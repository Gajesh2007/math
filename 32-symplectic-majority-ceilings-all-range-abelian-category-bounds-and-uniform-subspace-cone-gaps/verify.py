"""verify.py -- exact standalone verification script for Paper 32

    Symplectic Spin Majority Ceilings, All-Range Abelian-Category Matrix
    Bounds, and Uniform Twenty-Three-Label Subspace-Cone Gaps

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_4, F_8, F_9, F_16, and F_27),
rational Machin, Taylor, and artanh interval enclosures, and exact matrix
elimination. Section [0] audits this very source file and rejects inexact
numeric literals, division, floor-division, power, matmul, double-star,
backslash, forbidden names, duplicate top-level names, and imports outside
{ast, sys, fractions, itertools, collections}.

Exit status is 0, ending with ALL CHECKS PASSED, iff every check passes.
"""

import ast
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque

Fr = Fraction
NCHECK = [0]
FAILS = []
SECTION_COUNTS = []


def ok(cond, msg="check"):
    NCHECK[0] += 1
    if not cond:
        FAILS.append(str(msg))
        if len(FAILS) <= 25:
            print("   CHECK FAILED: " + str(msg))
            sys.stdout.flush()


def say(msg):
    print(msg)
    sys.stdout.flush()


def section(title):
    say("")
    say("== " + title)


def mark(tag):
    SECTION_COUNTS.append((tag, NCHECK[0]))


def fdiv(x, y):
    y = Fr(y)
    assert y != 0
    return Fr(x.numerator * y.denominator, x.denominator * y.numerator) if isinstance(x, Fr) else Fr(x) * Fr(y.denominator, y.numerator)


def finv(x):
    x = Fr(x)
    assert x != 0
    return Fr(x.denominator, x.numerator)


def idiv(a, b):
    q = Fr(a, b)
    assert q.denominator == 1
    return q.numerator


def floordiv(a, b):
    assert b > 0
    if a >= 0:
        q = 0
        rem = a
        step = b
        mul = 1
        while step <= rem:
            step <<= 1
            mul <<= 1
        while mul > 0:
            if step <= rem:
                rem -= step
                q += mul
            step >>= 1
            mul >>= 1
        return q
    return -floordiv((-a) + b - 1, b)


def ceildiv(a, b):
    assert b > 0
    return -floordiv(-a, b)


def ipow(base, exp):
    assert type(exp) is int and exp >= 0
    r = 1
    b = base
    e = exp
    while e:
        if e & 1:
            r *= b
        e >>= 1
        if e:
            b *= b
    return r


def fpow(base, exp):
    assert type(exp) is int and exp >= 0
    base = Fr(base)
    return Fr(ipow(base.numerator, exp), ipow(base.denominator, exp))


def modinv_p(a, p):
    a %= p
    assert a != 0
    res = 1
    b = a
    e = p - 2
    while e:
        if e & 1:
            res = (res * b) % p
        e >>= 1
        if e:
            b = (b * b) % p
    return res


def iisqrt(n):
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + floordiv(n, x)) >> 1
        if y >= x:
            assert x * x <= n < (x + 1) * (x + 1)
            return x
        x = y


def frac_sqrt_bounds(q, scale):
    q = Fr(q)
    assert q >= 0
    num = q.numerator * scale * scale
    den = q.denominator
    r = iisqrt(floordiv(num, den))
    lo = Fr(r, scale)
    hi = lo if (r * r * den == num) else Fr(r + 1, scale)
    assert lo * lo <= q <= hi * hi
    return lo, hi


def icomb(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return idiv(num, den)


def arctan_bounds(inv_m, terms):
    s = Fr(0)
    p = Fr(1, inv_m)
    m2 = inv_m * inv_m
    for k in range(terms):
        t = p * Fr(1, 2 * k + 1)
        s = s + t if (k % 2 == 0) else s - t
        p = p * Fr(1, m2)
    nxt = p * Fr(1, 2 * terms + 1)
    if terms % 2 == 0:
        return s, s + nxt
    return s - nxt, s


def pi_bounds():
    a5_lo, a5_hi = arctan_bounds(5, 18)
    a239_lo, a239_hi = arctan_bounds(239, 9)
    return 4 * (4 * a5_lo - a239_hi), 4 * (4 * a5_hi - a239_lo)


def arcsin_bounds(x, terms):
    x = Fr(x)
    s = Fr(0)
    x2 = x * x
    xp = x
    for k in range(terms):
        coeff = Fr(icomb(2 * k, k), 1 << (2 * k)) * Fr(1, 2 * k + 1)
        s += coeff * xp
        xp *= x2
    coeff_n = Fr(icomb(2 * terms, terms), 1 << (2 * terms)) * Fr(1, 2 * terms + 1)
    tail = coeff_n * xp * finv(1 - x2)
    return s, s + tail


def arccos_bounds(x, pi_lo, pi_hi, terms=20):
    as_lo, as_hi = arcsin_bounds(x, terms)
    return pi_lo * Fr(1, 2) - as_hi, pi_hi * Fr(1, 2) - as_lo


def ln_bounds(q, terms=80):
    q = Fr(q)
    assert q > 0
    m = 0
    u = q
    while u > Fr(3, 2):
        u = u * Fr(1, 2)
        m += 1
    while u < Fr(3, 4):
        u = u * 2
        m -= 1

    def artanh_series(t, n_terms):
        assert 0 <= abs(t) < 1
        t_pos = abs(t)
        s = Fr(0)
        tp = t_pos
        t2 = t_pos * t_pos
        for k in range(n_terms):
            s += fdiv(tp, 2 * k + 1)
            tp *= t2
        tail = tp * Fr(1, 2 * n_terms + 1) * finv(1 - t2)
        if t >= 0:
            return 2 * s, 2 * (s + tail)
        return -2 * (s + tail), -2 * s

    ln2_lo, ln2_hi = artanh_series(Fr(1, 3), terms)
    t_u = Fr(u.numerator - u.denominator, u.numerator + u.denominator)
    lu_lo, lu_hi = artanh_series(t_u, terms)
    if m >= 0:
        return m * ln2_lo + lu_lo, m * ln2_hi + lu_hi
    return m * ln2_hi + lu_lo, m * ln2_lo + lu_hi


def fmt_q(q, dec=10):
    q = Fr(q)
    assert q >= 0
    scale = ipow(10, dec)
    n = floordiv(q.numerator * scale, q.denominator)
    return str(floordiv(n, scale)) + "." + str(n % scale).zfill(dec)


def sci_int(n):
    assert type(n) is int and n >= 0
    s = str(n)
    if len(s) <= 4:
        return s
    return s[0] + "." + s[1:3] + "e+" + str(len(s) - 1)


class LCG:
    def __init__(self, seed):
        self.state = seed & 0xFFFFFFFF

    def next_u32(self):
        self.state = (1664525 * self.state + 1013904223) & 0xFFFFFFFF
        return self.state

    def randrange(self, bound):
        return (self.next_u32() >> 8) % bound

    def randint(self, lo, hi):
        return lo + self.randrange(hi - lo + 1)


# =====================================================================
# Shared GF(2^d), F_2 subspace, and M_3(F_3) linear algebra helpers
# =====================================================================

def gf2_ext_mul(a, b, mod, deg):
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        a <<= 1
        if a & (1 << deg):
            a ^= mod
    return res


def gf2_ext_inv(a, mod, deg):
    assert a != 0
    res = 1
    p = a
    e = (1 << deg) - 2
    while e:
        if e & 1:
            res = gf2_ext_mul(res, p, mod, deg)
        p = gf2_ext_mul(p, p, mod, deg)
        e >>= 1
    return res


def gf2_mat_mul(A, B, mod, deg):
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0] * m for _ in range(n)]
    for i in range(n):
        for k in range(p):
            a = A[i][k]
            if a == 0:
                continue
            for j in range(m):
                b = B[k][j]
                if b:
                    C[i][j] ^= gf2_ext_mul(a, b, mod, deg)
    return C


def mat_tr(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def gf2_mat_add(A, B):
    return [[A[i][j] ^ B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def gf2_mat_inv(A, mod, deg):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c]), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        iv = gf2_ext_inv(M[c][c], mod, deg)
        M[c] = [gf2_ext_mul(x, iv, mod, deg) for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [M[i][j] ^ gf2_ext_mul(f, M[c][j], mod, deg) for j in range(2 * n)]
    return [row[n:] for row in M]


def gf2_ext_rank(rows, mod, deg):
    piv = {}
    for row in rows:
        r = list(row)
        while any(r):
            j = next(i for i, v in enumerate(r) if v)
            if j in piv:
                s = r[j]
                p = piv[j]
                r = [v ^ gf2_ext_mul(pv, s, mod, deg) for v, pv in zip(r, p)]
            else:
                iv = gf2_ext_inv(r[j], mod, deg)
                piv[j] = [gf2_ext_mul(v, iv, mod, deg) for v in r]
                break
    return len(piv)


def gf2_ext_nullspace(rows, n, mod, deg):
    piv = {}
    for row in rows:
        r = list(row)
        while any(r):
            j = next(i for i, v in enumerate(r) if v)
            if j in piv:
                s = r[j]
                p = piv[j]
                r = [v ^ gf2_ext_mul(pv, s, mod, deg) for v, pv in zip(r, p)]
            else:
                iv = gf2_ext_inv(r[j], mod, deg)
                piv[j] = [gf2_ext_mul(v, iv, mod, deg) for v in r]
                break
    for c in sorted(piv.keys(), reverse=True):
        for c2 in list(piv.keys()):
            if c2 < c and piv[c2][c]:
                s = piv[c2][c]
                piv[c2] = [v ^ gf2_ext_mul(pv, s, mod, deg) for v, pv in zip(piv[c2], piv[c])]
    free = [j for j in range(n) if j not in piv]
    basis = []
    for f in free:
        v = [0] * n
        v[f] = 1
        for c, row in piv.items():
            v[c] = row[f]
        basis.append(v)
    return basis


def gf2_ext_inter_dim(A, B, mod, deg):
    return gf2_ext_rank(A, mod, deg) + gf2_ext_rank(B, mod, deg) - gf2_ext_rank(A + B, mod, deg)


def gf2_ext_solve_cols(cols, target, n, mod, deg):
    m = len(cols)
    M = [[cols[r][k] for r in range(m)] + [target[k]] for k in range(n)]
    piv = {}
    for row in M:
        r = list(row)
        while any(r[:m]):
            j = next(t for t in range(m) if r[t])
            if j in piv:
                s = r[j]
                p = piv[j]
                r = [v ^ gf2_ext_mul(pv, s, mod, deg) for v, pv in zip(r, p)]
            else:
                iv = gf2_ext_inv(r[j], mod, deg)
                piv[j] = [gf2_ext_mul(v, iv, mod, deg) for v in r]
                break
        if not any(r[:m]) and r[m]:
            return None
    for c in sorted(piv.keys(), reverse=True):
        for c2 in list(piv.keys()):
            if c2 < c and piv[c2][c]:
                s = piv[c2][c]
                piv[c2] = [v ^ gf2_ext_mul(pv, s, mod, deg) for v, pv in zip(piv[c2], piv[c])]
    x = [0] * m
    for c, row in piv.items():
        x[c] = row[m]
    return x


def basis2(rows):
    piv = {}
    out = []
    for x in rows:
        w = x
        while w:
            i = w.bit_length()
            if i in piv:
                w ^= piv[i]
            else:
                piv[i] = w
                out.append(x)
                break
    return out


def rref2_len(rows):
    return len(basis2(rows))


def sum2(A, B):
    return basis2(list(A) + list(B))


def dim_int2(A, B):
    return len(A) + len(B) - rref2_len(list(A) + list(B))


def dist2(A, B):
    return len(A) + len(B) - 2 * dim_int2(A, B)


def inter2(A, B, shift=16):
    rows = [(v << shift) | v for v in A] + [(v << shift) for v in B]
    piv = {}
    out = []
    for r in rows:
        x = r
        while x:
            i = x.bit_length() - 1
            if i < shift:
                out.append(x)
                break
            if i in piv:
                x ^= piv[i]
            else:
                piv[i] = x
                break
    return basis2(out)


def comp2_in(A, B, shift=16):
    inter_ab = inter2(A, B, shift)
    piv = {}
    for v in inter_ab:
        w = v
        while w:
            i = w.bit_length()
            if i in piv:
                w ^= piv[i]
            else:
                piv[i] = w
                break
    out = []
    for v in B:
        w = v
        while w:
            i = w.bit_length()
            if i in piv:
                w ^= piv[i]
            else:
                piv[i] = w
                out.append(v)
                break
    return out


def rank_mod(rows, mod):
    mat = [list(r) for r in rows]
    m = 0
    ncols = len(mat[0])
    for c in range(ncols):
        pick = next((r for r in range(m, len(mat)) if mat[r][c] % mod), None)
        if pick is None:
            continue
        mat[m], mat[pick] = mat[pick], mat[m]
        inv = 1 if mod == 2 else (mat[m][c] % 3)
        mat[m] = [(x * inv) % mod for x in mat[m]]
        for r in range(m + 1, len(mat)):
            f = mat[r][c] % mod
            if f:
                mat[r] = [(mat[r][k] - f * mat[m][k]) % mod for k in range(ncols)]
        m += 1
    return m


I3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
E11_E22 = (1, 0, 0, 0, 1, 0, 0, 0, 0)
E11_E33 = (1, 0, 0, 0, 0, 0, 0, 0, 1)
E22_E33 = (0, 0, 0, 0, 1, 0, 0, 0, 1)


def dot3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def dotn3(u, v):
    return sum(a * b for a, b in zip(u, v)) % 3


def outer3(u, v, scale=1):
    return tuple((scale * u[i] * v[j]) % 3 for i in range(3) for j in range(3))


def m3_add(a, b, s=1):
    return tuple((x + s * y) % 3 for x, y in zip(a, b))


def m3_mul(a, b):
    return tuple(
        (a[3 * i] * b[j] + a[3 * i + 1] * b[3 + j] + a[3 * i + 2] * b[6 + j]) % 3
        for i in range(3)
        for j in range(3)
    )


def m3_det(m):
    a, b, c, d, e, g, h, i, j = m
    return (a * (e * j - g * i) - b * (d * j - g * h) + c * (d * i - e * h)) % 3


def m3_rk(m):
    if m3_det(m) != 0:
        return 3
    for r, s in ((0, 3), (0, 6), (3, 6)):
        for t, u in ((0, 1), (0, 2), (1, 2)):
            if (m[r + t] * m[s + u] - m[r + u] * m[s + t]) % 3 != 0:
                return 2
    return 1 if any(m) else 0


def m3_inv(m):
    d = m3_det(m)
    assert d != 0
    a, b, c, dd, e, g, h, i, j = m
    cof = (
        (e * j - g * i) % 3, (c * i - b * j) % 3, (b * g - c * e) % 3,
        (g * h - dd * j) % 3, (a * j - c * h) % 3, (c * dd - a * g) % 3,
        (dd * i - e * h) % 3, (b * h - a * i) % 3, (a * e - b * dd) % 3,
    )
    return tuple((x * d) % 3 for x in cof)


def m3_row_normal(m):
    rows = [(m[0], m[1], m[2]), (m[3], m[4], m[5]), (m[6], m[7], m[8])]
    for v in product((0, 1, 2), repeat=3):
        if v != (0, 0, 0) and next(x for x in v if x != 0) == 1:
            if all(dot3(r, v) == 0 for r in rows):
                return v
    raise AssertionError("No normal vector found")


def m3_col_normal(m):
    mt = (m[0], m[3], m[6], m[1], m[4], m[7], m[2], m[5], m[8])
    return m3_row_normal(mt)


# =====================================================================
# [0] AST and raw-text exact-rational self-audit
# =====================================================================

def self_audit():
    section("[0] AST and raw-text exact-rational self-audit")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    lines = src.splitlines()
    slash_ch = chr(47)
    bslash_ch = chr(92)
    dstar = chr(42) + chr(42)
    ok(slash_ch not in src, "no slash character anywhere in source")
    ok(bslash_ch not in src, "no backslash character anywhere in source")
    ok(dstar not in src, "no double-star anywhere in source")

    tree = ast.parse(src)
    allowed_imports = {
        "ast": None,
        "sys": None,
        "fractions": {"Fraction"},
        "itertools": {"combinations", "permutations", "product"},
        "collections": {"Counter", "defaultdict", "deque"},
    }
    forbidden_names = {
        "fl" + "oat", "com" + "plex", "ro" + "und", "p" + "ow",
        "ev" + "al", "ex" + "ec", "com" + "pile", "__im" + "port__",
        "div" + "mod",
    }
    forbidden_ops = (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in forbidden_names, "no inexact numeric literal")
        elif isinstance(node, ast.operator):
            ok(not isinstance(node, forbidden_ops), "no forbidden binary op")
        elif isinstance(node, ast.AugAssign):
            ok(not isinstance(node.op, forbidden_ops), "no forbidden augassign op")
        elif isinstance(node, ast.Name):
            ok(node.id not in forbidden_names, "no forbidden name: " + node.id)
        elif isinstance(node, ast.Attribute):
            ok(node.attr not in forbidden_names, "no forbidden attr: " + node.attr)
        elif isinstance(node, ast.Import):
            for al in node.names:
                ok(al.name in allowed_imports and allowed_imports[al.name] is None, "allowed import")
        elif isinstance(node, ast.ImportFrom):
            ok(node.module in allowed_imports and allowed_imports[node.module] is not None, "allowed from-import")
            if node.module in allowed_imports and allowed_imports[node.module] is not None:
                for al in node.names:
                    ok(al.name in allowed_imports[node.module], "allowed imported symbol")

    top_names = []
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_names.append(stmt.name)
        elif isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name):
                    top_names.append(tgt.id)
    ok(len(top_names) == len(set(top_names)), "unique top-level names")
    say("   source lines: " + str(len(lines)) + ", AST nodes: " + str(node_count)
        + ", unique top-level names: " + str(len(top_names)))
    mark("[0]")


# =====================================================================
# PART I: Symplectic spin majority ceilings and Sym_3(F_3) b=0 bounds
# =====================================================================

def verify_part_I_1():
    section("[I.1] Fifteen-matrix non-Fano geometry in Sym_3(F_3)")
    pnames = ["A", "B", "C", "D", "d", "e", "h"]
    lnames = ["U", "V", "W", "X", "Y", "Z", "T"]
    cols = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    P = [outer3(cols[i], cols[i], 1 if i < 4 else -1) for i in range(7)]
    Ldefs = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5)]
    L = [m3_add(P[i], P[j]) for i, j in Ldefs]

    ok(all(m3_rk(P[i]) == 1 for i in range(7)), "7 points have rank 1")
    ok(all(m3_rk(L[l]) == 2 and L[l] == m3_add(P[Ldefs[l][0]], P[Ldefs[l][1]]) for l in range(7)),
       "7 lines have rank 2 and equal sum of first two points")

    inc = [[i for i in range(7) if m3_rk(m3_add(L[l], P[i], -1)) == 1] for l in range(7)]
    ok(inc == [[0, 1, 4], [0, 2, 5], [1, 2, 6], [0, 3, 6], [1, 3, 5], [2, 3, 4], [4, 5]],
       "exact 20-incidence list")
    ok(sum(len(x) for x in inc) == 20 and sum(7 - len(x) for x in inc) == 29,
       "20 incidences and 29 non-incidences")
    noninc_rks = {m3_rk(m3_add(L[l], P[i], -1)) for l in range(7) for i in range(7) if i not in inc[l]}
    ok(noninc_rks == {3}, "all 29 non-incidences have rank 3")
    pp_rks = {m3_rk(m3_add(P[i], P[j], -1)) for i in range(7) for j in range(i + 1, 7)}
    ok(pp_rks == {2}, "all 21 point pairs have rank 2")
    ll_cnt = Counter(m3_rk(m3_add(L[a], L[b], -1)) for a in range(7) for b in range(a + 1, 7))
    ok(ll_cnt == Counter({2: 19, 3: 2}), "line pair ranks: 19 rank-2, 2 rank-3")
    ok([(lnames[a], lnames[b]) for a in range(7) for b in range(a + 1, 7)
        if m3_rk(m3_add(L[a], L[b], -1)) == 3] == [("W", "T"), ("X", "T")],
       "exact rank-3 line pairs (W, T) and (X, T)")

    zero = (0,) * 9
    cube_count = 0
    all_cubes_ok = True
    for i in range(7):
        ls = [l for l in range(7) if i in inc[l]]
        for a in range(len(ls)):
            for b in range(a + 1, len(ls)):
                l1, l2 = ls[a], ls[b]
                s0 = P[i]
                s1 = m3_add(L[l1], P[i], -1)
                s2 = m3_add(L[l2], P[i], -1)
                verts = [zero, s0, s1, m3_add(s0, s1), s2, m3_add(s0, s2), m3_add(s1, s2),
                         m3_add(m3_add(s0, s1), s2)]
                if verts[3] != L[l1] or verts[5] != L[l2]:
                    all_cubes_ok = False
                for u in range(8):
                    for v in range(u + 1, 8):
                        if m3_rk(m3_add(verts[u], verts[v], -1)) != (u ^ v).bit_count():
                            all_cubes_ok = False
                if not (m3_rk(s0) == 1 and m3_rk(s1) == 1 and m3_rk(s2) == 1 and m3_rk(verts[7]) == 3):
                    all_cubes_ok = False
                cube_count += 1
    ok(all_cubes_ok and cube_count == 19, "all 19 incident triples form Hamming-rank 3-cubes")

    neg_h = tuple((-x) % 3 for x in P[6])
    ok(m3_add(m3_add(L[0], L[5]), L[6]) == neg_h and m3_add(m3_add(L[1], L[4]), L[6]) == neg_h,
       "ternary identities U+Z+T = V+Y+T = -h")

    mp = {0: 0, 1: 1, 2: 4, 3: 5, 4: 3, 5: 2, 6: 6}
    ml = {0: 0, 1: 1, 2: 5, 3: 4, 4: 2, 5: 3, 6: 6}
    ok(all((i in inc[l]) == (ml[l] in inc[mp[i]]) for i in range(7) for l in range(7)),
       "self-duality isomorphism of 15-matrix non-Fano design")
    mark("[I.1]")
    return pnames, lnames, inc


def verify_part_I_2(pnames, lnames, inc):
    section("[I.2] Non-commutative GL_n(K) symplectic obstruction and quantitative gap")
    for n, mod, deg, trials in [(1, 3, 1, 1), (2, 3, 1, 120), (2, 7, 2, 120), (3, 3, 1, 80), (4, 3, 1, 40)]:
        q = 1 << deg
        rng = LCG(181 + 31 * n + q)

        def rand_gl():
            while True:
                M = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
                if gf2_mat_inv(M, mod, deg) is not None:
                    return M

        mm = lambda X, Y: gf2_mat_mul(X, Y, mod, deg)
        mi = lambda X: gf2_mat_inv(X, mod, deg)
        all_ok = True
        for _ in range(trials):
            while True:
                S = rand_gl()
                S = gf2_mat_add(S, mat_tr(S))
                for i in range(n):
                    S[i][i] = rng.randrange(q)
                if mi(S) is not None:
                    break
            M1 = rand_gl()
            B = mm(mi(M1), S)
            A = rand_gl()
            Qm = rand_gl()
            R = rand_gl()
            M2 = mm(mat_tr(mi(A)), M1)
            C = mm(B, mi(A))
            M3 = mm(M1, C)
            if mat_tr(M3) != mm(M2, B):
                all_ok = False
            D = mm(Qm, mi(R))
            Pm = mm(R, mm(mi(B), C))
            if Pm != mm(R, mi(A)):
                all_ok = False
            if mm(M3, mi(Pm)) != mm(mat_tr(S), mi(R)):
                all_ok = False
            if mm(mm(M3, mi(Pm)), mi(D)) != mm(mm(mat_tr(A), mat_tr(M3)), mi(Qm)):
                all_ok = False
            al = mm(mi(Pm), R)
            be = mm(mi(R), Pm)
            if al != A or be != mi(A):
                all_ok = False
            b_wp = gf2_mat_add(mat_tr(M1), mm(mm(mm(mat_tr(M1), mi(R)), Pm), al))
            b_wq = gf2_mat_add(mat_tr(M2), mm(mat_tr(M1), be))
            if any(x != 0 for row in b_wp for x in row) or any(x != 0 for row in b_wq for x in row):
                all_ok = False
        ok(all_ok, "GL_n(K) char-2 forced vanishing n=" + str(n) + " q=" + str(q) + " (" + str(trials) + " trials)")

    def check_8n_gram(n, mod, deg):
        q = 1 << deg
        rng = LCG(700 + 13 * n + q)
        ident = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

        def rand_gl():
            while True:
                M = [[rng.randrange(q) for _ in range(n)] for _ in range(n)]
                if gf2_mat_inv(M, mod, deg) is not None:
                    return M

        mi_loc = lambda X: gf2_mat_inv(X, mod, deg)
        while True:
            S = rand_gl()
            S = gf2_mat_add(S, mat_tr(S))
            for i in range(n):
                S[i][i] = rng.randrange(q)
            if mi_loc(S) is not None:
                break
        M1 = rand_gl()
        B = gf2_mat_mul(mi_loc(M1), S, mod, deg)
        A = rand_gl()
        C = gf2_mat_mul(B, mi_loc(A), mod, deg)
        Qm = rand_gl()
        R = rand_gl()
        D = gf2_mat_mul(Qm, mi_loc(R), mod, deg)
        Pm = gf2_mat_mul(R, mi_loc(A), mod, deg)
        al = A
        be = mi_loc(A)

        def make_span(terms):
            rows = [[0] * (8 * n) for _ in range(n)]
            for bidx, M in terms:
                for r in range(n):
                    for c in range(n):
                        rows[r][bidx * n + c] ^= M[c][r]
            return rows

        def add_spans(s1, s2):
            return [[a ^ b for a, b in zip(r1, r2)] for r1, r2 in zip(s1, s2)]

        def mul_span(sp, M):
            out = [[0] * (8 * n) for _ in range(n)]
            for r in range(n):
                for k in range(n):
                    c = M[k][r]
                    if c:
                        for j in range(8 * n):
                            out[r][j] ^= gf2_ext_mul(c, sp[k][j], mod, deg)
            return out

        uA, vA = make_span([(0, ident)]), make_span([(1, ident)])
        uB, wB = make_span([(2, ident)]), make_span([(3, ident)])
        vC, wC = make_span([(4, ident)]), make_span([(5, ident)])
        xD, yD = make_span([(6, ident)]), make_span([(7, ident)])
        aX = add_spans(uA, mul_span(vA, A))
        bY = add_spans(uB, mul_span(wB, B))
        cZ = add_spans(vC, mul_span(wC, C))
        dZ = add_spans(xD, mul_span(yD, D))
        pU = add_spans(uA, uB)
        pZ = add_spans(cZ, mul_span(dZ, Pm))
        qV = add_spans(vA, vC)
        qY = add_spans(bY, mul_span(yD, Qm))
        rW = add_spans(wB, wC)
        rX = add_spans(aX, mul_span(xD, R))
        pT = add_spans(pU, mul_span(pZ, al))
        qT = add_spans(qV, mul_span(qY, be))

        Ps = [uA + vA, uB + wB, vC + wC, xD + yD, pU + pZ, qV + qY, rW + rX]
        Ls = [uA + uB, vA + vC, wB + wC, aX + xD, bY + yD, cZ + dZ, pT + qT]
        dim_v = 8 * n
        pidx = {}
        cnt = 0
        for i in range(dim_v):
            for j in range(i + 1, dim_v):
                pidx[(i, j)] = cnt
                pidx[(j, i)] = cnt
                cnt += 1

        def eq_row(x, y):
            row = [0] * cnt
            for i in range(dim_v):
                if x[i]:
                    for j in range(dim_v):
                        if y[j] and i != j:
                            row[pidx[(i, j)]] ^= gf2_ext_mul(x[i], y[j], mod, deg)
            return row

        def ev(sol, x, y):
            s = 0
            for i in range(dim_v):
                if x[i]:
                    for j in range(dim_v):
                        if y[j] and i != j:
                            s ^= gf2_ext_mul(sol[pidx[(i, j)]], gf2_ext_mul(x[i], y[j], mod, deg), mod, deg)
            return s

        eqs = []
        for i in range(7):
            for a in range(len(Ps[i])):
                for b in range(a + 1, len(Ps[i])):
                    eqs.append(eq_row(Ps[i][a], Ps[i][b]))
        for l in range(7):
            for a in range(len(Ls[l])):
                for b in range(a + 1, len(Ls[l])):
                    eqs.append(eq_row(Ls[l][a], Ls[l][b]))
        for l in range(7):
            for i in inc[l]:
                for x in Ps[i]:
                    for y in Ls[l]:
                        eqs.append(eq_row(x, y))
        ns = gf2_ext_nullspace(eqs, cnt, mod, deg)
        if n == 1:
            sol = ns[0]
            bad = []
            for l in range(7):
                for i in range(7):
                    if i not in inc[l]:
                        a0 = ev(sol, Ps[i][0], Ls[l][0])
                        b0 = ev(sol, Ps[i][0], Ls[l][1])
                        c0 = ev(sol, Ps[i][1], Ls[l][0])
                        d0 = ev(sol, Ps[i][1], Ls[l][1])
                        if (gf2_ext_mul(a0, d0, mod, deg) ^ gf2_ext_mul(b0, c0, mod, deg)) == 0:
                            bad.append((pnames[i], lnames[l]))
            ok(len(ns) == 1 and bad == [("h", "T")] and ev(sol, rW[0], pT[0]) == 0 and ev(sol, rW[0], qT[0]) == 0,
               "8x8 Gram unique nullspace forces (h, T) drop q=" + str(q))
        else:
            ok(len(ns) >= 1 and all(ev(sol, rw_v, lt_v) == 0 for sol in ns for rw_v in rW for lt_v in pT + qT),
               "16x16 Gram nullspace forces B(rW, L_T)=0 over F_2")

    check_8n_gram(1, 3, 1)
    check_8n_gram(1, 7, 2)
    check_8n_gram(1, 0x13, 4)
    check_8n_gram(2, 3, 1)

    S_map = {
        "uA": (0, 0), "uB": (1, 0), "pU": (4, 0),
        "vA": (0, 1), "vC": (2, 1), "qV": (5, 1),
        "wB": (1, 2), "wC": (2, 2), "rW": (6, 2),
        "aX": (0, 3), "xD": (3, 3), "rX": (6, 3),
        "bY": (1, 4), "yD": (3, 4), "qY": (5, 4),
        "cZ": (2, 5), "dZ": (3, 5), "pZ": (4, 5),
        "pT": (4, 6), "qT": (5, 6),
    }
    ok(all(pi in inc[li] for pi, li in S_map.values()), "all 20 generator subspaces sit in incident pairs")
    inc_pairs_used = [
        ("vA", "wC"), ("vA", "uB"), ("vC", "wB"), ("qV", "yD"),
        ("wB", "uA"), ("wC", "vA"), ("rW", "aX"),
        ("rX", "wB"), ("uA", "wB"), ("xD", "bY"), ("xD", "rW"),
        ("qY", "vA"), ("uB", "vA"), ("yD", "aX"), ("yD", "qV"),
        ("pU", "cZ"), ("uA", "vC"), ("uB", "wC"),
        ("pU", "dZ"), ("uA", "xD"), ("uB", "yD"),
        ("cZ", "xD"), ("vC", "dZ"),
        ("uB", "pZ"), ("uB", "wC"), ("uB", "yD"),
        ("qV", "pT"), ("vA", "uB"), ("vC", "uA"), ("vA", "wC"), ("vA", "xD"), ("vC", "dZ"),
        ("wB", "uA"), ("wC", "uB"), ("wB", "vC"), ("wB", "yD"), ("wC", "dZ"),
        ("pU", "qT"), ("uA", "vC"), ("uB", "vA"), ("pU", "bY"), ("uB", "yD"),
        ("wB", "vC"), ("wB", "yD"), ("wC", "qV"), ("wC", "bY"), ("cZ", "yD"),
    ]
    ok(all((S_map[f][0] in inc[S_map[g][1]]) or (S_map[g][0] in inc[S_map[f][1]]) for f, g in inc_pairs_used),
       "all 47 pairing-loss pairs contain an incidence")
    iso_pairs_used = [
        ("qV", "qY", "P"), ("wB", "uB", "P"), ("wC", "cZ", "P"), ("wB", "wC", "L"),
        ("vA", "vC", "L"), ("vC", "wC", "P"), ("uA", "vA", "P"), ("wB", "bY", "P"),
    ]
    ok(all((S_map[f][0] == S_map[g][0]) if knd == "P" else (S_map[f][1] == S_map[g][1]) for f, g, knd in iso_pairs_used),
       "all 8 isotropy pairs share a point or line")
    ok(all(pi not in inc[li] for pi, li in [(0, 2), (6, 6)]), "pairs (A, W) and (h, T) are non-incident")

    hp_P, hp_L, s_hi, pp, ll, pl_i = 1, 3, 2, 1, 3, 1
    d_m = 5 * (hp_L + pp) + 2 * (hp_P + ll)
    ker = {
        "uA": 0, "uB": pp, "pU": pp, "vA": ll, "aX": ll,
        "vC": ll + pp, "qV": ll + pp, "wB": pp + ll, "bY": pp + ll,
        "wC": 2 * pp + ll, "rW": 2 * pp + ll, "xD": ll + pp, "rX": ll + pp,
        "yD": 2 * pp + ll, "qY": 2 * pp + ll,
    }
    rk_M2_def = hp_P + (d_m + s_hi + ker["vA"]) + (hp_L + pp) + pl_i + (d_m + s_hi + ker["wB"]) + s_hi
    e_M2_M3T = 3 * pl_i
    e_M1_M2 = 3 * pl_i
    e_GC = pl_i + 2 * pl_i + e_M1_M2 + e_M2_M3T
    e_GD = pl_i + 8 * pl_i
    codim_pi1_C = d_m + hp_P + ker["wC"] + ll
    e_st = (rk_M2_def + codim_pi1_C) + (8 * pl_i + e_GC)
    codim_pi1_D = d_m + hp_P + ker["yD"] + ll
    e_sym = (e_st + e_GD) + codim_pi1_D
    e_xs = 9 * pl_i + rk_M2_def
    e_ut = 11 * pl_i + rk_M2_def
    e_rWpT = e_ut + e_st + 10 * pl_i
    ker_u_al = (ll + (pp + ll)) + (ll + ker["vC"] + ker["wC"]) + (ll + ker["xD"] + ker["yD"])
    e_codim_pT = s_hi + 5 * d_m + 3 * hp_P + hp_L + ker_u_al + ker["pU"] + ll
    e_codim_rW = d_m + s_hi + ker["rW"]
    rk_rWpT = e_codim_rW + e_codim_pT + e_rWpT
    e_rWqT = 28 * pl_i + e_sym
    ker_qT = ll + ker["qV"] + ker["qY"]
    e_codim_qT = d_m + hp_P + ker_qT + s_hi
    codim_pi2_C = d_m + hp_P + ker["vC"] + ll
    e_codim_rW2 = d_m + s_hi + ker["rW"] + codim_pi2_C
    rk_rWqT = e_codim_rW2 + e_codim_qT + e_rWqT
    C_n = hp_P + hp_L + pp + rk_rWpT + rk_rWqT
    ok((d_m, rk_M2_def, e_st, e_sym, e_xs, e_ut, e_rWpT, ker_u_al, e_codim_pT, e_codim_rW, rk_rWpT)
       == (28, 75, 129, 175, 84, 86, 225, 31, 183, 35, 443), "exact quantitative bounds (pT branch)")
    ok((e_rWqT, e_codim_qT, e_codim_rW2, rk_rWqT, C_n) == (203, 43, 71, 317, 765),
       "exact quantitative bounds (qT branch, C_n = 765)")
    C_s_d = 7 * C_n + 20
    C_k_d = 3 * C_s_d + 1
    c_gap = Fr(1, 3 * C_k_d)
    C_eps = Fr(2 * C_s_d + 1, C_k_d)
    ok(C_s_d == 5375 and C_k_d == 16126 and c_gap == Fr(1, 48378) and C_eps == Fr(10751, 16126) == Fr(2, 3) + c_gap,
       "exact uniform gap constants c = 1 over 48378 and C_eps = 10751 over 16126")
    mark("[I.2]")
    return c_gap, C_eps


def make_B(k):
    return [Fr(icomb(i, i >> 1), 1 << i) if (i % 2 == 0) else Fr(0) for i in range(k)]


def make_f_maj(k):
    B = make_B(k)
    f = [Fr(0)] * (k + 1)
    for i in range(k):
        f[i + 1] = f[i] + B[i] * B[k - 1 - i]
    assert f[k] == 1
    return f


def maj_dist(k, a, r, f=None):
    if f is None:
        f = make_f_maj(k)
    p = k - a - r
    tot = Fr(0)
    for j in range(p + 1):
        tot += Fr(icomb(p, j), 1 << p) * f[r + j]
    return tot


def verify_part_I_3(c_gap, C_eps):
    section("[I.3] Odd-majority Fourier weights, Family A, Borell ceilings, and M1_sym")
    pi_lo, pi_hi = pi_bounds()
    as_lo, as_hi = arcsin_bounds(Fr(1, 3), 20)
    ac_lo = pi_lo * Fr(1, 2) - as_hi
    ac_hi = pi_hi * Fr(1, 2) - as_lo
    thr_lo = pi_lo * finv(ac_hi)
    thr_hi = pi_hi * finv(ac_lo)
    ac_over_pi_hi = ac_hi * finv(pi_lo)
    ok(Fr(25521496560, 10000000000) < thr_lo and thr_hi < Fr(25521496561, 10000000000),
       "pi over arccos(1 over 3) bracketed to 10 decimals")

    def A_coeff(nn, jj):
        s = 0
        for t in range(nn + 1):
            if t <= 2 * jj and nn - t <= 2 * nn - 2 * jj:
                sgn = -1 if (t % 2 == 1) else 1
                s += sgn * icomb(2 * jj, t) * icomb(2 * nn - 2 * jj, nn - t)
        return s

    fw_ok = True
    for n in range(26):
        k = 2 * n + 1
        B = make_B(k)
        W = [Fr(k, 2 * j + 1) * B[2 * j] * B[2 * n] * B[2 * n - 2 * j] for j in range(n + 1)]
        if sum(W) != 1:
            fw_ok = False
        if n <= 12:
            for j in range(1, n + 1):
                if (2 * n - 2 * j + 1) * A_coeff(n, j) != -(2 * j - 1) * A_coeff(n, j - 1):
                    fw_ok = False
            f = make_f_maj(k)
            for a in range(k + 1):
                cf = sum(W[j] * Fr(icomb(a, 2 * j + 1), icomb(k, 2 * j + 1)) for j in range(n + 1))
                if cf != 1 - 2 * maj_dist(k, a, 0, f):
                    fw_ok = False
    ok(fw_ok, "closed-form maj_k Fourier weights and recurrence for odd k=1..51")

    bf_ok = True
    for k in (1, 3, 5, 7, 9):
        n = k >> 1
        B = make_B(k)
        W_exp = [Fr(k, 2 * j + 1) * B[2 * j] * B[2 * n] * B[2 * n - 2 * j] for j in range(n + 1)]
        for j in range(n + 1):
            m = 2 * j + 1
            s_tot = 0
            for mask in range(1 << k):
                maj_sgn = 1 if mask.bit_count() > n else -1
                par = ((mask & ((1 << m) - 1)).bit_count()) & 1
                s_tot += maj_sgn if par == 0 else -maj_sgn
            c_hat = Fr(s_tot, 1 << k)
            if icomb(k, m) * c_hat * c_hat != W_exp[j]:
                bf_ok = False
    ok(bf_ok, "brute-force Walsh-Fourier transform matches for k=1,3,5,7,9")

    mono_ok = True
    for n in range(1, 200):
        B2n = Fr(icomb(2 * n, n), 1 << (2 * n))
        B2n2 = Fr(icomb(2 * n + 2, n + 1), 1 << (2 * n + 2))
        if not ((2 * n + 2) * B2n2 * B2n2 > 2 * n * B2n * B2n and 2 * n * B2n * B2n < 2 * finv(pi_lo)):
            mono_ok = False
        if n <= 100:
            for i in range(1, floordiv(n, 3) + 1):
                if not ((2 * n - 6 * i + 3) * (2 * n - 6 * i) < (2 * n - 2 * i + 1) * (2 * n - 2 * i + 1)):
                    mono_ok = False
    ok(mono_ok, "2n B_{2n}^2 monotonicity, upper cap 2 over pi, and pair cancellation")

    r0_ok = True
    for k in range(3, 152, 2):
        f = make_f_maj(k)
        for s in range(0, floordiv(k - 1, 3) + 1):
            if not (maj_dist(k, s, 0, f) > ac_over_pi_hi):
                r0_ok = False
    ok(r0_ok, "r_1=0 bound holds for all odd k=3..151")

    abel_ok = True
    for k in range(3, 32, 2):
        n = k >> 1
        B = make_B(k)
        f = make_f_maj(k)
        q = [B[i] * B[k - 1 - i] for i in range(k)]
        for s in range(k):
            for r in range(1, floordiv(k - s - 1, 2) + 1):
                p = k - s - 2 * r
                lhs = 8 * (maj_dist(k, s + r, r, f) - maj_dist(k, s + r - 1, r - 1, f))
                rhs = sum(Fr(icomb(p - 1, j), 1 << (p - 1)) * (q[r - 1 + j] - q[r + 1 + j]) for j in range(p))
                if lhs != rhs or lhs < 0:
                    abel_ok = False
                abel = Fr(0)
                for u in range((n + 1) >> 1):
                    diff_q = q[2 * u] - q[2 * u + 2]
                    j1 = 2 * u - (r - 1)
                    j2 = 2 * n - 2 * u - 2 - (r - 1)
                    p1 = Fr(icomb(p - 1, j1), 1 << (p - 1)) if (0 <= j1 <= p - 1) else Fr(0)
                    p2 = Fr(icomb(p - 1, j2), 1 << (p - 1)) if (0 <= j2 <= p - 1) else Fr(0)
                    if diff_q < 0 or p1 < p2:
                        abel_ok = False
                    abel += diff_q * (p1 - p2)
                if abel != rhs:
                    abel_ok = False
    ok(abel_ok, "p_1>=1 telescoping and Abel partial-sum nonnegativity for odd k=3..31")
    ok(maj_dist(5, 3, 2) == Fr(3, 8) and maj_dist(5, 2, 1) == Fr(7, 16) and maj_dist(5, 1, 0) == Fr(55, 128)
       and Fr(3, 8) < Fr(55, 128) < Fr(7, 16),
       "p_1=0 counterexample to monotonicity at k=5, s=1, r=2 (3 over 8 < 55 over 128 < 7 over 16)")

    p0_ok = True
    for k in range(3, 102, 2):
        n = k >> 1
        f = make_f_maj(k)
        for s in range(1, k, 2):
            if 3 * s > k - 4:
                continue
            r1 = (k - s) >> 1
            a1 = s + r1
            if not (maj_dist(k, a1, r1, f) > ac_over_pi_hi):
                p0_ok = False
            if r1 % 2 == 0:
                if not (3 * (s + 1) <= 2 * n):
                    p0_ok = False
            else:
                if not (3 * (s - 1) < 2 * n):
                    p0_ok = False
    ok(p0_ok, "p_1=0 non-Family-A bound holds for all odd k=3..101")

    fam_ok = True
    for m in range(1, 101):
        k = 6 * m - 1
        a1, r1 = 4 * m - 1, 2 * m
        cands = [(a2, r2) for a2 in range(2 * a1 - k, r1 + 1) for r2 in range(a1, k - a2 + 1)]
        if cands != [(2 * m - 1, 4 * m - 1), (2 * m - 1, 4 * m), (2 * m, 4 * m - 1)]:
            fam_ok = False
        if not (2 * (2 * m - 1) + (4 * m - 1) < 2 * a1):
            fam_ok = False
        if not (2 * (2 * m) > a1):
            fam_ok = False
        if m >= 3 and not (9 * (2 * m - 1) - 4 * a1 == 2 * m - 5 > 0):
            fam_ok = False
    ok(fam_ok, "Family A Branches 1 (m>=1), 3 (m>=1), and 2 (m>=3) eliminated for m=1..100")

    fU, fV, fW, fX, fY = [1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]
    fZ, fT = [1, 1, 1, 1, 1], [0, 1, 2, 3, 1]
    F5 = [fU, fV, fW, fX, fY, fZ, fT]
    Eh = [fW, fX, [1, 2, 0, 0, 3]]
    Es = [[fU, fV, fX], [fU, fW, fY], [fV, fW, fZ], [fX, fY, fZ], [fU, fZ, fT], [fV, fY, fT], Eh]
    inc_pt = [[0, 1, 3], [0, 2, 4], [1, 2, 5], [3, 4, 5], [0, 5, 6], [1, 4, 6], [2, 3]]
    ok(all(gf2_ext_inter_dim(Es[i], [F5[l]], 7, 2) == (1 if l in inc_pt[i] else 0)
           for i in range(7) for l in range(7))
       and all(gf2_ext_inter_dim(Es[i], Es[j], 7, 2) == 1 for i in range(7) for j in range(i + 1, 7)),
       "m=1 F_4^5 (E_i, F_l) incidence config verified")
    Ep = [gf2_ext_nullspace(Es[i], 5, 7, 2) for i in range(7)]
    eqs_psi = []
    for i, j, k3 in [[0, 1, 4], [0, 2, 5], [1, 2, 6], [0, 3, 6], [1, 3, 5], [2, 3, 4]]:
        cols_ij = Ep[i] + Ep[j]
        for bi in (0, 1):
            coef = gf2_ext_solve_cols(cols_ij, Ep[k3][bi], 5, 7, 2)
            assert coef is not None
            row = [0] * 14
            row[2 * i], row[2 * i + 1], row[2 * j], row[2 * j + 1], row[2 * k3 + bi] = (
                coef[0], coef[1], coef[2], coef[3], 1
            )
            eqs_psi.append(row)
    ns_psi = gf2_ext_nullspace(eqs_psi, 14, 7, 2)
    ni_vanish = 0
    for l in range(7):
        a_pt, b_pt = [i for i in range(7) if l in inc_pt[i]][:2]
        for i in range(7):
            if l in inc_pt[i]:
                continue
            M6 = [[Ep[i][0][t], Ep[i][1][t], Ep[a_pt][0][t], Ep[a_pt][1][t], Ep[b_pt][0][t], Ep[b_pt][1][t]]
                  for t in range(5)]
            g = gf2_ext_nullspace(M6, 6, 7, 2)[0]
            diff = [0] * 14
            diff[2 * i] ^= g[0]
            diff[2 * i + 1] ^= g[1]
            diff[2 * a_pt] ^= g[2]
            diff[2 * a_pt + 1] ^= g[3]
            diff[2 * b_pt] ^= g[4]
            diff[2 * b_pt + 1] ^= g[5]
            all_zero = True
            for v in ns_psi:
                acc = 0
                for t in range(14):
                    acc ^= gf2_ext_mul(diff[t], v[t], 7, 2)
                if acc != 0:
                    all_zero = False
            if all_zero:
                ni_vanish += 1
    ok(len(ns_psi) == 5 and ni_vanish == 29, "m=1 F_4^5 dim(ns_psi)=5 collapses all 29 non-incidences")

    # Closed-cone Gaussian limit and Borell measurable-cut ceilings
    ok(C_eps == Fr(2, 3) + c_gap, "C_eps equals 2 over 3 plus c_gap")
    ac_cap_lo, _ = arccos_bounds(Fr(1, 3) - c_gap, pi_lo, pi_hi, 20)
    gauss_cap_hi = pi_hi * finv(ac_cap_lo)
    ok(gauss_cap_hi < Fr(25521042011, 10000000000) and thr_lo - gauss_cap_hi > Fr(4545, 100000000),
       "Borell M_3=1 ceiling <= 2.5521042011 (gap > 4.545e-5)")
    ac_third_lo, _ = arccos_bounds(Fr(1, 3) - c_gap * Fr(1, 3), pi_lo, pi_hi, 20)
    cap_u_small = pi_hi * finv(ac_third_lo)
    ok(cap_u_small < Fr(25521345042, 10000000000) and thr_lo - cap_u_small > Fr(1515, 100000000),
       "closed-cone odd-majority ceiling <= 2.5521345042 (gap > 1.515e-5)")
    s5_lo, _ = frac_sqrt_bounds(5, 10000000)
    t_min = Fr(1, 312)
    slope_bound = pi_hi * finv(s5_lo) * Fr(4, 5)
    ok(t_min * t_min < c_gap * Fr(1, 2) and ac_lo - slope_bound > Fr(1, 10)
       and t_min * Fr(1, 10) * finv(ac_hi) * finv(ac_hi) > Fr(1, 10000),
       "MVT crossover gap > 1e-4 for t in (1 over 312, 4 over 5]")

    def cos_lo_bound(t):
        t2 = t * t
        return 1 - t2 * Fr(1, 2) + t2 * t2 * Fr(1, 24) - t2 * t2 * t2 * Fr(1, 720)

    t_end = pi_hi * Fr(1, 3)
    tay_ok = True
    for idx_t in range(12):
        t_a = Fr(4, 5) + (t_end - Fr(4, 5)) * Fr(idx_t, 12)
        t_b = Fr(4, 5) + (t_end - Fr(4, 5)) * Fr(idx_t + 1, 12)
        y_max = Fr(1, 3) + Fr(2, 3) * (1 - cos_lo_bound(t_b))
        x_lo, _ = arccos_bounds(y_max, pi_lo, pi_hi, 30)
        if not ((pi_hi - t_a) * finv(x_lo) < Fr(254, 100)):
            tay_ok = False
    ok(tay_ok, "12-subinterval Taylor enclosure < 2.54 on [4 over 5, pi over 3]")
    ok(all((2 * c - 1) * (c - 1) <= 0 for c in (Fr(1, 2), Fr(3, 5), Fr(3, 4), Fr(9, 10), Fr(1, 1)))
       and Fr(5, 2) < thr_lo, "w <= 2pi over 3 gives <= 2 and S->0 gives <= 5 over 2")

    # Explicit M1_sym on all 729 matrices of Sym_3(F_3)
    pg2 = [v for v in product(range(3), repeat=3) if v != (0, 0, 0) and next(x for x in v if x != 0) == 1]
    ok(len(pg2) == 13, "PG(2,3) has 13 points")
    hist = Counter()
    ker_cnt = {0: 0, 1: 0, 2: 0, 3: 0}
    nz_diag = {1: 0, 2: 0, 3: 0}
    tot_cnt = {0: 0, 1: 0, 2: 0, 3: 0}
    for d00, d11, d22, d01, d02, d12 in product(range(3), repeat=6):
        D = (d00, d01, d02, d01, d11, d12, d02, d12, d22)
        rk = m3_rk(D)
        tot_cnt[rk] += 1
        if (D[0], D[3], D[6]) == (0, 0, 0):
            ker_cnt[rk] += 1
        if rk > 0 and D[0] != 0:
            nz_diag[rk] += 1
        rows = []
        for u in pg2:
            mask = 0
            for j, v in enumerate(pg2):
                s = sum(u[r] * D[3 * r + c] * v[c] for r in range(3) for c in range(3))
                if s % 3 != 0:
                    mask |= (1 << j)
            rows.append(mask)
        hist[(rk, rref2_len(rows))] += 1
    ok(hist == Counter({(0, 0): 1, (1, 1): 26, (2, 4): 234, (3, 13): 468}),
       "M1_sym exact rank histogram on all 729 Sym_3(F_3) matrices")
    f13 = make_f_maj(13)
    m1 = maj_dist(13, 4, 1, f13)
    m2 = maj_dist(13, 1, 4, f13)
    m3 = maj_dist(13, 0, 13, f13)
    ok(m1 == Fr(55589, 131072) and m2 == Fr(75483, 131072) and m3 == 1 and m1 + m2 - m3 == 0,
       "M1_sym maj_13 exact values and b=0")

    def make_sym_mat(a, r):
        p = 13 - a - r
        M = [[0] * 7 for _ in range(7)]
        for x in range(a + 1):
            cx = icomb(a, x)
            for y in range(r + 1):
                cy = icomb(r, y)
                for z1 in range(p + 1):
                    cz1 = icomb(p, z1)
                    w1 = x + y + z1
                    i1 = w1 if w1 <= 6 else 13 - w1
                    sg1 = 1 if w1 <= 6 else -1
                    for z2 in range(p + 1):
                        w2 = x + (r - y) + z2
                        i2 = w2 if w2 <= 6 else 13 - w2
                        sg2 = 1 if w2 <= 6 else -1
                        M[i1][i2] += cx * cy * cz1 * icomb(p, z2) * sg1 * sg2
        return M, 1 << (a + r + 2 * p)

    P1, d1 = make_sym_mat(4, 1)
    P2, d2 = make_sym_mat(1, 4)
    best_sym = (Fr(0), None)
    for mask in range(64):
        s_half = [1 if ((mask >> i) & 1) else -1 for i in range(6)] + [1]
        corr1 = sum(P1[i][j] * s_half[i] * s_half[j] for i in range(7) for j in range(7))
        corr2 = sum(P2[i][j] * s_half[i] * s_half[j] for i in range(7) for j in range(7))
        mm1 = Fr(d1 - corr1, 2 * d1)
        mm2 = Fr(d2 - corr2, 2 * d2)
        if mm1 + mm2 >= 1 and mm1 > 0:
            rat = finv(mm1)
            if rat > best_sym[0]:
                best_sym = (rat, mask)
    ok(d1 == d2 and best_sym == (Fr(131072, 55589), 63),
       "maj_13 uniquely optimal among all 64 symmetric odd cuts with b>=0")
    dict_av = [Fr(nz_diag[j], tot_cnt[j]) + Fr(1, 2) * Fr(tot_cnt[j] - ker_cnt[j] - nz_diag[j], tot_cnt[j])
               for j in (1, 2, 3)]
    ok(dict_av == [Fr(9, 13), Fr(10, 13), Fr(11, 13)] and dict_av[0] + dict_av[1] - dict_av[2] == Fr(8, 13),
       "mode dictator gives (9,10,11) over 13 and b = 8 over 13")
    cnt_m = [Fr(13 - a + r, 26) for a, r in ((4, 1), (1, 4), (0, 13))]
    ok(cnt_m == [Fr(5, 13), Fr(8, 13), Fr(1, 1)] and cnt_m[0] + cnt_m[1] - cnt_m[2] == 0,
       "range-13 count score gives (5,8,13) over 13 and b=0")
    mark("[I.3]")


def verify_part_I_4():
    section("[I.4] Unrestricted abelian-category range-1 b=0 bound h_0 <= 9 t_0")

    def add(a, b, s=1):
        return (a[0] + s * b[0], a[1] + s * b[1], a[2] + s * b[2])

    d0, t0, h0 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    x, y, z = (1, 2, 1), (0, 2, 2), (1, 4, 3)

    def atom_vec(pred):
        v = [0, 0, 0]
        for m in range(16):
            if (m & 1) == 0 and pred(m):
                wt = m.bit_count()
                idx = 0 if wt in (0, 4) else (1 if wt in (1, 3) else 2)
                v[idx] += 1
        return tuple(v)

    e_cut = lambda i: (lambda m: (m >> i) & 1)
    o_cut = lambda i: (lambda m: ((m >> i) & 1) ^ 1)
    both = lambda p, q: (lambda m: p(m) and q(m))
    H1, H2, H3 = o_cut(1), o_cut(2), o_cut(3)
    L12, L13 = e_cut(3), e_cut(2)

    ok(add(x, y) == z and atom_vec(H1) == x and atom_vec(L12) == y
       and atom_vec(both(H1, H2)) == (1, 1, 0) and atom_vec(both(H1, L12)) == (0, 1, 1)
       and atom_vec(both(both(H1, H2), L12)) == t0 and atom_vec(both(both(H1, L12), L13)) == h0
       and atom_vec(both(both(H1, H2), H3)) == d0,
       "16-atom 3-cube table matches symbolic (d_0, t_0, h_0) dimensions")

    F_HX_AD = add(y, add(add((0, 1, 1), (0, 1, 1)), t0, -1), -1)
    F_hX_W = add((0, 1, 1), h0, -1)
    F_dT = add(x, (0, 1, 1), -1)
    zE_lo = add(add((0, 1, 1), F_HX_AD, -1), add(F_hX_W, F_HX_AD), -1)
    E_lo = add(zE_lo, add(t0, t0))
    Ep_lo = add(E_lo, (0, -6, 0))
    H_hi = add(y, (0, 1, 1), -1)
    H_cap_T_lo = add(add(h0, h0), (0, 1, 1), -1)
    F_Hd_T = add(add(H_hi, h0, -1), F_dT)
    F_L_T = add(H_hi, H_cap_T_lo, -1)
    zEp_hi = add(add(F_Hd_T, F_L_T), (1, 1, 0), -1)
    ok((F_HX_AD, F_hX_W, F_dT, E_lo, Ep_lo, H_hi, H_cap_T_lo, F_Hd_T, F_L_T, zEp_hi)
       == (t0, t0, (1, 1, 0), h0, (0, -6, 1), (0, 1, 1), (0, -1, 1), (1, 2, 0), (0, 2, 0), (0, 3, 0)),
       "exact symbolic tuple steps for h_0 <= 9 t_0")
    ok(add(zEp_hi, Ep_lo, -1) == (0, 9, -1), "h_0 <= 9 t_0 for all d_0 >= 0")
    ok(Fr(32, 12) == Fr(8, 3) and Fr(33, 13) < Fr(2552149, 1000000) and Fr(40, 20) == 2
       and Fr(32886, 12886) < Fr(2552149, 1000000) and Fr(32885, 12885) > Fr(2552150, 1000000),
       "exact ratio milestones and 1.886 crossover with pi over arccos(1 over 3)")
    mark("[I.4]")


# =====================================================================
# PART II: All-range abelian-category bounds on full M_3(F_3)
# =====================================================================

def verify_part_II_1():
    section("[II.1] Range-1 W-relation, M_6 non-extendability, Jordan tightness, 4-cycles")
    pts_v = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1), (1, 1, 0), (1, 0, 1), (1, 1, 1)]
    lns_n = [(1, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 2), (1, 0, 2), (1, 2, 0), (1, 2, 2)]
    inc_sets = [{1, 2, 3}, {0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 5, 6}, {2, 4, 6}, {4, 5}]
    P_mats = []
    for a, b, c in pts_v:
        u = (a, b, c)
        w = (a, b, (c - b) % 3)
        d = dot3(u, w)
        assert d != 0
        P = outer3(u, w, d)
        assert m3_rk(P) == 1 and m3_mul(P, P) == P
        P_mats.append(P)
    L_mats = []
    for a, b, c in lns_n:
        l = (a, b, c)
        u = (a, (b + c) % 3, c)
        d = dot3(u, l)
        assert d != 0
        L = m3_add(I3, outer3(u, l, d), -1)
        assert m3_rk(L) == 2 and m3_mul(L, L) == L
        L_mats.append(L)
    ok(all(m3_rk(m3_add(P_mats[i], P_mats[j], -1)) == 2
           and m3_rk(m3_add(L_mats[i], L_mats[j], -1)) == 2
           and m3_row_normal(L_mats[i]) != m3_row_normal(L_mats[j])
           and m3_col_normal(L_mats[i]) != m3_col_normal(L_mats[j])
           for i in range(7) for j in range(i + 1, 7))
       and all(m3_rk(m3_add(P_mats[pi], L_mats[li], -1)) == (1 if pi in inc_sets[li] else 3)
               for li in range(7) for pi in range(7)),
       "14-site non-Fano idempotent configuration (all 91 pairs)")

    pi_lo, pi_hi = pi_bounds()
    as_lo, as_hi = arcsin_bounds(Fr(1, 3), 20)
    ac_lo = pi_lo * Fr(1, 2) - as_hi
    ac_hi = pi_hi * Fr(1, 2) - as_lo
    thr_lo = pi_lo * finv(ac_hi)
    thr_hi = pi_hi * finv(ac_lo)
    a_max = 11 - 10 * Fr(2, 3)
    ok(a_max == Fr(13, 3) and 3 - 2 * finv(a_max) == Fr(33, 13) and Fr(33, 13) < thr_lo,
       "t >= 2 over 3 u yields M_3 over M_1 <= 33 over 13 < pi over arccos(1 over 3)")
    # Exact bracket on threshold t* = (31 acos(1 over 3) - 11 pi) over (10 (3 acos(1 over 3) - pi))
    t_num_lo = 31 * ac_lo - 11 * pi_hi
    t_num_hi = 31 * ac_hi - 11 * pi_lo
    t_den_lo = 10 * (3 * ac_lo - pi_hi)
    t_den_hi = 10 * (3 * ac_hi - pi_lo)
    ok(Fr(6534222476, 10000000000) < t_num_lo * finv(t_den_hi)
       and t_num_hi * finv(t_den_lo) < Fr(6534222477, 10000000000),
       "conditional t threshold in (0.6534222476, 0.6534222477)")

    def rref_f2_canon(vecs):
        r = []
        for x in vecs:
            for e in r:
                if (x ^ e) < x:
                    x ^= e
            if x:
                r.append(x)
                r.sort(reverse=True)
        for ii in range(len(r)):
            piv = r[ii].bit_length() - 1
            for jj in range(len(r)):
                if ii != jj and ((r[jj] >> piv) & 1):
                    r[jj] ^= r[ii]
        r.sort(reverse=True)
        return tuple(r)

    def meet_dim_f2(b1, b2):
        return len(rref_f2_canon(b1)) + len(rref_f2_canon(b2)) - len(rref_f2_canon(list(b1) + list(b2)))

    def span_f2(b):
        sp = {0}
        for v in b:
            sp |= {x ^ v for x in sp}
        return sp

    pts6 = [(1, 2, 4), (4, 8, 16), (1, 8, 32), (7, 24, 40), (9, 18, 4), (1, 34, 12), (9, 50, 12)]
    lns6 = [(8, 16, 32), (4, 2, 16), (2, 1, 32), (5, 2, 48), (12, 16, 34), (9, 18, 32), (13, 22, 35)]
    lns7 = [l + (64,) for l in lns6]
    ok(all(meet_dim_f2(pts6[i], pts6[j]) == 1 and meet_dim_f2(lns7[i], lns7[j]) == 2
           for i in range(7) for j in range(i + 1, 7))
       and all(meet_dim_f2(pts6[pi], lns7[li]) == (2 if pi in inc_sets[li] else 0)
               for li in range(7) for pi in range(7)),
       "M_6 + L_1 in F_2^7 realizes (a,u,n)=(3,1,2)")
    indep_cnt = 0
    indep_zero = True
    for i, j, k in combinations(range(7), 3):
        if any({i, j, k} <= s for s in inc_sets):
            continue
        indep_cnt += 1
        if len(span_f2(pts6[i]) & span_f2(pts6[j]) & span_f2(pts6[k])) != 1:
            indep_zero = False
    ok(indep_cnt == 29 and indep_zero, "all 29 independent triples in M_6 have t=0")
    V1_7 = rref_f2_canon(tuple(span_f2(lns7[4]) & span_f2(lns7[0])))
    S1_7 = rref_f2_canon(tuple((span_f2(pts6[4] + pts6[0])) & span_f2(lns7[0])))
    ok(len(V1_7) == 2 and len(S1_7) == 2 and 2 - meet_dim_f2(V1_7, S1_7) == 1,
       "M_6 + L_1 has F(V_1, S_1)=1 (theta=2)")

    cur = {()}
    for _ in range(3):
        nxt = set()
        for bas in cur:
            sp = span_f2(bas)
            for v in range(1, 64):
                if v not in sp:
                    nxt.add(rref_f2_canon(list(bas) + [v]))
        cur = nxt
    ok(len(cur) == 1395, "enumerated all 1,395 3-spaces of F_2^6")
    pts6_r = {rref_f2_canon(s) for s in pts6}
    lns6_r = {rref_f2_canon(s) for s in lns6}
    all_pg = [v for v in product((0, 1, 2), repeat=3) if v != (0, 0, 0) and next(x for x in v if x != 0) == 1]
    rem_pt_pats = {tuple(2 if dot3(v, n) == 0 else 0 for n in lns_n) for v in all_pg if v not in pts_v}
    rem_ln_pats = {tuple(2 if dot3(v, n) == 0 else 0 for v in pts_v) for n in all_pg if n not in lns_n}
    ext_pts = [s for s in cur if s not in pts6_r and all(meet_dim_f2(s, p) == 1 for p in pts6)
               and tuple(meet_dim_f2(s, l) for l in lns6) in rem_pt_pats]
    ext_lns = [s for s in cur if s not in lns6_r and all(meet_dim_f2(s, l) == 1 for l in lns6)
               and tuple(meet_dim_f2(s, p) for p in pts6) in rem_ln_pats]
    ok(len(ext_pts) == 0 and len(ext_lns) == 0, "M_6 admits zero PG(2,3) point or line extensions")

    a1, a2, a3, a4, a5 = (1 << i for i in range(5))
    e1, e2, e3, e4, e5, e6, e7, e8 = (1 << (5 + i) for i in range(8))
    A_j = (a1, a2, a3, a4, a5)
    W_j = (e1, e2, e3, e4, e5, e6, e7, e8)
    B1_j = (a1, e2, e3, e4, e5)
    Q1_j = (a1, a2, a3, a4, e3, e4, e5, e6)
    P1_j = (a2, a1 ^ e4, a3 ^ e5, a4 ^ e6, a5 ^ e7)
    L1_j = (e1, e2, e3, e4, a1 ^ e5, a3 ^ e6, a4 ^ e7, a5 ^ e8)
    V1_j = (e1, e2, e3, e4)
    S1_j = (e4, e5, e6, e7)
    ok(all(len(rref_f2_canon(X)) == 5 for X in (A_j, B1_j, P1_j))
       and all(len(rref_f2_canon(X)) == 8 for X in (W_j, Q1_j, L1_j))
       and all(meet_dim_f2(X, Y) == 0 for X, Y in ((A_j, W_j), (A_j, L1_j), (P1_j, W_j), (P1_j, L1_j)))
       and all(meet_dim_f2(X, Y) == 1 for X, Y in ((A_j, B1_j), (A_j, P1_j), (B1_j, P1_j)))
       and all(meet_dim_f2(X, Y) == 4 for X, Y in ((W_j, Q1_j), (W_j, L1_j), (Q1_j, L1_j)))
       and all(meet_dim_f2(X, Y) == 4 for X, Y in ((A_j, Q1_j), (B1_j, W_j), (B1_j, Q1_j), (B1_j, L1_j), (P1_j, Q1_j)))
       and meet_dim_f2(V1_j, L1_j) == 4 and meet_dim_f2(V1_j, W_j) == 4
       and meet_dim_f2(S1_j, W_j) == 4 and meet_dim_f2(S1_j, P1_j + A_j) == 4
       and 4 - meet_dim_f2(V1_j, S1_j) == 3,
       "13D 4-step nilpotent Jordan block realizes theta=0 (F(V_1,S_1)=3)")

    A_m = (0, 0, 0, 0, 0, 0, 0, 0, 1)
    W_m = (1, 0, 0, 0, 1, 0, 0, 0, 0)
    Ps, P_uv, seenP = [], [], set()
    for u1, u2, v1, v2 in product((0, 1, 2), repeat=4):
        d = (u1 * v1 + u2 * v2 + 1) % 3
        if d:
            P = outer3((u1, u2, 1), (v1, v2, 1), d)
            if P not in seenP and m3_rk(m3_add(W_m, P, -1)) == 3 and m3_rk(m3_add(A_m, P, -1)) == 2:
                seenP.add(P)
                Ps.append(P)
                P_uv.append(((u1, u2, 1), (v1, v2, 1), d))
    Ls, seenL = [], set()
    for r1, r2, s1, s2 in product((0, 1, 2), repeat=4):
        d = (r1 * s1 + r2 * s2 + 1) % 3
        if d:
            L = m3_add(I3, outer3((r1, r2, 1), (s1, s2, 1), d), -1)
            if L not in seenL and m3_rk(m3_add(L, A_m, -1)) == 3:
                seenL.add(L)
                Ls.append(L)
    Bs, seenB = [], set()
    for u1, u2, v1, v2 in product((0, 1, 2), repeat=4):
        d = (u1 * v1 + u2 * v2) % 3
        if d:
            B = outer3((u1, u2, 0), (v1, v2, 0), d)
            if B not in seenB:
                seenB.add(B)
                Bs.append(B)
    P_by_B = [[] for _ in range(len(Bs))]
    for pi, (u, v, _) in enumerate(P_uv):
        d = (u[0] * v[0] + u[1] * v[1]) % 3
        if d:
            P_by_B[Bs.index(outer3((u[0], u[1], 0), (v[0], v[1], 0), d))].append(pi)
    L_by_B = [[li for li, L in enumerate(Ls) if m3_rk(m3_add(L, B, -1)) == 1] for B in Bs]
    RK = [[m3_rk(m3_add(Ls[li], Ps[pi], -1)) for pi in range(len(Ps))] for li in range(len(Ls))]
    sols_4cyc = 0
    for b2, b3 in combinations(range(len(Bs)), 2):
        for p2, p2p in combinations(P_by_B[b2], 2):
            for p3, p3p in combinations(P_by_B[b3], 2):
                for b0, b1 in permutations(range(len(Bs)), 2):
                    if b0 in (b2, b3) or b1 in (b2, b3):
                        continue
                    L0_ok = [l for l in L_by_B[b0] if RK[l][p2] == 1 and RK[l][p3p] == 1 and RK[l][p2p] == 3 and RK[l][p3] == 3]
                    L0p_ok = [l for l in L_by_B[b0] if RK[l][p2p] == 1 and RK[l][p3] == 1 and RK[l][p2] == 3 and RK[l][p3p] == 3]
                    L1_ok = [l for l in L_by_B[b1] if RK[l][p2] == 1 and RK[l][p3] == 1 and RK[l][p2p] == 3 and RK[l][p3p] == 3]
                    L1p_ok = [l for l in L_by_B[b1] if RK[l][p2p] == 1 and RK[l][p3p] == 1 and RK[l][p2] == 3 and RK[l][p3] == 3]
                    sols_4cyc += len(L0_ok) * len(L0p_ok) * len(L1_ok) * len(L1p_ok)
    ok(sols_4cyc == 12, "exactly 12 idempotent 4-cycle obstructions in M_3(F_3)")
    mark("[II.1]")


def build_234_frames():
    vectors = [v for v in product(range(3), repeat=3) if next(filter(bool, v), 0) == 1]
    labels = [(u, v) for u, v in product(vectors, repeat=2) if dot3(u, v)]
    assert len(labels) == 117
    frames = [t for t in combinations(range(117), 3)
              if all(not dot3(labels[i][0], labels[j][1]) for i, j in permutations(t, 2))]
    assert len(frames) == 234
    return labels, frames


def close_atoms(frames, S_list, x):
    chart = [frames[j] for j in S_list]
    words = [w for w in product((-1, 0, 1), repeat=3) if sum(w) == -x]
    domains = {}
    pivots = {}

    def reduce_rel(v):
        rest = 0
        while v:
            j = v.bit_length()
            if j in pivots:
                v ^= pivots[j]
            else:
                high = 1 << (j - 1)
                rest ^= high
                v ^= high
        return rest

    def add_rel(v):
        r = reduce_rel(v)
        if r:
            pivots[r.bit_length()] = r

    n = len(words)
    unit = (1 << n) - 1
    first = {}
    for e, row in enumerate(chart):
        add_rel((unit << (n * e)) ^ unit)
        for pos, label in enumerate(row):
            outputs = domains.setdefault(label, [0, 0, 0])
            for index, score in enumerate((-1, 0, 1)):
                v = sum(1 << (n * e + j) for j, w in enumerate(words) if w[pos] == score)
                outputs[index] |= v
                add_rel(v ^ first.setdefault((label, score), v))
    all_masks = [(sum(outputs), outputs) for outputs in domains.values()]
    ranks = [len(pivots)]
    while True:
        rem = [reduce_rel(1 << j) for j in range(n * len(chart))]
        for mask, outputs in all_masks:
            local = {}
            while mask:
                j = mask.bit_length() - 1
                tag = 1 << j
                mask ^= tag
                v = rem[j]
                while v and v.bit_length() in local:
                    p, q = local[v.bit_length()]
                    v ^= p
                    tag ^= q
                if v:
                    local[v.bit_length()] = v, tag
                else:
                    for y in outputs:
                        add_rel(tag & y)
        if len(pivots) == ranks[-1]:
            break
        ranks.append(len(pivots))
    forced = all(
        not reduce_rel(1 << (j * n + k))
        for j in range(len(chart))
        for k, w in enumerate(words)
        if w != (0, 0, 0)
    )
    return forced, ranks


def verify_part_II_2():
    section("[II.2] Range-2 eight-triangle theorem, 45-frame F_4 circuit, and world-record bounds")
    vs = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    signs = [1, 1, 1, 1, 2, 2, 2]
    P = [None] + [outer3(v, v, s) for v, s in zip(vs, signs)]
    Y = [
        m3_add(P[1], P[2]), m3_add(P[1], P[3]), m3_add(P[1], P[4]),
        m3_add(P[2], P[3]), m3_add(P[2], P[4]), m3_add(P[3], P[4]),
        m3_add(P[5], P[6]), m3_add(P[5], P[7]), m3_add(P[6], P[7]),
    ]
    tris = [
        ((0, 1, 3), (3, 2, 1)), ((0, 1, 4), (6, 2, 1)),
        ((0, 1, 5), (3, 5, 1)), ((0, 1, 6), (6, 5, 1)),
        ((0, 2, 3), (7, 2, 1)), ((0, 2, 4), (4, 2, 1)),
        ((0, 2, 5), (4, 5, 1)), ((0, 2, 7), (7, 5, 1)),
    ]
    cube678 = ((6, 7, 8), (7, 6, 5))
    tri_ok = True
    for (la, lb, lc), (pa, pb, pc) in tris + [cube678]:
        ls, ps = (la, lb, lc), (pa, pb, pc)
        for i in range(3):
            if m3_rk(m3_add(P[ps[i]], Y[ls[i]], -1)) != 3 or m3_rk(m3_add(P[ps[i]], Y[ls[i]])) != 3:
                tri_ok = False
            for j in range(3):
                if i != j:
                    if (m3_rk(m3_add(P[ps[i]], Y[ls[j]], -1)) != 1
                            or m3_rk(m3_add(P[ps[i]], P[ps[j]], -1)) != 2
                            or m3_rk(m3_add(Y[ls[i]], Y[ls[j]], -1)) != 2):
                        tri_ok = False
    ok(tri_ok and all(m3_rk(P[i]) == 1 for i in range(1, 8)) and all(m3_rk(Y[j]) == 2 for j in range(9)),
       "all 8 triangles and cube (6,7,8) pairwise ranks exact")

    counts = Counter()
    for (la, lb, lc), (pa, pb, pc) in tris:
        counts[(pa, la)] += 1
        counts[(pb, lb)] += 1
        counts[(pc, lc)] += 1
    ok(sorted(k for k, v in counts.items() if v % 2 == 1) == [(1, 6), (1, 7)],
       "mod-2 cancellation leaves exactly (P_1, Y_6) and (P_1, Y_7)")

    def check_cube_equiv(Ya, Yb, Yc, pa, pb, pc):
        u1, u2, u3 = vs[pa - 1], vs[pb - 1], vs[pc - 1]
        V = (u1[0], u2[0], u3[0], u1[1], u2[1], u3[1], u1[2], u2[2], u3[2])
        Vi = m3_inv(V)
        ViT = (Vi[0], Vi[3], Vi[6], Vi[1], Vi[4], Vi[7], Vi[2], Vi[5], Vi[8])
        S = (signs[pa - 1], 0, 0, 0, signs[pb - 1], 0, 0, 0, signs[pc - 1])
        Lm = m3_mul(S, Vi)
        Rm = ViT
        return (m3_det(Lm) != 0 and m3_det(Rm) != 0
                and m3_mul(m3_mul(Lm, Ya), Rm) == E22_E33
                and m3_mul(m3_mul(Lm, Yb), Rm) == E11_E33
                and m3_mul(m3_mul(Lm, Yc), Rm) == E11_E22)

    ok(check_cube_equiv(Y[0], Y[1], Y[3], 3, 2, 1)
       and check_cube_equiv(Y[0], Y[2], Y[4], 4, 2, 1)
       and check_cube_equiv(Y[6], Y[7], Y[8], 7, 6, 5),
       "3 standard 3-cube GL_3(F_3)^2 equivalences")

    def factor_rk1(M):
        for r in range(3):
            row = (M[3 * r], M[3 * r + 1], M[3 * r + 2])
            if any(row):
                j0 = next(j for j in range(3) if row[j] != 0)
                col = tuple((M[3 * i + j0] * row[j0]) % 3 for i in range(3))
                assert outer3(col, row, 1) == M
                return col, row
        raise AssertionError("zero matrix")

    eq24_ok = True
    for (la, lb, lc), (pa, pb, pc) in tris:
        for li, lj, pk in [(la, lb, pc), (la, lc, pb), (lb, lc, pa)]:
            Pk = P[pk]
            u1, w1 = factor_rk1(Pk)
            u2, w2 = factor_rk1(m3_add(Y[li], Pk, -1))
            u3, w3 = factor_rk1(m3_add(Y[lj], Pk, -1))
            U = (u1[0], u2[0], u3[0], u1[1], u2[1], u3[1], u1[2], u2[2], u3[2])
            W = (w1[0], w1[1], w1[2], w2[0], w2[1], w2[2], w3[0], w3[1], w3[2])
            Lm, Rm = m3_inv(U), m3_inv(W)
            if not (m3_mul(m3_mul(Lm, Y[li]), Rm) == E11_E22 and m3_mul(m3_mul(Lm, Y[lj]), Rm) == E11_E33):
                eq24_ok = False
    ok(eq24_ok, "all 24 line-pair GL_3(F_3)^2 equivalences verified")
    im_delta = {(((v & 1) ^ ((2 | 4) if (v & 4) else 0)) ^ ((v & 1) | (v & 4))) for v in range(8)}
    ok(im_delta == {0, 2}, "3D sharpness witness for factor 2 in 2 rk(Delta)")

    labels, frames = build_234_frames()
    idx50 = (
        1, 2, 4, 8, 19, 20, 28, 29, 30, 31, 34, 35, 36, 38, 39, 40, 43,
        44, 46, 47, 50, 51, 52, 53, 55, 56, 58, 61, 62, 63, 64, 68, 70, 73,
        74, 76, 77, 79, 80, 87, 89, 100, 101, 104, 106, 107, 109, 110, 112, 113,
    )
    idx50_set = set(idx50)
    S50 = {j for j, f in enumerate(frames) if set(f) <= idx50_set}
    ok(len(idx50_set) == 50 and len(S50) == 50 and rref2_len([sum(1 << u for u in frames[j]) for j in S50]) == 50,
       "50-frame invertible closed system S_50")

    c1_x1 = (
        12, 13, 27, 29, 51, 52, 94, 96, 103, 105, 109, 115, 116, 118, 139,
        140, 142, 144, 145, 146, 148, 149, 156, 157, 160, 161, 165, 167, 180,
        181, 183, 184, 188, 198, 201, 202, 203, 204, 206, 207, 213, 214, 219, 229,
    )
    c2_x1 = (
        12, 15, 28, 29, 43, 46, 51, 52, 103, 105, 107, 115, 116, 118, 138,
        140, 141, 145, 146, 147, 149, 156, 158, 159, 160, 161, 165, 167, 170,
        180, 194, 195, 201, 202, 203, 204, 206, 214, 219, 229,
    )
    for c in (c1_x1, c2_x1):
        tot = 0
        for f in c:
            for lab in frames[f]:
                tot ^= (1 << lab)
        ok(len(set(c)) == len(c) and tot == 0, "even binary frame circuit of size " + str(len(c)))
    ok(all((u * (u + v) - v * v) % 2 == 1 for u, v in ((1, 0), (0, 1), (1, 1))),
       "all 3 nonzero F_4 2x2 matrices invertible mod 2")
    u_x1 = set(c1_x1) | set(c2_x1)
    S45 = sorted(u_x1 & S50)
    B12 = sorted(u_x1 - S50)
    ok(len(S45) == 45 and len(B12) == 12, "S_45 (45 internal) and B_12 (12 external)")
    forced1, ranks1 = close_atoms(frames, S45, 1)
    ok(forced1 and ranks1[-1] == 270, "close_atoms forces all 270 words at |x|=1")
    say("   close_atoms ranks (|x|=1, S_45): " + str(ranks1))

    t17_8 = (0, 9, 12, 15, 18, 21, 42, 45)
    m8 = 0
    for f in t17_8:
        for lab in frames[f]:
            m8 ^= (1 << lab)
    P0 = outer3(labels[0][0], labels[0][1], dot3(labels[0][0], labels[0][1]))
    P1 = outer3(labels[1][0], labels[1][1], dot3(labels[1][0], labels[1][1]))
    ok(m8 == 3 and m3_rk(m3_add(P0, P1, -1)) == 1, "8-frame E_17 identity leaves labels {0, 1}")

    pts_nf = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    lns_nf = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2), (1, 0, 2), (1, 2, 0), (1, 2, 2)]
    inc_nf = [
        (0, 0), (1, 0), (4, 0), (0, 1), (2, 1), (5, 1), (1, 2), (2, 2), (6, 2),
        (0, 3), (3, 3), (6, 3), (1, 4), (3, 4), (5, 4), (2, 5), (3, 5), (4, 5), (4, 6), (5, 6),
    ]
    mixed_opp = [(3, 0), (3, 0), (3, 1), (2, 0), (6, 6), (4, 3)]
    P_t16 = [outer3((a, b, c), (a, (b - c) % 3, (c - a) % 3),
                    dot3((a, b, c), (a, (b - c) % 3, (c - a) % 3))) for a, b, c in pts_nf]
    L_t16 = [m3_add(I3, outer3(((a + b + c) % 3, b, (b + c) % 3), (a, b, c),
                               dot3(((a + b + c) % 3, b, (b + c) % 3), (a, b, c))), -1) for a, b, c in lns_nf]
    ok(all(m3_rk(p) == 1 for p in P_t16) and all(m3_rk(l) == 2 for l in L_t16)
       and all(m3_rk(m3_add(P_t16[i], L_t16[j], -1)) == 1 for i, j in inc_nf)
       and all(m3_rk(m3_add(P_t16[i], L_t16[j], -1)) == 3 for i, j in mixed_opp)
       and m3_rk(m3_add(P_t16[6], P_t16[4], -1)) == 2,
       "modified non-Fano embedding for F_16*")

    orbs = sorted({min(tuple(sorted(t)), tuple(sorted(-x for x in t))) for t in product((-1, 0, 1), repeat=4)})
    ok(len(orbs) == 9, "9 symmetry orbits on {-1,0,1}^4")
    perms4 = list(permutations(range(4)))

    def sym_sum48(fn, orb):
        tot = Fr(0)
        for p in perms4:
            t = (orb[p[0]], orb[p[1]], orb[p[2]], orb[p[3]])
            tot += fn(t) + fn((-t[0], -t[1], -t[2], -t[3]))
        return tot

    fn_f = lambda t: Fr(sum(t) * sum(t), 2)
    fn_H2 = lambda t: Fr(1 if t[0] != t[1] else 0)
    fn_H3 = lambda t: Fr(1 if t[0] != 0 else 0)
    fn_X2 = lambda t: Fr(1 if (t[0] - t[1]) % 2 != 0 else 0)
    fn_R1 = lambda t: (Fr(0) if abs(t[0]) != 1 else
                       Fr(45 if sum(t) != 0 else 0) - Fr(33, 2) * (sum(t) & 1) - Fr(1 if t != (0, 0, 0, 0) else 0))
    fn_T8 = lambda t: Fr(0) if t[0] != 0 else Fr(4 * (sum(t) & 1) + 12 * sum(t) * sum(t) - ((t[1] - t[2]) & 1))
    fn_E17 = lambda t: Fr(16 * (sum(t) & 1) - ((sum(t) & 1) if t[0] == 0 else 0) - ((t[0] - t[1]) & 1))

    def fn_F16(t):
        if t[0] != -1:
            return Fr(0)
        _, y, z, _ = t
        th_p = (0, 0, 1, 1, 0, 0, 1)
        th_l = (0, 0, 1, 1, 0, 1, 0)
        Py = [1 if -y >= th_p[i] else 0 for i in range(7)]
        Pz = [1 if -z >= th_p[i] else 0 for i in range(7)]
        Ly = [1 if y >= th_l[j] else 0 for j in range(7)]
        Lz = [1 if z >= th_l[j] else 0 for j in range(7)]
        val = (sum(1 if (Py[i] and not Lz[j]) else 0 for i, j in inc_nf)
               + sum(1 if (Py[i] and Ly[j]) else 0 for i, j in mixed_opp)
               - (1 if (Py[6] and Pz[4]) else 0)
               + Ly[2] + Ly[3] + Ly[4] + Ly[5] - sum(Py) - 2 * Py[3])
        return Fr(val)

    for orb in orbs:
        fv, h2, h3, x2 = sym_sum48(fn_f, orb), sym_sum48(fn_H2, orb), sym_sum48(fn_H3, orb), sym_sum48(fn_X2, orb)
        r1, t8, e17, f16 = sym_sum48(fn_R1, orb), sym_sum48(fn_T8, orb), sym_sum48(fn_E17, orb), sym_sum48(fn_F16, orb)
        ok(Fr(15923, 372) * fv - h2 - Fr(2, 3) * r1 - Fr(79, 62) * t8 - Fr(7, 62) * e17 >= 0,
           "H_2 range-2 dual >= 0 at " + str(orb))
        ok(Fr(1197, 32) * fv - h3 - Fr(79, 136) * r1 - Fr(171, 136) * t8 - Fr(171, 68) * f16 >= 0,
           "H_3 range-2 dual >= 0 at " + str(orb))
        ok(Fr(962, 31) * fv - x2 - Fr(2, 31) * t8 - Fr(30, 31) * e17 >= 0,
           "X_2 range-2 dual >= 0 at " + str(orb))

    cross_orig = [(2, 0), (1, 1), (6, 6)]
    pp_orig = [(0, 3), (1, 2)]
    w1_sums = []
    for n_neg in (4, 3, 2):
        t_orb = (-1,) * n_neg + (1,) * (4 - n_neg)
        tot = 0
        for sgn in (1, -1):
            for a, b, c, _ in perms4:
                vals = (sgn * t_orb[a], sgn * t_orb[b], sgn * t_orb[c])
                if vals[0] != -1:
                    continue
                Pb = [1 if -vals[1] >= thr else 0 for thr in (1, 1, 0, 1, 1, 0, 1)]
                Pc = [1 if -vals[2] >= thr else 0 for thr in (1, 1, 0, 1, 1, 0, 1)]
                Lc = [1 if vals[2] >= thr else 0 for thr in (1, 0, 1, 1, 1, 1, 0)]
                Lb = [1 if vals[1] >= thr else 0 for thr in (1, 0, 1, 1, 1, 1, 0)]
                tot += (sum(Pb[i] and not Lc[j] for i, j in inc_nf)
                        + sum(Pb[i] and Pc[j] for i, j in pp_orig)
                        + sum(Pb[i] and Lb[j] for i, j in cross_orig)
                        + sum(Lc[2:6]) - sum(Pb) - Pb[1] - Pb[2])
        w1_sums.append(tot)
    ok(w1_sums == [312, 72, -8], "width-1 grade bound yields H_3=M_3<=20f and H_2=X_2<=13f")
    m3_c = 4 * Fr(1197, 32)
    ok(m3_c == Fr(1197, 8) and 3 * m3_c * finv(m3_c + 1) == Fr(3591, 1205)
       and Fr(15923, 372) < Fr(166111, 3570) and Fr(1197, 32) < Fr(12267, 310) and Fr(962, 31) < Fr(406, 13),
       "M_3 <= 1197 over 8 f, M_3 over M_1 <= 3591 over 1205, strict improvements")
    mark("[II.2]")
    return frames, S50


def verify_part_II_3(frames, S50):
    section("[II.3] All-range 3-circuit F_8 automorphism and widths q=1..8")
    det_ok = True
    for u, v, w in product((0, 1), repeat=3):
        M = [[u, w, v], [v, (u + w) % 2, (v + w) % 2], [w, v, (u + w) % 2]]
        d = (M[0][0] * (M[1][1] * M[2][2] ^ M[1][2] * M[2][1])
             ^ M[0][1] * (M[1][0] * M[2][2] ^ M[1][2] * M[2][0])
             ^ M[0][2] * (M[1][0] * M[2][1] ^ M[1][1] * M[2][0])) & 1
        if d != (0 if (u, v, w) == (0, 0, 0) else 1):
            det_ok = False
    ok(det_ok, "all 7 nonzero F_8 companion matrices invertible mod 2")

    ar_circs = (
        (12, 15, 28, 29, 46, 47, 52, 53, 103, 105, 109, 138, 140, 141, 142, 143, 147, 149, 156,
         158, 159, 160, 165, 167, 170, 184, 188, 195, 201, 203, 206, 212, 213, 214, 216, 218, 219, 229),
        (6, 9, 12, 17, 20, 23, 27, 28, 58, 62, 86, 103, 138, 139, 140, 142, 143, 144, 145, 146,
         147, 148, 156, 157, 159, 161, 170, 172, 181, 194, 198, 201, 203, 207, 213, 214, 229, 233),
        (15, 17, 27, 28, 142, 143, 144, 145, 147, 149, 156, 158, 159, 160, 165, 166, 170, 184,
         194, 198, 212, 213, 216, 218, 219, 229),
    )
    for c in ar_circs:
        tot = 0
        for f in c:
            for lab in frames[f]:
                tot ^= (1 << lab)
        ok(len(set(c)) == len(c) and tot == 0, "even F_8 circuit of size " + str(len(c)))
    u_ar = set().union(*ar_circs)
    a_ar, b_ar = len(u_ar & S50), len(u_ar - S50)
    gamma_ar = Fr(a_ar - b_ar, 2)
    ok(a_ar == 48 and b_ar == 13 and gamma_ar == Fr(35, 2), "union gives a=48, b_ext=13, gamma=35 over 2")

    short21 = (
        (12, 93, 0), (28, 36, 1), (106, 86, 1), (25, 75, 2), (109, 39, 2),
        (73, 52, 4), (106, 77, 4), (25, 84, 6), (82, 52, 6), (112, 12, 103),
        (29, 36, 20), (33, 84, 20), (29, 75, 24), (33, 93, 24), (28, 55, 40),
        (82, 55, 37), (109, 56, 37), (110, 39, 101), (73, 56, 40),
        (112, 77, 101), (110, 86, 103),
    )
    frame_set = set(frames)
    m21 = 0
    for row in short21:
        assert tuple(sorted(row)) in frame_set
        m21 ^= sum(1 << u for u in row)
    ok(m21 == 1 and (m21 ^ sum(1 << u for u in short21[0])) == ((1 << 12) | (1 << 93)),
       "20-frame compatible-pair identity leaves labels {12, 93}")
    ok(50 - gamma_ar == 65 * Fr(4, 8) and Fr(199 - 4 * gamma_ar, 3) == 86 * Fr(4, 8)
       and Fr(50) <= 65 * Fr(16, 8) and Fr(199, 3) <= 86 * Fr(16, 8),
       "universal bounds H_2 <= 65f and H_3 <= 86f")

    width_certs = {
        1: (Fr(40), {}, {1: Fr(1, 3)}),
        2: (Fr(619, 12), {2: Fr(2, 3)}, {0: Fr(301, 684), 2: Fr(41, 684)}),
        3: (Fr(7421, 120), {1: Fr(2, 3)}, {1: Fr(19, 120), 3: Fr(61, 120)}),
        4: (Fr(936911, 14808), {0: Fr(1177, 1234), 2: Fr(2, 3), 4: Fr(2639, 3702)},
            {2: Fr(1243, 7404), 4: Fr(527, 3702)}),
        5: (Fr(769, 12), {1: Fr(127, 189), 3: Fr(188, 189), 5: Fr(127, 189)},
            {1: Fr(1, 6), 5: Fr(1, 6)}),
        6: (Fr(519, 8), {0: Fr(5, 6), 2: Fr(1), 4: Fr(5, 6), 6: Fr(1)},
            {0: Fr(1, 12), 4: Fr(1, 12)}),
        7: (Fr(257, 4), {1: Fr(5, 6), 3: Fr(5, 6), 5: Fr(5, 6), 7: Fr(5, 6)},
            {1: Fr(1, 12), 3: Fr(1, 12), 5: Fr(1, 12), 7: Fr(1, 12)}),
        8: (Fr(65), {0: Fr(1), 2: Fr(1), 4: Fr(1), 6: Fr(1), 8: Fr(1)}, {}),
    }
    prev_k = {
        1: Fr(40), 2: Fr(623, 12), 3: Fr(2798, 45), 4: Fr(726778, 11361),
        5: Fr(779, 12), 6: Fr(395, 6), 7: Fr(781, 12), 8: Fr(66),
    }
    for q in range(1, 9):
        k, r_map, p_map = width_certs[q]
        all_nonneg = True
        cnt_orbs = 0
        seq = list(range(-q, q + 1, 2))
        for i0 in range(len(seq)):
            for i1 in range(i0, len(seq)):
                for i2 in range(i1, len(seq)):
                    for i3 in range(i2, len(seq)):
                        t = (seq[i0], seq[i1], seq[i2], seq[i3])
                        cnt_orbs += 1
                        s = sum(t)
                        odd = (s >> 1) & 1
                        slack = k * 3 * s * s - 2 * sum(1 for x, y in permutations(t, 2) if x != y)
                        for j, a in enumerate(t):
                            b, c, d = t[:j] + t[j + 1:]
                            R_val = Fr(50 if s != 0 else 0) - gamma_ar * odd - Fr(1 if (a + 3 * b != 0 or b != c or c != d) else 0)
                            P_val = Fr(60 * odd - 2 * (1 if ((b - c) % 4 != 0 or (b - d) % 4 != 0) else 0))
                            av = abs(a)
                            slack -= 6 * (r_map.get(av, Fr(0)) * R_val + p_map.get(av, Fr(0)) * P_val)
                        if slack < 0:
                            all_nonneg = False
        ok(all_nonneg and (q == 1 or k < prev_k[q]) and all(v >= 0 for v in r_map.values())
           and all(v >= 0 for v in p_map.values()),
           "width q=" + str(q) + " dual certificate (" + str(cnt_orbs) + " multiset orbits)")
    ok(Fr(257, 4) < Fr(519, 8) < Fr(65), "running max at m=6,7 is 519 over 8")
    mark("[II.3]")


# =====================================================================
# PART III: 23-label K_sub(F_2) gap and sharpened sparse matrix pinches
# =====================================================================

def build_t34():
    omit_p = {1, 4, 5, 7, 9, 11, 13, 14, 15, 18, 25}
    omit_h = {0, 4, 7, 9, 11, 13, 14, 15, 17, 18, 21}
    pool = [(1,) + t + (0, 0) for t in product(range(3), repeat=3) if any(t)]
    P = [x for i, x in enumerate(pool) if i not in omit_p]
    H = [x for i, x in enumerate(pool) if i not in omit_h]
    e5, e6 = (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)
    pairs = [(i, j) for i, p in enumerate(P) for j, h in enumerate(H) if dotn3(p, h)]
    adj = [
        {j for j in range(i + 1, len(pairs))
         if dotn3(P[pairs[i][0]], H[pairs[j][1]]) == 0
         and dotn3(P[pairs[j][0]], H[pairs[i][1]]) == 0}
        for i in range(len(pairs))
    ]
    charts = []

    def dfs(cur, cand):
        if len(cur) == 4:
            charts.append(cur)
            return
        for idx in sorted(cand):
            dfs(cur + (idx,), cand & adj[idx])

    dfs((), set(range(len(pairs))))
    used = sorted({u for f in charts for u in f})
    return P, H, e5, e6, pairs, charts, used


def verify_part_III_1():
    section("[III.1] Twenty-three-label uniform K_sub(F_2) separation (1 + 1 over 700,000)")
    P, H, e5, e6, pairs, charts, used = build_t34()
    a_v = (1, 0, 0, 0, 1, 1)
    ok(len(P) == 15 and len(H) == 15 and len(charts) == 140 and len(used) == 124
       and all(dotn3(x, a_v) == 1 for x in P + H + [e5, e6]),
       "34-label affine incidence table and 140 frames on 124 variable pairs")
    idx = {u: k for k, u in enumerate(used)}
    row_masks = [sum(1 << idx[u] for u in f) for f in charts]
    mat = [[1 if (row_masks[r] >> c) & 1 else 0 for c in range(124)] for r in range(140)]
    ok(rank_mod(mat, 2) == 123 and rank_mod(mat, 3) == 109, "140x124 frame matrix F_2-rank 123, F_3-rank 109")

    fids = (5, 45, 47, 78, 80, 81, 84, 89)
    xor_sum = 0
    counts = {}
    used_p, used_h = set(), set()
    dual_ok = True
    for fid in fids:
        xor_sum ^= row_masks[fid]
        full = [(P[i], H[j]) for i, j in [pairs[u] for u in charts[fid]]] + [(e5, e5), (e6, e6)]
        for r1, (p, _) in enumerate(full):
            for r2, (_, h) in enumerate(full):
                if bool(dotn3(p, h)) != (r1 == r2):
                    dual_ok = False
        for u in charts[fid]:
            counts[u] = counts.get(u, 0) + 1
            used_p.add(pairs[u][0])
            used_h.add(pairs[u][1])
    odd_pairs = sorted(pairs[u] for u, c in counts.items() if c % 2 == 1)
    even_mults = sorted(c for u, c in counts.items() if c % 2 == 0)
    ok(dual_ok and odd_pairs == [(0, 2), (3, 2)] and xor_sum.bit_count() == 2
       and len(counts) == 16 and len(used_p) == 10 and len(used_h) == 9
       and len(used_p) + len(used_h) + 4 == 23 and even_mults == [2] * 13 + [4],
       "8-frame 16-pair 23-label certificate with XOR sum {(0,2),(3,2)}")

    sub_used = set(counts.keys())
    adj_sub = {u: set() for u in sub_used}
    for fid in fids:
        for u in charts[fid]:
            for v in charts[fid]:
                if u != v:
                    adj_sub[u].add(v)
    start = next(iter(sub_used))
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in adj_sub[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    sub_list = sorted(sub_used)
    mat8 = [[1 if u in charts[fid] else 0 for u in sub_list] for fid in fids]
    ok(seen == sub_used and rank_mod(mat8, 2) == 8, "8-frame hypergraph connected and F_2-rank 8")

    # Exact K=4 F_3^6 embedding check on each frame
    p_vecs = [tuple(3 if t == k else 0 for t in range(6)) for k in range(6)]
    h_vecs = [tuple(-2 if t == k else 1 for t in range(6)) for k in range(6)]
    ok(all(sum((p_vecs[k1][t] - p_vecs[k2][t]) * (p_vecs[k1][t] - p_vecs[k2][t]) for t in range(6)) == (0 if k1 == k2 else 18)
           and sum((h_vecs[k1][t] - h_vecs[k2][t]) * (h_vecs[k1][t] - h_vecs[k2][t]) for t in range(6)) == (0 if k1 == k2 else 18)
           and sum((p_vecs[k1][t] - h_vecs[k2][t]) * (p_vecs[k1][t] - h_vecs[k2][t]) for t in range(6)) == (30 if k1 == k2 else 12)
           for k1 in range(6) for k2 in range(6)),
       "exact distortion-1 K=4 embedding in F_3^6")

    def eta2(X, Y, U):
        J, K = sum2(X, Y), inter2(X, Y)
        return dim_int2(U, J) + dim_int2(U, K) - dim_int2(U, X) - dim_int2(U, Y)

    def d2_sum2(X1, Y1, X2, Y2):
        J1, K1 = sum2(X1, Y1), inter2(X1, Y1)
        J2, K2 = sum2(X2, Y2), inter2(X2, Y2)
        return (len(J1) + 3 * len(K1) + len(J2) + 3 * len(K2)
                - 2 * (dim_int2(J1, J2) + dim_int2(J1, K2) + dim_int2(K1, J2) + dim_int2(K1, K2)))

    def Q2(X1, Y1, X2, Y2):
        return dist2(X1, X2) + dist2(Y1, Y2) + dist2(X1, Y2) + dist2(Y1, X2) - dist2(X1, Y1) - dist2(X2, Y2)

    rng = LCG(18301)
    ambient = [1 << k for k in range(5)]
    k2_ok = True
    for _ in range(500):
        rsub = lambda: basis2([rng.randint(1, 31) for _ in range(rng.randint(0, 5))])
        X5, Y5 = rsub(), rsub()
        if rng.randint(0, 2) > 0:
            Y5 = comp2_in(X5, ambient)
        Xi = basis2(X5[:max(0, len(X5) - rng.randint(0, 1))] + [rng.randint(1, 31) for _ in range(rng.randint(0, 1))])
        Yi = basis2(Y5[:max(0, len(Y5) - rng.randint(0, 1))] + [rng.randint(1, 31) for _ in range(rng.randint(0, 1))])
        Xj = basis2(X5[:max(0, len(X5) - rng.randint(0, 1))] + [rng.randint(1, 31) for _ in range(rng.randint(0, 1))])
        Yj = basis2(Y5[:max(0, len(Y5) - rng.randint(0, 1))] + [rng.randint(1, 31) for _ in range(rng.randint(0, 1))])
        J5, K5 = sum2(X5, Y5), inter2(X5, Y5)
        Ji = sum2(Xi, Yi)
        q5i, q5j, qij = Q2(X5, Y5, Xi, Yi), Q2(X5, Y5, Xj, Yj), Q2(Xi, Yi, Xj, Yj)
        if q5i != d2_sum2(X5, Y5, Xi, Yi) + 2 * (eta2(X5, Y5, Xi) + eta2(X5, Y5, Yi) + eta2(Xi, Yi, J5) + eta2(Xi, Yi, K5)):
            k2_ok = False
        bXi, bYi = sum2(inter2(Xi, J5), K5), sum2(inter2(Yi, J5), K5)
        bXj, bYj = sum2(inter2(Xj, J5), K5), sum2(inter2(Yj, J5), K5)
        Ei0, Ej0 = sum2(comp2_in(bXi, bYi), K5), sum2(comp2_in(bXj, bYj), K5)
        dbar = lambda U, V: len(U) + len(V) - rref2_len(U + V) - len(K5)
        del_i = lambda U: (len(U) - len(K5)) - dbar(U, bXi) - dbar(U, Ei0)
        if not (dbar(bXi, bYi) + (len(J5) - rref2_len(bXi + bYi)) <= q5i
                and dist2(Xi, Yi) >= (len(J5) - len(K5)) - q5i
                and del_i(bXj) >= 0 and del_i(Ej0) >= 0
                and (len(bXj) - len(K5)) - dbar(bXj, bXi) - dbar(bXj, bYi) <= eta2(Xi, Yi, Xj) + dist2(Ji, J5)
                and 2 * (del_i(bXj) + del_i(Ej0)) <= qij + 4 * q5i + 2 * q5j):
            k2_ok = False
        pg_ij = dbar(bXi, bXj) - (dim_int2(inter2(Xi, Xj), J5) - dim_int2(inter2(Xi, Xj), K5))
        dW_ij = (len(bXi) - len(K5)) + (len(bXj) - len(K5)) - 2 * dbar(bXi, bXj)
        if not (0 <= pg_ij <= len(K5) - dim_int2(Xi, K5) and 0 <= pg_ij <= len(K5) - dim_int2(Xj, K5)
                and 0 <= dist2(Xi, Xj) - dW_ij <= d2_sum2(X5, Y5, Xi, Yi) + d2_sum2(X5, Y5, Xj, Yj) + 2 * min(d2_sum2(X5, Y5, Xi, Yi), d2_sum2(X5, Y5, Xj, Yj))):
            k2_ok = False
        bXY = sum2(inter2(bXj, bYj), K5)
        if del_i(bXY) > del_i(bXj) + del_i(bYj):
            k2_ok = False
    ok(k2_ok, "500 F_2^5 tests of K=2 quadrangle, splitting, eta+delta(J_i,J_5), and Projection Gain Lemma")

    proj_ok = True
    for _ in range(300):
        def rand_proj():
            E1 = basis2([rng.randint(1, 15) for _ in range(rng.randint(0, 4))])
            E0 = comp2_in(E1, basis2([rng.randint(1, 15) for _ in range(rng.randint(0, 4))]))
            C = comp2_in(E1 + E0, [1, 2, 4, 8])
            full = E1 + E0 + C
            rows = [(full[r] << 4) | (E1[r] if r < len(E1) else 0) for r in range(4)]
            piv = {}
            for row in rows:
                w = row
                while w:
                    b = w.bit_length() - 1
                    if b in piv:
                        w ^= piv[b]
                    else:
                        piv[b] = w
                        break
            for b in sorted(piv.keys()):
                for b2 in sorted(piv.keys()):
                    if b2 > b and ((piv[b2] >> b) & 1):
                        piv[b2] ^= piv[b]
            return E1, [piv[4 + k] & 15 for k in range(4)]

        EA, pA = rand_proj()
        EB, pB = rand_proj()
        if dist2(EA, EB) > 2 * rref2_len([pA[k] ^ pB[k] for k in range(4)]):
            proj_ok = False
    ok(proj_ok, "300 F_2^4 idempotent-pair rank bounds delta(E_A, E_B) <= 2 rk(pi_A + pi_B)")

    t0_num = (Fr(5, 2) + 2 * (Fr(5, 2) + Fr(7, 2)) + 4 * (Fr(5, 2) + 2 * Fr(7, 2))
              + 8 * (Fr(5, 2) + 3 * Fr(7, 2)) + 16 * (Fr(5, 2) + 4 * Fr(7, 2)))
    q_coeff_frame = 31 * t0_num + Fr(105, 2)
    q_coeff_total = 2 * 8 * q_coeff_frame + 4
    eps_coeff = Fr(960, 2) + q_coeff_total * Fr(20, 3)
    ok(t0_num == Fr(841, 2) and q_coeff_frame == 13088 and q_coeff_total == 209412
       and eps_coeff == 1396560 and eps_coeff * Fr(1, 700000) < 2,
       "exact uniform K_sub(F_2) distortion gap >= 1 + 1 over 700,000")
    mark("[III.1]")


def verify_part_III_2():
    section("[III.2] Negative-type certificates, frame inequality, and arbitrary-K structure")
    P, H, e5, e6, _, _, _ = build_t34()
    inc = [[1 if dotn3(p, h) == 0 else 0 for h in H] for p in P]
    labels = [("P", p) for p in P + [e5, e6]] + [("H", h) for h in H + [e5, e6]]
    b = [0, 1, 0, -1, 2, 0, 1, -3, -2, 2, 0, 3, 0, 0, -2, 0, 0,
         0, 2, -2, -2, 0, 0, 2, 3, 1, -1, -1, 0, 0, 0, -3, 0, 0]
    ok(len(b) == 34 and sum(b) == 0, "b in Z^34 balanced")

    pos2, neg2 = Fr(0), Fr(0)
    csp = csn = cip = cin = cnp = cnn = 0
    for i, (ti, vi) in enumerate(labels):
        for j, (tj, vj) in enumerate(labels):
            if i == j or b[i] == 0 or b[j] == 0:
                continue
            w = b[i] * b[j]
            if ti == tj:
                d = Fr(2)
                if w > 0:
                    csp += w
                else:
                    csn += -w
            else:
                p, h = (vi, vj) if ti == "P" else (vj, vi)
                if dotn3(p, h) == 0:
                    d = Fr(4, 3)
                    if w > 0:
                        cip += w
                    else:
                        cin += -w
                else:
                    d = Fr(10, 3)
                    if w > 0:
                        cnp += w
                    else:
                        cnn += -w
            if w > 0:
                pos2 += w * d
            else:
                neg2 += (-w) * d
    ratio2 = fdiv(pos2, neg2)
    ok(pos2 == 1376 and neg2 == Fr(3380, 3) and ratio2 == Fr(1032, 845),
       "34-label R^2 negative-type distortion >= 1032 over 845")

    s6_lo, s6_hi = frac_sqrt_bounds(6, 1000000)
    s10_lo, s10_hi = frac_sqrt_bounds(10, 1000000)
    ratioR_lo = fdiv(csp * s6_lo + cip * 2 + cnp * s10_lo, csn * s6_hi + cin * 2 + cnn * s10_hi)
    ok(ratioR_lo > Fr(1036, 1000), "34-label R negative-type distortion >= 1.0360")

    pi_lo, pi_hi = pi_bounds()
    x_lo2 = Fr(640, 10000) * pi_hi
    x_hi2 = Fr(642, 10000) * pi_lo
    sin_hi = x_lo2 - fdiv(fpow(x_lo2, 3), 6) + fdiv(fpow(x_lo2, 5), 120)
    sin_lo = x_hi2 - fdiv(fpow(x_hi2, 3), 6)
    ok(sin_hi < Fr(1, 5) < sin_lo, "arccos(-1 over 5) over pi in (0.5640, 0.5642)")
    al_lo, al_hi = Fr(5640, 10000), Fr(5642, 10000)
    ratioA_lo = fdiv(csp * al_lo + cip * (1 - al_hi) + cnp, csn * al_hi + cin * (1 - al_lo) + cnn)
    ok(ratioA_lo > Fr(1209, 1000), "34-label D_arccos negative-type distortion >= 1.2092")

    h6 = next(j for j in range(15) if sum(inc[i][j] for i in range(15)) == 8)
    pts8 = [i for i in range(15) if inc[i][h6]]
    ok(len(pts8) == 8 and all(dotn3(P[i], H[h6]) == 0 and dotn3(P[i], e5) == 0 and dotn3(P[i], e6) == 0 for i in pts8)
       and (6 + 3) * 2 - 12 * Fr(4, 3) == 2
       and fdiv((28 * 9 + 3 * 64) * 2, 24 * 24 * Fr(4, 3)) == Fr(37, 32),
       "7-label hypermetric (+2) and 11-label negative-type (37 over 32) certificates")

    cuts_ok = True
    for bits in range(1 << 12):
        xs = [(bits >> i) & 1 for i in range(6)]
        ys = [(bits >> (i + 6)) & 1 for i in range(6)]
        dxy = sum(xs[i] != ys[i] for i in range(6))
        dxx = sum(xs[i] != xs[j] for i in range(6) for j in range(i + 1, 6))
        ff = 6 * dxy - 4 * dxx
        qq = sum((xs[i] != xs[j]) + (ys[i] != ys[j]) + (xs[i] != ys[j]) + (xs[j] != ys[i])
                 - (xs[i] != ys[i]) - (xs[j] != ys[j])
                 for i in range(6) for j in range(i + 1, 6))
        if 5 * ff + 14 * qq < 0 or (qq > 0 and 5 * (ff + 3 * qq) < dxx):
            cuts_ok = False
    ok(cuts_ok, "all 4,096 cuts satisfy F_f + (14 over 5) Q_f >= 0 and F_f + 3 Q_f >= (1 over 5) D_f")

    non_inc = [[1 - v for v in r] for r in inc]
    ok(rank_mod(non_inc, 2) == 15 and rank_mod(non_inc, 3) == 10
       and rank_mod(inc, 2) == 14 and rank_mod(inc, 3) == 9,
       "15x15 non-incidence ranks (15, 10) and incidence ranks (14, 9)")
    non_masks = [sum(1 << j for j in range(15) if not inc[i][j]) for i in range(15)]
    max_nt = 0
    for bits in range(1, 1 << 15):
        t_non = 0
        for i in range(15):
            if (bits >> i) & 1:
                t_non |= non_masks[i]
        T = ((1 << 15) - 1) ^ t_non
        if T:
            max_nt = max(max_nt, bits.bit_count() + T.bit_count())
    ok(max_nt == 9, "max nontrivial incidence biclique has |S|+|T| = 9 < 15")

    inc_P = [set(j for j in range(15) if inc[i][j]) for i in range(15)]
    inc_H = [set(i for i in range(15) if inc[i][j]) for j in range(15)]
    nf_count = 0
    for t in range(15):
        for d, e in combinations(sorted(inc_H[t]), 2):
            dl = [j for j in inc_P[d] if j != t and e not in inc_H[j]]
            el = [j for j in inc_P[e] if j != t and d not in inc_H[j]]
            for w, x in combinations(dl, 2):
                for y, z in combinations(el, 2):
                    if w in (y, z) or x in (y, z):
                        continue
                    As = (inc_H[w] & inc_H[y]) - inc_H[t] - inc_H[x] - inc_H[z]
                    Ds = (inc_H[w] & inc_H[z]) - inc_H[t] - inc_H[x] - inc_H[y]
                    Bs = (inc_H[x] & inc_H[z]) - inc_H[t] - inc_H[w] - inc_H[y]
                    Cs = (inc_H[x] & inc_H[y]) - inc_H[t] - inc_H[w] - inc_H[z]
                    if not (As and Ds and Bs and Cs):
                        continue
                    for A in As:
                        for B in Bs:
                            if B == A:
                                continue
                            Us = (inc_P[A] & inc_P[B]) - {t, w, x, y, z}
                            if not Us:
                                continue
                            for C in Cs:
                                if C in (A, B):
                                    continue
                                for D in Ds:
                                    if D in (A, B, C):
                                        continue
                                    Vs = (inc_P[C] & inc_P[D]) - {t, w, x, y, z}
                                    if not Vs:
                                        continue
                                    for u in Us:
                                        if C in inc_H[u] or D in inc_H[u] or d in inc_H[u] or e in inc_H[u]:
                                            continue
                                        for v in Vs:
                                            if v == u or A in inc_H[v] or B in inc_H[v] or d in inc_H[v] or e in inc_H[v]:
                                                continue
                                            hs = (inc_H[u] & inc_H[v]) - inc_H[t] - inc_H[w] - inc_H[x] - inc_H[y] - inc_H[z]
                                            for h in hs:
                                                if h not in (A, B, C, D, d, e):
                                                    nf_count += 1
    ok(nf_count == 396, "exactly 396 (7, 7) non-Fano subconfigurations in P_15 x H_15")

    planes5 = []
    for i in range(1, 32):
        for j in range(i + 1, 32):
            hi, hj = i.bit_length() - 1, j.bit_length() - 1
            if not (((j >> hi) & 1) or ((i >> hj) & 1)):
                planes5.append((i, j))
    ps_idx = (137, 96, 18, 139, 103, 7, 82)
    qs_idx = (36, 138, 122, 60, 51, 57, 98)
    nf_inc = [{0, 1, 6}, {2, 3, 6}, {0, 3, 4}, {1, 2, 4}, {0, 2, 5}, {1, 3, 5}, {4, 5}]
    nf5_ok = (len(planes5) == 155)
    for li, lset in enumerate(nf_inc):
        q = planes5[qs_idx[li]]
        R_l = basis2([v for v in range(1, 32) if ((v & q[0]).bit_count() & 1) == 0 and ((v & q[1]).bit_count() & 1) == 0])
        if len(R_l) != 3:
            nf5_ok = False
        for pi in range(7):
            di = dim_int2(list(planes5[ps_idx[pi]]), R_l)
            if (pi in lset and di < 1) or (pi not in lset and di != 0):
                nf5_ok = False
    ok(nf5_ok, "explicit (2, 3, 5, >=1) F_2^5 non-Fano realization")
    mark("[III.2]")


def make_fpe(p, mod_poly):
    e = len(mod_poly) - 1
    assert mod_poly[-1] == 1
    elems = list(product(range(p), repeat=e))
    zero = (0,) * e
    one = (1,) + (0,) * (e - 1)
    add = lambda a, b: tuple((x + y) % p for x, y in zip(a, b))
    neg = lambda a: tuple((-x) % p for x in a)

    def mul(a, b):
        t = [0] * (2 * e - 1)
        for i in range(e):
            for j in range(e):
                t[i + j] += a[i] * b[j]
        for i in range(2 * e - 2, e - 1, -1):
            c = t[i] % p
            if c:
                for k in range(e):
                    t[i - e + k] -= c * mod_poly[k]
        return tuple(x % p for x in t[:e])

    def pow_f(a, n):
        r = one
        b = a
        k = n
        while k:
            if k & 1:
                r = mul(r, b)
            b = mul(b, b)
            k >>= 1
        return r

    order = ipow(p, e)
    assert all(pow_f(x, order - 1) == one for x in elems if x != zero)
    inv = lambda a: pow_f(a, order - 2)

    def rank_f(rows):
        mat = [list(r) for r in rows]
        m = 0
        nc = len(mat[0])
        for c in range(nc):
            pick = next((r for r in range(m, len(mat)) if mat[r][c] != zero), None)
            if pick is None:
                continue
            mat[m], mat[pick] = mat[pick], mat[m]
            iv = inv(mat[m][c])
            mat[m] = [mul(iv, v) for v in mat[m]]
            for r in range(m + 1, len(mat)):
                if mat[r][c] != zero:
                    ng = neg(mat[r][c])
                    mat[r] = [add(mat[r][k], mul(ng, mat[m][k])) for k in range(nc)]
            m += 1
        return m

    def mat_fp(x):
        cols = [mul(x, tuple(1 if j == i else 0 for j in range(e))) for i in range(e)]
        return [[cols[j][i] for j in range(e)] for i in range(e)]

    def fp_rk(mat):
        rows = [list(r) for r in mat]
        m = 0
        nc = len(rows[0])
        for c in range(nc):
            pick = next((r for r in range(m, len(rows)) if rows[r][c] % p), None)
            if pick is None:
                continue
            rows[m], rows[pick] = rows[pick], rows[m]
            iv = modinv_p(rows[m][c], p)
            rows[m] = [(v * iv) % p for v in rows[m]]
            for r in range(m + 1, len(rows)):
                f = rows[r][c] % p
                if f:
                    rows[r] = [(rows[r][k] - f * rows[m][k]) % p for k in range(nc)]
            m += 1
        return m

    def systematic(gen_rows):
        k = len(gen_rows)
        nc = len(gen_rows[0])
        mat = [list(r) for r in gen_rows]
        piv_cols = []
        r = 0
        for c in range(nc):
            pick = next((j for j in range(r, k) if mat[j][c] != zero), None)
            if pick is None:
                continue
            mat[r], mat[pick] = mat[pick], mat[r]
            iv = inv(mat[r][c])
            mat[r] = [mul(iv, v) for v in mat[r]]
            for j in range(k):
                if j != r and mat[j][c] != zero:
                    ng = neg(mat[j][c])
                    mat[j] = [add(mat[j][t], mul(ng, mat[r][t])) for t in range(nc)]
            piv_cols.append(c)
            r += 1
        assert r == k
        return mat, piv_cols

    def verify_lift(gen_rows, d_min_lb):
        k = len(gen_rows)
        nc = len(gen_rows[0])
        sys_G, piv_cols = systematic(gen_rows)
        prods = [[mul(sys_G[a][j], sys_G[b][j]) for j in range(nc)] for a in range(k) for b in range(k)]
        dim_U = rank_f(prods)
        id_ok = True
        for r1 in range(k):
            for r2 in range(k):
                s = zero
                for c in piv_cols:
                    s = add(s, mul(sys_G[r1][c], sys_G[r2][c]))
                if s != (one if r1 == r2 else zero):
                    id_ok = False
        split_ok = True
        if k <= 10:
            col0 = [sys_G[r][nc - 1] for r in range(k)]
            sc = (1, 1) + (0,) * (e - 2)
            big = [[0] * (e * k) for _ in range(e * k)]
            for r1 in range(k):
                for r2 in range(k):
                    blk = mat_fp(mul(sc, mul(col0[r1], col0[r2])))
                    for i in range(e):
                        for j in range(e):
                            big[r1 * e + i][r2 * e + j] = blk[i][j]
            if fp_rk(big) != e:
                split_ok = False
            sc_m = mat_fp(sc)
            parts = []
            for t in range(e):
                part = [[0] * (e * k) for _ in range(e * k)]
                for r1 in range(k):
                    c_blk = mat_fp(col0[r1])
                    for r2 in range(k):
                        d_blk = mat_fp(col0[r2])
                        for i in range(e):
                            cs_val = sum(c_blk[i][u] * sc_m[u][t] for u in range(e)) % p
                            for j in range(e):
                                part[r1 * e + i][r2 * e + j] = (cs_val * d_blk[t][j]) % p
                if fp_rk(part) > 1:
                    split_ok = False
                parts.append(part)
            for i in range(e * k):
                for j in range(e * k):
                    if sum(part[i][j] for part in parts) % p != big[i][j]:
                        split_ok = False
        assert id_ok and split_ok
        return dim_U, e * k, e * dim_U, Fr(d_min_lb, nc)

    return elems, zero, one, add, mul, pow_f, inv, rank_f, verify_lift


def verify_part_III_3():
    section("[III.3] Small-extension F_9 and F_27 subspaces and exact GS tower genus")
    F9, z9, o9, add9, mul9, pow9, inv9, rk9, lift9 = make_fpe(3, (1, 0, 1))
    ok(len(F9) == 9, "constructed F_9 = F_3[z] mod (z^2 + 1)")
    for name, nc, k, exp_u, exp_eta in [
        ("RS(9,4)", 9, 4, 7, Fr(1, 3)),
        ("RS(10,4)", 10, 4, 7, Fr(2, 5)),
        ("RS(10,5)", 10, 5, 9, Fr(1, 5)),
    ]:
        G = ([[pow9(x, d) for x in F9] for d in range(k)] if nc == 9
             else [[pow9(x, d) for x in F9] + [o9 if d == k - 1 else z9] for d in range(k)])
        ok(lift9(G, nc - (2 * k - 2)) == (exp_u, 2 * k, 2 * exp_u, exp_eta), name + " verified")

    pts_H = [(x, y) for x in F9 for y in F9 if add9(pow9(y, 3), y) == pow9(x, 4)]
    ok(len(pts_H) == 27, "Hermitian curve y^3 + y = x^4 has 27 F_9-rational points")
    for D, exp_k, exp_u, exp_d in [(8, 6, 14, 11), (9, 7, 16, 9), (10, 8, 18, 7), (11, 9, 20, 5), (12, 10, 22, 3)]:
        mons = [(a, b) for b in range(3) for a in range(floordiv(D, 3) + 1) if 3 * a + 4 * b <= D]
        G = [[mul9(pow9(x, a), pow9(y, b)) for x, y in pts_H] for a, b in mons]
        ok(len(mons) == exp_k and rk9(G) == exp_k and lift9(G, exp_d) == (exp_u, 2 * exp_k, 2 * exp_u, Fr(exp_d, 27)),
           "Hermitian(27, D=" + str(D) + ") verified")

    Z3 = [x for x in F9 if add9(pow9(x, 3), x) == z9]
    S3 = [x for x in F9 if x not in Z3]
    pts_GS2 = []
    for x1 in S3:
        rhs = mul9(pow9(x1, 3), inv9(add9(o9, pow9(x1, 2))))
        for x2 in F9:
            if add9(pow9(x2, 3), x2) == rhs:
                pts_GS2.append((x1, x2))
    ok(len(Z3) == 3 and len(S3) == 6 and len(pts_GS2) == 18, "GS2 over F_9 has 18 evaluation points")
    fiber_ok = True
    for x in S3:
        y = mul9(pow9(x, 3), inv9(add9(o9, pow9(x, 2))))
        roots = [w for w in F9 if add9(pow9(w, 3), w) == y]
        if not (y != z9 and pow9(y, 3) == y and len(roots) == 3 and all(w in S3 for w in roots)):
            fiber_ok = False
    ok(fiber_ok, "GS2 F_9 fiber structure (6x3, values in F_3^x)")
    for D, exp_k, exp_u, exp_d in [(7, 4, 9, 4), (8, 5, 13, 2)]:
        mons = [(a, b, 0 if b == 0 else 1) for b in (0, 1, 2)
                for a in range(floordiv(D, 3) + 1) if 3 * a + 6 * (0 if b == 0 else 1) + b <= D]
        G = [[mul9(mul9(pow9(x1, a), pow9(x2, b)), pow9(add9(o9, pow9(x1, 2)), c))
              for x1, x2 in pts_GS2] for a, b, c in mons]
        ok(rk9(G) == exp_k and lift9(G, exp_d) == (exp_u, 2 * exp_k, 2 * exp_u, Fr(exp_d, 18)),
           "GS2(18, D=" + str(D) + ") verified")

    F27, z27, o27, _, _, pow27, _, rk27, lift27 = make_fpe(3, (1, 2, 0, 1))
    ok(len(F27) == 27, "constructed F_27 = F_3[t] mod (t^3 + 2t + 1)")
    for name, nc, k, exp_u, exp_d in [("RS(28,11)", 28, 11, 21, 8), ("RS(28,12)", 28, 12, 23, 6), ("RS(28,13)", 28, 13, 25, 4)]:
        G = [[pow27(x, d) for x in F27] + [o27 if d == k - 1 else z27] for d in range(k)]
        ok(rk27(G) == k and lift27(G, exp_d) == (exp_u, 3 * k, 3 * exp_u, Fr(exp_d, nc)), name + " verified")

    genus_ok = True
    for r in range(1, 7):
        q = ipow(3, r)
        g = 0
        for l in range(1, 12):
            A = ipow(q, l - 1)
            ram = q + (q - 1) * sum(ipow(q, i - 1) for i in range(2, floordiv(l + 1, 2) + 1))
            exact_g = (ipow(q, floordiv(l + 1, 2)) - 1) * (ipow(q, floordiv(l, 2)) - 1)
            if not (ram == ipow(q, floordiv(l + 1, 2)) and g == exact_g and g < q * A):
                genus_ok = False
            N = (q * q - q) * A
            if r >= 2:
                for rho in (Fr(1, 4), Fr(1, 10)):
                    D = floordiv((rho * N).numerator, (rho * N).denominator)
                    if 1 + D - g > 0:
                        r_sh = floordiv(D, 2)
                        if not (2 * D < N and Fr(N - 2 * D + r_sh, N - r_sh) >= Fr(N - 2 * D, N) >= 1 - 2 * rho):
                            genus_ok = False
            elif r == 1:
                D3 = floordiv(N, 2) - 1
                if not (1 + D3 - g > 0 and (l % 2 != 0 or 1 + D3 - g == 2 * ipow(3, floordiv(l, 2)) - 1)):
                    genus_ok = False
            g = q * g + (q - 1) * (ram - 1)
    ok(genus_ok, "exact GS genus identity and shortening for q=3^1..3^6, l=1..11")

    for q in (9, 27, 81, 243, 729):
        rho = Fr(1, 4)
        gd = fdiv(1, rho * (q - 1))
        if q == 9:
            gd9 = fdiv(1, Fr(9, 20) * (q - 1))
            ok(2 * gd9 < 1 and fdiv(2, 1 - 2 * gd9) == Fr(9, 2), "q=9 shortening ratio 9 over 2 at rho=9 over 20")
        elif q == 81:
            ok(fdiv(2, 1 - gd) < Fr(211, 100) and fdiv(2, 1 - 2 * gd) < Fr(223, 100),
               "q=81 asymptotic dimension ratios < 2.11 and < 2.23")
        elif q == 729:
            ok(fdiv(2, 1 - gd) < Fr(2012, 1000), "q=729 asymptotic dimension ratio < 2.012")
    mark("[III.3]")


def verify_part_III_4():
    section("[III.4] Sharpened cube lemma, C_upper table, and two-midpoint scaling")
    pi_lo, pi_hi = pi_bounds()
    sq2_lo, _ = frac_sqrt_bounds(2, 1000000)
    ln_opt_lo, _ = ln_bounds(sq2_lo + 1, 80)
    opt_lo = fpow(4 * ln_opt_lo, 2)
    ok(4 * pi_hi > opt_lo and fdiv(4 * pi_hi, opt_lo) < Fr(1012, 1000),
       "pure density constant 4pi within 1.2 percent of variational optimum")
    ok(all(Fr(s1, 20) * Fr(s2, 20) <= Fr(1, 16) for s1 in range(11) for s2 in range(11 - s1)),
       "residual singular value bound S_1 S_2 <= 1 over 16")

    _, ln7_hi = ln_bounds(7, 100)
    _, sqln7_hi = frac_sqrt_bounds(ln7_hi, 1000000)
    net_c_hi = fpow(Fr(18, 17), 2) * 2 * sqln7_hi
    c2_hi = Fr(628, 100)
    c3_hi = Fr(887, 1000)
    ok(net_c_hi < Fr(3128, 1000) and 4 * pi_hi * Fr(3128, 1000) < fpow(c2_hi, 2) and fdiv(pi_hi, 4) < fpow(c3_hi, 2),
       "sharpened (C+) constants 3.128, 6.28, and 0.887")

    def c_upper_base_hi(C, e, eta, a):
        alpha = fdiv(a, e)
        theta = 1 - fdiv(eta, 2)
        nlt_lo, _ = ln_bounds(finv(theta), 120)
        _, ln2_hi = ln_bounds(2, 120)
        K = fdiv(4, eta) + 1
        tau_lo = fpow(fdiv(alpha, 8 * K), 2) * fdiv(nlt_lo, 4 * ln2_hi)
        _, sqC1_hi = frac_sqrt_bounds(C + 1, 1000000)
        Kp_hi = 2 * K * sqC1_hi + 1
        delta_lo = fpow(fdiv(alpha, 64 * Kp_hi), 2)
        lam_lo = delta_lo * fpow(fdiv(alpha, 16000 * Kp_hi), 4)
        sq_lo, _ = frac_sqrt_bounds(lam_lo * tau_lo * delta_lo, ipow(10, 80))
        return fdiv(4000, sq_lo)

    def c_upper_ours_hi(C, e, eta, a, kappa):
        alpha = fdiv(a, e)
        theta = fdiv(1 - eta, 1 - fdiv(eta, kappa))
        assert 0 < theta < 1
        nlt_lo, nlt_hi = ln_bounds(finv(theta), 120)
        ln2_lo, ln2_hi = ln_bounds(2, 120)
        K = fdiv(2 * kappa, eta) + Fr(1, 1000)
        kmv2 = fdiv(2 * kappa, eta * (1 - fdiv(eta, kappa)))
        tau_lo = fdiv(fpow(fdiv(Fr(1, 5) * alpha, 2), 2), kmv2) * fdiv(nlt_lo, ln2_hi)
        tau_hi = fdiv(fpow(fdiv(Fr(1, 5) * alpha, 2), 2), kmv2) * fdiv(nlt_hi, ln2_lo)
        assert tau_hi < Fr(1, 100)
        _, tau_sq_hi = frac_sqrt_bounds(Fr(8, 3) * (C + Fr(1, 100)), 1000000)
        Kp_hi = K * tau_sq_hi + Fr(1, 1000)
        s0_lo = fpow(fdiv(Fr(2, 5) * alpha, 8 * Kp_hi), 2)
        assert s0_lo < Fr(1, 4)
        lam_lo = s0_lo * fpow(fdiv(Fr(2, 5) * alpha, 4 * c2_hi * Kp_hi), 4)
        sq_lo, _ = frac_sqrt_bounds(lam_lo * tau_lo * s0_lo, ipow(10, 40))
        return fdiv(4 * c3_hi, sq_lo)

    a = Fr(1, 2)
    kappa = Fr(112, 100)
    cases = [
        ("q=9 (rho=1 over 4, s=ek_l)", Fr(5), 4, Fr(1, 162), Fr(9, 2), 4, Fr(1, 2), ipow(10, 18), ipow(10, 21)),
        ("q=27 (vs q=81 base, s=ek_l)", Fr(2133, 1000), 8, Fr(1, 13122), fdiv(351, 702 * Fr(1, 4) - 27), 6, Fr(1, 2), 2 * ipow(10, 18), ipow(10, 32)),
        ("q=81 (rho=1 over 4, s=ek_l)", Fr(2133, 1000), 8, Fr(1, 13122), fdiv(3240, 6480 * Fr(1, 4) - 81), 8, Fr(1, 2), 6 * ipow(10, 18), ipow(10, 31)),
        ("q=81 ([s_l over 2, s_l], t_0=1)", Fr(2133, 1000), 8, Fr(1, 13122), fdiv(2, 1 - fdiv(2, 20)), 8, Fr(1, 2), 7 * ipow(10, 18), 8 * ipow(10, 31)),
        ("q=81 (ALL s, t_0<=q)", Fr(2133, 1000), 8, Fr(1, 13122), Fr(82, 81) * fdiv(3240, 6480 * Fr(1, 4) - 81), 8, Fr(1, 162), 3 * ipow(10, 28), 2 * ipow(10, 22)),
        ("q=729 (rho=1 over 10, s=ek_l)", Fr(2014, 1000), 12, Fr(1, 1062882), fdiv(530712 * Fr(1, 5), 530712 * Fr(1, 10) - 729), 12, Fr(4, 5), 4 * ipow(10, 18), 3 * ipow(10, 43)),
    ]
    for name, Cb, eb, etab, Cn, en, etan, ub, gn in cases:
        b_hi = c_upper_base_hi(Cb, eb, etab, a)
        o_hi = c_upper_ours_hi(Cn, en, etan, a, kappa)
        gain = fdiv(b_hi, o_hi)
        ok(o_hi < ub and gain > gn, name + " C_upper <= " + sci_int(floordiv(o_hi.numerator, o_hi.denominator)))
        say("   " + name + ": <= " + sci_int(floordiv(o_hi.numerator, o_hi.denominator))
            + " (" + sci_int(floordiv(gain.numerator, gain.denominator)) + "x gain)")

    for name, C, e, eta, bound in [
        ("RS(10,4) F_9", Fr(7, 4), 2, Fr(2, 5), 2 * ipow(10, 16)),
        ("Hermitian(27,D=9) F_9", Fr(16, 7), 2, Fr(1, 3), 6 * ipow(10, 16)),
        ("GS2(18,D=7) F_9", Fr(9, 4), 2, Fr(2, 9), 4 * ipow(10, 17)),
        ("RS(28,11) F_27", Fr(21, 11), 3, Fr(1, 4), 2 * ipow(10, 18)),
    ]:
        o_hi = c_upper_ours_hi(C, e, eta, a, kappa)
        ok(o_hi < bound, name + " C_upper <= " + sci_int(floordiv(o_hi.numerator, o_hi.denominator)))

    tm_ok = True
    for t in (Fr(1, 4), Fr(1, 2), Fr(2, 3)):
        for z2 in (Fr(1), Fr(2), Fr(4)):
            p2 = t * t + (1 - t) * (1 - t) * z2
            ip_A = -t + (1 - t) * z2
            if not (fdiv(1 + z2, t * t) >= 1 and fdiv(1, t * t) >= 1):
                tm_ok = False
            if t == Fr(1, 2) and z2 == Fr(2) and not (p2 == Fr(3, 4) and ip_A == Fr(1, 2)):
                tm_ok = False
    ok(tm_ok and all(fdiv(ipow(2 * k - 1, 2), k * k) >= 1 for k in range(1, 10)),
       "two-midpoint seed norms >= 1 over t and k-splitting ratio (2k-1) over k >= 1")

    ln3_lo, ln3_hi = ln_bounds(3, 80)
    ok(pi_lo * ln3_lo > fpow(Fr(185, 100), 2) and pi_hi * ln3_hi < fpow(Fr(186, 100), 2)
       and fdiv(Fr(1, 4), Fr(7, 4) * pi_hi * ln3_hi) > fpow(Fr(203, 1000), 2)
       and fdiv(Fr(1, 4), Fr(16, 7) * pi_hi * ln3_hi) > fpow(Fr(177, 1000), 2)
       and fdiv(Fr(1, 4), Fr(2106, 1000) * pi_hi * ln3_hi) > fpow(Fr(185, 1000), 2),
       "sqrt(pi ln 3) in (1.85, 1.86) and c_lower brackets")
    mark("[III.4]")


def main():
    self_audit()
    pnames, lnames, inc = verify_part_I_1()
    c_gap, C_eps = verify_part_I_2(pnames, lnames, inc)
    verify_part_I_3(c_gap, C_eps)
    verify_part_I_4()
    verify_part_II_1()
    frames, S50 = verify_part_II_2()
    verify_part_II_3(frames, S50)
    verify_part_III_1()
    verify_part_III_2()
    verify_part_III_3()
    verify_part_III_4()

    say("")
    say("== summary")
    prev = 0
    for tag, total in SECTION_COUNTS:
        say("   " + tag + ": " + str(total - prev) + " checks")
        prev = total
    say("checks run: " + str(NCHECK[0]) + ", failures: " + str(len(FAILS)))
    if FAILS:
        say("FAILED")
        sys.exit(1)
    say("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
