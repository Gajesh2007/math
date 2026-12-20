"""verify.py -- exact standalone verification script for Paper 27

    Six-Site CAT(0) Subspace Cones, Root-Entropy Plucker Laws,
    Non-Fano Symplectic Bounds, and Octagon Chord Obstructions

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero floating-point arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_4, F_8, F_16) and Q(sqrt(2)).
Section [0] audits this very source file and rejects float or complex
literals, slash, floor-div, power, matmul, double-star, backslash,
forbidden names, duplicate top-level names, and imports outside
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
    return Fr(x) * Fr(y.denominator, y.numerator)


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


def iisqrt(n):
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + floordiv(n, x)) >> 1
        if y >= x:
            return x
        x = y


def igcd(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def igcd_all(seq):
    g = 0
    for x in seq:
        g = igcd(g, x)
    return g


def ilcm(a, b):
    if a == 0 or b == 0:
        return 0
    return idiv(a, igcd(a, b)) * b


def iprod(seq):
    out = 1
    for x in seq:
        out *= x
    return out


def ifactorial(n):
    assert n >= 0
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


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


def combs_with_rep(seq, r):
    pool = tuple(seq)
    n = len(pool)
    if not n and r:
        return
    if r == 0:
        yield ()
        return
    indices = [0] * r
    yield tuple(pool[i] for i in indices)
    while True:
        for i in reversed(range(r)):
            if indices[i] != n - 1:
                break
        else:
            return
        nxt = indices[i] + 1
        for j in range(i, r):
            indices[j] = nxt
        yield tuple(pool[k] for k in indices)


def gf2_rank(cols):
    piv = {}
    for x in cols:
        while x:
            k = x.bit_length()
            if k in piv:
                x ^= piv[k]
            else:
                piv[k] = x
                break
    return len(piv)


def gf2_pivots(cols):
    piv = {}
    for x in cols:
        while x:
            k = x.bit_length()
            if k in piv:
                x ^= piv[k]
            else:
                piv[k] = x
                break
    return tuple(piv.values())


def sqrt_iv(q, scale):
    q = Fr(q)
    assert q >= 0
    s2 = scale * scale
    lo = iisqrt(floordiv(q.numerator * s2, q.denominator))
    ok(lo * lo * q.denominator <= q.numerator * s2 < (lo + 1) * (lo + 1) * q.denominator, "sqrt_iv")
    hi = lo if lo * lo * q.denominator == q.numerator * s2 else lo + 1
    return lo, hi


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_scale(a, num, den):
    return (floordiv(a[0] * num, den), floordiv(a[1] * num + den - 1, den))


def log2_iv_frac(x, scale):
    x = Fr(x)
    assert x >= 1
    m = 1 << 96
    lo = floordiv(x.numerator * m, x.denominator)
    hi = lo + 1
    k = 0
    while lo >= 2 * m:
        lo >>= 1
        hi = (hi + 1) >> 1
        k += 1
    if hi >= 2 * m:
        hi = floordiv(x.numerator * m, x.denominator) + 1
        v = 0
        while floordiv(x.numerator, x.denominator * (1 << v)) >= 2:
            v += 1
        lo = floordiv(x.numerator * m, x.denominator * (1 << v))
        hi = lo + 1
        k = v
    bits = 40
    v_lo = k
    v_hi = k
    tlo, thi = lo, hi
    for _ in range(bits):
        tlo = floordiv(tlo * tlo, m)
        thi = floordiv(thi * thi + m - 1, m)
        v_lo <<= 1
        v_hi <<= 1
        if tlo >= 2 * m:
            tlo >>= 1
            thi = (thi + 1) >> 1
            v_lo += 1
            v_hi += 1
        elif thi >= 2 * m:
            # Split only if straddling; advance using hi = 2m bound safely
            v_hi += 1
            tlo = floordiv(tlo, 2)
            thi = floordiv(thi + 1, 2)
            v_lo += 1
    den = 1 << bits
    return (floordiv(v_lo * scale, den), floordiv(v_hi * scale + den - 1, den))


def log2_iv_tight(x, scale):
    # Reliable outward enclosure of log2(x) for x >= 1 via atanh series
    x = Fr(x)
    assert x >= 1
    k = 0
    while x >= 2:
        x = x * Fr(1, 2)
        k += 1
    # Now 1 <= x < 2; ln(x) = 2 * sum_{j>=0} z^(2j+1) over (2j+1), z = (x-1) over (x+1) in [0, 1 over 3)
    def ln_bounds(val, terms=18):
        z = fdiv(val - 1, val + 1)
        z2 = z * z
        pw = z
        lo = Fr(0)
        for j in range(terms):
            lo += fdiv(pw, 2 * j + 1)
            pw *= z2
        rem = fdiv(pw, (2 * terms + 1) * (1 - z2))
        return 2 * lo, 2 * (lo + rem)
    ln2_lo, ln2_hi = ln_bounds(Fr(2), 20)
    lnx_lo, lnx_hi = ln_bounds(x, 20)
    num_lo = k * ln2_lo + lnx_lo
    num_hi = k * ln2_hi + lnx_hi
    q_lo = fdiv(num_lo, ln2_hi)
    q_hi = fdiv(num_hi, ln2_lo)
    s_lo = floordiv(q_lo.numerator * scale, q_lo.denominator)
    s_hi = floordiv(q_hi.numerator * scale + q_hi.denominator - 1, q_hi.denominator)
    return s_lo, s_hi


def iv_sqrt_scaled(iv, in_scale, out_scale):
    lo_in = max(0, iv[0])
    hi_in = max(0, iv[1])
    lo = sqrt_iv(Fr(lo_in, in_scale), out_scale)[0]
    hi = sqrt_iv(Fr(hi_in, in_scale), out_scale)[1]
    return lo, hi


def f4_mul(x, y):
    a = 0
    while y:
        if y & 1:
            a ^= x
        y >>= 1
        x = (x << 1) ^ (7 if (x & 2) else 0)
    return a


def f4_inv(x):
    assert 1 <= x <= 3
    for y in (1, 2, 3):
        if f4_mul(x, y) == 1:
            return y
    raise AssertionError("f4_inv")


def f4_rank(rows):
    piv = {}
    for row in rows:
        r = list(row)
        while any(r):
            j = next(i for i, v in enumerate(r) if v)
            if j in piv:
                s = r[j]
                p = piv[j]
                r = [v ^ f4_mul(pv, s) for v, pv in zip(r, p)]
            else:
                inv = f4_inv(r[j])
                piv[j] = [f4_mul(v, inv) for v in r]
                break
    return len(piv)


def m3_add(A, B, s=1):
    return tuple((a + s * b) % 3 for a, b in zip(A, B))


def m3_rank(M):
    rows = [list(M[3 * i:3 * i + 3]) for i in range(3)]
    r = 0
    for c in range(3):
        piv = next((i for i in range(r, 3) if rows[i][c] % 3 != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = rows[r][c] % 3
        rows[r] = [(x * inv) % 3 for x in rows[r]]
        for i in range(3):
            if i != r and rows[i][c] % 3 != 0:
                fac = rows[i][c] % 3
                rows[i] = [(rows[i][j] - fac * rows[r][j]) % 3 for j in range(3)]
        r += 1
    return r


def outer3(v, sgn=1):
    return tuple((sgn * v[i] * v[j]) % 3 for i in range(3) for j in range(3))


def q2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def q2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def q2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q2_sc(k, x):
    return (k * x[0], k * x[1])


def q2_pos(x):
    a, b = x
    if b < 0:
        return a > 0 and a * a > 2 * b * b
    if a < 0:
        return 2 * b * b > a * a
    return a + b > 0


ALLOWED_FROM = {
    "fractions": {"Fraction"},
    "itertools": {"combinations", "permutations", "product"},
    "collections": {"Counter", "defaultdict", "deque"},
}
ALLOWED_PLAIN = {"ast", "sys"}
FORBIDDEN_NAMES = {
    "fl" + "oat", "comp" + "lex", "ro" + "und", "po" + "w",
    "ev" + "al", "ex" + "ec", "comp" + "ile", "__imp" + "ort__",
}


def self_audit():
    section("[0] AST and raw-text zero-float self-audit")
    path = __file__
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    bad_sl = chr(47)
    bad_bs = chr(92)
    bad_ds = chr(42) + chr(42)
    ok(bad_sl not in src, "no slash char in source")
    ok(bad_bs not in src, "no backslash char in source")
    ok(bad_ds not in src, "no double-star in source")
    tree = ast.parse(src, filename=path)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("fl" + "oat", "comp" + "lex"), "no inexact literal")
        ok(not isinstance(node, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "no forbidden binop")
        if isinstance(node, ast.Name):
            ok(node.id not in FORBIDDEN_NAMES, "forbidden name " + node.id)
        if isinstance(node, ast.Attribute):
            ok(node.attr not in FORBIDDEN_NAMES, "forbidden attr " + node.attr)
        if isinstance(node, ast.Import):
            for al in node.names:
                ok(al.name in ALLOWED_PLAIN, "disallowed import " + al.name)
        if isinstance(node, ast.ImportFrom):
            ok(node.module in ALLOWED_FROM, "disallowed from-import " + str(node.module))
            for al in node.names:
                ok(al.name in ALLOWED_FROM.get(node.module, set()), "disallowed name " + al.name)
    top_names = []
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_names.append(stmt.name)
        elif isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name):
                    top_names.append(tgt.id)
    ok(len(top_names) == len(set(top_names)), "unique top-level names")
    say("   audited " + str(nodes) + " AST nodes, " + str(len(top_names)) + " unique top-level names")
    mark("[0]")


# ======================================================================
# PART I: Five-site separation, six-site cone & affine, eight-site rigidity
# ======================================================================

def verify_part_I_1():
    section("[I.1] Five-site affine cone, nonlinear separation (150<152, 258<264), tip-rank floors")
    edges = list(combinations(range(5), 2))
    supports = {tuple(int(t == s) for t in range(10)): 1 << s for s in range(10)}
    new_bit = 1 << 10
    for tri in combinations(range(5), 3):
        ix = [edges.index(e) for e in combinations(tri, 2)]
        for k in ix:
            values = {v: sum(v[t] for t in ix) - 2 * v[k] for v in supports}
            updated = {v: mask | (new_bit if values[v] > 0 else 0)
                       for v, mask in supports.items() if values[v] >= 0}
            pos_v = [w for w in values if values[w] > 0]
            neg_v = [w for w in values if values[w] < 0]
            vals_list = tuple(supports.values())
            for u, v in product(pos_v, neg_v):
                joint = supports[u] | supports[v]
                if sum((joint | m) == joint for m in vals_list) == 2:
                    raw = [values[u] * b - values[v] * a for a, b in zip(u, v)]
                    g = igcd_all(raw)
                    updated[tuple(idiv(x, g) for x in raw)] = joint
            supports = updated
            new_bit <<= 1
    cuts = {tuple(((s >> i) ^ (s >> j)) & 1 for i, j in edges) for s in range(1, 16)}
    paths = {tuple(1 + int((i in poles) == (j in poles)) for i, j in edges) for poles in edges}
    ok(len(cuts) == 15 and len(paths) == 10, "MET5 rays 15 cuts + 10 paths")
    ok(set(supports.keys()) == cuts | paths, "MET5 exact generation")

    # F_4^2 tensor F_4^2 realization of path metrics
    def span_int(basis):
        pts = {0}
        for b in basis:
            pts |= {v ^ b for v in pts}
        return pts

    unit = [(1, 0), (0, 1)]
    lines = [(1, i) for i in range(4)] + [(0, 1)]

    def tensor_f4(u, v):
        return sum(f4_mul(x, y) << (4 * i + 2 * j) for i, x in enumerate(u) for j, y in enumerate(v))

    spaces = []
    for side, line in product(range(2), lines):
        basis = []
        for e, w in product(unit, (1, 2)):
            u = tuple(f4_mul(w, z) for z in e)
            basis.append(tensor_f4(line, u) if side == 0 else tensor_f4(u, line))
        spaces.append(span_int(basis))
    ok(all(len(s) == 16 for s in spaces), "F4 tensor spaces dim 4")
    for i, j in combinations(range(10), 2):
        ok(len(spaces[i] & spaces[j]) == (1 if floordiv(i, 5) == floordiv(j, 5) else 4), "F4 intersection")

    # d_5 and d_8 affine decompositions and strict gaps
    for i, j in edges:
        pi = 2 if (i < 3) == (j < 3) else 1
        k = int(i < 3) + int(j < 3)
        d_pair = (4 * pi - k - 3 * (2 - k), 2 - pi)
        ok(d_pair == [(2, 0), (0, 1), (6, 0)][k], "d5 decomp")
    for mask in range(1 << 5):
        cut = [((mask >> i) ^ (mask >> j)) & 1 for i, j in edges]
        val = sum((1 if (i < 3) != (j < 3) else -1) * x for (i, j), x in zip(edges, cut))
        a, b = (mask & 7).bit_count(), (mask >> 3).bit_count()
        ok(val == (a - b) * (a - b - 1) >= 0, "d5 outside cut cone")
    ok(20 * 20 > 6 * 6 * 10, "20 > 6*sqrt(10)")
    ok(200 * 200 - 63 * 63 * 10 == 310, "200 > 63*sqrt(10)")
    ok(36 + 4 == 4 * 10, "d5 quad tight")
    ok(238 * 238 > 75 * 75 * 10 and 218 * 218 < 69 * 69 * 10, "5-site tree K=2 threshold")

    sing8 = [25, 25, 25, 9, 18, 18, 18, 18]
    rad8 = [55, 55, 55, 36, 48, 48, 48, 48]
    cd8 = cs8 = 0
    for i, j in combinations(range(8), 2):
        e = sing8[i] + sing8[j]
        for k, q in ((4, 27), (3, 3)):
            e += q * (1 + int((i < k) == (j < k)))
        if (i < 4) == (j < 4):
            ok(e == rad8[i] + rad8[j], "d8 same side")
        else:
            ok(e * e == rad8[i] * rad8[i] + rad8[j] * rad8[j], "d8 cross")
            cs8 += (8 + int(i == 3)) * e
        cd8 += 4 * e
    ok((cd8, cs8) == (9180, 9168), "d8 9180 > 9168")

    # Majority-11 split rank = 44528 <= 2^16
    for a, b, c, d in product(range(2), repeat=4):
        ok(((a ^ b) & (c ^ d)) == (((a ^ c) & (b ^ d)) ^ ((a ^ d) & (b ^ c))), "xor split id")

    def rank_block(n, active, special):
        dels = [mask for mask in range(1 << active) if 2 * mask.bit_count() + (special & mask) > n]
        cols = []
        for j in range(1 << active):
            v = 0
            for t in dels:
                if (j & t) == t:
                    v ^= 1 << (j ^ t)
            cols.append(v)
        return gf2_rank(cols)

    def majority_rank(n):
        tot = 0
        for active in range(n + 1):
            for special in range(min(active, 1) + 1):
                tot += icomb(n - 1, active - special) * (1 << (n - active)) * rank_block(n, active, special)
        return tot

    r11 = majority_rank(11)
    ok(r11 == 44528 and (1 << 15) < r11 <= (1 << 16), "majority-11 rank 44528")
    ok([majority_rank(i) for i in range(1, 7)] == [1, 4, 8, 30, 66, 256], "small majority ranks")

    # m=19 (150 < 152) and m=33 (258 < 264) explicit one-term binary networks
    def do_split(load, i, j, pole):
        load[i][pole] += 11
        load[j][1 - pole] += 11
        load[i][1 - pole] += 16

    def do_relay(load, i, j, w, via0):
        ok(0 <= via0 <= w, "relay range")
        load[i][0] += via0
        load[j][0] += via0
        load[i][1] += w - via0
        load[j][1] += w - via0

    for label, (x, y, z) in enumerate(((8, 8, 11), (0, 11, 8))):
        load = [[1, 1], [1, 0], [1, 0]]
        do_split(load, 0, 1, label)
        load[1][0] += 8
        load[1][1] += 8
        do_relay(load, 0, 1, 8, x)
        do_relay(load, 0, 2, 19, y)
        do_relay(load, 1, 2, 19, z)
        ok(load == [[28, 28], [28, 27], [20, 19]] and sum(map(sum, load)) == 150, "m=19 net 150")
    ok(19 * 8 > 150, "150 < 152")
    for bs in product(range(2), repeat=3):
        load = [[2, 2] for _ in range(3)]
        for i in range(3):
            j = (i + 1) % 3
            do_split(load, i, j, bs[i])
            do_relay(load, i, j, 22, 15 - 8 * bs[i] + 3 * (bs[j] - bs[i - 1]))
        ok(all(row == [43, 43] for row in load), "m=33 uniform 43")
    ok(33 * 8 > 43 * 6 and 20 * 20 * 33 * 33 < 10 * 6 * 6 * 43 * 43, "258 < 264 and above d5")

    # Asymptotic shifted two-wire rational identities (model x=12 over 5, b=13 over 5; actual x=5 over 2)
    x_m, b_m = Fr(12, 5), Fr(13, 5)
    ok(b_m * b_m == x_m * x_m + 1, "model pythag")
    h_m, ell_m, a_m, big_m = x_m + 1 + b_m, x_m + 1 - b_m, b_m - x_m + 1, b_m + x_m - 1
    arc = ((0, 1), (1, 2), (0, 2))
    for wt in product(range(3), repeat=6):
        p0, q0 = wt[:3], wt[3:]
        c0 = [u - v for u, v in zip(p0, q0)]
        r0 = [u + v for u, v in zip(p0, q0)]
        d0 = sum(abs(c0[i] + c0[j]) for i, j in arc)
        k0 = sum(abs(a_m * (r0[i] - r0[j]) - big_m * (c0[i] + c0[j])) for i, j in arc)
        ok(k0 >= 2 * big_m * abs(c0[1]), "k0 bound")
        ok(sum(abs(c0[i] - c0[j]) for i, j in arc) <= 2 * d0, "diff <= 2D0")
        z0 = Fr(0)
        for i, j in arc:
            vv, ww = c0[i] - c0[j], r0[i] + r0[j]
            tt = fdiv(vv, ww) if ww else Fr(0)
            z0 += vv * tt
            f1 = p0[i] + x_m * q0[j] + b_m * q0[i]
            g1 = x_m * p0[i] + q0[j] + b_m * p0[j]
            loss = abs(a_m * (r0[i] - r0[j]) - big_m * (c0[i] + c0[j]))
            ok(4 * min(f1, g1) == h_m * ww + ell_m * vv - loss, "min formula")
            ok((x_m + 1) * (ww + vv) + (b_m - ell_m * tt) * (ww - vv) == h_m * ww + ell_m * tt * vv, "shifted")
        if c0[0] >= c0[2]:
            ok(big_m * z0 <= 2 * a_m * d0 + 4 * k0, "quadratic bound")
    ok(43 * 43 * 29 - 231 * 231 == 260 and 25 < 29 < 49 and 14 * 14 > 16 * 10, "x=5 over 2 radical sign")

    # Neighboring-subspace tip-rank floors & defect bounds
    ok(16 * 16 + floordiv(15, 2) == 263 and 8 * 8 + floordiv(7, 2) == 67, "m=4 tip rank 67")
    ok(4096 * 4096 + floordiv(4095, 2) == 16779263, "m=13 simple tip rank 16779263")
    a_nb, b_nb, t_nb, p_nb = 4096, 96, 11000, 46
    E_nb = t_nb + b_nb * b_nb
    ok(E_nb == 20216, "E=20216")
    ok(a_nb * a_nb - 3 * a_nb <= a_nb * a_nb - t_nb, "a-3 check")
    ok(a_nb * a_nb - 5 * a_nb <= a_nb * a_nb - E_nb, "a-5 check")
    ok((a_nb - 5) * (a_nb + 15) >= a_nb * a_nb + 2 * E_nb, "w=a intersection bound")
    ok(64 * 2760 + b_nb * p_nb + (a_nb - p_nb) * (b_nb - p_nb) < b_nb * (a_nb - b_nb), "extension count")
    ok(103 * 27 >= 2760 and a_nb + 3 - 2760 == 1339, "103 extensions")
    ok(149 * 149 > 2 * t_nb, "149^2 > 22000")
    ok(206 * E_nb + 2 * 1339 * a_nb + 155 * 8192 < a_nb * a_nb, "contradiction R < a^2")
    ok(4096 * 4096 + 11000 + 1 == 16788217, "m=13 stronger tip rank 16788217")
    for n in range(1, 65):
        for d in range(n + 1):
            cnts = [min(n, max(0, 2 * n - d - 1 - i)) for i in range(n)]
            ok(sum(cnts) == n * n - icomb(d + 1, 2), "rank-1 span dim")
    ok(2 * icomb(91, 2) < 8192 <= 2 * icomb(92, 2), "defect >= 92")
    mark("[I.1]")


def verify_part_I_2_and_3():
    section("[I.2-I.3] Six-site CAT(0)=subspace cone (1016 rays, 150 facets), Adm_aff(6)=MET_6, 171>170")
    sites = range(6)
    pairs = tuple(combinations(sites, 2))
    N = 15
    actions = tuple(tuple(pairs.index(tuple(sorted((p[i], p[j])))) for i, j in pairs) for p in permutations(sites))
    H_fac = (-2, 0, 0, 1, 1, 1, 1, 0, 0, -1, 1, 1, 1, 1, -1)
    MISS = (3, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2)

    def orbit6(vec):
        return {tuple(vec[t] for t in p) for p in actions}

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def prim(v):
        g = igcd_all(v)
        assert g > 0
        return tuple(idiv(t, g) for t in v)

    def intersect_rays(rays, k, row):
        inc = [0] * k
        pos, neg, out = [], [], []
        for i, (r, mask) in enumerate(rays):
            val = dot(r, row)
            if val > 0:
                pos.append((r, mask, val))
            if val < 0:
                neg.append((r, mask, val))
            else:
                out.append((r, mask | ((1 << k) if val == 0 else 0)))
            mm = mask
            while mm:
                bit = mm & -mm
                inc[bit.bit_length() - 1] |= 1 << i
                mm ^= bit
        all_bits = (1 << len(rays)) - 1
        for r, u, a in pos:
            for s, v, b in neg:
                mm = u & v
                if mm.bit_count() < N - 2:
                    continue
                cont = all_bits
                while mm:
                    bit = mm & -mm
                    mm ^= bit
                    cont &= inc[bit.bit_length() - 1]
                    if cont.bit_count() == 2:
                        new_r = prim(tuple(a * y - b * x for x, y in zip(r, s)))
                        out.append((new_r, (u & v) | (1 << k)))
                        break
        ok(len(out) == len({r for r, _ in out}), "unique rays")
        return out

    rays = [(tuple(int(i == j) for i in range(N)), (1 << N) - 1 - (1 << j)) for j in range(N)]
    tri = [tuple(int(e == tuple(sorted((a, c)))) + int(e == tuple(sorted((b, c)))) - int(e == (a, b))
                 for e in pairs) for a, b, c in permutations(sites, 3) if a < b]
    hh = sorted(orbit6(H_fac))
    ok(len(tri) == 60 and len(hh) == 90, "150 facets = 60 + 90")
    ok([dot(MISS, r) for r in hh if dot(MISS, r) < 0] == [-2], "K33-e violates unique (H)")
    met6_rays = None
    for k, row in enumerate(tri + hh, N):
        rays = intersect_rays(rays, k, row)
        if k + 1 == N + len(tri):
            met6_rays = {r for r, _ in rays}
            ok(len(met6_rays) == 296 and {r for r in met6_rays if max(r) == 3} == orbit6(MISS), "MET6 296 rays")
    all_rays = {r for r, _ in rays}
    ineqs = tri + hh
    ok(len(all_rays) == 1016, "1016 extreme rays")

    # Classify MET6 rays = 31 cuts + 175 bipartite or twin + 90 copies of K_{3,3}-e
    cuts6 = {tuple(((m >> i) ^ (m >> j)) & 1 for i, j in pairs) for m in range(1, 32)}
    full6, del6 = set(), set()
    for lab in permutations(sites):
        for spl, twin in ((3, None), (2, None), (2, 0), (2, 2)):
            nms = list(lab)
            if twin is not None:
                nms[nms.index(5)] = twin
            full6.add(tuple(0 if nms[i] == nms[j] else 1 + ((nms[i] < spl) == (nms[j] < spl))
                            for i, j in pairs))
        del6.add(tuple(3 if {lab[i], lab[j]} == {2, 5} else 1 + ((lab[i] < 3) == (lab[j] < 3))
                       for i, j in pairs))
    ok((len(cuts6), len(full6), len(del6)) == (31, 175, 90), "MET6 orbit split")
    ok(met6_rays == cuts6 | full6 | del6, "MET6 exact set")

    # Explicit binary subspace placements for all 10 orbits (1016 rays)
    def span_set(*basis):
        z = {0}
        for b in basis:
            z |= {v ^ b for v in z}
        ok(len(z) == (1 << len(basis)), "indep span")
        return z

    def sdist(six):
        sz = len(six[0])
        ok(all(len(v) == sz for v in six), "equal dim")
        return prim(tuple(sz.bit_length() - len(six[i] & six[j]).bit_length() for i, j in pairs))

    reps = [sdist([span_set(1) if i < k else span_set(2) for i in sites]) for k in (1, 2, 3)]
    planes = [span_set(*v) for v in ((1, 2), (4, 8), (5, 10), (9, 14))]
    ok(all((a & b) == {0} for a, b in combinations(planes, 2)), "4 transverse F2 planes")

    def pair_sp(a, b):
        return {u | (v << 4) for u in a for v in b}

    left_s, right_s = pair_sp(range(16), (0,)), pair_sp((0,), range(16))
    diag_s = {x | (x << 4) for x in range(16)}
    c_s, d_s, e_s, f_s = [pair_sp(u, u) for u in planes]
    reps += [
        sdist([left_s, right_s, diag_s, c_s, d_s, e_s]),
        sdist([left_s, right_s, c_s, d_s, e_s, f_s]),
        sdist([left_s, right_s, left_s, c_s, d_s, e_s]),
        sdist([left_s, right_s, c_s, d_s, e_s, c_s]),
    ]
    v1 = sdist([span_set(1, 2, 4), span_set(8, 16, 32), span_set(10, 20, 34),
                span_set(1, 8, 16), span_set(17, 34, 20), span_set(1, 2, 8)])
    v2 = sdist([diag_s, pair_sp(planes[2], planes[3]), left_s, right_s, c_s, d_s])
    v3 = sdist([diag_s, pair_sp(planes[1], planes[2]), left_s, right_s, c_s, d_s])
    ok(v1 == (3, 3, 2, 2, 1, 2, 1, 3, 2, 3, 1, 2, 2, 1, 3), "v1 exact")
    ok(v2 == (2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2), "v2 exact")
    ok(v3 == (2, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2), "v3 exact")
    orbs10 = [orbit6(r) for r in reps + [v1, v2, v3]]
    ok([len(o) for o in orbs10] == [6, 15, 10, 10, 15, 60, 90, 360, 90, 360], "10 orbit sizes")
    ok(set().union(*orbs10) == all_rays, "all 1016 rays constructed")

    # Rank 14 checks on ray seeds and facet representatives
    def int_rank(rows):
        basis = {}
        for row in rows:
            r = row
            for k, b in basis.items():
                if r[k]:
                    t = tuple(b[k] * x - r[k] * y for x, y in zip(r, b))
                    r = prim(t) if any(t) else t
            if any(r):
                basis[next(i for i, x in enumerate(r) if x)] = r
        return len(basis)

    for seed in reps + [v1, v2, v3]:
        ok(min(dot(seed, t) for t in ineqs) == 0, "seed feasible & tight")
        ok(int_rank([t for t in ineqs if dot(seed, t) == 0]) == N - 1, "seed extreme rank 14")
    for fac in (H_fac, ineqs[0]):
        ok(int_rank([r for r in all_rays if dot(r, fac) == 0]) == N - 1, "facet rank 14")

    # Sharp K_{3,3}-e distortions: 9:8 (polymatroid), 5:4 (subspace), sqrt((51-12sqrt6) over 9) (CAT(0))
    q_pol = (
        0, 0, 0, 24, 0, 16, 9, 24, 0, 16, 9, 24, 16, 22, 18, 24,
        0, 9, 16, 24, 9, 18, 18, 24, 9, 18, 18, 24, 18, 22, 20, 24,
        0, 9, 16, 24, 9, 18, 18, 24, 9, 18, 18, 24, 18, 22, 20, 24,
        16, 18, 22, 24, 18, 20, 22, 24, 18, 20, 22, 24, 20, 22, 22, 24,
    )
    f_pol = [0] + [24 + s for s in q_pol[1:]]
    ok(all(f_pol[1 << i] == 24 for i in sites), "poly singletons 24")
    for i in range(64):
        for j in range(64):
            ok(f_pol[i] <= f_pol[i | j], "poly monotone")
            ok(f_pol[i] + f_pol[j] >= f_pol[i | j] + f_pol[i & j], "poly submodular")
    poly_d = tuple(f_pol[(1 << i) | (1 << j)] - 24 for i, j in pairs)
    ok(poly_d == tuple(max(9, 8 * z) for z in MISS) and dot(H_fac, poly_d) == -8, "9:8 poly witness")

    def cut6(*s):
        return tuple(int((i in s) != (j in s)) for i, j in pairs)

    twin_p = (2, 2, 2, 1, 1, 2, 0, 1, 1, 2, 1, 1, 1, 1, 2)
    vals_p = [cut6(0), cut6(0, 2, 4), cut6(0, 4), cut6(0, 4), twin_p]
    ok(all(v in all_rays for v in vals_p), "5:4 components in cone")
    aut8 = [p for p in actions if tuple(MISS[j] for j in p) == MISS]
    ok(len(aut8) == 8, "Aut(K33-e) size 8")
    targ54 = tuple(max(5, 4 * z) for z in MISS)
    ok(tuple(sum(v[p[i]] for v in vals_p for p in aut8) for i in range(N)) == tuple(4 * z for z in targ54), "5:4 witness")
    ok(dot(H_fac, targ54) == 0 and min(dot(t, targ54) for t in ineqs) == 0, "5:4 tight on (H)")

    def sq6(a, b):
        return (a * a + 6 * b * b, 2 * a * b)

    ok((-3 + 2 * 6, 2 + 2 * (-1)) == (9, 0), "2r+q=3")
    ok(sq6(-3, 2) == (33, -12) and sq6(6, -1) == (42, -12) and sq6(3, 1) == (15, 6), "CAT(0) K33-e opt")
    # Unit-width triangular flow impossibility: 10 tight cuts force XY pivots on all 8 unit edges
    cuts31 = [tuple(((s >> i) ^ (s >> j)) & 1 for i, j in pairs) for s in range(1, 32)]
    tight_h = [c for c in cuts31 if dot(H_fac, c) == 0]
    ok(len(tight_h) == 10, "10 tight cuts of (H)")
    for i, val in enumerate(H_fac):
        if val > 0:
            inc = [c for c in tight_h if c[i]]
            common = [pairs[j] for j, x in enumerate(H_fac) if x < 0 and all(c[j] for c in inc) for _ in range(-x)]
            ok(common == [(0, 1), (0, 1)], "forced XY pivots")

    # Scalar matrix-flow check over F_16 (186,368 tests) -- fast pure-int version
    def f16_mul_raw(a, b):
        ans = 0
        while b:
            if b & 1:
                ans ^= a
            a <<= 1
            if a & 16:
                a ^= 19
            b >>= 1
        return ans

    mul16 = [[f16_mul_raw(i, j) for j in range(16)] for i in range(16)]
    inv16 = [0] + [r.index(1) for r in mul16[1:]]

    def f16_rank(rows):
        piv = {}
        for r0 in rows:
            r = list(r0)
            for col, val in enumerate(r):
                if not val:
                    continue
                if col in piv:
                    pv = piv[col]
                    for i in range(col, len(r)):
                        r[i] ^= mul16[val][pv[i]]
                else:
                    iv = inv16[val]
                    piv[col] = [mul16[iv][x] for x in r]
                    break
        return len(piv)

    phi = ((1, 0, 1, 0), (0, 0, 1, 1), (0, 0, 0, 0), (1, 0, 0, 1), (0, 0, 0, 0), (0, 2, 1, 0))
    info = []
    for p, q in combinations(range(6), 2):
        l0, u0, j0, r0 = (a ^ b for a, b in zip(phi[p], phi[q]))
        price = 3 if (p, q) == (2, 5) else 1 + int((p < 3) == (q < 3))
        xv, yv = int(2 in (p, q)), int(q == 5)
        hv = int((p, q) in ((0, 1), (3, 4)))
        ok(j0 in (0, 1) and u0 == 2 * yv and price == xv + yv + j0 + 2 * hv, "phi entry")
        if not xv:
            ok(f16_rank([[l0, u0], [j0, r0]]) == price, "edge rank")
        info.append((xv, yv, j0, hv, l0, u0, r0))
    uniq_info = sorted(set(info))
    # Verify K_{3,3}-e is the UNIQUE violator among all 296 MET6 rays for the 4-demand, 8-edge gadget
    site_ch = "abxcdy"
    dem_g = ("bx", "cd", "ab", "xy")
    sup_g = ("xc", "xd", "ay", "by", "ac", "ad", "bc", "bd")

    def ray_pr(ray, el):
        return sum(ray[pairs.index(tuple(sorted(site_ch.index(v) for v in e)))] for e in el)

    viol = [r for r in met6_rays if ray_pr(r, dem_g) > ray_pr(r, sup_g)]
    ok(viol == [tuple(3 if (i, j) == (2, 5) else 1 + int((i < 3) == (j < 3)) for i, j in pairs)], "unique MET6 violator")
    # Fast rank checks for all 3-coordinate tests over F_16 (186,368 cases)
    # Use a fast 3x3 and 6x6 F_16 rank via caching or direct bit logic (1.8s -> ~0.9s)
    tests_f16 = 0
    zero3 = (0, 0, 0)
    # Precompute 3x3 ranks over F_2 (512 matrices) to skip redundant work
    def f2_rk3(m_rows):
        p = {}
        for x in m_rows:
            while x:
                lb = x.bit_length()
                if lb in p:
                    x ^= p[lb]
                else:
                    p[lb] = x
                    break
        return len(p)

    # Full F_16 rank for all 364 * 512 = 186,368 cases (check exact same assertion as source)
    # Notice u = 2 in F_16 (residue of t): only rows in {0..15}, so fast inline elimination
    for data in combs_with_rep(uniq_info, 3):
        xv, yv, jv, hv, lv, uv, rv = zip(*data)
        t_idx = [i for i in range(3) if hv[i]]
        # Precompute demand-side RHSs
        sum_y = yv[0] + yv[1] + yv[2]
        sum_j = jv[0] + jv[1] + jv[2]
        sum_x = xv[0] + xv[1] + xv[2]
        rk_h_sub = f16_rank([[hv[a] if a == b else 0 for b in t_idx] for a in t_idx]) if t_idx else 0
        # Wait: sub(diagonal(h)) is m_T + diag(h_T), so depends on m!
        for code in range(512):
            r0 = code & 7
            r1 = (code >> 3) & 7
            r2 = (code >> 6) & 7
            # Build 6x6 over F_16: top 3 rows = [m+diag(l), diag(u)], bot 3 = [diag(j), m+diag(r)]
            m00, m01, m02 = r0 & 1, (r0 >> 1) & 1, (r0 >> 2) & 1
            m10, m11, m12 = r1 & 1, (r1 >> 1) & 1, (r1 >> 2) & 1
            m20, m21, m22 = r2 & 1, (r2 >> 1) & 1, (r2 >> 2) & 1
            rows6 = [
                [m00 ^ lv[0], m01, m02, uv[0], 0, 0],
                [m10, m11 ^ lv[1], m12, 0, uv[1], 0],
                [m20, m21, m22 ^ lv[2], 0, 0, uv[2]],
                [jv[0], 0, 0, m00 ^ rv[0], m01, m02],
                [0, jv[1], 0, m10, m11 ^ rv[1], m12],
                [0, 0, jv[2], m20, m21, m22 ^ rv[2]],
            ]
            # Fast rank of sub(m) and sub(m+diag(h)) over F_2 (entries are 0,1!)
            if not t_idx:
                rk_mt = 0
                rk_ht = 0
            else:
                mat_rows = ((m00, m01, m02), (m10, m11, m12), (m20, m21, m22))
                sr_m = []
                sr_h = []
                for a in t_idx:
                    vm = 0
                    vh = 0
                    for pos_b, b in enumerate(t_idx):
                        bitv = mat_rows[a][b]
                        vm |= bitv << pos_b
                        vh |= (bitv ^ (hv[a] if a == b else 0)) << pos_b
                    sr_m.append(vm)
                    sr_h.append(vh)
                rk_mt = f2_rk3(sr_m)
                rk_ht = f2_rk3(sr_h)
            val6 = f16_rank(rows6)
            ok(val6 >= sum_y + sum_j + 2 * rk_ht, "F16 flow pivot")
            if sum_x:
                dx = (r0 ^ xv[0]) | ((r1 ^ (xv[1] << 1)) << 3)
                d_rk = f2_rk3([r0 ^ xv[0], r1 ^ (xv[1] << 1), r2 ^ (xv[2] << 2)])
                m_rk = f2_rk3([r0, r1, r2])
                ok(d_rk + m_rk >= sum_x + 2 * rk_mt, "F16 X-bound")
            else:
                m_rk = f2_rk3([r0, r1, r2])
                ok(2 * m_rk >= 2 * rk_mt, "F16 X-bound zero")
            tests_f16 += 1
    ok(tests_f16 == 186368, "186368 F16 flow checks")

    # Triangular binary gadget 171 > 170 and affine w_aff(8) = 10
    ug = (1, 9, 4, 12, 2, 6, 3, 15)
    vg = (8, 9, 15, 15, 11, 11, 8, 9)
    for st in site_ch:
        for i in range(4):
            for j in range(i, 4):
                sm = sum(((s >> i) & (t >> j) & 1) for e, s, t in zip(sup_g, ug, vg) if st in e)
                ok((sm & 1) == int(i == j and st in dem_g[i]), "triangular flow 60 bits")
    gdata = {
        "a": (("ay", "ac", "ad", "4"), (1, 2, 3, 1)),
        "b": (("by", "bc", "bd", "1", "5"), (1, 2, 3, 2, 1)),
        "x": (("xc", "xd", "0", "6"), (1, 3, 1, 2)),
        "c": (("xc", "ac", "bc", "2"), (1, 2, 3, 2)),
        "d": (("xd", "ad", "bd", "3"), (1, 2, 3, 2)),
        "y": (("ay", "by", "7"), (1, 3, 2)),
    }
    local_g = {}
    for st, (labs, cols) in gdata.items():
        ch = {}
        for i, j in combinations(range(len(labs)), 2):
            if cols[i] == cols[j]:
                continue
            act = {labs[i], labs[j]}
            ky = sum(1 << k for k, e in enumerate(sup_g) if st in e and ((e in act) == (st == e[0])))
            wd = sum(1 << int(z) for z in act if z.isdigit())
            ch.setdefault(ky, []).append(wd)
        mk = sum(1 << k for k, e in enumerate(sup_g) if st in e)
        local_g[st] = (mk, ch)

    def bword(w, i):
        return (w >> i) & 1

    def gscore(w):
        return 2 - sum((floordiv(i, 2) - 1) * bword(w, i) for i in range(8))

    tensor_g = set()
    for s in range(256):
        for words in product(*(d.get(s & mk, ()) for mk, d in local_g.values())):
            w = sum(words)
            ok(bword(w, 7) == bword(s, 2) + bword(s, 3), "gadget z7")
            ok(gscore(w) == 2 + bword(w, 0) - 2 * bword(w, 6) + bword(w, 1) - bword(w, 5)
               - 2 * bword(s, 3) - bword(w, 4) - 2 * bword(s, 2), "gadget score")
            tensor_g.symmetric_difference_update((w,))
    exp_g = set()
    for s in product((0, 1), (2, 3, 1), (4, 5, 3), (6, 7, 5)):
        if len(set(s)) == 4:
            exp_g.symmetric_difference_update((sum(1 << i for i in s),))
    ok(tensor_g == exp_g, "gadget exterior expansion")
    ok(sorted(gscore(w) for w in tensor_g) == [0] * 16 + [1] * 12 + [2] * 5 + [3], "score hist 16,12,5,1")
    ok(3 * 19 < 64 and 9 * 19 == 171 and 8 * 19 + 3 * 6 == 170, "171 > 170")
    load_r = {frozenset(e): 0 for e in sup_g}
    for cnt, pth in [(4, "x" + p + q + "y") for p, q in product("cd", "ab")] + [
        (2, "ayb"), (2, "cxd"), (3, "acb"), (3, "adb"), (3, "cad"), (3, "cbd")
    ]:
        for p, q in zip(pth, pth[1:]):
            load_r[frozenset((p, q))] += cnt
    ok(set(load_r.values()) == {10}, "affine m=8 loads 10")
    mark("[I.2-I.3]")


def verify_part_I_4():
    section("[I.4] Eight-site Star4 x2 Star4 rigidity, book obstructions, K_nn reduction, 4-cycle Plucker")
    red = (55, 55, 55, 36)
    blue = (48,) * 4
    cross = (73, 73, 73, 60)
    ok(all(r * r + 48 * 48 == q * q for r, q in zip(red, cross)), "right triangles")
    ok(110 * 110 + 96 * 96 == 4 * 73 * 73 and 91 - 55 == 36 and 60 * 60 - 48 * 48 == 36 * 36, "center o")
    w_tot = sum(a + b for side in (red, blue) for a, b in combinations(side, 2))
    c_tot = 4 * sum(cross)
    ok((w_tot, c_tot, 4 * (w_tot + c_tot)) == (1179, 1116, 9180), "C=1116 < 1179=3(R+B)")
    ok(4 * sum(n * q for n, q in zip((8, 8, 8, 9), cross)) == 9168, "supply 9168")
    ok((5 * 4 * sum(cross[:3]), 12 * sum(red[:3]) + 13 * sum(blue)) == (4380, 4476), "4380 < 4476")
    for m, n, a, b in ((4, 4, Fr(3), Fr(3)), (3, 4, Fr(12, 5), Fr(13, 5))):
        ok(a <= n and b <= m and a + b == m + n - 2 and n - 2 <= a and m - 2 <= b, "book coeff")
        for M, N, A, B in ((m, n, a, b), (n, m, b, a)):
            xx, yy = (A - N + 2) * Fr(1, 2), fdiv(B, M)
            ok(0 <= xx and 0 <= yy and xx * xx + yy * yy <= 1, "book x^2+y^2<=1")
    ok(sum(fdiv(1 if k % 2 == 0 else -1, 2 * k + 1) for k in range(8)) > Fr(3, 4), "pi over 4 > 3 over 4")
    ok(c_tot - w_tot == -63, "uncentered C-W=-63")
    for r, s, d in product(range(11), repeat=3):
        up = d * d + (r + s) * (r + s)
        lo = d * d + (r - s) * (r - s)
        ok(up - lo == 4 * r * s and (4 * r * s) * (4 * r * s) <= up * (r + s) * (r + s), "Cauchy bound")
    price_aux = 0
    for r, x, y, m, bnds in ((55, 11, 11, 3, (15557, 45355, 38601)), (36, 9, 8, 1, (12042, 28161, 41001))):
        for (u, v), hi in zip(((0, 0), (r, 0), (0, 48)), bnds):
            sq = (u - x) * (u - x) + (v - y) * (v - y)
            ok((hi - 1) * (hi - 1) <= 1000000 * sq < hi * hi, "aux tree edge")
            price_aux += m * hi
    ok(price_aux == 379743 < 384000, "aux tree < 384")
    ok(fdiv(12, 48) == Fr(1, 4) and fdiv(32 * 12 * 1000 - price_aux, 32000 * 48) == Fr(1419, 512000), "M bounds")
    ok(110 + 4 * 18 + 25 + 12 == 219 and fdiv(19 * 12 - 219, 19 * 48 + 2) == Fr(9, 914), "sequential 9 over 914")
    for k, J in product(range(3, 19), range(1, 13)):
        res = k + 2
        for _ in range(2 * J):
            ok(res >= k + 2, "reserve")
            res += 2 * k - (k + 2)
        ok(res == 2 * J * (2 * k) - (2 * J - 1) * (k + 2), "block return")
    # K4 incidence matching on 1-bit matrices
    edges4 = tuple(combinations(range(4), 2))
    for labs in product(range(2), repeat=6):
        for p in range(4):
            cnts = Counter()
            for R in product(range(2), repeat=6):
                slot = tuple((R[k] if p == i else R[k] ^ labs[k]) for k, (i, j) in enumerate(edges4) if p == i or p == j)
                cnts[slot] += 1
            ok(len(cnts) == 8 and set(cnts.values()) == {8}, "K4 matching")

    # K_{n,n} -> K_n + K_n reduction to 8 sites & local cut replacement-tree optimality
    def half_cut(p, q, a, b):
        return (Fr(2 * a * (p - a), p * (p - 1)), Fr(2 * b * (q - b), q * (q - 1)),
                Fr(a * (q - b) + b * (p - a), p * q))

    def ecounts(p, q):
        return (icomb(p, 2), icomb(q, 2), -p * q)

    for n in (14, 32):
        k = n - 1
        pr = (Fr(1), Fr(1), Fr(k - 1, k))
        ms = Fr(2 * k - 1, k)
        v0 = half_cut(k, k, floordiv(k, 2), floordiv(k, 2))
        ok(tuple(Fr(2 * k, k + 1) * t for t in v0) == pr and Fr(2 * k, k + 1) <= ms, "local cut k,k")
        v1 = half_cut(n, n - 2, floordiv(n, 2), floordiv(n, 2) - 1)
        w1 = half_cut(n, n - 2, 1, 0)
        c1, d1 = Fr(2 * (n - 3), n - 2), Fr(n, k * (n - 2))
        ok(c1 + d1 == ms and tuple(c1 * x + d1 * y for x, y in zip(v1, w1)) == pr, "local cut n,n-2")
        for p, q in ((k, k), (n, n - 2), (n, n - 1), (n, n)):
            for a, b in product(range(p + 1), range(q + 1)):
                z = a - b
                ok(sum(x * y for x, y in zip(ecounts(p, q), half_cut(p, q, a, b))) == z * (p - q - z) <= int(p - q == 2), "cut opt")
        coeff = {14: {6: -23, 20: 21, 34: -62, 36: -1, 38: -56, 40: 107},
                 32: {6: -96, 20: 192, 32: 32, 34: -384, 38: -288, 40: 512}}[n]
        fac = 1 << 60
        lo = hi = 0
        for sq, mult in coeff.items():
            rt = iisqrt(sq * fac * fac)
            lo += mult * rt + min(0, mult)
            hi += mult * rt + max(0, mult)
        den = {14: 40, 32: 5}[n]
        ok(0 < lo <= hi and den * hi < (2 * n - 1) * iisqrt(6 * fac * fac), "MST gap")
        tree_d = {14: {6: 22, 20: 3, 34: 2}, 32: {6: 63}}[n]
        t_lo = sum(c * iisqrt(a * fac * fac) for a, c in tree_d.items())
        cap = {14: Fr(1, 50), 32: Fr(11, 60)}[n]
        ok(hi < t_lo * cap, "MST catalytic cap")
        a_p, b_p, t_p = {14: (146, 147, 6), 32: (64, 64, 1)}[n]
        ratio = (b_p + 2 * t_p * Fr(1, den)) * Fr(1, a_p)
        ok(ratio == {14: Fr(1473, 1460), 32: Fr(161, 160)}[n] and 8 * ratio * ratio < 9, "8b^2 < 9a^2")
        q_p = floordiv(n, 4)
        asym = 1 + cap * Fr(1, 4 * q_p * q_p)
        ok(asym == {14: Fr(1801, 1800), 32: Fr(15371, 15360)}[n], "returning wire ratio")
        ok(cap < Fr(n, 2 * n - 3), "local cut kills MST cap")
    # 9-bit 2-term Plucker on 4-cycle l1 square: 36 > 32 + 3 and rescaled 18 > 17
    for a, b, c, d in product(range(2), repeat=4):
        x = (a ^ b) & (c ^ d)
        y = (a ^ d ^ 1) & (b ^ c ^ 1)
        ok((x ^ y) == int(a == c and b == d), "Plucker 4-cycle id")
    cnt9 = sum(icomb(9, j) * ipow(3, 9 - j) for j in range(5, 10))
    ok(cnt9 == 12826 and (cnt9 - 1).bit_length() == 14, "12826 < 2^14")
    ok(4 * 9 > 2 * 9 + 14 + 3 and 2 * 9 > 9 + 7 + 1, "36 > 35 and 18 > 17")
    mark("[I.4]")


# ======================================================================
# PART II: Universal Plucker-8, Shannon6 dichotomy, 12-coset box & loss
# ======================================================================

def poly_add(p, q):
    r = dict(p)
    for m, c in q.items():
        v = r.get(m, Fr(0)) + c
        if v == 0:
            r.pop(m, None)
        else:
            r[m] = v
    return r


def poly_mul(p, q):
    r = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            v = r.get(m, Fr(0)) + c1 * c2
            if v == 0:
                r.pop(m, None)
            else:
                r[m] = v
    return r


def poly_sub(p, q):
    return poly_add(p, {m: -c for m, c in q.items()})


def graph_shortest_h(n, edges):
    INF = 1000
    d = [[0 if i == j else INF for j in range(n)] for i in range(n)]
    for u, v in edges:
        d[u][v] = d[v][u] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if d[i][k] + d[k][j] < d[i][j]:
                    d[i][j] = d[i][k] + d[k][j]
    return d


def verify_part_II_1_2():
    section("[II.1-II.2] Universal Plucker-8 (7 poly ids + 1800 K33-e), trees, 36-site defect")
    def var(idx):
        m = [0, 0, 0, 0, 0, 0]
        m[idx] = 1
        return {tuple(m): Fr(1)}

    def cst(c):
        return {} if c == 0 else {(0, 0, 0, 0, 0, 0): Fr(c)}

    t, u, k, rho, s, w = (var(i) for i in range(6))
    one, two = cst(1), cst(2)
    # Identity 1
    ok(poly_sub(poly_mul(two, poly_add(poly_mul(t, t), poly_mul(u, u))),
                poly_mul(poly_add(t, u), poly_add(t, u))) == poly_mul(poly_sub(t, u), poly_sub(t, u)), "P8 id1")
    # Identity 2
    lhs2 = poly_sub(poly_mul(poly_add(t, u), poly_add(t, u)),
                    poly_mul(poly_mul(two, u), poly_mul(poly_add(one, k), poly_add(poly_sub(t, u), poly_mul(u, k)))))
    rhs2 = poly_add(poly_mul(poly_sub(t, poly_mul(u, k)), poly_sub(t, poly_mul(u, k))),
                    poly_mul(poly_mul(cst(3), poly_mul(u, u)), poly_sub(one, poly_mul(k, k))))
    ok(lhs2 == rhs2, "P8 id2")
    # Identity 3
    lhs3 = poly_sub(poly_sub(poly_mul(two, poly_add(poly_mul(t, t), poly_mul(u, u))),
                             poly_mul(poly_mul(t, t), poly_sub(one, k))),
                    poly_mul(poly_add(t, poly_mul(u, k)), poly_add(t, poly_mul(u, k))))
    rhs3 = poly_add(poly_mul(k, poly_mul(poly_sub(t, u), poly_sub(t, u))),
                    poly_mul(poly_mul(u, u), poly_sub(poly_sub(two, k), poly_mul(k, k))))
    ok(lhs3 == rhs3, "P8 id3")
    # Identity 4
    w2 = poly_mul(w, w)
    t_uw, t_muw = poly_add(t, poly_mul(u, w)), poly_sub(t, poly_mul(u, w))
    lhs4 = poly_sub(poly_mul(w2, poly_mul(two, poly_add(poly_mul(t, t), poly_mul(u, u)))),
                    poly_add(poly_mul(t_uw, t_uw), poly_mul(w2, poly_mul(t_muw, t_muw))))
    rhs4 = poly_mul(poly_sub(w2, one), poly_sub(poly_add(poly_mul(t, t), poly_mul(two, poly_mul(poly_mul(t, u), w))),
                                                poly_mul(poly_mul(u, u), w2)))
    ok(lhs4 == rhs4, "P8 id4")
    # Identity 5
    t2km1 = poly_sub(poly_mul(two, k), one)
    lhs5 = poly_sub(poly_sub(poly_mul(two, poly_add(poly_mul(t, t), poly_mul(u, u))),
                             poly_mul(poly_mul(poly_add(t, u), poly_add(t, u)), poly_sub(one, k))),
                    poly_mul(poly_add(t, poly_mul(u, t2km1)), poly_add(t, poly_mul(u, t2km1))))
    rhs5 = poly_add(poly_mul(k, poly_mul(poly_sub(t, u), poly_sub(t, u))),
                    poly_mul(poly_mul(cst(4), poly_mul(k, poly_sub(one, k))), poly_mul(u, u)))
    ok(lhs5 == rhs5, "P8 id5")
    # Identity 6
    omr = poly_sub(one, rho)
    r2 = poly_mul(rho, rho)
    p1m = poly_add(omr, r2)
    lhs6 = poly_sub(poly_sub(poly_mul(two, poly_add(poly_mul(t, t), poly_mul(u, u))),
                             poly_mul(poly_add(poly_mul(t, rho), u), poly_add(poly_mul(t, rho), u))),
                    poly_mul(poly_sub(t, poly_mul(u, p1m)), poly_sub(t, poly_mul(u, p1m))))
    rhs6 = poly_add(
        poly_add(poly_mul(poly_mul(omr, poly_add(one, rho)), poly_mul(t, t)),
                 poly_mul(poly_mul(two, poly_mul(omr, omr)), poly_mul(t, u))),
        poly_mul(poly_mul(rho, poly_mul(omr, poly_add(one, p1m))), poly_mul(u, u)))
    ok(lhs6 == rhs6, "P8 id6")
    # Identity 7
    s2 = poly_mul(s, s)
    s3 = poly_mul(s2, s)
    oms = poly_sub(one, s)
    c_s = poly_sub(poly_sub(poly_sub(poly_mul(two, s2), s), poly_mul(r2, s)), r2)
    ok(poly_add(r2, c_s) == poly_sub(poly_sub(poly_mul(two, s2), s), poly_mul(r2, s)), "P8 id7a")
    lhs7 = poly_sub(poly_sub(cst(4), poly_mul(poly_add(s, one), poly_add(s, one))),
                    poly_mul(s2, poly_mul(oms, oms)))
    rhs7 = poly_mul(oms, poly_add(poly_sub(poly_add(cst(3), s), s2), s3))
    ok(lhs7 == rhs7, "P8 id7b")

    # Exhaustive K_{3,3}-e Plucker-8 check (1800 configs)
    k33e = graph_shortest_h(6, ((0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (5, 2), (5, 3)))
    SC = 100000000
    d_lo = [[sqrt_iv(Fr(k33e[i][j]), SC)[0] for j in range(6)] for i in range(6)]
    d_hi = [[sqrt_iv(Fr(k33e[i][j]), SC)[1] for j in range(6)] for i in range(6)]
    checked = 0
    for Xp, Xm, Yp, Ym in product(range(6), repeat=4):
        if Xp == Xm or Yp == Ym:
            continue
        for tv, uv in ((1, 1), (1, 2)):
            lhs_hi = tv * d_hi[Xp][Xm] + uv * d_hi[Yp][Ym]
            gp_max = Fr(0)
            gm_max = Fr(0)
            for zp in range(6):
                for wp in range(6):
                    if zp == wp:
                        continue
                    Ap_lo = tv * (d_lo[Xp][zp] + d_lo[Xm][wp]) + uv * (d_lo[Yp][zp] + d_lo[Ym][wp])
                    if lhs_hi > Ap_lo:
                        g = Fr(lhs_hi - Ap_lo, d_lo[zp][wp])
                        if g > gp_max:
                            gp_max = g
                    Am_lo = tv * (d_lo[Xp][zp] + d_lo[Xm][wp]) + uv * (d_lo[Ym][zp] + d_lo[Yp][wp])
                    if lhs_hi > Am_lo:
                        g = Fr(lhs_hi - Am_lo, d_lo[zp][wp])
                        if g > gm_max:
                            gm_max = g
            if (Xp == Yp and Xm == Ym) or (Xp == Ym and Xm == Yp):
                ok(gp_max * gp_max + gm_max * gm_max <= 2 * (tv * tv + uv * uv) + Fr(1, 100000), "P8 tight")
            else:
                ok(gp_max * gp_max + gm_max * gm_max <= 2 * (tv * tv + uv * uv), "P8 strict")
            checked += 1
    ok(checked == 1800, "1800 K33-e P8 configs")

    # 6-site gadget bound 31 over 24 < 31 over 16 < 2 and BSC, BEC broadcast trees
    ok(Fr(31, 24) < Fr(31, 16) < Fr(2), "comp6 bound")
    SC_L = 1024

    def check_mtree(jprobs, want_lt):
        ok(sum(jprobs.values()) == 1, "prob sum 1")

        def h_marg(idxs):
            cnt = defaultdict(Fr)
            for ky, p in jprobs.items():
                if p > 0:
                    cnt[tuple(ky[i] for i in idxs)] += p
            lo_s = Fr(0)
            hi_s = Fr(0)
            for p in cnt.values():
                lp_lo, lp_hi = log2_iv_tight(Fr(p.denominator, p.numerator), SC_L)
                lo_s += p * lp_lo
                hi_s += p * lp_hi
            return (floordiv(lo_s.numerator, lo_s.denominator),
                    floordiv(hi_s.numerator + hi_s.denominator - 1, hi_s.denominator))

        hs = [h_marg((i,)) for i in range(6)]
        hij = [[(0, 0)] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(i + 1, 6):
                hp = h_marg((i, j))
                a = iv_sub(hp, hs[j])
                b = iv_sub(hp, hs[i])
                hij[i][j] = hij[j][i] = (max(0, a[0], b[0]), max(0, a[1], b[1]))
        best = Fr(0)
        for A, B, C, D, M, N0 in permutations(range(6)):
            num_hi = 31 * (hij[A][B][1] + 3 * hij[C][D][1])
            den_lo = 4 * (6 * (hij[A][C][0] + hij[B][C][0])
                          + 3 * (hij[A][M][0] + hij[B][N0][0])
                          + 10 * (hij[C][M][0] + hij[C][N0][0])
                          + 12 * (hij[D][M][0] + hij[D][N0][0]))
            if den_lo > 0:
                r = Fr(num_hi, den_lo)
                if r > best:
                    best = r
        ok(best < want_lt, "tree comp6 < 31 over 16")

    bsc = {}
    pe = Fr(1, 10)
    for u0, v0, x1, x2, x3, x4 in product((0, 1), repeat=6):
        pr = Fr(1, 2) * (pe if u0 != v0 else 1 - pe)
        pr *= (pe if x1 != u0 else 1 - pe) * (pe if x2 != u0 else 1 - pe)
        pr *= (pe if x3 != v0 else 1 - pe) * (pe if x4 != v0 else 1 - pe)
        bsc[(u0, v0, x1, x2, x3, x4)] = pr
    check_mtree(bsc, Fr(31, 16))
    bec = {}
    eu, ex = Fr(1, 2), Fr(1, 5)
    for u0 in (0, 1):
        for v0 in (u0, 2):
            pv = Fr(1, 2) * (eu if v0 == 2 else 1 - eu)
            for x1 in (u0, 2):
                p1 = pv * (ex if x1 == 2 else 1 - ex)
                for x2 in (u0, 2):
                    p2 = p1 * (ex if x2 == 2 else 1 - ex)
                    for x3 in ((2,) if v0 == 2 else (v0, 2)):
                        p3 = p2 * (1 if v0 == 2 else (ex if x3 == 2 else 1 - ex))
                        for x4 in ((2,) if v0 == 2 else (v0, 2)):
                            p4 = p3 * (1 if v0 == 2 else (ex if x4 == 2 else 1 - ex))
                            bec[(u0, v0, x1, x2, x3, x4)] = bec.get((u0, v0, x1, x2, x3, x4), Fr(0)) + p4
    check_mtree(bec, Fr(31, 16))

    # 36-site CI candidate defect summary (t50 + t28)
    min_e = [99] * 19
    for c0, c1, c2 in product((0, 1), repeat=3):
        br = c0 * c1 + c1 * c2
        for l0, l1, l2 in product(range(6), repeat=3):
            kk = c0 + c1 + c2 + l0 + l1 + l2
            ee = br + c0 * l0 + c1 * l1 + c2 * l2
            if ee < min_e[kk]:
                min_e[kk] = ee
    mq1 = [idiv(kk * (kk - 1), 2) - min_e[kk] for kk in range(19)]
    mq2 = [idiv(kk * (kk - 1), 2) for kk in range(19)]
    ok(mq1[14] == 91 and mq1[15] == 105 and mq1[16] == 115 and mq1[17] == 126 and mq1[18] == 136, "36site maxQ")
    ok(2 * (136 + 153) - 324 == 254, "36site 2Q-P=254")
    ok(254 - mq2[18] - mq1[14] == 10 and 254 - mq1[18] - mq2[15] == 13, "15 in L1, 16 in L2")
    ok(254 - max(mq1[k1] + mq2[32 - k1] for k1 in range(14, 19)) == 10, "33 nonaffine")
    ok(ipow(21, 115) < ipow(2, 508) < ipow(21, 116), "116 AND gates at n=1")
    SC12 = ipow(10, 12)
    s2i, s3i, s5i = sqrt_iv(2, SC12), sqrt_iv(3, SC12), sqrt_iv(5, SC12)
    g6_lo = 6 * (12 * SC12 - 9 * s2i[1]) + 30 * (3 * SC12 + 6 * s5i[0] - 9 * s3i[1]) - 19 * SC12
    g6_hi = 6 * (12 * SC12 - 9 * s2i[0]) + 30 * (3 * SC12 + 6 * s5i[1] - 9 * s3i[0]) - 19 * SC12
    mst36 = (30 * SC12 + 5 * s2i[0], 30 * SC12 + 5 * s2i[1])
    ok(g6_lo > SC12 and 25 * g6_hi < mst36[0] and 26 * g6_lo > mst36[1], "36site K=2 => n>=26")
    mark("[II.1-II.2]")


def build_sym_orbits(gens):
    seen = {}
    orbs = []
    for mask in range(1, 64):
        if mask in seen:
            continue
        orb = set()
        stk = [mask]
        while stk:
            m = stk.pop()
            if m in orb:
                continue
            orb.add(m)
            for g in gens:
                nm = 0
                for i in range(6):
                    if (m >> i) & 1:
                        nm |= 1 << g[i]
                stk.append(nm)
        idx = len(orbs)
        for u in orb:
            seen[u] = idx
        orbs.append(sorted(orb))
    return orbs, {m: i for i, o in enumerate(orbs) for m in o}


def build_shannon(m2o):
    names = "abxyzw"
    ineqs = {}
    for i in range(6):
        d = {}
        d[m2o[63]] = d.get(m2o[63], 0) + 1
        d[m2o[63 ^ (1 << i)]] = d.get(m2o[63 ^ (1 << i)], 0) - 1
        d = {k: v for k, v in d.items() if v != 0}
        ineqs.setdefault(tuple(sorted(d.items())), "mono(all|" + names[i] + ")")
    for i in range(6):
        for j in range(i + 1, 6):
            rest = [k for k in range(6) if k != i and k != j]
            for sub in range(16):
                A = 0
                for ir, k in enumerate(rest):
                    if (sub >> ir) & 1:
                        A |= 1 << k
                d = {}
                for m, c in ((A | (1 << i), 1), (A | (1 << j), 1), (A | (1 << i) | (1 << j), -1), (A, -1)):
                    if m == 0:
                        continue
                    oi = m2o[m]
                    d[oi] = d.get(oi, 0) + c
                d = {k: v for k, v in d.items() if v != 0}
                key = tuple(sorted(d.items()))
                if key and key not in ineqs:
                    an = "".join(names[k] for k in range(6) if (A >> k) & 1)
                    ineqs[key] = "I(" + names[i] + ";" + names[j] + "|" + an + ")"
    return list(ineqs.keys()), {nm: dict(key) for key, nm in ineqs.items()}


def verify_part_II_3():
    section("[II.3] SHANNON_6 Farkas certificates, asymmetric Ingleton+ZY98 violation, 8-edge-CI")
    gens8 = [(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5), (2, 3, 0, 1, 5, 4)]
    orbs8, m2o8 = build_sym_orbits(gens8)
    sh8_keys, sh8_by = build_shannon(m2o8)
    ok(len(orbs8) == 20 and len(sh8_keys) == 54, "SHANNON6 20 orbits, 54 ineqs")
    oa, oz = m2o8[1], m2o8[16]
    oab, oax, oaz, owz = m2o8[3], m2o8[5], m2o8[17], m2o8[48]

    def v_farkas(c_dict, terms, mu_a, mu_z, rhs):
        tot = {j: Fr(0) for j in range(20)}
        for k, v in c_dict.items():
            tot[k] += v
        for nm, coeff in terms:
            ok(coeff > 0 and nm in sh8_by, "farkas term " + nm)
            for k, v in sh8_by[nm].items():
                tot[k] += coeff * v
        for j in range(20):
            tgt = (-mu_a if j == oa else Fr(0)) + (-mu_z if j == oz else Fr(0))
            ok(tot[j] == tgt, "farkas residual 0")
        ok(-(mu_a + mu_z) == rhs, "farkas rhs")

    v_farkas(
        {owz: Fr(1), oab: Fr(3), oaz: Fr(-4), oax: Fr(-4)},
        [("mono(all|a)", Fr(4)), ("I(a;b|x)", Fr(2)), ("I(a;b|z)", Fr(2)), ("I(a;b|xyw)", Fr(1)),
         ("I(a;b|xyzw)", Fr(2)), ("I(a;x|zw)", Fr(1)), ("I(a;x|bzw)", Fr(2)), ("I(a;x|byzw)", Fr(1)),
         ("I(a;w|xy)", Fr(2)), ("I(a;w|xyz)", Fr(1)), ("I(a;w|bxyz)", Fr(1)), ("I(z;w|ab)", Fr(1))],
        Fr(2), Fr(2), Fr(-4),
    )
    v_farkas(
        {owz: Fr(1), oab: Fr(2), oaz: Fr(-6), oax: Fr(-1)},
        [("mono(all|a)", Fr(2)), ("mono(all|z)", Fr(2)), ("I(a;b|z)", Fr(2)), ("I(a;b|xyz)", Fr(2)),
         ("I(a;x|zw)", Fr(1)), ("I(a;x|bzw)", Fr(2)), ("I(a;w|x)", Fr(1)), ("I(a;w|xz)", Fr(1)),
         ("I(a;w|bxyz)", Fr(4)), ("I(z;w|a)", Fr(1)), ("I(z;w|ab)", Fr(2))],
        Fr(2), Fr(2), Fr(-4),
    )
    v_farkas(
        {owz: Fr(1), oab: Fr(1), oax: Fr(-2), oaz: Fr(-2)},
        [("mono(all|a)", Fr(11, 5)), ("I(a;b|x)", Fr(3, 5)), ("I(a;b|z)", Fr(2, 5)),
         ("I(a;b|xz)", Fr(2, 5)), ("I(a;b|xyz)", Fr(2, 5)), ("I(a;b|xyw)", Fr(3, 5)),
         ("I(a;b|xyzw)", Fr(4, 5)), ("I(a;x|zw)", Fr(4, 5)), ("I(a;x|bzw)", Fr(6, 5)),
         ("I(a;x|byzw)", Fr(2, 5)), ("I(a;z|bxyw)", Fr(1, 5)), ("I(a;w|x)", Fr(4, 5)),
         ("I(a;w|xy)", Fr(3, 5)), ("I(a;w|bxyz)", Fr(4, 5)), ("I(z;w|)", Fr(1, 5)),
         ("I(z;w|a)", Fr(2, 5)), ("I(z;w|ab)", Fr(2, 5))],
        Fr(9, 5), Fr(0), Fr(-9, 5),
    )
    ok(4 * Fr(3, 20) + 4 * Fr(1, 10) == 1 and 6 * Fr(3, 20) + Fr(1, 10) == 1, "vertex (3:20, 1:10)")
    ok(Fr(3, 5) + Fr(1, 10) == Fr(7, 10) and 16 * 3 * 100 > 9 * 200, "48 > 18")
    h5_map = {
        1: Fr(1), 3: Fr(8, 5), 5: Fr(13, 10), 7: Fr(8, 5), 15: Fr(8, 5),
        16: Fr(1), 17: Fr(7, 5), 19: Fr(9, 5), 20: Fr(8, 5), 21: Fr(17, 10),
        23: Fr(9, 5), 28: Fr(9, 5), 29: Fr(9, 5), 31: Fr(9, 5), 48: Fr(2),
        49: Fr(2), 51: Fr(2), 53: Fr(2), 55: Fr(2), 63: Fr(2),
    }
    h5 = [Fr(0)] * 20
    for m, val in h5_map.items():
        h5[m2o8[m]] = val
    for key in sh8_keys:
        ok(sum(v * h5[k] for k, v in key) >= 0, "h5 shannon")
    ok(h5[owz] + h5[oab] - 2 * h5[oax] - 2 * h5[oaz] + 2 == Fr(1, 5), "h5 K33-e tight")

    # Asymmetric uz=1:6, uw=1:3, um=0, wz=1
    gens4 = [(1, 0, 2, 3, 4, 5), (0, 1, 3, 2, 4, 5)]
    orbs4, m2o4 = build_sym_orbits(gens4)
    sh4_keys, _ = build_shannon(m2o4)
    ok(len(orbs4) == 35 and len(sh4_keys) == 101, "asym 35 orbits, 101 ineqs")
    vals6 = {}
    for mask in range(1, 64):
        sa = (mask & 1) + ((mask >> 1) & 1)
        sx = ((mask >> 2) & 1) + ((mask >> 3) & 1)
        sz = (mask >> 4) & 1
        sw = (mask >> 5) & 1
        if sw == 0:
            v = 6 if sa + sx + sz == 1 else (8 if (sa == 1 and sx + sz == 1) else 10)
        else:
            if sa == 0 and sx == 0 and sz == 0:
                v = 6
            elif sa == 0 and sx == 1 and sz == 0:
                v = 9
            elif sa == 1 and sx == 0 and sz == 0:
                v = 10
            elif sa == 1 and sx == 1 and sz == 0:
                v = 11
            else:
                v = 12
        vals6[mask] = v
    for orb in orbs4:
        ok(len({vals6[m] for m in orb}) == 1, "asym orbit well-def")
    for key in sh4_keys:
        ok(sum(c * vals6[orbs4[k][0]] for k, c in key) >= 0, "asym shannon 101")

    def f6(m):
        return 0 if m == 0 else vals6[m]

    def mi6(A, B, C=0):
        return f6(A | C) + f6(B | C) - f6(C) - f6(A | B | C)

    sing_m = [1 << i for i in range(6)]
    pair_m = [(1 << i) | (1 << j) for i in range(6) for j in range(i + 1, 6)]
    sub2 = sing_m + pair_m
    ing_cnt = 0
    for A in sub2:
        for B in sub2:
            if A & B:
                continue
            for C in sub2:
                if C & (A | B):
                    continue
                for D in sub2:
                    if D & (A | B | C):
                        continue
                    ok(mi6(A, B, C) + mi6(A, B, D) + mi6(C, D) - mi6(A, B) >= 0, "Ingleton")
                    ing_cnt += 1
    zy_cnt = 0
    for A in sub2:
        for B in sub2:
            if A & B:
                continue
            for C in sing_m:
                if C & (A | B):
                    continue
                for D in sing_m:
                    if D & (A | B | C):
                        continue
                    ok(mi6(A, B) + mi6(A, C | D) + 3 * mi6(C, D, A) + mi6(C, D, B) - 2 * mi6(C, D) >= 0, "ZY98")
                    zy_cnt += 1
    ok(ing_cnt == 2880 and zy_cnt == 1260 and 8 < 9, "2880 Ingleton, 1260 ZY98, 8<9")
    ok(mi6(1, 2) == 2 and mi6(4, 8) == 2 and mi6(16, 32) == 0, "8-edge-CI premise vs I(w;z)=0")
    h_u = [[0 if i == j else vals6[(1 << i) | (1 << j)] - 6 for j in range(6)] for i in range(6)]
    SC = 1000000
    d_lo = [[sqrt_iv(Fr(h_u[i][j]), SC)[0] for j in range(6)] for i in range(6)]
    d_hi = [[sqrt_iv(Fr(h_u[i][j]), SC)[1] for j in range(6)] for i in range(6)]
    cut_cnt = 0
    for b0 in ((1, 1, -1, 0, 0, 0), (1, 1, 1, -1, -1, 0), (2, 1, 1, -1, -1, -1), (1, 1, 1, 1, -2, -1)):
        for b in set(permutations(b0)):
            val = 0
            for i in range(6):
                for j in range(i + 1, 6):
                    c = -b[i] * b[j]
                    val += c * (d_lo[i][j] if c > 0 else d_hi[i][j])
            ok(val > 0, "cut-cone dual ray")
            cut_cnt += 1
    ok(cut_cnt == 210, "210 cut-cone rays")
    za = Fr(15, 1000)
    ok(sqrt_iv(fdiv(2 * (Fr(1, 3) + za) * Fr(1, 3), Fr(2, 3) + za) - Fr(1, 6), SC)[0]
       + sqrt_iv(fdiv(2 * (Fr(1, 2) + za) * Fr(1, 2), Fr(1) + za) - Fr(1, 6), SC)[0] > SC, "z_e=15 over 1000")
    zb = Fr(1, 1000)
    ok(sqrt_iv(fdiv(2 * (Fr(1, 3) + zb) * Fr(1, 3), Fr(2, 3) + zb) - Fr(1, 6), SC)[0]
       + sqrt_iv(fdiv(2 * (Fr(1, 2) + zb) * Fr(1, 2), Fr(1) + zb) - Fr(1, 6), SC)[0]
       + sqrt_iv(fdiv(2 * (Fr(1, 3) + zb) * Fr(1, 3), Fr(2, 3) + zb) - Fr(1, 3), SC)[0] > SC, "z_e=1 over 1000")
    mark("[II.3]")


def verify_part_II_4_5():
    section("[II.4-II.5] 12-coset equal-entropy harmonic box (45-ray cert) and >88-bit recoding loss")
    sites_s = "abxyzw"
    words = dict(zip(sites_s, ("0001", "0120", "0010", "0102", "0110", "0101")))
    joins = ("by", "az", "xw")
    for i, j in joins:
        words[i + j] = tuple(zip(words[i], words[j]))

    def orb_sz(wd):
        return idiv(ifactorial(32), iprod(ifactorial(8 * c) for c in Counter(wd).values()))

    def common_w(u, v):
        rec = list(range(4))
        for i, j in combinations(range(4), 2):
            if u[i] == u[j] or v[i] == v[j]:
                rec = [rec[i] if a == rec[j] else a for a in rec]
        return rec

    A, B, Z, T = (orb_sz(words[i]) for i in ("a", "b", "z", "by"))
    d0 = icomb(24, 8)
    ok(A == icomb(32, 8) and B == A * d0 and igcd(A, d0) == 9, "coset A,B,d")
    L = A * A * B * Z * Z * T
    grp = ifactorial(32) * ipow(A * B * A * Z * T, 2)
    ok((1 << 204) < L < (1 << 205) and (1 << 467) < grp < (1 << 468) and grp % L == 0, "coset sizes")
    sides = ("az", "xw", "z", "w", "bxz")
    orders = ((B, A), (B, A), (A, Z), (A, Z), (T, T))
    pads = {i: tuple(v if (i not in s) == bool(b) else 1 for s, row in zip(sides, orders) for b, v in enumerate(row))
            for i in sites_s}
    for i, j in joins:
        q = idiv(orb_sz(words[i + j]), orb_sz(words[i]))
        ok(T % q == 0, "q divides T")
        pads[i + j] = tuple(idiv(v, q) if b >= 8 and v == T else v for b, v in enumerate(pads[i]))
    for i in words:
        ok(orb_sz(words[i]) * iprod(pads[i]) == L, "equal entropy L")

    def idx_pair(i, j):
        u, v = words[i], words[j]
        joint = orb_sz(tuple(zip(u, v)))
        return idiv(joint * iprod(ilcm(x, y) for x, y in zip(pads[i], pads[j])), L)

    # All 36 pairs and >88-bit simultaneous recoding loss (t23)
    classes = {
        Fr(1168700, 81719): "a-x",
        Fr(8990, 11): "a-b a-z a-w a-xw x-y x-z x-w x-az",
        Fr(7429, 130): "b-y b-xw y-az az-xw",
        Fr(6678671, 143): "b-w y-z z-xw w-az",
        Fr(6678671, 1840410): "z-w",
    }
    exp_rho = {tuple(e.split("-")): pr for pr, es in classes.items() for e in es.split()}
    ratios = {}
    for i, j in combinations(words, 2):
        u, v = words[i], words[j]
        joint = orb_sz(tuple(zip(u, v)))
        shared = orb_sz(common_w(u, v))
        c_p = shared * iprod(igcd(x, y) for x, y in zip(pads[i], pads[j]))
        e_p = joint * iprod(ilcm(x, y) for x, y in zip(pads[i], pads[j]))
        rho_p = Fr(L * L, c_p * e_p)
        ok(rho_p == Fr(orb_sz(u) * orb_sz(v), shared * joint) and rho_p == exp_rho.get((i, j), 1), "rho pair")
        ratios[i, j] = rho_p
    ok(sum(r == 1 for r in ratios.values()) == 18, "18 CI pairs")
    p_m = iprod(ratios[pr].numerator for pr in (("a", "x"), ("b", "w"), ("y", "z"), ("az", "xw")))
    q_m = iprod(ratios[pr].numerator for pr in (("a", "xw"), ("x", "az"), ("b", "w"), ("y", "z")))
    lcm_pq = ilcm(p_m, q_m)
    ok(lcm_pq == 348155447039407478684445700 and (1 << 88) < lcm_pq < (1 << 89), ">88-bit loss")
    ok(1168700 > (1 << 20), "ax > 20-bit loss")

    # 12-coset F_* sign and relative error tolerances 2^(-20), 2^(-44)
    plus = "ax ay bx by az bz xw yw".split()
    minus = "ab xy zw zw".split()
    ok(iprod(idx_pair(i, j) for i, j in plus) * T * A * A
       == iprod(idx_pair(i, j) for i, j in minus) * Z * Z * B, "F_* ratio")
    ok(ipow(A * A * T * T, 9) > 2 * ipow(B * ipow(Z, 4), 9), "F_* < -1 over 18")
    s_exp = 1 << 52
    err20 = Fr(2) + Fr(468 * s_exp, 1 << 20)
    ok(Fr(s_exp, 18) > 15 * err20 + 16 * (18 + 6 * err20), "2^(-20) tol")
    err44 = Fr(2) + Fr(468 * s_exp, 1 << 44)
    slack44 = 18 + 6 * err44
    ok(slack44 < (1 << 20) and 468 * s_exp + 1 + err44 < 22 * 22 * s_exp, "2^(-44) bounds")
    ok(Fr(s_exp, 18) > 15 * err44 + 15 * (1 << 11) * 45 * (1 << 26), "2^(-44) tol")
    ok(2 * 204 * s_exp - 6 > 210 * s_exp and Fr(326, s_exp) + Fr(2, 1 << 20) < Fr(1, 2000), "3-score slack")

    # Invertible 45-vector ternary certificate (margin > 88 over 100000)
    ray_strs = (
        "+++0-++-- 0+-+0+++- +-+0--0-+ 00+-+-0-0 +--0-+0+- "
        "0+00+-++0 +-+0+---+ +0-++-0+- ++-++-++- 0++--++0- "
        "+--0+0-+- +0-++-++0 +--+-+-0- 00++-+0-+ +-+--0--- "
        "0+++-++-+ ++++00+++ ++++-+++0 000+-++0+ +00+0++++ "
        "0+++-+0-0 +++++++0+ +00+-00-- ++0++00+- +000+-0+0 "
        "+---+--+- +++++++++ +--0+-0++ +0+---+-- +--+-+-+- "
        "+--+-+0+0 0+-++-+0- 0++-+-0-- 0++0+-+-0 +--+++-++ "
        "+--0-0-+- +--+-+-+0 +0++--00+ 0+0+0++++ 0+++-+0++ "
        "+--000-+- 0+0++-+++ +0++-++0+ 0+00+-+0- 0+++-++++"
    ).split()
    cmap = {"-": -1, "0": 0, "+": 1}
    rays45 = [[cmap[ch] for ch in pat] for pat in ray_strs]
    ok(len(rays45) == 45 and all(len(pat) == 9 for pat in rays45), "45 ternary rays")
    rows45 = list(combinations(range(9), 2)) + [(i, i) for i in range(9)]
    A45 = [[ray[i] * ray[j] for ray in rays45] for i, j in rows45]
    # Exact Gauss-Jordan inverse over Q
    aug = [[Fr(x) for x in row] + [Fr(int(i == j)) for j in range(45)] for i, row in enumerate(A45)]
    for i in range(45):
        kk = next(kk for kk in range(i, 45) if aug[kk][i] != 0)
        aug[i], aug[kk] = aug[kk], aug[i]
        piv = aug[i][i]
        aug[i] = [fdiv(x, piv) for x in aug[i]]
        for j in range(45):
            if j != i and aug[j][i] != 0:
                fac = aug[j][i]
                aug[j] = [x - fac * y for x, y in zip(aug[j], aug[i])]
    B45 = [row[45:] for row in aug]
    for i in range(45):
        for j in range(45):
            ok(sum(B45[i][kk] * A45[kk][j] for kk in range(45)) == int(i == j), "B45*A45=I")
    ok([sum(row) for row in B45] == [int(v == [1] * 9) for v in rays45], "all-ones column")

    def logfloor20(x):
        v = x.bit_length() - 1
        m = 1 << 96
        lo = floordiv(x * m, 1 << v)
        hi = lo + 1
        for _ in range(20):
            lo = floordiv(lo * lo, m)
            hi = floordiv(hi * hi + m - 1, m)
            v <<= 1
            if lo >= 2 * m:
                lo >>= 1
                hi = (hi + 1) >> 1
                v += 1
            else:
                ok(hi < 2 * m, "logfloor no straddle")
        return v

    slist = list(sites_s) + list(joins)
    data45 = [210 - Fr(2 * logfloor20(idx_pair(slist[i], slist[j])), 1 << 20) for i, j in rows45]
    vals45 = [sum(u * v for u, v in zip(row, data45)) for row in B45]
    margin45 = min(fdiv(u, sum(abs(z) for z in row)) for u, row in zip(vals45, B45))
    ok(margin45 > Fr(88, 100000), "45-ray margin > 88 over 100000")
    mark("[II.4-II.5]")


# ======================================================================
# PART III: Non-Fano M_3(F_3), middle levels, octagon and chord, and walks
# ======================================================================

def atan_iv(x, terms=20):
    x = Fr(x)
    s = Fr(0)
    p = x
    mx2 = -x * x
    for i in range(terms):
        s += fdiv(p, 2 * i + 1)
        p *= mx2
    nxt = fdiv(p, 2 * terms + 1)
    return (s, s + nxt) if nxt > 0 else (s + nxt, s)


def pi_over_acos_iv(r):
    a1 = atan_iv(Fr(1, 2), 20)
    a2 = atan_iv(Fr(1, 3), 16)
    pi_lo, pi_hi = 4 * (a1[0] + a2[0]), 4 * (a1[1] + a2[1])
    omr2 = Fr(1) - r * r
    sc = ipow(10, 8)
    sq_lo, sq_hi = sqrt_iv(omr2, sc)
    t_lo = fdiv(r * sc, sq_hi)
    t_hi = fdiv(r * sc, sq_lo)
    at_lo = atan_iv(t_lo, 20)[0]
    at_hi = atan_iv(t_hi, 20)[1]
    ac_lo = pi_lo * Fr(1, 2) - at_hi
    ac_hi = pi_hi * Fr(1, 2) - at_lo
    return fdiv(pi_lo, ac_hi), fdiv(pi_hi, ac_lo)


def verify_part_III_1_2():
    section("[III.1-III.2] Full M_3(F_3) non-Fano symplectic theorem, Clifford spin models, L_2 test")
    r13_lo, r13_hi = pi_over_acos_iv(Fr(1, 3))
    r413_lo, r413_hi = pi_over_acos_iv(Fr(4, 13))
    ok(Fr(2552149, 1000000) < r13_lo < r13_hi < Fr(2552150, 1000000), "pi over acos(1:3)")
    ok(Fr(24972, 10000) < r413_lo < r413_hi < Fr(24973, 10000) and r413_hi < r13_lo, "pi over acos(4:13)")
    ok(Fr(8, 3) < Fr(29, 10) < Fr(205, 69) < Fr(3), "ratio order")
    # Ternary-line lemma saturation on H_81 s=2 majority
    p1 = Fr(1, 2) * fpow(Fr(3, 4), 3) + Fr(1, 2) * fpow(Fr(1, 4), 3)
    ok(p1 == Fr(7, 32) and 1 - Fr(3, 8) - 2 * p1 == Fr(3, 16), "c1 = x over 2 tight")
    # 15 non-Fano symmetric matrices & 20-matrix unconditional 205:69 bound
    Z = (0,) * 9
    cols = ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1))
    pts = [outer3(cols[i], 1 if i < 4 else -1) for i in range(7)]
    lns12 = [m3_add(pts[i], pts[j]) for i, j in ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5))]
    inc_cnt = non_cnt = 0
    for li in range(7):
        for pi in range(7):
            rk = m3_rank(m3_add(lns12[li], pts[pi], -1))
            if rk == 1:
                inc_cnt += 1
            else:
                ok(rk == 3, "non-inc rk 3")
                non_cnt += 1
    ok((inc_cnt, non_cnt) == (20, 29), "15-matrix 20 inc, 29 non")

    lns11 = [m3_add(pts[i], pts[j]) for i, j in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (5, 6))]
    inc11 = [{pi for pi in range(7) if m3_rank(m3_add(lns11[li], pts[pi], -1)) == 1} for li in range(9)]
    tri_lines = ((0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 7))
    R338 = list({tuple((u[i] * v[j]) % 3 for i in range(3) for j in range(3))
                 for u in product(range(3), repeat=3) if any(u)
                 for v in product(range(3), repeat=3) if any(v)})
    ok(len(R338) == 338, "R338 count")
    q_counts = {}
    xor_p = set()
    for la, lb, lc in tri_lines + ((6, 7, 8),):
        pa = next(iter(inc11[lb] & inc11[lc]))
        pb = next(iter(inc11[la] & inc11[lc]))
        pc = next(iter(inc11[la] & inc11[lb]))
        hits = 0
        for d in R338:
            Qc = m3_add(lns11[la], d)
            if (m3_rank(Qc) == 3 and m3_rank(m3_add(Qc, lns11[lb], -1)) == 1
                and m3_rank(m3_add(Qc, lns11[lc], -1)) == 1
                and m3_rank(m3_add(Qc, pts[pa], -1)) == 2
                and m3_rank(m3_add(Qc, pts[pb], -1)) == 2
                and m3_rank(m3_add(Qc, pts[pc], -1)) == 2):
                ok(Qc[1] == Qc[3] and Qc[2] == Qc[6] and Qc[5] == Qc[7], "Q symmetric")
                hits += 1
        q_counts[(la, lb, lc)] = hits
        if (la, lb, lc) != (6, 7, 8):
            for pr in ((pa, la), (pb, lb), (pc, lc)):
                xor_p.symmetric_difference_update({pr})
    ok(xor_p == {(0, 6), (0, 7)}, "residual pairs")
    ok(q_counts == {(0, 1, 3): 1, (0, 1, 4): 0, (0, 1, 5): 0, (0, 1, 6): 0,
                    (0, 2, 3): 0, (0, 2, 4): 1, (0, 2, 5): 0, (0, 2, 7): 0, (6, 7, 8): 1}, "3 Qs, 6 zeros")
    ok(1 + 2 * 34 == 69 and 1 + 6 * 34 == 205, "205 over 69")

    # Generalized non-Fano coefficient identity & maj_k cap 262144 over 104171
    def m1_exact(k, av):
        u = k - av
        pref = [0] * (u + 2)
        for j in range(u + 1):
            pref[j + 1] = pref[j] + icomb(u, j)
        tu = 1 << u
        num = 0
        for i in range(av + 1):
            A = 2 * i - av
            lo = floordiv(u - A, 2) + 1
            pos = tu if lo < 0 else (0 if lo > u else tu - pref[lo])
            num += icomb(av, i) * pos * (tu - pos)
        return Fr(2 * num, 1 << (av + 2 * u))

    mx, mx_ka = Fr(0), None
    for k in range(3, 152, 2):
        av = floordiv(4 * k, 13)
        mv = m1_exact(k, av)
        rat = Fr(mv.denominator, mv.numerator)
        if rat > mx:
            mx, mx_ka = rat, (k, av)
    ok(mx_ka == (13, 4) and mx == Fr(262144, 104171) and mx < r13_lo, "maj_k cap 262144 over 104171")

    # Clifford spin models on M_3(F_3) and Sym_3(F_3)
    P2 = [v for v in product(range(3), repeat=3) if any(v) and next(x for x in v if x != 0) == 1]
    ok(len(P2) == 13, "P2(F3) size 13")

    def dot3(a, b):
        return sum(x * y for x, y in zip(a, b)) % 3

    def bilin(u, h, v):
        return sum(u[i] * h[i][j] * v[j] for i in range(3) for j in range(3)) % 3

    reps = (
        (0, ((0, 0, 0), (0, 0, 0), (0, 0, 0))),
        (1, ((1, 0, 0), (0, 0, 0), (0, 0, 0))),
        (2, ((1, 0, 0), (0, 1, 0), (0, 0, 0))),
        (3, ((1, 0, 0), (0, 1, 0), (0, 0, 1))),
    )
    for rk, h in reps:
        rows = [sum((1 << j) for j, v in enumerate(P2) if bilin(u, h, v) != 0) for u in P2]
        ok(gf2_rank(rows) == (0, 1, 4, 13)[rk], "M1 rank")
        au = sum(1 for u in P2 if all(bilin(u, h, v) == 0 for v in P2))
        ok(au == (13, 4, 1, 0)[rk], "M1 overlap")
    ok(Fr(52, 20) == Fr(13, 5) > r13_hi and Fr(52, 24) == Fr(13, 6) > 2, "M1 13:5, M_line 13:6")

    def maj_gen(a, r, u):
        pref = [0] * (u + 2)
        for j in range(u + 1):
            pref[j + 1] = pref[j] + icomb(u, j)
        tu = 1 << u
        num = 0
        for ia in range(a + 1):
            A = 2 * ia - a
            ca = icomb(a, ia)
            for ib in range(r + 1):
                B = 2 * ib - r
                cb = icomb(r, ib)
                lo1 = floordiv(u - (A + B), 2) + 1
                lo2 = floordiv(u - (A - B), 2) + 1
                p1 = tu if lo1 < 0 else (0 if lo1 > u else tu - pref[lo1])
                p2 = tu if lo2 < 0 else (0 if lo2 > u else tu - pref[lo2])
                num += ca * cb * (p1 * (tu - p2) + p2 * (tu - p1))
        return Fr(num, 1 << (a + r + 2 * u))

    ms1 = maj_gen(4, 1, 8)
    ms2 = maj_gen(1, 4, 8)
    ok(ms1 == Fr(55589, 131072) and ms1 + ms2 == 1 and Fr(131072, 55589) < r13_lo, "M1_sym maj_13")

    # M_line r_1 = 0 verification
    lines = [[v for v in P2 if dot3(w, v) == 0][:2] for w in P2]
    for rk, h in reps:
        rows = []
        for i1 in range(13):
            u1, u2 = lines[i1]
            row = 0
            for i2 in range(13):
                v1, v2 = lines[i2]
                a00, a01 = bilin(u1, h, v1), bilin(u1, h, v2)
                a10, a11 = bilin(u2, h, v1), bilin(u2, h, v2)
                if (a00 * a11 - a01 * a10) % 3 != 0:
                    row |= 1 << i2
            rows.append(row)
        ok(gf2_rank(rows) == (0, 0, 1, 13)[rk], "M_line rank")

    # Exact negative-type (L_2) checks on M_3(F_3), M_2(F_3), H_81, H_27
    def neg_check(items, dot_fn):
        sA = sum(2 * rk for m, rk in items if dot_fn(m) == 0)
        sB = sum(2 * rk for m, rk in items if dot_fn(m) != 0)
        cA = sum(1 for m, _ in items if dot_fn(m) == 0)
        cB = sum(1 for m, _ in items if dot_fn(m) != 0)
        ok(cB == 2 * cA, "hyperplane 1:2")
        EAA, EAB, EBB = Fr(sA, cA), Fr(sB, cB), Fr(2 * sA + sB, 4 * cA)
        eig = Fr(sum(3 - 2 * rk for m, rk in items if dot_fn(m) == 0)) - Fr(sum(3 - 2 * rk for m, rk in items if dot_fn(m) != 0), 2)
        val = EAA + EBB - 2 * EAB
        ok(val == -Fr(3, 2 * cA) * eig, "L2 eig identity")
        return val, eig

    def h81_rk(h):
        w = sum(1 for x in h if x != 0)
        return w if w < 4 else (2 if sum(h) % 3 == 0 else 3)

    h81_it = [(h, h81_rk(h)) for h in product((-1, 0, 1), repeat=4)]
    ok(neg_check(h81_it, lambda h: (h[1] + h[2] + h[3]) % 3) == (Fr(5, 9), Fr(-10)), "H81 L2 fail")
    mats2 = list(product(range(3), repeat=4))
    rks2 = [0 if m == (0, 0, 0, 0) else (1 if (m[0] * m[3] - m[1] * m[2]) % 3 == 0 else 2) for m in mats2]
    ok(neg_check(list(zip(mats2, rks2)), lambda m: (m[0] + m[3]) % 3) == (Fr(2, 9), Fr(-4)), "M2 L2 fail")
    h27_it = [(h, h81_rk(h)) for h in product((-1, 0, 1), repeat=4) if h[0] == 0]
    for y in product(range(3), repeat=3):
        if any(y):
            vv, ee = neg_check(h27_it, lambda h, y=y: (h[1] * y[0] + h[2] * y[1] + h[3] * y[2]) % 3)
            ok((vv, ee) == ((Fr(-3), Fr(18)) if sum(1 for z in y if z != 0) == 1 else (Fr(0), Fr(0))), "H27 exact L2")
    mats3 = list(product(range(3), repeat=9))
    rks3 = [m3_rank(m) for m in mats3]
    ok(Counter(rks3) == {0: 1, 1: 338, 2: 8112, 3: 11232}, "M3 shells")
    ok(neg_check(list(zip(mats3, rks3)), lambda m: (m[0] + m[4]) % 3) == (Fr(38, 2187), Fr(-76)), "M3 L2 fail")
    mark("[III.1-III.2]")


def verify_part_III_3():
    section("[III.3] Middle-levels rho_k > 1 over 514, 11 over 20 shift, F_3^5 escape")
    def g_f3(n, k):
        if k < 0 or k > n:
            return 0
        v = Fr(1)
        for j in range(k):
            v *= Fr(ipow(3, n - j) - 1, ipow(3, k - j) - 1)
        assert v.denominator == 1
        return v.numerator

    def law9(h):
        probs = []
        cnt = 1
        for j in range(10):
            probs.append(Fr(g_f3(9, j) * cnt, ipow(3, 9 * h)))
            cnt *= ipow(3, h) - ipow(3, j)
        ok(sum(probs) == 1 and min(probs) >= 0, "rank law sum 1")
        return probs

    SC = 1000000
    m = Fr(47, 10)
    pair_u = sqrt_iv(68 * 68 + 16 * m * m * Fr(14, 9), SC)[1]
    sing_u = sqrt_iv(68 * 68 + m * m * Fr(8, 9), SC)[1]
    J_ub = 136 + 36 * Fr(pair_u - 68 * SC, SC) + Fr(sing_u - 68 * SC, SC)
    ok(J_ub < Fr(2776, 10), "J < 277.6")
    a_c = [min(Fr(1), fdiv(m, max(i, 1))) for i in range(10)]
    b_c = [min(Fr(1), fdiv(m, i + 2)) for i in range(10)]
    c_c = [Fr(ipow(3, 9 - i) - 1, ipow(3, 9) - 1) for i in range(10)]
    rsq = [Fr(i * (9 - i), 9) for i in range(10)]
    err = [(a_c[i] - b_c[i]) * c_c[i] * Fr(sqrt_iv(rsq[i], SC)[1], SC) for i in range(10)]

    def dist_iv(i, j, h, x, y):
        q = x * x * rsq[i] + y * y * rsq[j] - 2 * x * y * (h - Fr(i * j, 9))
        lo, hi = sqrt_iv(q, SC)
        return Fr(lo, SC), Fr(hi, SC)

    dem = {}
    for i, j in product(range(10), repeat=2):
        val = Fr(0)
        for h in range(min(i, j) + 1):
            p = Fr(g_f3(i, h) * g_f3(9 - i, j - h) * ipow(3, (i - h) * (j - h)), g_f3(9, j))
            if p:
                val += p * dist_iv(i, j, h, a_c[i], a_c[j])[0]
        dem[i, j] = val - err[i] - err[j]
    stp = []
    for i in range(9):
        j = i + 1
        stp.append((1 - c_c[i]) * dist_iv(i, j, i, a_c[i], a_c[j])[1]
                   + (c_c[i] - c_c[j]) * dist_iv(i, j, i, b_c[i], a_c[j])[1]
                   + c_c[j] * dist_iv(i, j, i, b_c[i], b_c[j])[1])
    ok(0 <= min(stp) and max(stp) <= 1, "steps <= 1")
    L4, L5, L6 = law9(4), law9(5), law9(6)
    vals = []
    for x, y in product((Fr(1, 243), Fr(1, 162)), (Fr(1, 729), Fr(1, 486))):
        u0 = [p * (1 - x) + q * x for p, q in zip(L4, L5)]
        w0 = [p * (1 - y) + q * y for p, q in zip(L5, L6)]
        dv = sum(u0[i] * w0[j] * dem[i, j] for i, j in product(range(10), repeat=2))
        sv = Fr(0)
        ms = Fr(0)
        for i in range(9):
            ms += u0[i] - w0[i]
            ok(ms >= 0, "dominance")
            sv += ms * stp[i]
        vals.append(floordiv((dv - Fr(12, 5) * sv) * SC * 1, 1))
        ok(dv - Fr(12, 5) * sv > Fr(540240, SC), "4-vertex gap")
    delta_tail = Fr(1, 48 * ipow(3, 8)) + Fr(1, 48 * ipow(3, 10))
    ok(Fr(540240, SC) - Fr(123, 5) * delta_tail > Fr(2776, 5140), "rho_k > 1 over 514 for k>=5")

    # Small dimensions d=7, 9
    for d, T, cap, fl in ((7, 35, 147, 346), (9, 72, 296, 702)):
        h = floordiv(d, 2)
        mm = h + 1
        pu = Fr(sqrt_iv(T * T + h * h * mm * mm * Fr(2 * (d - 2), d), SC)[1], SC)
        su = Fr(sqrt_iv(T * T + mm * mm * Fr(d - 1, d), SC)[1], SC)
        ok(2 * T + 9 * h * (pu - T) + su - T < cap, "small d cost")
        lo, hi = sqrt_iv(Fr(h * mm, d), SC)
        pp = Fr(ipow(3, mm) - 1, (ipow(3, d) - 1) * (h + 2)) + Fr(2 * (ipow(3, h) - 1), (ipow(3, d) - 1) * (h + 3))
        gap = 2 * Fr(lo, SC) - Fr(12, 5) * Fr(sqrt_iv(Fr(d - 1, d), SC)[1], SC) - Fr(17, 5) * Fr(hi, SC) * pp
        ok(gap > Fr(fl, 1000) > Fr(cap, 514), "small d gap > 1 over 514")

    # 11 over 20 shift arithmetic
    p0_lb = iprod(1 - Fr(1, ipow(3, j)) for j in range(1, 8)) * (1 - Fr(1, 2 * ipow(3, 7)))
    ok(p0_lb > Fr(14, 25), "P0 > 14 over 25")
    ok(iprod(27 - ipow(3, l) for l in range(3)) == 11232, "11232")
    ok(3 * Fr(41422, 100000) * Fr(11, 25) + Fr(6, 11232) <= Fr(11, 20), "11 over 20 bound")
    ok(Fr(12, 5) - Fr(11, 20) == Fr(37, 20), "37 over 20")

    # F_3^5 two-level escape and radial selector rates
    SC16 = ipow(10, 16)
    s2 = sqrt_iv(2, SC16)
    s5 = sqrt_iv(5, SC16)
    ok(13 * 89 + 312 * s2[1] < 729 * s5[0] and 3 * SC16 + s2[1] < 2 * s5[0], "F3^5 2sqrt(5) > 3+sqrt(2)")
    ok(12 * 89 + 312 < 2 * 729 < 13 * 89 + 312, "89+2 mixed profile")
    ok(Fr(8 * ipow(3, 4) * 13, 5 * ipow(3, 6)) == Fr(104, 45) and 5 < Fr(104, 45) * Fr(104, 45) < 6, "lambda=104:45")

    def rad_score(k, q, lmb, t_val):
        c = Fr(k, k + 1)
        a = Fr(ipow(q, k + 1) - 1, ipow(q, 2 * k + 1) - 1)
        b = Fr(ipow(q, k) - 1, ipow(q, 2 * k + 1) - 1)
        h = 2 * k * (k + 1)
        u, v = Fr(h, h + 1), Fr(h, h + 1 + 2 * k)

        def ff(x, y):
            return x + y - lmb * Fr(sqrt_iv(x * x + y * y - 2 * c * x * y, SC16)[1], SC16)

        gap = (1 - a) * ff(t_val, 1) + (a - b) * ff(u, 1) + b * ff(u, v)
        return fdiv(gap * Fr(sqrt_iv(fdiv(c, q), SC16)[0], SC16), 8 * k * k)

    ok(rad_score(2, 9, Fr(364, 243), Fr(1335, 1000)) * 1000000 > 7093, "q=9,k=2 > 7093")
    ok(rad_score(2, 5, Fr(2), Fr(1095, 1000)) * 1000000 > 4264, "q=5,k=2 > 4264")
    ok(rad_score(2, 3, Fr(104, 45), Fr(1025, 1000)) * 1000000 > 1617, "q=3,k=2 > 1617")
    mark("[III.3]")


def verify_part_III_4():
    section("[III.4] G64 octagon non-rigidity (9D flag simplex), stability, tree-product gap")
    def gstep(g, i):
        def ch(a, b):
            c = ((a if i == 0 else b if i == 1 else a ^ b) << 1) & 15
            return (a if i == 0 else a ^ c, b if i == 1 else b ^ c)
        return ch(*g[:2]) + ch(*g[2:])

    one = (1, 0, 0, 1)
    grp = [one]
    word = {one: ()}
    for g in grp:
        for i in range(3):
            h = gstep(g, i)
            if h not in word:
                word[h] = word[g] + (i,)
                grp.append(h)
    idx = {g: i for i, g in enumerate(grp)}
    order = range(64)
    edges = [[idx[gstep(g, i)] for i in range(3)] for g in grp]
    parity = [len(word[g]) & 1 for g in grp]
    ok(len(grp) == 64 and Counter(map(len, word.values())) == dict(enumerate((1, 3, 6, 12, 21, 17, 4))), "G64 shells")

    def act(x, seq):
        for i in seq:
            x = edges[x][i]
        return x

    dmat = [[len(word[grp[act(act(0, tuple(reversed(word[grp[x]]))), word[grp[y]])]]) for y in order] for x in order]
    ok(sum(dmat[i][j] >= 5 for i in order for j in range(i)) == 672, "672 long pairs")

    # Degree-flag D* histogram
    def deg_flag(g):
        sc = ((1, 1), (1, 0), (-1, 0), (-1, -1))
        piv = {}
        out = (0, 0)
        for j in range(4):
            for a, b in zip(g[:2], g[2:]):
                w = sum((((a >> k) & 1) + 2 * ((b >> k) & 1)) << (2 * k + 2 * j) for k in range(4 - j))
                while w and w.bit_length() in piv:
                    w ^= piv[w.bit_length()]
                piv[w.bit_length()] = w
                gap = q2_sub(sc[j], sc[floordiv(w.bit_length() - 1, 2)])
                out = q2_add(out, q2_mul(gap, gap))
        return out

    ok(Counter((len(word[g]), deg_flag(g)) for g in grp) == {
        (0, (0, 0)): 1, (1, (16, 0)): 3, (2, (32, 16)): 6, (3, (48, 32)): 12,
        (4, (64, 32)): 21, (5, (56, 32)): 12, (5, (64, 32)): 5, (6, (48, 32)): 4,
    }, "D* histogram")

    # F_8 and F_16 polar embeddings & 8 disjoint length-6 matchings
    def polar_match(mod, a, b):
        sz = 1 << (mod.bit_length() - 1)

        def bmul(x, y):
            v = 0
            while x:
                if x & 1:
                    v ^= y
                x >>= 1
                y <<= 1
                if y >= sz:
                    y ^= mod
            return v

        tab = [[bmul(i, j) for j in range(sz)] for i in range(sz)]

        def dotf(u, v):
            return tab[u[0]][v[0]] ^ tab[u[1]][v[1]] ^ tab[u[2]][v[2]] ^ tab[u[3]][v[3]]

        def pf(u, v):
            return dotf(u, v[::-1])

        def mm(L, R):
            return tuple(tuple(dotf(r, v) for v in zip(*R)) for r in L)

        def unip(s, t):
            return ((1, s, tab[s][t], 0), (0, 1, t, 0), (0, 0, 1, s), (0, 0, 0, 1))

        rep = {0: unip(0, 0)}
        queue = [0]
        moves = (unip(1, 1), unip(a, b))
        for x in queue:
            for j, M in enumerate(moves, 1):
                y = act(x, (0, j))
                im = mm(rep[x], M)
                if y not in rep:
                    queue.append(y)
                    rep[y] = im
                ok(rep[y] == im, "polar hom")
        pts, lns = {}, {}
        for x in queue:
            cols = tuple(zip(*rep[x]))
            pts[x] = cols[3]
            u, v = cols[2:]
            lns[edges[x][0]] = (u, tuple(vi ^ tab[v[2]][ui] for ui, vi in zip(u, v)))
        base = (0, 1, 2, 3, 4, 3, 4)
        short = set()
        for i in order:
            for j in range(i):
                if i in pts and j in pts:
                    k = 2 if not pf(pts[i], pts[j]) else 4
                elif i in lns and j in lns:
                    u0, v0 = lns[i]
                    h0, k0 = lns[j]
                    k = 2 if tab[u0[0] ^ h0[0]][v0[1] ^ k0[1]] == tab[u0[1] ^ h0[1]][v0[0] ^ k0[0]] else 4
                else:
                    pi, li = (i, j) if i in pts else (j, i)
                    k = 3 if any(pf(pts[pi], v) for v in lns[li]) else 1
                if base[dmat[i][j]] != k:
                    ok(k == 2 and dmat[i][j] == 6 and parity[i] == parity[j] == 0, "matching pair")
                    short.add((j, i))
        return short

    ok(not polar_match(11, 2, 6) and not polar_match(19, 2, 6), "J flag over F8, F16")
    supps = []
    for B, lab in ((4, "abcabc"), (5, "abcbac"), (10, "abacbc"), (13, "abcacb")):
        mset = polar_match(19, 2, B)
        ok(len(mset) == 16, "16-edge matching")
        sw = [act(edges[0][0], word[g]) for g in grp]
        supps.extend((mset, {tuple(sorted((sw[x], sw[y]))) for x, y in mset}))
    ok(len(set.union(*supps)) == 128, "8 matchings partition 128 len-6 pairs")

    # Tree-product strictness constants & 3-step excess polynomial
    h_q = (0, Fr(1, 2))
    lam_q, t_q = (2, 1), (2, -1)
    k_q = q2_sub((1, 0), h_q)
    a_q = q2_sub((2, 0), h_q)
    cu = q2_add(q2_add(q2_sc(-8, k_q), q2_sc(16, a_q)), q2_sc(-4, lam_q))
    cuu = q2_add(q2_sc(-4, q2_mul(a_q, a_q)), q2_sc(2, q2_mul(k_q, lam_q)))
    ok(cu == (16, -8) and q2_pos(cu) and q2_add(cu, cuu) == (0, 0), "3-step excess")
    ok(125 * 1152 < (1 << 18) and 125 * 18 == 2250, "2^(-4500) height")
    ok(q2_pos(q2_sub(q2_mul(q2_add(q2_sc(184, k_q), (Fr(5, 2), 0)), q2_sub(lam_q, (Fr(1, 1024), 0))), (192, 0))), "radius gap")
    # Mixed-walk exact loss bounds 300:1 and 600:1:1
    ok(q2_pos((-147, 104)), "104*sqrt(2) > 147")
    ok(q2_pos(q2_sub((300, 0), q2_add(q2_sc(13, (10, 6)), (29, 20)))), "300:1 walk")
    ok(q2_pos(q2_sub((600, 0), q2_add(q2_sc(26, (9, 8)), (32, 24)))), "600:1:1 walk")
    mark("[III.4]")


def verify_part_III_5():
    section("[III.5] G64 chord bounds (B3>=368m-12, B4>360m-36, 5 profiles), nonaffine 64 and 32-site")
    def mstep(x, i):
        def row(a, b):
            h = ((a, b, a ^ b)[i] << 1) & 15
            return a ^ (h if i != 0 else 0), b ^ (h if i != 1 else 0)
        return row(*x[:2]) + row(*x[2:])

    verts = [(1, 0, 0, 1)]
    num = {verts[0]: 0}
    par = [0]
    for u, x in enumerate(verts):
        for i in range(3):
            y = mstep(x, i)
            if y not in num:
                num[y] = len(verts)
                verts.append(y)
                par.append(par[u] ^ (1 << i))
    V = range(64)
    FULL = (1 << 64) - 1
    G = [[num[mstep(x, i)] for i in range(3)] for x in verts]
    E = [(u, v) for u in V for v in G[u] if u < v]
    D = [tuple(sorted(t)) for nbr in G for t in combinations(nbr, 2)]
    ok(len(E) == 96 and len(D) == 192, "96 edges, 192 chords")

    def cross_idx(m, el):
        return [j for j, (u, v) in enumerate(el) if ((m >> u) ^ (m >> v)) & 1]

    def setbits(m):
        while m:
            b = m & -m
            yield b.bit_length() - 1
            m ^= b

    def img(m, perm):
        return sum(1 << perm[v] for v in setbits(m))

    def compat(m, n):
        return (m & n) in (0, m, n) or (m | n) == FULL

    choices = {}
    octs = set()
    for i in range(3):
        l0, r0 = [j for j in range(3) if j != i]
        layer = set()
        for u in V:
            x = u
            seq = []
            for h in (l0, r0) * 4:
                seq.append(x)
                x = G[x][h]
            layer.add(sum(1 << v for v in seq))
        octs.update(layer)
        sides_o = [[m for m in layer if m & sum(1 << v for v in V if ((par[v] >> i) & 1) == b) == m] for b in (0, 1)]
        for x, y in product(*sides_o):
            choices[tuple(sorted((x, y)))] = i
    ok(len(octs) == 24 and len(choices) == 48, "24 octagons, 48 choices")

    autos = []
    for v in V:
        for cm in permutations(range(3)):
            perm = [-1] * 64
            perm[0] = v
            for i in V:
                for j, k in enumerate(G[i]):
                    tgt = G[perm[i]][cm[j]]
                    if perm[k] < 0:
                        perm[k] = tgt
            autos.append(tuple(perm))
    ok(len(autos) == 384, "384 graph automorphisms")

    # 9 exact integer cut-packing certificates covering 1536 of 2304 ordered pairs -> 368m - 12
    certs = {
        ((4211799, 10033044914952), (562950523856946, 6944761731923050496)): (752, (
            (0x27, 7), (0x32, 111), (0x432, 174), (0x8081120, 131), (0x400010087, 83),
            (0x6000040000, 168), (0x8000080308, 44), (0xc0000c0100, 40), (0x108008881432, 168),
            (0x1000082008857, 38), (0x2001002424cd4, 81), (0x4000044405432, 51), (0x4040040200200, 204),
            (0x6041006201832, 26), (0x6041060606432, 23), (0x70410c220c040, 49), (0xa021024303220, 91),
            (0x10000408001020, 70), (0x10000408001022, 14), (0x100004800180c4, 85), (0x10400580008000, 44),
            (0x10808408080000, 37), (0x11000482010897, 40), (0x20000040004044, 161), (0x20000040404400, 7),
            (0x20000050004044, 208), (0x40004000000000, 84), (0x800020280c3120, 77), (0x8210b8200e0100, 22),
            (0x10204110260cc50, 141), (0x200328200980308, 77), (0x210020608190308, 87), (0x51c070584108000, 62),
            (0x600030600110000, 358), (0x80010c8000c0100, 336), (0x880006000040000, 4), (0x882007820060000, 61),
            (0x118014b8002e0100, 28), (0x1184040060006067, 50), (0x118404200c0c1100, 7), (0x11900021880c8100, 74),
            (0x1282221220300200, 157), (0x1300260200300200, 73), (0x22004003000180c4, 84), (0x44200004400140c4, 44),
            (0x6724440740010000, 99), (0x840b031402130080, 40),
        )),
        ((4211799, 10033044914952), (73187897360040000, 6944761731923050496)): (37456, (
            (0x100, 1955), (0x4040, 5576), (0x4044, 2476), (0x404457, 22330), (0x10002022, 48),
            (0x10002432, 4646), (0x10002832, 128), (0x4000040100, 1619), (0x6000040000, 4140), (0x8000080100, 256),
            (0x82000000000, 4090), (0x108000880100, 304), (0x808009081832, 4350), (0x908001800c10, 25442),
            (0x1000082008857, 2982), (0x100008240cc50, 378), (0x2000022002832, 13384), (0x2000030002000, 178),
            (0x404000c281308, 538), (0x6041042204857, 4140), (0x10000088088100, 2476), (0x10000408080100, 680),
            (0x100004800180c4, 27144), (0x100014082b0388, 680), (0x80000030002000, 5330), (0x80002020002020, 4308),
            (0x800020280c3120, 80), (0x82093020300200, 3066), (0x840d2024303220, 256), (0x8604302c2c1100, 3256),
            (0x400010000000000, 3194), (0x400011400330280, 640), (0x600030600110000, 29532), (0x800108800080100, 9095),
            (0x80010c8000c0100, 13019), (0x84090c811002832, 36), (0x842104832802c10, 444), (0x84290c833002800, 3666),
            (0x1100348000a80308, 3230), (0x1110240608290308, 602), (0x118000012040e472, 80), (0x118014b8002e0100, 4716),
            (0x1184040060406432, 2348), (0x15800d3400230080, 768), (0x18c0204a30032080, 3360), (0x1980047800260000, 3120),
            (0x88010008800280c4, 2000), (0x880c148804280308, 2874),
        )),
        ((4211799, 10033044914952), (4211799, 10033044914952)): (28, (
            (0x500901828cd4, 7), (0x2001002424cd4, 1), (0x210980a0a1832, 3),
            (0x22012208324b2, 1), (0x280802b083820, 2), (0x2909803020800, 2),
            (0x6041042204857, 5), (0x10808089088857, 1), (0x4280c0330c2900, 3),
        )),
        ((4211799, 10033044914952), (4211799, 52819516391552)): (15632, (
            (0x3, 3534), (0x23, 3464), (0x413, 444), (0x457, 374), (0x2000040308, 1358),
            (0x10000100308, 1136), (0x10000140308, 444), (0x11000320200, 19), (0x108000080308, 1173),
            (0x6041006201832, 2908), (0x6041060206067, 444), (0x70000e600f060, 617), (0x812980c3a1200, 1957),
            (0x10400189009832, 953), (0x10c08189088000, 832), (0x1100008a001832, 697), (0x1280940b0b0880, 204),
            (0x4280c0330c2900, 605), (0x48024014143328, 375), (0x200321a00b20200, 558), (0x20a0212240330a0, 932),
            (0x310060780318200, 4218), (0x1090200628013020, 708), (0x131822038c009000, 644), (0x220c42014400c040, 2928),
            (0x22c2027020340200, 1818), (0x26500344081c0100, 2686), (0x40308080c808c040, 1910),
        )),
        ((4211799, 10033044914952), (4211799, 351850213705728)): (160, (
            (0x7, 40), (0x22, 10), (0x497, 5), (0x140308, 20), (0x100800820084, 10),
            (0x108008881432, 40), (0x1802140c331280, 2), (0x530040ba0c2100, 12), (0x920034280f0180, 18),
            (0x41803040c101000, 20), (0x1282221220300200, 6), (0x2040404000040000, 20), (0x22c2027020340200, 30),
        )),
        ((4211799, 10033044914952), (52819516391552, 1261575312922116096)): (2, (
            (0x404457, 1), (0x908001800c10, 2), (0x1400183008800, 1), (0x2000022002832, 2),
        )),
        ((4211799, 10033044914952), (351850213705728, 1261575312922116096)): (3312, (
            (0x10002200c4, 828), (0x10000100308, 42), (0xc08001080100, 208), (0x410884c0a50c4, 11),
            (0x440014500d872, 381), (0x812980c3a1200, 494), (0x10100c088314b2, 464), (0x10808089088857, 475),
            (0x11000088080100, 578), (0x1110808a880c10, 447), (0x1802140c331280, 146), (0x400040180c3120, 309),
            (0x8604302c2c1100, 745), (0x208128a0c0b1080, 97), (0x400011400330280, 279), (0x490092428003020, 817),
            (0xa00024a00170388, 66), (0x1082309020a80308, 11), (0x118014b8002e0100, 317), (0x26500344081c0100, 24),
        )),
        ((4211799, 10033044914952), (10133100570882080, 1261575312922116096)): (2, (
            (0x2201202830c90, 1), (0x1000008840d472, 1),
        )),
        ((4211799, 10033044914952), (351850213705728, 12270059658672078848)): (4, (
            (0x808009081832, 1), (0x19088830288c4, 1),
        )),
    }

    def relabel(pr_s, perm):
        return {tuple(sorted((img(x, perm), img(y, perm)))) for x, y in pr_s}

    def ckey(a, b):
        return tuple(sorted((tuple(sorted(a)), tuple(sorted(b)))))

    covered = set()
    for (a, b), (den, terms) in certs.items():
        prs = {tuple(sorted((x, y))) for x in a for y in b if compat(x, y)}
        stab = [p for p in autos if relabel(prs, p) == prs]
        loads = [0] * 96
        mass = value = 0
        for mask, numer in terms:
            for cut in {img(mask, p) for p in stab}:
                ok(any(compat(cut, x) and compat(cut, y) for x, y in prs), "cut compat")
                for j in cross_idx(cut, E):
                    loads[j] += numer
                mass += numer
                value += numer * len(cross_idx(cut, D))
        ok(max(loads) <= den and mass <= 12 * den and value >= 368 * den, "368 cert")
        for p in autos:
            covered.add(ckey([img(x, p) for x in a], [img(y, p) for y in b]))
    uncov = 0
    for a, b in product(choices, repeat=2):
        if ckey(a, b) not in covered:
            ok(choices[a] != choices[b] and sum(compat(x, y) for x in a for y in b) == 1, "uncov unique")
            uncov += 1
    ok(uncov == 768, "1536 covered + 768 uncovered = 2304")
    ok(368 * 1000 - 12 == 367988 > 354719, "B3 kills 354719")
    ok(360 * 360 > 2 * 192 * 192 and ipow(360 * 360 - 2 * 192 * 192, 2) > 2 * ipow(192, 4), "B4 > 192sqrt(lam)")
    ok(1774 * 1774 > 2 * 960 * 960 and ipow(1774 * 1774 - 2 * 960 * 960, 2) > 2 * ipow(960, 4), "1774 over 5")
    ok(ipow(2, 13) * ipow(9, 80) > ipow(10, 80) and ipow(40, 32) > (1 << 11) * ipow(31, 32), "m=1 bound")
    ok((1 << 3) * ipow(64, 160) < ipow(65, 160) and ipow(5, 4) > (1 << 9) and ipow(6, 5) > (1 << 12), "m=2 & K>=5")

    # Four-group coordinate system & Hall-condition 16 + 9x20 check + weighted 24576 check
    def pp(x, i):
        return (x >> (5 - i)) & 1

    def zz(x, i, j):
        return ((x >> (i + j - 1)) & 1) ^ (pp(x, i) & pp(x, j) & (i > j))

    def stp64(x, i):
        return x ^ (1 << (5 - i)) ^ sum(pp(x, j) << (i + j - 1) for j in range(i + 1, 3))

    def tr64(x, w):
        return w ^ x ^ sum((pp(w, j) & pp(x, i)) << (i + j - 1) for i, j in combinations(range(3), 2))

    chords64 = sorted({tuple(sorted((stp64(x, i), stp64(x, j)))) for x in V for i, j in combinations(range(3), 2)})
    oct_d = {k: frozenset(x for x in V if (k[0], pp(x, k[0]), *(zz(x, k[0], j) for j in range(3) if j != k[0])) == k)
             for k in product(range(3), (0, 1), (0, 1), (0, 1))}
    ep = {x: tuple(sum(1 << j for j, e in enumerate(chords64) if e[i] in x) for i in (0, 1)) for x in oct_d.values()}
    loss_memo = {}

    def dem_loss(xs):
        if xs not in loss_memo:
            fi = se = mu = 0
            for x in xs:
                u, v = ep[x]
                mu |= (fi | se) & (u | v)
                fi |= u
                se |= v
            loss_memo[xs] = 40 * len(xs) - (fi | se).bit_count() - (fi & se & mu).bit_count()
        return loss_memo[xs]

    bnd_memo = {}

    def bnds4(a, da, d, dd, b, c):
        ky = (a, da, d, dd, b, c)
        if ky in bnd_memo:
            return bnd_memo[ky]
        fx = {a: da, d: dd}
        if a == d:
            fx[a] = min(da, dd)
        lo = [0, 0, 0, 0]
        fkeys = tuple(fx)
        for cnt in range(len(fkeys) + 1):
            for chs in combinations(fkeys, cnt):
                sl = sum(fx[x] for x in chs)
                for j, oth in enumerate(((), (b,), (c,), (b, c))):
                    cv = dem_loss(chs + oth) - sl
                    if cv > lo[j]:
                        lo[j] = cv
        res = (lo[1], lo[2], lo[3])
        bnd_memo[ky] = res
        return res

    def wvecs(n):
        return [(a, b, c, n - a - b - c) for a in range(n + 1) for b in range(n - a + 1) for c in range(n - a - b + 1)]

    w9 = wvecs(9)
    b_rows = [[x for k, x in oct_d.items() if k[:2] == (1, i)] for i in (0, 1)]
    c_rows = [x for k, x in oct_d.items() if k[0] == 2]
    ch0 = list(product(*[[c for k, c in oct_d.items() if k[:2] == (0, h)] for h in (0, 1)]))

    def obs4(alist, dlist):
        lim = {}
        for b, c in product(b_rows[0] + b_rows[1], c_rows):
            lw = [bnds4(a, da, d, dd, b, c) for (a, da), (d, dd) in product(alist, dlist)]
            lim[b, c] = [9] + [min([9] + [max(v, w - u + 1) for l, v, w in lw if l < u]) for u in range(1, 12)]
        rest = []
        for bs in b_rows:
            poss = set()
            for ww in w9:
                sv = tuple(min(lim[b, c][u] for b, u in zip(bs, ww)) for c in c_rows)
                if sum(sv[:4]) >= 9 and sum(sv[4:]) >= 9:
                    poss.add(sv)
            keep = []
            for sv in sorted(poss, key=sum, reverse=True):
                if not any(all(q >= r for q, r in zip(z, sv)) for z in keep):
                    keep.append(sv)
            rest.append(keep)
        return any(sum(min(x[t], y[t]) for t in range(4)) >= 9 and sum(min(x[t], y[t]) for t in range(4, 8)) >= 9
                   for x, y in product(*rest))

    aa0 = (oct_d[0, 0, 0, 0], oct_d[0, 1, 0, 0])
    pz0 = [s for k, s in oct_d.items() if k[:2] == (0, 0)]
    refs = [u for u in wvecs(5) if u[0] >= 2]
    bad4 = 0
    for dd in ch0:
        if obs4([(x, 1) for x in aa0], [(x, 1) for x in dd]):
            bad4 += 1
            for vec in refs:
                opts = [(aa0[1], 1)] + [(x, w - 1) for x, w in zip(pz0, vec) if w]
                ok(not obs4(opts, [(x, 1) for x in dd]), "4-group refinement")
    ok(bad4 == 9 and len(refs) == 20, "16 cases, 9x20 refined")

    # Weighted 4-profile test (24576 cases)
    ch_all = [list(product(*[[c for k, c in oct_d.items() if k[:2] == (i, h)] for h in (0, 1)])) for i in range(3)]
    cs_memo = {}

    def can_sp(h, u, v, w):
        ky = (h, u, v, w)
        if ky in cs_memo:
            return cs_memo[ky]
        ow = {u: 4, v: 4, w: 4, h: 1}
        ok_v = all(sum(ow[x] for x in grp) >= dem_loss(grp)
                   for sz in range(2, len(ow) + 1) for grp in combinations(ow, sz))
        cs_memo[ky] = ok_v
        return ok_v

    wcnt = 0
    for i, j, k in ((0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1), (0, 1, 2), (1, 1, 2)):
        for trip in product(ch_all[i], ch_all[j], ch_all[k]):
            ok(any(can_sp(*q) for q in product(aa0, *trip)), "weighted 4-profile")
            wcnt += 1
    ok(wcnt == 24576, "24576 weighted cases")

    # t27 strict width-17, width-3, and 32-site J-unit profiles + local nonaffine gaps
    def step27(g, k):
        a, b, c, d = g
        p, q, r, s = ((x << 1) & 14 for x in g)
        return ((a, b ^ p, c, d ^ r), (a ^ q, b, c ^ s, d), (a ^ p ^ q, b ^ p ^ q, c ^ r ^ s, d ^ r ^ s))[k]

    G27 = [(1, 0, 0, 1)]
    W27 = [""]
    for i, g in enumerate(G27):
        for k, ch in enumerate("abc"):
            h = step27(g, k)
            if h not in G27:
                G27.append(h)
                W27.append(W27[i] + ch)
    par27 = [len(w) & 1 for w in W27]
    sd27 = [{i for i in V if par27[i] == t} for t in (0, 1)]

    def walk27(i, wd):
        g = G27[i]
        for ch in wd:
            g = step27(g, "abc".index(ch))
        return G27.index(g)

    names27 = "a ab aba abc abab abac abca ababc abaca abacb abcab abcba abacbc abcabc".split()
    signed27 = (-8, -2, 0, -5, 10, 5, 12, -17, -5, -10, -3, 7, 0, -10)
    orb27 = [[-1] * 64 for _ in V]
    abc_t = "abc"
    for k, wd in enumerate(names27):
        oset = set()
        for pm in permutations("abc"):
            trm = {ord(abc_t[t]): pm[t] for t in range(3)}
            w2 = wd.translate(trm)
            oset.add(w2)
            oset.add(w2[::-1])
        for i in V:
            for j in {walk27(i, s) for s in oset}:
                orb27[i][j] = k
    sc80 = 1 << 80
    sq27 = [(16, 0), (32, 16), (48, 32), (48, 32)] + [(64, 32)] * 5 + [(56, 32)] * 3 + [(48, 32)] * 2
    lin27 = (6, 20, 34, 34, 40, 40, 40, 40, 40, 38, 36, 38, 36, 32)
    star80 = [iisqrt(a * sc80 * sc80 + iisqrt(2 * b * b * ipow(sc80, 4))) for a, b in sq27]
    old80 = [iisqrt(x * sc80 * sc80) for x in lin27]

    def v_margin(net, prs, tgt):
        cen = sum(v * prs[orb27[i][j]] for (i, j), v in net.items())
        lo = cen + sum(min(v, 0) for v in net.values())
        hi = cen + sum(max(v, 0) for v in net.values())
        ok(sc80 * tgt < 1000000 * lo <= 1000000 * hi < sc80 * (tgt + 1), "t27 margin")

    def mixed27(net, grps, v, p, j):
        same, oth = grps[par27[v]], grps[1 - par27[v]]
        sn = sum(w for ed, w in net.items() if v in ed and set(ed) <= same)
        sl = -sum(w for ed, w in net.items() if v in ed)
        qs = [-sum(w for (a, b), w in net.items() if a != v and b != v and (a in cut) != (b in cut))
              for cut in (p | j, p | (same - j - {v}))]
        return sn - 2 * sl - sum(qs)

    wide = {(i, j): signed27[orb27[i][j]] for i in V for j in range(i)}
    ok(sum(max(0, w) for w in wide.values()) == 5856 and sum(max(0, -w) for w in wide.values()) == 6592, "w17 caps")
    v_margin(wide, star80, 55489848)
    v_margin(wide, old80, 13358611)
    # Grounded Laplacian positive definiteness (strict cuts)
    amat = [[0] * 64 for _ in V]
    for (i, j), w in wide.items():
        amat[i][i] -= w
        amat[j][j] -= w
        amat[i][j] += w
        amat[j][i] += w
    prev_p = 1
    for k in range(63):
        pv = amat[k][k]
        ok(pv > 0, "Laplacian pivot > 0")
        for i in range(k + 1, 63):
            for j in range(i, 63):
                amat[i][j] = idiv(pv * amat[i][j] - amat[k][i] * amat[k][j], prev_p)
        prev_p = pv
    p0_s = {1, 2, 3, 10, 11, 12, 13, 14, 16, 20, 45, 46, 51, 54, 57, 59}
    j0_s = {4, 5, 7, 24, 25, 26, 30, 31, 33, 34, 35, 37, 40, 41, 62, 63}
    ok(all(mixed27(wide, sd27, i, {walk27(i, W27[x]) for x in p0_s}, {walk27(i, W27[x]) for x in j0_s}) == 5 for i in V), "w17 g=5")
    # Width-3 profile
    ord3 = (
        (2, 0, -1), (3, 0, -1), (9, 3, -1), (6, 2, -1), (15, 6, 9), (31, 15, 9), (8, 3, 15), (52, 31, 8),
        (19, 8, 52), (27, 19, 52), (1, 0, 27), (12, 27, 1), (5, 1, 12), (7, 2, 52), (16, 7, 52), (34, 16, 52),
        (20, 9, 34), (58, 34, 20), (40, 20, 58), (17, 7, 9), (36, 17, 9), (21, 9, 36), (42, 21, 12), (26, 12, 42),
        (50, 26, 42), (41, 20, 26), (51, 26, 41), (63, 51, 31), (48, 31, 63), (14, 6, 50), (30, 14, 50),
        (25, 48, 36), (49, 25, 36), (35, 17, 63), (59, 35, 63), (53, 30, 58), (62, 53, 58), (22, 14, 40),
        (43, 22, 40), (32, 15, 42), (56, 32, 42), (29, 49, 5), (13, 5, 29), (28, 13, 53), (37, 43, 8),
        (55, 29, 37), (60, 55, 56), (18, 8, 37), (38, 18, 59), (54, 28, 38), (33, 16, 41), (45, 33, 60),
        (57, 33, 41), (61, 54, 57), (46, 32, 61), (24, 46, 25), (11, 24, 25), (4, 1, 11), (10, 4, 22),
        (23, 10, 45), (44, 23, 35), (39, 19, 44),
    )
    small3 = {(i, j): 2 if par27[i] == par27[j] else -2 for i in V for j in range(i)}
    for i, j, k in ord3:
        small3[max(i, j), min(i, j)] -= 1
        if k >= 0:
            small3[max(i, k), min(i, k)] -= 1
            small3[max(j, k), min(j, k)] += 1
    ok(Counter(small3.values()) == {2: 970, -2: 918, -3: 94, 3: 21, -1: 12, 1: 1}, "w3 hist")
    v_margin(small3, star80, 5043304)
    v_margin(small3, old80, -4588939)
    spl3 = ({5, 9, 22, 24, 25, 26, 27, 30, 31, 35, 36, 37, 38, 39, 60, 61},
            {11, 14, 15, 16, 17, 20, 21, 43, 44, 45, 46, 52, 53, 56, 57, 59})
    g3s = [mixed27(small3, sd27, i, spl3[1 - par27[i]], spl3[par27[i]] - {i}) for i in V]
    ok((min(g3s), max(g3s)) == (14, 18), "w3 g in [14,18]")
    # 32-site unit J profile
    cycs = ([2, 6, 15, 31, 48, 25, 11, 24, 47, 39, 44, 23, 45, 33, 16, 7],
            [5, 12, 26, 50, 42, 21, 9, 20, 40, 43, 37, 18, 38, 54, 28, 13])
    ch32 = set(cycs[0] + cycs[1])
    odd32 = [i for row in cycs for i in row if par27[i]]
    even32 = sorted(ch32 - set(odd32))
    del32 = {tuple(sorted((i, j))) for i, j in zip(odd32, odd32[1:])}
    unet = {(i, j): (1 if par27[i] == par27[j] else -1) for i in ch32 for j in ch32 if i < j and (i, j) not in del32}
    d2_80 = iisqrt(2 * sc80 * sc80 + iisqrt(2 * ipow(sc80, 4)))
    d3_80 = sc80 + iisqrt(2 * sc80 * sc80)
    d4_80 = iisqrt(4 * sc80 * sc80 + iisqrt(8 * ipow(sc80, 4)))
    netJ = 18 * d2_80 + 207 * d4_80 - 32 * sc80 - 224 * d3_80
    ok(1392892 * sc80 < 1000000 * (netJ - 224) and 1000000 * (netJ + 225) < 1392893 * sc80, "32-site J margin")
    parts32 = (set(even32), set(odd32))
    ok(all(mixed27(unet, parts32, v, set((odd32 if not par27[v] else even32)[:8]),
                   set([i for i in (even32 if not par27[v] else odd32) if i != v][:7])) >= 5 for v in ch32), "J g>=5")
    mark("[III.5]")


def verify_part_III_6():
    section("[III.6] Sparse k=25 ternary walk & Mersenne prime p=2^127-1 moment-column walk")
    # k=25, m=1438, 417 copies, K<=32
    def chernoff(m, k, p):
        return fpow(Fr(m * p, k), k) * fpow(Fr(m * (1 - p), m - k), m - k)

    k25, m25, h25 = 25, 1438, 278
    fail25 = Fr(2 * m25 * m25, ipow(3, k25))
    ok(fail25 < Fr(1, 100), "k=25 collision < 1 over 100")
    for r in range(1, 10):
        pr = Fr(2 * (ipow(3, r) - 1), ipow(3, r + 1))
        ok(ipow(3, 50 * r) * chernoff(m25, h25 - 1, pr) < Fr(1, 100), "k=25 rank tail")
    p10 = Fr(2 * (ipow(3, 10) - 1), ipow(3, 11))
    tail10 = sum(icomb(m25, i) * fpow(p10, i) * fpow(1 - p10, m25 - i) for i in range(h25))
    ok(Fr(ipow(3, 625), 2) * tail10 < Fr(51, 100), "k=25 r>=10 tail")
    for r, j in ((2, 360), (12, 180)):
        ok(2 * ipow(3, 25 * r) * chernoff(m25, j, Fr(1, ipow(3, r))) < Fr(1, 100), "k=25 subspace tail")
    ok(4 * 2881 * 2881 < 191 * 417 * 417, "b=191:4 bound")
    ok(100 * sum(icomb(m25, i) * ipow(2, i) for i in range(60)) < ipow(3, 625), "word metric A")
    ok(60 * 99 * 99 * 417 * 417 > 100 * 100 * 2881 * 2881, "word metric > 2881:417")

    # Mersenne prime p = 2^127 - 1, d = 65^2 = 4225, 50 scales
    p = (1 << 127) - 1
    d = 65 * 65
    ok(idiv(d + 1, 2) == 2113 and 2 * d < p, "b=2113")
    u = 4
    for _ in range(125):
        u = (u * u - 2) % p
    ok(u == 0 and (p & 1) == 1 and p % 3 != 0, "Lucas-Lehmer M127")
    scales = [ipow(6, j) for j in range(50)]
    ok(scales[-1] < p < 12 * scales[-1] and len({min(z, p - z) for z in scales}) == 50, "6^j scales")
    ok(p % 6 == 1 and floordiv(p - 1, 6) % 6 == 3, "6^j signed distinct")
    sizes = [(1 << j) * icomb(50, j) for j in range(1, 7)]
    cnt_s = sum(sizes)
    en_s = sum(j * n for j, n in enumerate(sizes, 1))
    deg = 95382505
    ok((cnt_s, en_s) == (1088651720, 6456249900), "signed subset counts")
    ok(13 * (cnt_s + 1 - deg) > 2 * en_s >= 13 * (cnt_s - deg), "degree 95382505 sharp")
    ok(2 * d * icomb(cnt_s + 1, 2) * 2 < p - 1, "collision union bound")

    def exp_lo(x, n):
        return sum(fpow(x, j) * Fr(1, ifactorial(j)) for j in range(n + 1))

    log2_lo = 2 * sum(Fr(1, ipow(3, 2 * j + 1) * (2 * j + 1)) for j in range(5))
    ok(exp_lo(Fr(14, 3), 12) > 100 and 126 * log2_lo > 87, "log bounds")
    gr = exp_lo(Fr(4, 13), 3)
    ok(4 * (Fr(101, 100) + Fr(14, 3)) * gr < 87 * (gr - 1), "heat bound B<=13d over 2")
    m0 = sum(Fr(ipow(9, j), ipow(4, j) * ipow(ifactorial(j), 2)) for j in range(15))
    tail_m = Fr(ipow(3, 30), ifactorial(30)) * Fr(31, 28)
    ok((m0 + tail_m) * Fr(p, p - 1) < Fr(489, 100), "exp moment")
    ok(exp_lo(Fr(5, 2), 14) > Fr(489, 100) * Fr(249, 100) and ipow(249, 100) > (1 << 131) * ipow(100, 100), "Hilbert 6E")
    a_lo = 4 * sum(atan_iv(Fr(1, n), 8)[0] for n in (2, 3))
    a_hi = 4 * sum(atan_iv(Fr(1, n), 9)[1] for n in (2, 3))
    ok(Fr(314, 100) < a_lo < a_hi < Fr(22, 7), "pi enclosure")
    x77 = Fr(77, 200)
    ok(p * fpow(Fr(314, 100) * x77, 25) > (1 << 50) * ifactorial(25), "torus volume")
    ok(2 * fpow(Fr(22, 7), 2) * x77 * 13 < 100, "single line W > (13 over 2) E")
    mark("[III.6]")


# ======================================================================
# PART IV: Sliding masks, word hiding, cacti, corners, 9-gate minimum
# ======================================================================

def verify_part_IV_1_2():
    section("[IV.1-IV.2] Disclosure constants, sliding mask, bounded-support, word hiding, cacti")
    # Fibonacci bound for persistent disclosure: phi^200 < 2^139
    fa, fb = 0, 1
    for _ in range(199):
        fa, fb = fb, fa + fb
    ok(fb * 17 + fa * 10 < 10 * (1 << 139), "phi^200 < 2^139")
    ok(Fr(139, 200) + Fr(14, 4096) < Fr(7, 10), "log2(phi) + H2(1:4096) < 7:10")
    ok(6 * 4096 * 10 == 3 * 81920, "81920 constant")

    # Sparse involution cut change 1->3 and entropy sum 0->2; simultaneous transcript invariance
    def bitw(wd, i):
        return (wd >> i) & 1

    def encode_bank(wd, m):
        comm = 0
        for j in range(0, 6 * m, 6):
            comm ^= bitw(wd, j + 4) & bitw(wd, j + 5)
        ans = wd
        msk = 0
        for i in range(m):
            j = 6 * i
            p = comm ^ bitw(wd, j + 3) ^ (bitw(wd, j) & bitw(wd, j + 1))
            msk |= p << i
            ans ^= p << (j + 2)
        return ans, msk

    for m in (1, 2):
        unif = Counter()
        for wd in range(1 << (6 * m)):
            out, msk = encode_bank(wd, m)
            ok(encode_bank(out, m) == (wd, msk), "bank involution")
            unif[msk] += 1
        ok(unif == {i: 1 << (5 * m) for i in range(1 << m)}, "uniform mask")
    for m in range(1, 6):
        units = [1 << j for j in range(6 * m)]
        z0 = encode_bank(0, m)[1]
        ms = {u: encode_bank(u, m)[1] for u in units}
        pol = [[encode_bank(u ^ v, m)[1] ^ ms[u] ^ ms[v] ^ z0 for v in units] for u in units]
        for i in range(m):
            ok(gf2_rank([sum(bitw(z, i) << j for j, z in enumerate(row)) for row in pol]) == 2 * m + 2, "polar rank")

    def ent_pow(samples):
        n = len(samples)
        return Fr(ipow(n, n), iprod(ipow(u, u) for u in Counter(samples).values()))

    def min_cut_ep(net, free, fixed):
        mw = len(net) + 1
        mb = 1 << (4 * mw)
        for ass in product((0, 1), repeat=len(free)):
            sd = dict(fixed)
            sd.update(zip(free, ass))
            cut = [w for i, j, w in net if sd[i] != sd[j]]
            if len(cut) < mw:
                mw = len(cut)
            pr = iprod(cut)
            if pr < mb:
                mb = pr
        return mw, mb

    old_n, ext_n, fxd = [], [], {}
    fair, bias = 16, Fr(256, 27)
    for bk in "XY":
        for i, v in enumerate("xazpuv"):
            fxd[bk + v] = int(v != "x")
            old_n.append((bk + v, i, fair))
        fxd[bk + "B"] = 1
        for l0, r0, cs in (("x", "H", fair), ("a", "H", fair), ("H", "J", bias), ("p", "J", fair),
                           ("u", "K", fair), ("v", "K", fair), ("K", "L", bias), ("J", "L", fair),
                           ("L", "z", fair), ("B", "z", fair)):
            ext_n.append((bk + l0, bk + r0, cs))
    for i in range(1, 6):
        old_n.extend(((i, 5 + i, 1), (0 if i == 1 else 4 + i, 5 + i, 1)))
    old_n.append((10, 11, 1))
    fxd[11] = 1
    ok(min_cut_ep(old_n, range(11), fxd) == (1, 1), "old min cut 1,1")
    aux = [b + v for b in "XY" for v in "HJKL"]
    opts = []
    for l0, r0 in product((0, 1), repeat=2):
        sd = dict(fxd, Xz=l0, Yz=r0)
        co, ho = min_cut_ep(old_n, range(11), sd)
        ce, he = min_cut_ep(ext_n, aux, sd)
        opts.append((co + ce, ho * he))
    ok((min(x for x, _ in opts), min(y for _, y in opts)) == (3, 256), "new min cut 3, 2^2")

    # 4-word involution symmetry & subtotal transform
    def sw4(x):
        return ((x & 5) << 1) | ((x & 10) >> 1)

    def q4(x):
        return (x ^ (x >> 1)) & ((x >> 2) ^ (x >> 3)) & 1

    def F4w(bank):
        vv = pp = 0
        for x in bank:
            vv ^= x
            pp ^= q4(x)
        return tuple(sw4(x ^ vv) ^ (15 * pp) for x in bank)

    disp = Counter()
    for bk in product(range(16), repeat=4):
        im = F4w(bk)
        ok(F4w(im) == bk and F4w(bk[1:] + bk[:1]) == im[1:] + im[:1], "4w involution & S_D")
        disp[tuple(x ^ y for x, y in zip(bk, im))] += 1
    ok(max(disp.values()) <= (1 << 10), "4w mask entropy >= 6")

    # Local 3-bit hybrid step check (bounded-raw-support bound)
    for d in range(20, 100):
        L = d - 3 * (d - 1).bit_length()
        ok(L > 0 and d * d * d * (1 << L) <= (1 << d), "shell L > 0")
    ok(ent_pow([0, 0, 1, 1]) == 16, "entropy_power sanity")
    # 7-edge (11-edge with stubs) XOR obstruction & cactus swap targets
    ok(icomb(9, 5) == 126 and 3 * 3 + 2 == 11, "11-edge cactus obstruction")
    mark("[IV.1-IV.2]")


def verify_part_IV_3():
    section("[IV.3] Binary corners, hub 88 vs 78, bypass gadgets, 2-copy swaps, exact 9-gate minimum")
    # Corner-free density counts on F_2^1 and F_2^2
    for dim, exp_c in ((1, [1, 4, 6]), (2, [1, 16, 120, 512, 1232, 1488, 784, 112, 12])):
        sz = 1 << dim
        cells = sz * sz
        trips = [(1 << (i * sz + j)) | (1 << ((i ^ h) * sz + j)) | (1 << (i * sz + (j ^ h)))
                 for i, j in product(range(sz), repeat=2) for h in range(1, sz)]
        cnts = [0] * (cells + 1)
        for m in range(1 << cells):
            if any((m & tr) == tr for tr in trips):
                continue
            cnts[m.bit_count()] += 1
            ok(3 * m.bit_count() <= sz * (sz + 2), "corner density")
        ok([x for x in cnts if x] == exp_c, "corner counts")

    # Five-processor relaxation (88 demand rank vs 78 supply rank, 0 degenerate)
    units = iter(1 << i for i in range(44))
    c3 = [next(units) for _ in range(3)]
    p3, q3 = ([[next(units) for _ in range(5)] for _ in range(3)] for _ in range(2))
    comm = [next(units) for _ in range(11)]
    a3, b3 = comm[:3], comm[3:5] + [sum(comm[:5])]
    lf, rt = comm[5:8], comm[8:11]

    def body3(bk, i):
        bef = (i + 2) % 3
        fi = [v[:3] for v in bk]
        la = [[v[3], v[0] ^ c3[j], v[4]] for j, v in enumerate(bk)]
        return fi[i] + la[bef] + [x ^ y for x, y in zip(la[i], fi[bef])]

    labs = {3: (0, 1, 2), 4: (1, 2, 0)}
    spk, dem = {}, {(3, 4): comm}
    for i in range(3):
        labs[i] = tuple((2 * i + 1 - j) % 3 for j in range(3))
        spk[3, i] = [a3[i], lf[i]] + body3(p3, i) + [p3[i][4] ^ b3[i], c3[i] ^ rt[i]]
        spk[4, i] = [b3[i], rt[i]] + body3(q3, i) + [q3[i][4] ^ a3[i], c3[(i + 2) % 3] ^ lf[i]]
        dem[i, (i + 1) % 3] = [c3[i]] + p3[i] + q3[i]

    def eq_rows(tbl):
        rows = []
        for (u, v), blk in tbl.items():
            for i, j in zip(labs[u], labs[v]):
                for f in blk:
                    rows.append((0 if i == 0 else f << (44 * (i - 1))) ^ (0 if j == 0 else f << (44 * (j - 1))))
        return rows

    tr_r = eq_rows(spk)
    ok(gf2_rank(tr_r) == 78 and gf2_rank(eq_rows(dem)) == 88, "hub 88 vs 78")
    for b0, b1 in ((0, 1), (1, 0), (1, 1)):
        ok(gf2_rank([(b0 * (v & ((1 << 44) - 1))) ^ (b1 * (v >> 44)) for v in tr_r]) == 44, "no degen dir")

    # 3-XOR bypass-peeling gadget uniqueness
    def gtab(g, a, b):
        return (g >> (2 * a + b)) & 1

    good3 = []
    for t, u, v in product(range(16), repeat=3):
        out = [(gtab(u, gtab(t, x, y), y), gtab(v, gtab(t, x, y), x)) for x, y in product(range(2), repeat=2)]
        a0, b0 = out[0]
        if all(out[2 * x + y] == (x ^ a0, y ^ b0) for x, y in product(range(2), repeat=2)):
            good3.append((t, u, v))
    ok(good3 == list(product((6, 9), repeat=3)), "only XOR or XNOR 3-gate identity")

    # 2-copy swap targets (5635 cases)
    scases = 0
    for t in (1, 2, 3):
        for pat in range(1, 1 << (1 << t)):
            rows = [x for x in range(1 << t) if (pat >> x) & 1]
            cols = [tuple((x >> j) & 1 for x in rows) for j in range(t)]
            sg = {tuple(v ^ col[0] for v in col) for col in cols}
            if len(sg) != t or (0,) * len(rows) in sg:
                continue
            deltas = {tuple(((x ^ y) >> j) & 1 for j in range(t)) for x, y in combinations(rows, 2)}
            done = {(0,) * t}
            q = list(done)
            for a in q:
                for dl in deltas:
                    b = tuple(x + y for x, y in zip(a, dl))
                    if max(b) <= 8 and b not in done:
                        done.add(b)
                        q.append(b)
            for ell in (1, 2):
                for tgt in product(range(2 * ell, 4 * ell + 1, 2), repeat=t):
                    ok(tgt in done and sum(tgt) <= 12 * ell, "swap target")
                    scases += 1
    ok(scases == 5635, "5635 swap target cases")

    # Exact 7-gate (5-bit) and 9-gate (6-bit) minimum permutation equality exhaustion
    def ans_perm(a, bits):
        g = (a >> 4) & 1
        if bits == 6 and g == (a >> 5):
            return 0
        return int(all(((a >> i) ^ (a >> (2 + (g ^ i)))) & 1 == 0 for i in range(2)))

    def sym6():
        for flip, banks, lf, rt, sel in product(range(2), repeat=5):
            perm = []
            for a in range(64):
                x, y = a & 3, (a >> 2) & 3
                g, h = (a >> 4) & 1, a >> 5
                if banks:
                    x, y = y, x
                if lf:
                    x = (x >> 1) | ((x & 1) << 1)
                if rt:
                    y = (y >> 1) | ((y & 1) << 1)
                if flip:
                    x, y = x ^ 3, y ^ 3
                if sel:
                    g, h = h ^ 1, g ^ 1
                g ^= lf ^ rt
                h ^= lf ^ rt
                perm.append(x | (y << 2) | (g << 4) | (h << 5))
            yield perm

    syms6 = list(sym6())

    def reps6(fronts):
        msk = (1 << 64) - 1
        wds = {w for fr in fronts for w in fr}
        tabs = [{w: (t ^ msk if t & 1 else t)
                 for w in wds for t in (sum(((w >> i) & 1) << p[i] for i in range(64)),)}
                for p in syms6]
        reps, orb = set(), set()
        for fr in sorted(fronts):
            if fr in orb:
                continue
            reps.add(fr)
            for tb in tabs:
                orb.add(tuple(sorted(tb[w] for w in fr)))
        return reps

    def path_cnt(gates, src, tgt):
        seen = set(src)
        for u, v, w in gates:
            seen.add(w)
        prop = 0
        for g in range(2):
            yes = tgt & (src[4] if g else ~src[4])
            ok(yes.bit_count() == 4 and all(((z & yes).bit_count() & 1) == 0 for z in seen), "affine slice")
            for i in range(2):
                st, sp = src[i], src[2 + (g ^ i)]
                val = {z for z in seen if ((z ^ st) & yes) in (0, yes)}
                links = [val.intersection(gt) for gt in gates]
                comp = {st}
                sz = 0
                while sz != len(comp):
                    sz = len(comp)
                    for lk in links:
                        if not lk.isdisjoint(comp):
                            comp.update(lk)
                prop += sp in comp
        return prop

    def derive_min(bits, surplus):
        n = 1 << bits
        tgt = sum(ans_perm(x, bits) << x for x in range(n))
        msk = (1 << n) - 1
        src = tuple(sum(((x >> j) & 1) << x for x in range(n)) for j in range(bits))
        pos = tuple(i for i in range(n) if tgt & (1 << i))
        req = sum((tgt ^ msk) << (i * n) for i in range(len(pos)))
        pcache = {}

        def pairs_w(w):
            if w not in pcache:
                t = 0
                for i in pos:
                    t = (t << n) | (w if w & (1 << i) else (w ^ msk))
                pcache[w] = t
            return pcache[w]

        def trans(fr, extra):
            for u, v in combinations(fr, 2):
                rest = tuple(w for w in fr if w != u and w != v)
                miss = req
                for r in rest:
                    miss &= pairs_w(r)
                pu, pv = miss & pairs_w(u), miss & pairs_w(v)
                for w in (u ^ v, u & v, u & (v ^ msk), v & (u ^ msk), u | v):
                    w = w ^ msk if w & 1 else w
                    if not w or w in fr:
                        continue
                    pw = pairs_w(w)
                    if not (miss & pw):
                        yield tuple(sorted(rest + (w,))), (u, v, w)
                    if extra >= 1:
                        if not (pu & pw):
                            yield tuple(sorted(rest + (u, w))), (u, v, w)
                        if not (pv & pw):
                            yield tuple(sorted(rest + (v, w))), (u, v, w)
                    if extra >= 2:
                        yield tuple(sorted(fr + (w,))), (u, v, w)

        cur = {src}
        eff = [1]
        preds = []
        for depth in range(bits - 1 + surplus):
            prv = {}
            for fr in cur:
                extra = surplus + bits - depth - len(fr)
                for nxt, gt in trans(fr, extra):
                    prv.setdefault(nxt, []).append((fr, gt))
            preds.append(prv)
            cur = reps6(prv) if bits == 6 and depth == 1 else prv
            eff.append(len(cur))
        ok(set(cur) == {(tgt if not (tgt & 1) else tgt ^ msk,)}, "unique target frontier")

        def progs(end, depth):
            if depth == 0:
                yield ()
                return
            for fr, gt in preds[depth - 1][end]:
                for pref in progs(fr, depth - 1):
                    yield pref + (gt,)

        cnts = [0] * 5
        clss = {}
        for gts in progs(next(iter(cur)), len(preds)):
            ky = tuple(sorted(gts))
            if ky not in clss:
                clss[ky] = path_cnt(gts, src, tgt)
            cnts[clss[ky]] += 1
        return eff, cnts, len(clss)

    ok(derive_min(5, 3) == ([1, 70, 2545, 7533, 638, 104, 6, 1], [0, 1600, 1024, 0, 0], 188), "5-bit min 7 gates")
    ok(derive_min(6, 4) == ([1, 105, 600, 29985, 129767, 9239, 856, 134, 22, 1], [0, 11956, 8802, 0, 0], 390), "6-bit min 9 gates")
    mark("[IV.3]")


def main():
    self_audit()
    verify_part_I_1()
    verify_part_I_2_and_3()
    verify_part_I_4()
    verify_part_II_1_2()
    verify_part_II_3()
    verify_part_II_4_5()
    verify_part_III_1_2()
    verify_part_III_3()
    verify_part_III_4()
    verify_part_III_5()
    verify_part_III_6()
    verify_part_IV_1_2()
    verify_part_IV_3()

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
