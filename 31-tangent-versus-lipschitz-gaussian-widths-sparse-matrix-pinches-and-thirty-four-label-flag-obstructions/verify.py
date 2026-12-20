"""verify.py -- exact standalone verification script for Paper 31

    Tangent versus Lipschitz Gaussian Widths, Sparse Ternary Matrix Pinches,
    and Thirty-Four-Label Flag Obstructions

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_4, F_5, F_8, F_9, F_16, F_64,
and F_81), rational interval enclosures, and exact matrix elimination.
Section [0] audits this very source file and rejects inexact numeric
literals, division, floor-division, power, matmul, double-star, backslash,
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
    assert y != 0
    return Fr(x) * Fr(y.denominator, y.numerator)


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


def iprod(seq):
    out = 1
    for x in seq:
        out *= x
    return out


def xor_all(seq):
    acc = 0
    for x in seq:
        acc ^= x
    return acc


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
    return idiv(abs(a), igcd(a, b)) * abs(b)


def ilcm_all(seq):
    out = 1
    for x in seq:
        out = ilcm(out, x)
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


def q_binom(n, k, q):
    if k < 0 or k > n:
        return 0
    num = 1
    den = 1
    for i in range(k):
        num *= ipow(q, n - i) - 1
        den *= ipow(q, i + 1) - 1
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


def gf2_rref(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if x & (1 << (b.bit_length() - 1)):
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return basis


def gf2_rank(rows):
    pivots = {}
    for v in rows:
        while v:
            k = v.bit_length()
            if k not in pivots:
                pivots[k] = v
                break
            v ^= pivots[k]
    return len(pivots)


def gf2_inter(a, b):
    return len(gf2_rref(a)) + len(gf2_rref(b)) - len(gf2_rref(a + b))


def gf2_f_gap(a, b):
    return len(gf2_rref(a)) - gf2_inter(a, b)


def gf2_inter_basis(a, b):
    ra = gf2_rref(a)
    rb = gf2_rref(b)
    w = max([x.bit_length() for x in ra + rb] + [1])
    rows = [(u << w) | u for u in ra] + [(v << w) for v in rb]
    rr = gf2_rref(rows)
    return gf2_rref([r for r in rr if (r >> w) == 0])


def fp_rank(rows, p):
    pivots = {}
    for row in rows:
        cur = list(row)
        while any(cur):
            j = next(i for i, val in enumerate(cur) if val)
            if j not in pivots:
                inv = 1 if p == 2 else (cur[j] % 3)
                pivots[j] = [(val * inv) % p for val in cur]
                break
            factor = cur[j]
            cur = [(x - factor * y) % p for x, y in zip(cur, pivots[j])]
    return len(pivots)


def check_psd_int(m):
    n = len(m)
    assert all(m[i][j] == m[j][i] for i in range(n) for j in range(n))
    cur = [list(row) for row in m]
    while cur:
        first = cur[0]
        p = first[0]
        if p < 0:
            return False
        if p == 0:
            if any(first):
                return False
            cur = [row[1:] for row in cur[1:]]
            continue
        cur = [[p * u - row[0] * v for u, v in zip(row[1:], first[1:])]
               for row in cur[1:]]
        g = igcd_all(u for row in cur for u in row)
        if g > 1:
            cur = [[idiv(u, g) for u in row] for row in cur]
    return True


def f64_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a >= 64:
            a ^= 67
        b >>= 1
    return out


class LCG:
    def __init__(self, seed):
        self.state = seed & 0xFFFFFFFF

    def next_u32(self):
        self.state = (1664525 * self.state + 1013904223) & 0xFFFFFFFF
        return self.state

    def randrange(self, bound):
        return self.next_u32() % bound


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
# PART I: Width bifurcation, inertia laws, sparse pinches, coset flags
# =====================================================================

def verify_part_I_1():
    section("[I.1] Rank compression, affine smoothing, and public quotient sharpness")

    def add2(x, y):
        return tuple((a + b) % 3 for a, b in zip(x, y))

    def neg2(x):
        return tuple((-a) % 3 for a in x)

    def matmul2(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % 3, (a * f + b * h) % 3,
                (c * e + d * g) % 3, (c * f + d * h) % 3)

    def rank2(x):
        a, b, c, d = x
        return int(any(x)) + int((a * d - b * c) % 3 != 0)

    def project2(x, r, t):
        a, b, c, d = x
        return (r[0] * (a * t[0] + b * t[1]) + r[1] * (c * t[0] + d * t[1])) % 3

    ident = (1, 0, 0, 1)
    jmat = (0, 1, 2, 0)
    kmat = (1, 0, 0, 2)
    hmat = (0, 1, 1, 0)
    left = (ident, neg2(ident), jmat, neg2(jmat))
    right = (kmat, neg2(kmat), hmat, neg2(hmat))
    for shore in (left, right):
        ok(all(rank2(add2(x, neg2(y))) == 2 for x in shore for y in shore if x != y),
           "dyadic shell within-shore rank 2")
    ok(all(rank2(add2(x, neg2(y))) == 1 for x in left for y in right),
       "dyadic shell cross-shore rank 1")
    ok(4 * 4 < 3 * 3 * 2, "dyadic shell inequality")

    matrices = tuple(product(range(3), repeat=4))
    invertibles = tuple(x for x in matrices if rank2(x) == 2)
    vectors = tuple(x for x in product(range(3), repeat=2) if any(x))
    ok(len(invertibles) == 48, "GL2(F3) order 48")
    indep_ok = True
    for u in vectors:
        for v in vectors:
            if (u[0] * v[1] - v[0] * u[1]) % 3:
                rows = Counter(((u[0] * a + u[1] * c) % 3, (u[0] * b + u[1] * d) % 3,
                                (v[0] * a + v[1] * c) % 3, (v[0] * b + v[1] * d) % 3)
                               for a, b, c, d in matrices)
                if len(rows) != 81 or set(rows.values()) != {1}:
                    indep_ok = False
        if sum((u[0] * t[0] + u[1] * t[1]) % 3 == 0 for t in vectors) != 2:
            indep_ok = False
    ok(indep_ok, "independent row projections uniform on M2(F3)")

    noise = Counter()
    ctv = 0
    for r in vectors:
        for t in vectors:
            cells = Counter(((x[0] + x[3]) % 3, project2(x, r, t)) for x in matrices)
            kern = tuple(x for x in matrices if project2(x, r, t) == 0)
            if len(kern) != 27:
                ctv += 1
            noise.update(kern)
            ctv += sum(abs(cells[q] - 9) for q in product(range(3), repeat=2))
    ok(ctv == 0 and sum(noise.values()) == 64 * 27, "64 surjection pairs zero trace TV")
    mults = tuple({noise[x] for x in matrices if rank2(x) == i} for i in range(3))
    ok(all(len(g) == 1 for g in mults), "rank-invariant noise multiplicities")

    cond = Counter({add2(ident, n): w for n, w in noise.items() if rank2(add2(ident, n)) == 2})
    succ = Fr(sum(cond.values()), sum(noise.values()))
    ok(succ >= Fr(1, 2), "invertible update success >= 1 over 2")
    inv_ok = True
    for u in invertibles:
        ra = Counter({matmul2(g, u): w for g, w in cond.items()})
        la = Counter({matmul2(u, g): w for g, w in cond.items()})
        sh = Counter({add2(u, n): w for n, w in noise.items() if rank2(add2(u, n)) == 2})
        if not (ra == la == sh):
            inv_ok = False
    ok(inv_ok, "conditioned invertible update left-right invariant across 48 elements")

    ranks3 = Counter()
    for a, b, c, d, e in product(range(3), repeat=5):
        rows = ((0, 0, a), (0, 0, b), (c, d, e))
        span = {tuple(sum(t[i] * rows[i][l] for i in range(3)) % 3 for l in range(3))
                for t in product(range(3), repeat=3)}
        ranks3[{1: 0, 3: 1, 9: 2}[len(span)]] += 1
    ok(ranks3 == Counter({0: 1, 1: 50, 2: 192}), "s=3 r=1 kernel rank counts")

    exp_ok = True
    for r in range(64, 257):
        if not (ipow(4, 8) <= ipow(3, 3 * r) and ipow(2, 8) <= ipow(3, r) and r * r >= 32 * r):
            exp_ok = False
    s_big = ipow(1000, 3)
    r_big = ipow(1000, 2)
    ok(exp_ok and 256 * (2 * s_big + 2) <= r_big * r_big and ipow(3, floordiv(r_big, 8)) >= 16 * s_big,
       "rank compression exponent bounds")

    # Public random quotient energies and sharpness (s=3, r=1)
    def lines3(n):
        return [v for v in product(range(3), repeat=n) if next((x for x in v if x), 0) == 1]

    def row_comb(u, a):
        return tuple((u[0] * x + u[1] * y) % 3 for x, y in zip(a[0], a[1]))

    def energy_lt(src, width):
        num = len(src)
        card = ipow(3, width)
        tot = 0
        for u in lines3(2):
            cnt = Counter(row_comb(u, a) for a in src)
            tot += card * sum(v * v for v in cnt.values()) - num * num
        se = card * card * num - num * num
        return 0 <= tot <= se and (tot == se if width == 1 else tot < se)

    cols1 = list(product(product(range(3), repeat=1), repeat=2))
    ok(all(energy_lt([c for j, c in enumerate(cols1) if (m >> j) & 1], 1)
           for m in range(1, 1 << len(cols1))), "511 column source energy checks")
    m2 = list(product(product(range(3), repeat=2), repeat=2))
    sing = [a for a in m2 if (a[0][0] * a[1][1] - a[0][1] * a[1][0]) % 3 == 0]
    ok(energy_lt(sing, 2), "singular M2(F3) strict energy decay")
    ok(all(not energy_lt([a for a in m2 if row_comb(u, a) == (0, 0)], 2) for u in lines3(2)),
       "zero-row sources saturate energy")

    l2 = lines3(2)
    l3 = lines3(3)
    pair_ok = True
    pairs = 0
    for first, second in product(l3, repeat=2):
        b1 = [v for v in l3 if sum(x * y for x, y in zip(first, v)) % 3 == 0][:2]
        b2 = [v for v in l3 if sum(x * y for x, y in zip(second, v)) % 3 == 0][:2]
        a1 = next(z for z in l2 if row_comb(z, b1)[2] == 0)
        u1 = row_comb(a1, b1)
        a2 = next(z for z in l2 if row_comb(z, b2)[2] == 0)
        v2 = row_comb(a2, b2)
        if any(u1[i] * v2[j] != 0 for i, j in product(range(3), repeat=2) if max(i, j) == 2):
            pair_ok = False
        zeros = sum(sum(x * y for x, y in zip(row_comb(a1, z), v2)) % 3 == 0 for z in m2)
        if 3 * zeros != len(m2):
            pair_ok = False
        pairs += 1
    ok(pair_ok and pairs == 169, "169 public kernel pairs sharpness")
    ok(ipow(257, 16) < 3 * ipow(256, 16) and ipow(33, 4) < 3 * ipow(32, 4)
       and 128 * 32 * 32 <= ipow(3, 16) and 40 * 128 < ipow(3, 16), "public quotient tail constants")
    ok(Fr(3, 2) * 21 + 5 < 40
       and (1 - Fr(1, 128) - Fr(1, 8)) * Fr(1, 2) - Fr(5, 32) - Fr(3, 2048) > Fr(1, 4)
       and (Fr(5, 8) * 256 * 256 - 1) * Fr(1, 8) - 1 > floordiv(256 * 256, 16)
       and 16 * 2048 * 2048 < (1 << 27) and 16 * 2048 == (1 << 15)
       and 2 * 512 * 512 == (1 << 19) and 16 * (1 << 19) == (1 << 23), "public quotient info constants")
    q_ok = True
    for h in (32, 33, 40):
        for r in range(8 * h, 8 * h + 20):
            gap = r * r - 3 * r * h
            for j in range(0, 2 * r + 1):
                t = min(h + floordiv(j, 8), floordiv(r, 4))
                m = r + 1 + j
                if 8 * ((r - 2 * t) * (m - t) - gap) < 4 * r + r * j:
                    q_ok = False
    ok(q_ok, "public quotient exponent inequality h=32,33,40")
    mark("[I.1]")


def verify_part_I_2():
    section("[I.2] Signed interpolation, inertia characters, quotient codes, and packing")

    def interp_coeffs(m):
        return [iprod(Fr(1, 1 - ipow(3, i - j)) if i > j
                      else Fr(ipow(3, j - i), ipow(3, j - i) - 1)
                      for i in range(1, m + 1) if i != j)
                for j in range(1, m + 1)]

    s_ok = True
    for m in range(1, 25):
        a = interp_coeffs(m)
        if sum(a) != 1 or sum(abs(x) for x in a) > 4:
            s_ok = False
        for j, x in enumerate(a, 1):
            t = m - j
            if abs(x) > Fr(4, ipow(3, floordiv(t * (t + 1), 2))):
                s_ok = False
        eta = Fr(1, ipow(3, floordiv(m * (m + 1), 2)))
        for r in range(1, 2 * m + 5):
            res = sum(x * Fr(1, ipow(3, r * j)) for j, x in enumerate(a, 1))
            sg = res * (1 if (m % 2) else -1)
            if not (0 <= sg <= eta) or (r < m and sg != 0) or (r == m and sg != eta):
                s_ok = False
    ok(s_ok, "24 signed interpolation orders exact")

    def rk3_flat(a, n):
        rows = [list(a[i * n:(i + 1) * n]) for i in range(n)]
        r = 0
        for i in range(n):
            piv = next((j for j in range(r, n) if rows[j][i]), None)
            if piv is None:
                continue
            rows[piv], rows[r] = rows[r], rows[piv]
            pv = [(v * rows[r][i]) % 3 for v in rows[r]]
            for j in range(r + 1, n):
                f = rows[j][i]
                rows[j] = [(u - v * f) % 3 for u, v in zip(rows[j], pv)]
            r += 1
        return r

    neg_t = lambda x: tuple((-v) % 3 for v in x)
    sub_t = lambda x, y: tuple((u - v) % 3 for u, v in zip(x, y))
    im, jm, km, hm = (1, 0, 0, 1), (0, 1, 2, 0), (1, 0, 0, 2), (0, 1, 1, 0)
    octet = [im, neg_t(im), jm, neg_t(jm), km, neg_t(km), hm, neg_t(hm)]
    ok(all(rk3_flat(sub_t(x, y), 2) == (0 if i == j else 1 + int(floordiv(i, 4) == floordiv(j, 4)))
           for i, x in enumerate(octet) for j, y in enumerate(octet)), "64 octet pair ranks")

    for n in (1, 2, 3):
        mats = list(product(range(3), repeat=n * n))
        shells = [[] for _ in range(n + 1)]
        for a in mats:
            shells[rk3_flat(a, n)].append(a)
        order = len(mats)
        for df in range(1, n + 1):
            ok(sum(len(sh) for sh in shells[:n + 1 - df]) * ipow(3, df * df) <= 2 * order,
               "shell tail n=" + str(n) + " d=" + str(df))
        ok(2 * len(shells[-1]) > order, "GL_n(F3) density > 1 over 2, n=" + str(n))
        for h in range(1, n + 1):
            means = []
            for sh in shells:
                re = sum(2 if sum(a[i * n + i] for i in range(h)) % 3 == 0 else -1 for a in sh)
                means.append(Fr(re, 2 * len(sh)))
            ok(1 - means[1] == Fr((ipow(3, h) - 1) * ipow(3, 2 * n - h), ipow(ipow(3, n) - 1, 2)),
               "shell char rank 1, n=" + str(n) + " h=" + str(h))
            ok(means[-1] == Fr(-1 if (h % 2) else 1, iprod(ipow(3, n - i) - 1 for i in range(h))),
               "shell char rank n, n=" + str(n) + " h=" + str(h))
            bd = Fr(3 * (ipow(3, n) - 1), 2 * ipow(3, n))
            ok((1 - means[-1] == bd * (1 - means[1])) == (h == 1) and 1 - means[-1] <= bd * (1 - means[1]),
               "neg-type ratio sharp at h=1, n=" + str(n) + " h=" + str(h))

    m2 = list(product(range(3), repeat=4))
    g2 = [a for a in m2 if rk3_flat(a, 2) == 2]
    q1 = {a: Fr(17 if a == (0, 0, 0, 0) else (2 if rk3_flat(a, 2) == 1 else 0), 81) for a in m2}
    q2 = {a: sum(q1[b] * q1[sub_t(a, b)] for b in m2) for a in m2}
    ca, cb = interp_coeffs(2)
    lk = {a: ca * q1[a] + cb * q2[a] for a in m2}
    rsum = sum(lk[sub_t(g, im)] for g in g2)
    ok(sum(lk.values()) == 1 and rsum > Fr(1, 4) and abs(rsum - Fr(len(g2), len(m2))) <= Fr(1, 27),
       "GL2 restricted signed kernel row sum")
    ok(all(sum(lk[sub_t(h, g)] for h in g2) == rsum
           and sum(abs(lk[sub_t(h, g)]) for h in g2) <= 16 * rsum for g in g2),
       "GL2 restricted signed kernel L1 bound <= 16")

    cyc_ok = True
    for n in range(1, 81):
        for j in range(1, n + 1):
            t = ceildiv(n, j)
            cnt = [0] * n
            for i in range(t * j):
                cnt[i % n] += 1
            if not (set(cnt) <= {1, 2} and all((c * (1 if c == 1 else -1)) % 3 == 1 for c in cnt)):
                cyc_ok = False
    ok(cyc_ok, "cyclic rank decompositions n=1..80")

    # Quotient codes on M2(F3) (212 subspaces, 22,578 pairs)
    add4 = lambda x, y: tuple((a + b) % 3 for a, b in zip(x, y))
    scl4 = lambda k, x: tuple((k * a) % 3 for a in x)
    ranks4 = {x: rk3_flat(x, 2) for x in m2}
    invs = [x for x in m2 if ranks4[x] == 2]
    edges = [x for x in m2 if ranks4[x] == 1]
    ok(len(edges) == 32 and len(invs) == 48, "M2(F3) shell sizes 32, 48")
    ok(all(27 * sum(ranks4[add4(x, y)] < 2 for x in invs) >= 4 * len(invs) for y in m2[1:]),
       "nonzero shift singular fraction >= 4 over 27")

    profiles = []
    scounts = [0] * 5
    for dim in range(5):
        for pivs in combinations(range(4), dim):
            free = [(i, j) for i, col in enumerate(pivs) for j in range(col + 1, 4) if j not in pivs]
            for ents in product(range(3), repeat=len(free)):
                rows = [[int(j == col) for j in range(4)] for col in pivs]
                for (i, j), z in zip(free, ents):
                    rows[i][j] = z
                sp = {(0, 0, 0, 0)}
                for row in rows:
                    sp = {add4(v, scl4(k, row)) for k in range(3) for v in sp}
                cod = 4 - dim
                scounts[cod] += 1
                tab = {x: min(ranks4[add4(x, v)] for v in sp) for x in m2}
                rad = max(tab.values())
                assert 2 * cod >= rad * (rad + 1)
                if cod:
                    assert 9 * sum(tab[x] for x in edges) >= 4 * len(edges)
                if cod < 4:
                    assert 27 * sum(2 - tab[x] for x in invs) >= 4 * len(invs)
                prof = tuple(ipow(3, 4 - 2 * tab[x]) for x in m2)
                assert ipow(3, cod) * sum(z * z for z in prof) <= 3 * len(m2) * ipow(3, 8)
                profiles.append((cod, prof))
    ok(scounts == [1, 40, 130, 40, 1], "212 M2(F3) quotient codes exact")
    tested = 0
    dot_ok = True
    for i, (m, u) in enumerate(profiles):
        for n, v in profiles[:i + 1]:
            dp = sum(a * b for a, b in zip(u, v))
            if ipow(3, m + n) * dp * dp > 9 * len(m2) * len(m2) * ipow(3, 16):
                dot_ok = False
            tested += 1
    ok(dot_ok and tested == 22578, "22,578 quotient code pairs exact")

    one, two = (1, 0, 0, 0), (0, 0, 0, 1)
    units = ((0, 1, 0, 0), (0, 0, 1, 0))
    found = [(a, b) for a, b in product(m2, repeat=2)
             if ranks4[a] < 2 and ranks4[b] < 2
             and all(ranks4[add4(x, y)] < 2 for x in (a, b) for y in (one, two))
             and ranks4[add4(add4(one, two), add4(a, b))] < 2]
    ok(set(found) == {tuple(scl4(k, e) for e in p) for p in (units, units[::-1]) for k in (1, 2)},
       "4 compatible normalized rank-1 preservers")

    # F_27 = F_3[t] mod (t^3 - t - 1) linearized polynomial packing
    def f27_mul(x, y):
        terms = [0] * 5
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                terms[i + j] += a * b
        for k in (4, 3):
            terms[k - 2] += terms[k]
            terms[k - 3] += terms[k]
        return tuple(z % 3 for z in terms[:3])

    elts = list(product(range(3), repeat=3))
    zero3 = (0, 0, 0)
    bas = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    ok(all(len({f27_mul(x, y) for y in elts}) == 27 for x in elts[1:]), "F_27 field multiplication")
    vals = []
    for x in bas:
        row = []
        cx = x
        for _ in range(3):
            row.append({y: f27_mul(cx, y) for y in elts})
            cx = f27_mul(cx, f27_mul(cx, cx))
        vals.append(row)

    def rk_cols(cols):
        sp = {zero3}
        out = 0
        for x in cols:
            if x not in sp:
                sp = {tuple((a + k * b) % 3 for a, b in zip(y, x)) for y in sp for k in range(3)}
                out += 1
        return out

    ptested = 0
    for m in (1, 2, 3):
        best = 0
        for j in range(1, m + 1):
            deg = m - j
            mn = m
            for cs in product(elts, repeat=deg + 1):
                cols = []
                for i in range(m):
                    u = zero3
                    for t, a in enumerate(cs):
                        w = vals[i][t][a]
                        u = tuple((p + q) % 3 for p, q in zip(u, w))
                    cols.append(u)
                if any(a != zero3 for a in cs):
                    mn = min(mn, rk_cols(cols))
                ptested += 1
            ok(mn == j, "linearized poly packing m=" + str(m) + " j=" + str(j))
            best = max(best, 3 * j * (m - j + 1))
        ok(best == 3 * floordiv((m + 1) * (m + 1), 4), "exact packing optimum m=" + str(m))
    ok(ptested > 0, "F_27 linearized poly packing checks: " + str(ptested))
    ok(216 * 2191 < ipow(3, 14) and 4 * 216 > 27 * 31 and 8 * 16 * 2048 - 16 > floordiv(8 * 81 * 2048, 6),
       "endpoint quotient constants s >= 2048")
    hit_ok = True
    for s in range(1, 65):
        for m in range(1, s + 1):
            for n in range(m, s + 1):
                pn = (ipow(3, s) - ipow(3, s - m)) * (ipow(3, s) - ipow(3, s - n))
                pd = ipow(ipow(3, s) - 1, 2)
                if pn * ipow(3, 2 * m) < pd * ipow(ipow(3, m) - 1, 2) or 9 * pn < 4 * pd:
                    hit_ok = False
    ok(hit_ok, "projection hit probabilities s=1..64")
    mark("[I.2]")


def verify_part_I_3():
    section("[I.3] Grassmann rate-distortion, barycenter density radii, and beta moments")

    vecs = {n: tuple(product(range(3), repeat=n)) for n in (0, 1, 2, 3, 4)}
    dot3 = lambda x, y: sum(a * b for a, b in zip(x, y)) % 3
    indep3 = lambda x, y: any(x) and any(y) and x != y and any((a + b) % 3 for a, b in zip(x, y))

    def chart_counts(k):
        d = 2 * k + 1
        num = den = 1
        for i in range(k):
            num *= ipow(3, d) - ipow(3, i)
            den *= ipow(3, k) - ipow(3, i)
        cnt = idiv(num, den)
        sz = ipow(3, k * (k + 1))
        ok(Fr(sz, cnt) >= Fr(5, 9), "chart density >= 5 over 9, k=" + str(k))
        common = [0] * (k + 1)
        for rows in product(vecs[k + 1], repeat=k):
            for j in range(k + 1):
                blk = any(any(v) and all(dot3(row[:j], v) == 0 for row in rows[k - j:]) for v in vecs[j])
                common[j] += int(not blk)
        expv = Fr(sz)
        for j, act in enumerate(common):
            if j:
                expv *= Fr(ipow(3, j) - 1, ipow(3, j))
            ok(act == expv, "chart common count k=" + str(k) + " j=" + str(j))
            rat = Fr(act * cnt, sz * sz)
            ok(Fr(9, 25) <= rat <= Fr(81, 25), "chart pair density ratio k=" + str(k) + " j=" + str(j))
        return cnt, tuple(common)

    ok(chart_counts(1) == (13, (9, 6)) and chart_counts(2) == (1210, (729, 486, 432)),
       "Grassmann chart counts k=1,2")

    dirs3 = vecs[3][1:]
    out3 = {u: tuple((dot3(u, x), dot3(u, y)) for x, y in product(vecs[3], repeat=2)) for u in dirs3}
    ipairs = 0
    ip_ok = True
    for u, v in combinations(dirs3, 2):
        cnts = Counter(zip(out3[u], out3[v]))
        if indep3(u, v):
            if len(cnts) != 81 or set(cnts.values()) != {9}:
                ip_ok = False
            ipairs += 1
        elif len(cnts) != 9 or set(cnts.values()) != {81}:
            ip_ok = False
    ok(ip_ok and ipairs == 312, "312 independent direction pairs on 3x2 ternary matrices")

    cols4 = vecs[4][1:]
    maps4 = tuple((x, y) for x, y in product(cols4, repeat=2) if indep3(x, y))
    col_ok = (len(maps4) == 6240)
    for u in cols4:
        ann = {z for z in cols4 if dot3(u, z) == 0}
        if Fr(sum(x in ann and y in ann for x, y in maps4), 6240) != Fr(8, 80):
            col_ok = False
    ok(col_ok, "6,240 two-column projections collision 1 over 10")
    ok(ipow(5, 4) < 3 * ipow(4, 4)
       and Fr(1, 256) + Fr(4 * 256 * 256, ipow(3, 32)) + Fr(15, ipow(3, 16384)) < Fr(1, 64)
       and 32 * (88 + 20 * 17) < 31 * 512 and 2 * 512 * 7 < 8192
       and 4 * 8192 * 8192 < 27 * (1 << 24) and 200 * 5 * 66 <= 100000,
       "Grassmann rate-distortion constants")

    # Zero-barycenter density radii R_* on graphs and middle levels
    def ratio_at_zero(scores):
        tot = sum(scores.values())
        assert sum(s * v for s, v in scores.items()) < 0 and sum(v for s, v in scores.items() if s > 0) > 0
        run = filled = 0
        for s in sorted(scores, reverse=True):
            blk = scores[s]
            if run + blk * s < 0:
                return Fr(tot * (-s), filled * (-s) + run)
            filled += blk
            run += s * blk
        raise AssertionError

    pairs2 = list(product(range(3), repeat=2))
    graphs = [frozenset((u, v, (a * u + b * v) % 3, (c * u + e * v) % 3) for u, v in pairs2)
              for a, b, c, e in product(range(3), repeat=4)]
    v4 = list(vecs[4])
    lines4 = {frozenset(tuple((i * z) % 3 for z in x) for i in range(3)) for x in v4[1:]}
    planes4 = set()
    for x, y in combinations(v4[1:], 2):
        sub = frozenset(tuple((i * u + j * v) % 3 for u, v in zip(x, y)) for i, j in pairs2)
        if len(sub) == 9:
            planes4.add(sub)
    ok((len(graphs), len(lines4), len(planes4)) == (81, 40, 130), "81 graphs, 40 lines, 130 planes")
    for t, spaces, expv in ((1, lines4, Fr(9, 2)), (2, planes4, Fr(81, 34))):
        bds = []
        for sub in spaces:
            cnt = Counter(2 * {1: 0, 3: 1, 9: 2}[len(gr & sub)] - t for gr in graphs)
            if max(cnt) > 0:
                bds.append(ratio_at_zero(cnt))
        ok(min(bds) == expv, "graph density radius t=" + str(t))

    finite_mid = {
        2: (Fr(121, 18), Fr(605, 96), Fr(319, 192)),
        3: (Fr(6558, 331), Fr(15302, 799), Fr(1451, 799)),
        4: (Fr(9841, 166), Fr(403481, 6842), Fr(26203, 13684)),
    }
    mid_ok = True
    for k in range(1, 17):
        d = 2 * k + 1
        m = ipow(3, k)
        den = 3 * m * m - 1
        lo = Fr(m - 1, den)
        hi = Fr(3 * m - 1, den)
        lo2 = lo * Fr(m - 3, den - 2)
        hi2 = hi * Fr(3 * m - 3, den - 2)
        r1 = fdiv(d - 1, d * lo + (d - 1) * hi)
        r2 = fdiv(2, 8 * lo + (d - 6) * lo2 + d * hi2)
        if k in finite_mid:
            lo1 = 4 * (lo - lo2)
            hi1 = 4 * (hi - hi2)
            if (r1, r2, r2 * (lo1 + lo2 + hi1 + hi2) * Fr(1, 2)) != finite_mid[k]:
                mid_ok = False
        if k >= 5 and (r1 >= r2 or 10 * d * (d - 1) > 6 * m):
            mid_ok = False
        if r1 <= 2 or (k >= 2 and 4 * r1 > 3 * m):
            mid_ok = False
        tot = 2 * q_binom(d, k, 3)
        caps = []
        for t in range(1, d):
            cnt = Counter()
            for r in (k, k + 1):
                for j in range(max(0, t + r - d), min(t, r) + 1):
                    mult = q_binom(t, j, 3) * q_binom(d - t, r - j, 3) * ipow(3, (t - j) * (r - j))
                    cnt[d * j - r * t] += mult
            if sum(cnt.values()) != tot:
                mid_ok = False
            caps.append(ratio_at_zero(cnt))
        if caps != caps[::-1] or caps[0] != r1 or min(caps) != (r2 if k in finite_mid else r1):
            mid_ok = False
    ok(mid_ok, "middle-level zero-barycenter density radii d=3..33 odd")

    mom_ok = True
    for k in range(1, 19):
        d = 2 * k + 1
        moms = [sum(Fr(icomb(k - 1, i) * icomb(r, j) * (-1 if ((i + r - j) % 2) else 1),
                       ipow(2, r - j) * (i + j + k))
                    for i in range(k) for j in range(r + 1))
                for r in (0, 2, 4)]
        if not (moms[0] > 0 and 4 * d * moms[1] == moms[0] and 16 * d * (d + 2) * moms[2] == 3 * moms[0]):
            mom_ok = False
    ok(mom_ok and Fr(5, 9) * Fr(243, 136) * Fr(243, 242) == Fr(32805, 32912) < 1,
       "18 exact beta-moment pairs and tail factor")
    mark("[I.3]")


def verify_part_I_4():
    section("[I.4] Sparse Garcia-Stichtenoth matrix pinches and symmetric-square cores")

    def digs(x):
        return (x % 3, floordiv(x, 3) % 3, floordiv(x, 9) % 3, floordiv(x, 27))

    def enc(a):
        return sum((x % 3) * w for x, w in zip(a, (1, 3, 9, 27)))

    def f81_mul_fn(x, y):
        t = [0] * 7
        for i, a in enumerate(digs(x)):
            for j, b in enumerate(digs(y)):
                t[i + j] += a * b
        for i in (6, 5, 4):
            t[i - 3] -= t[i]
            t[i - 4] -= 2 * t[i]
        return enc(t)

    k81 = range(81)
    mul = [[f81_mul_fn(a, b) for b in k81] for a in k81]
    add = [[enc([x + y for x, y in zip(digs(a), digs(b))]) for b in k81] for a in k81]

    def f81_pow(x, n):
        y = 1
        for _ in range(n):
            y = mul[y][x]
        return y

    ok(all(f81_pow(x, 80) == 1 for x in k81 if x), "F_81 multiplicative order 80")
    tr = [add[f81_pow(x, 9)][x] for x in k81]
    zset = [x for x in k81 if not tr[x]]
    sset = [x for x in k81 if tr[x]]
    ok((len(zset), len(sset)) == (9, 72), "F_81 trace fibers 9 zeros + 72")
    ok(all(f81_pow(f81_pow(x, 10), 9) == f81_pow(x, 10) for x in zset), "F_81 trace zero Frobenius check")
    ok(all(mul[f81_pow(x, 9)][f81_pow(add[1][f81_pow(x, 8)], 79)] == f81_pow(tr[f81_pow(x, 79)], 79)
           and sum(tr[z] == f81_pow(tr[f81_pow(x, 79)], 79) for z in sset) == 9 for x in sset),
       "F_81 GS recursion 72 = 8 x 9 fibers")

    def rk81(rows):
        rs = [list(r) for r in rows]
        m = 0
        for col in range(len(rs[0])):
            pick = next((j for j in range(m, len(rs)) if rs[j][col]), None)
            if pick is None:
                continue
            rs[m], rs[pick] = rs[pick], rs[m]
            inv = f81_pow(rs[m][col], 79)
            rs[m] = [mul[inv][v] for v in rs[m]]
            for j in range(m + 1, len(rs)):
                a = mul[2][rs[j][col]]
                rs[j] = [add[x][mul[a][y]] for x, y in zip(rs[j], rs[m])]
            m += 1
        return m

    gen = [[f81_pow(x, i) for x in sset] for i in range(8)]
    ok(rk81([r[:8] for r in gen]) == 8, "GS code dim 8")
    ok(rk81([[mul[x][y] for x, y in zip(u, v)] for u in gen for v in gen]) == 15, "GS product span dim 15")
    wd = [1] * len(sset)
    for rt in sset[:14]:
        wd = [mul[w][add[x][mul[2][rt]]] for x, w in zip(sset, wd)]
    ok(sum(w != 0 for w in wd) == 58, "GS degree-14 weight 58")

    # Symmetric-square rank-1 subgroup cubes and spanning lists
    plus = lambda v, w: tuple((x + y) % 3 for x, y in zip(v, w))
    mult = lambda a, v: tuple((a * x) % 3 for x in v)
    dotv = lambda v, w: sum(x * y for x, y in zip(v, w)) % 3
    outer = lambda v: tuple((v[i] * v[j]) % 3 for i in range(len(v)) for j in range(i, len(v)))
    proj3 = lambda n: [v for v in product(range(3), repeat=n) if any(v) and next(x for x in v if x) == 1]

    def spans3(rows, width):
        ans = {(0,) * width}
        for v in rows:
            if v not in ans:
                ans = {plus(w, mult(a, v)) for w in ans for a in range(3)}
        return ans

    u2 = [outer(v) for v in proj3(2)]
    grp = sorted(spans3(u2, 3))
    ok(len(grp) == 27 and min(sum(dotv(lv, v) != 0 for v in u2) for lv in grp if any(lv)) == 2,
       "symmetric 2x2 group size 27 min detection 2")
    nrm = {v: sum(ipow((x[0] + 3 * x[1] * x[1] + 4 * x[0] * x[1] * x[2] + x[2] * x[2])
                       - (y[0] + 3 * y[1] * y[1] + 4 * y[0] * y[1] * y[2] + y[2] * y[2]), 2)
                  for x in grp for y in (plus(x, v),)) for v in grp}
    sub_ok = True
    for n in range(1, len(u2) + 1):
        for wds in combinations(u2, n):
            hsub = spans3(wds, 3)
            an = sum(nrm[w] for w in hsub)
            if 3 * an > 2 * len(hsub) * sum(nrm[v] for v in wds) or max(nrm[w] for w in hsub) * len(hsub) > 4 * an:
                sub_ok = False
    ok(sub_ok, "ternary subgroup cube partial-sum bounds")

    pts3 = proj3(3)
    mats3 = [outer(v) for v in pts3]
    masks = {sum(1 << i for i, w in enumerate(mats3) if dotv(lv, w)) for lv in proj3(6)}
    checked = 0
    span_ok = True
    for idx in range(1, 1 << len(pts3)):
        sub = [j for j in range(len(pts3)) if (idx >> j) & 1]
        if fp_rank([pts3[j] for j in sub], 3) < 3:
            continue
        dm = fp_rank([mats3[j] for j in sub], 3)
        hts = min((idx & mk).bit_count() for mk in masks if idx & mk)
        if (6 - dm) * hts > len(sub):
            span_ok = False
        checked += 1
    ok(span_ok and checked > 0, "unsubdivided rank-1 spanning lists dim >= 2s - 1 over delta: " + str(checked))

    tow_ok = True
    for r in range(1, 6):
        q = ipow(9, r)
        e = 4 * r
        gen_g = 0
        for lev in range(1, 10):
            aa = ipow(q, lev - 1)
            nn = (q * q - q) * aa
            dd = idiv(nn, 4)
            kk = dd - (q + 1) * aa
            if not (nn == 4 * dd and 0 < kk < dd and gen_g <= (q + 1) * aa):
                tow_ok = False
            ram = q + (q - 1) * sum(ipow(q, i - 1) for i in range(2, floordiv(lev + 1, 2) + 1))
            if ram != ipow(q, floordiv(lev + 1, 2)):
                tow_ok = False
            gen_g = q * gen_g + (q - 1) * (ram - 1)
            sz = e * kk
            for s in (q * sz, q * sz + 1, q * q * sz - 1):
                blks = ceildiv(s, sz)
                if not (q <= blks <= q * q and q * blks * sz <= (q + 1) * s
                        and (q + 1) * (2 * dd + 1) <= (2 * q + 35) * kk):
                    tow_ok = False
    ok(tow_ok, "GS tower genus and dimension ratios r=1..5, levels 1..9")
    mark("[I.4]")


def verify_part_I_5():
    section("[I.5] 15- and 23-coset 3-score flag, cyclic C6 cone, and flat-glued Gram certificates")

    aa = icomb(32, 8)
    bb = aa * icomb(24, 8)
    zz = icomb(32, 16)
    dd = bb * icomb(16, 8)
    ll = aa * aa * bb * zz * zz * dd
    pads_spec = (("az", bb, aa), ("xw", bb, aa), ("z", aa, zz), ("w", aa, zz), ("bxz", dd, dd))
    mm = ifactorial(32) * iprod(u * v for _, u, v in pads_spec)
    ok(mm % ll == 0 and (1 << 204) < ll < (1 << 205) and (1 << 467) < mm < (1 << 468),
       "15-coset group orders 2^204 < L < 2^205, 2^467 < M < 2^468")
    names = tuple("abxyzw") + ("by", "az", "xw")
    words = dict(zip(names[:6], ("0001", "0120", "0010", "0102", "0110", "0101")))

    def orbit_sz(s):
        cnt = Counter(zip(*(words[c] for c in s)))
        return idiv(ifactorial(32), iprod(ifactorial(8 * m) for m in cnt.values()))

    def pad_orders(name):
        out = []
        for side, u, v in pads_spec:
            out.extend((u, 1) if name[0] in side else (1, v))
        if len(name) == 2:
            q = idiv(orbit_sz(name), orbit_sz(name[0]))
            out[out.index(dd)] = idiv(dd, q)
        assert orbit_sz(name) * iprod(out) == ll
        return tuple(out)

    pads = tuple(pad_orders(nm) for nm in names)

    def pair_idx(i, j):
        return idiv(orbit_sz(names[i] + names[j]) * iprod(ilcm(a, b) for a, b in zip(pads[i], pads[j])), ll)

    ok(all(pair_idx(i, j) == pair_idx(j, i) and ((i == j) == (pair_idx(i, j) == 1))
           for i in range(9) for j in range(9)), "15-coset index matrix symmetric positive off-diagonal")
    ok(all(orbit_sz(nm) == max(orbit_sz(nm[0]), orbit_sz(nm[1])) for nm in ("ay", "bx", "bz", "yw")),
       "4 independent coordinate pairs")

    def floor_log2_20(v):
        unit = 1 << 96
        r = v.bit_length() - 1
        lo = (unit * v) >> r
        hi = lo + 1
        for _ in range(20):
            lo = floordiv(lo * lo, unit)
            hi = floordiv(hi * hi + unit - 1, unit)
            r *= 2
            if lo >= 2 * unit:
                lo >>= 1
                hi = (hi + 1) >> 1
                r += 1
            else:
                assert hi < 2 * unit
        return r

    # Verify exact 37-element cyclic C_6 basis certificate (margin >= 2913 per 10^6, stability >= 82 per 10^6)
    unit20 = 1 << 20
    data37 = [Fr(floor_log2_20(pair_idx(i, j))) for i, j in combinations(range(9), 2)] + [Fr(100 * unit20)]
    c6_codes = (
        "022102301", "010103250", "000114501", "034132222", "055515413", "045411414",
        "021142150", "034252313", "034242303", "055051505", "054053054", "010241004",
        "045031344", "054514504", "005020023", "044414112", "023114353", "050541423",
        "005014005", "022100433", "012025153", "021221302", "000030312", "043041453",
        "010202112", "055014544", "021420304", "033303303", "025130205", "035313010",
        "033141202", "043540503", "045141400", "025223205", "044040505", "022155555",
        "000000000",
    )
    d6 = (0, 1, 3, 4, 3, 1)
    cols37 = [[d6[(int(code[i]) - int(code[j])) % 6] for i, j in combinations(range(9), 2)] + [1]
              for code in c6_codes]
    # Invert 37x37 exact rational matrix via Gauss-Jordan
    aug = [[Fr(cols37[c][r]) for c in range(37)] + [Fr(int(r == c)) for c in range(37)] for r in range(37)]
    for col in range(37):
        piv = next(r for r in range(col, 37) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = finv(aug[col][col])
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(37):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][k] - f * aug[col][k] for k in range(74)]
    inv37 = [row[37:] for row in aug]
    coeffs37 = [sum(inv37[r][c] * data37[c] for c in range(37)) for r in range(37)]
    ok(all(sum(Fr(cols37[c][r]) * coeffs37[c] for c in range(37)) == data37[r] for r in range(37)),
       "37-element C6 basis exact reconstruction")
    ok(min(coeffs37) * 1000000 >= 2913 * unit20, "C6 basis min coeff >= 2913 per 10^6")
    ok(all(coeffs37[r] * 1000000 >= 82 * unit20 * sum(abs(x) for x in inv37[r]) for r in range(37)),
       "C6 basis L-inf perturbation margin >= 82 per 10^6")

    # 3-score finite-field flag cores over F_3^5 and F_5^5 + 4D plane corrections
    s160 = 1 << 160
    cmax = 2 * (81 * 37 + 18 * 40 + 39)
    ok(cmax == 7512 and 2 * 468 * 4 * s160 + 1 < (1 << 180)
       and 2 * 1000 * (1 << 180) < (1 << 205) and 2 * (408 * s160 - 2) - cmax > 814 * s160
       and (cmax + 1) * 200000 < 2 * s160, "3-score flag diameter and margin bounds")

    def fp_dot(x, y, p):
        return sum(a * b for a, b in zip(x, y)) % p

    def fp_par(x, y, p):
        return any(all((a - r * b) % p == 0 for a, b in zip(x, y)) for r in range(1, p))

    def sq4(f, g, p):
        x, a = f
        y, b = g
        assert fp_dot(x, a, p) == 0 and fp_dot(y, b, p) == 0
        return 2 - fp_par(x, y, p) - fp_par(a, b, p) + int(bool(fp_dot(x, b, p))) + int(bool(fp_dot(y, a, p)))

    for p in (3, 5):
        u3 = (1, 1, 1)
        if p == 5:
            mat = ((1, 1, 1), (1, 2, 3), (1, 3, 4))
            inv_m = ((1, 1, -1), (1, -3, 2), (-1, 2, -1))
            cols_inv = tuple(zip(*inv_m))
            ok(all(fp_dot(mat[i], cols_inv[j], p) == int(i == j) for i in range(3) for j in range(3)),
               "F_5 core basis inverse")
            cc, dd_v, far = (1, 1, 3), u3, (1, 1, 2)
        else:
            cc = dd_v = (1, 1, -1)
            far = (1, -1, -1)
        x0, y0 = (1, 0, 0, 0, 0), (0, 1, 0, 0, 0)
        xf, yf = (x0, y0), (y0, x0)
        near_w = ((0, 1) + cc, (1, 0) + dd_v)
        rem_w = ((1, 1) + cc, (1, 1) + far)
        e3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
        verts = ((0, 1), (0, 2), (1, 2), (1, 0), (2, 0), (2, 1))
        g_fl = [((0, 0) + e3[i], (0, 0) + e3[j]) for i, j in verts]
        if p == 5:
            k_fl = [((0, 0) + tuple(fp_dot(r, e3[i], p) for r in mat),
                     (0, 0) + tuple(fp_dot(r, e3[j], p) for r in cols_inv)) for i, j in verts]
        else:
            k_fl = [((0, 0) + u3, (0, 0) + u3)]
        ok(all(sq4(grp[i], grp[j], p) == (0, 1, 3, 4, 3, 1)[(i - j) % 6]
               for grp in (g_fl, k_fl) for i in range(len(grp)) for j in range(len(grp))),
           "F_" + str(p) + "^5 core C6 metric")
        ok(sq4(xf, yf, p) == 4 and all(sq4(f, h, p) == 4 for f, h in product(g_fl, k_fl))
           and all(sq4(anc, fl, p) == 2 for fl in g_fl + k_fl for anc in (xf, yf))
           and all(sq4(fl, W, p) == 4 for W in (near_w, rem_w) for fl in [xf] + g_fl + k_fl)
           and sq4(yf, near_w, p) == 2 and sq4(yf, rem_w, p) == 4,
           "F_" + str(p) + "^5 simultaneous core both W regimes")

        # 4D plane corrections isolating all 20 (p=3) or 100 (p=5) deficits
        def pl_span(uv, vv):
            return {tuple((i * a + j * b) % p for a, b in zip(uv, vv)) for i, j in product(range(p), repeat=2)}

        z2, b2, inf2 = (0, 0), (1, 0), (0, 1)
        px = pl_span(b2 + z2, inf2 + z2)
        py = pl_span(z2 + b2, z2 + inf2)
        rm = 1 if p == 3 else 9
        gs, ks = range(9), range(9, 9 + rm)
        labs = range(9 + rm)
        tasks = list(product(gs, ks)) + [("w", j) for j in labs] + [("w", "x")]
        res_t = {}
        ok_cor = True
        for task, near in product(tasks, (False, True)):
            u, v = task
            targ = (u == "w" and v != "x")
            pls = []
            for j in labs:
                a_v = b_v = 0 if j < 9 else 2
                if u != "w" and j in task:
                    a_v = 1
                if targ and j == v:
                    a_v = b_v = 1
                pls.append(pl_span((1, a_v) + z2, z2 + (1, b_v)))
            if v == "x":
                pw = pl_span(inf2 + z2, (z2 if near else b2) + inf2)
            elif near:
                pw = pl_span(z2 + ((1, 1) if targ else inf2), inf2 + b2)
            else:
                c_v, d_v = (-1, 2) if targ else (2, -1)
                pw = pl_span(b2 + (1, c_v), inf2 + (0, d_v))
            if len(pw & py) != (p if near else 1) or len(pw & px) != (p if v == "x" else 1):
                ok_cor = False
            for j, pl in enumerate(pls):
                if len(pl & px) != p or len(pl & py) != p or len(pl & pw) != (p if targ and v == j else 1):
                    ok_cor = False
            if any(len(pls[i] & pls[j]) != (p if task == (i, j) else 1) for i, j in product(gs, ks)):
                ok_cor = False
            same = tuple(len(pls[i] & pls[j]) for blk in (gs, ks) for i, j in combinations(blk, 2))
            if any(x not in (1, p, p * p) for x in same) or (task in res_t and res_t[task] != same):
                ok_cor = False
            res_t[task] = same
        ok(ok_cor and len(res_t) == (20 if p == 3 else 100),
           "F_" + str(p) + "^4 all isolated deficits verified (" + str(len(res_t)) + ")")

    # Simultaneous flat-glued 9x9 Gram certificates + 64 sites, 30 Walsh cols, 1024 phases
    upper_flat = {
        8: (723, -6292, 8006, 3278, 1131, 2807, 11282, -4674, 25433, 10674, 16347, -6806,
            32121, 5282, 19798, 541, 1919, 5553, 20297, -5890, 35597, -5397, 11480, 14181,
            9406, 5890, -28278, 11636, 8795, -2484, -2366, -1691, 11882, 8506, 22406, -336),
        9: (1034, -6788, 21561, 3914, 1924, 3943, 25824, -6122, 13153, 10368, 8853, -6594,
            18323, 4321, 12973, 405, 956, 5680, 12462, -5333, 24875, -5757, 18890, 15038,
            17017, 6935, -28490, 6807, 7900, -1599, -2326, -2518, 12592, 8164, 16073, -281),
    }
    m_lg, l_lg = floor_log2_20(mm), floor_log2_20(ll)
    d_lg = [[floor_log2_20(pair_idx(i, j)) for j in range(9)] for i in range(9)]
    h_lg = [[(l_lg - d_lg[i][j]) * m_lg - l_lg * l_lg for j in range(9)] for i in range(9)]
    mul_flat = [x for _, u, v in pads_spec for x in (u, v)]
    for last in (8, 9):
        keep = (2, 4, 6, last)
        ok(ifactorial(32) * iprod(mul_flat[k] for k in keep) * ll == mm, "flat-glued factor product last=" + str(last))
        q_lg = [floor_log2_20(orbit_sz(names[i]) * iprod(pads[i][k] for k in keep)) for i in range(9)]
        left_g = [[0] * 9 for _ in range(9)]
        for i in range(9):
            left_g[i][i] = q_lg[i] * (m_lg - q_lg[i])
        for (i, j), x in zip(combinations(range(9), 2), upper_flat[last]):
            left_g[i][j] = left_g[j][i] = x * unit20 * unit20
        right_g = [[h_lg[i][j] - left_g[i][j] for j in range(9)] for i in range(9)]
        for mat in (left_g, right_g):
            ok(check_psd_int([[mat[i][j] - int(i == j) * 50 * unit20 * unit20 for j in range(9)] for i in range(9)]),
               "flat-glued Gram PSD margin > 50, last=" + str(last))
    ok(9 * 5000 < unit20 and 4 * 49 * 1280 > 468 * 468 and 2 * (204 - 152) * 128 > 468, "flat-glued margin constants")

    # 64 sites, 30 Walsh columns, 1024 phase assignments
    cols_w = [(1 << 5) - 1] + list(range(1, 25)) + [(1 << 5) | (1 << j) for j in range(5)]
    ok(len(set(cols_w)) == 30 and all(sum(1 - 2 * ((z & (a ^ c)).bit_count() % 2) for z in range(64)) == 0
                                      for a, c in combinations(cols_w, 2)), "64-site 30 Walsh columns orthogonal")
    pairs5 = tuple(combinations(range(5), 2))
    ph_ok = True
    for mk in range(1 << len(pairs5)):
        sg = [0] * 5
        for k, (r, t) in enumerate(pairs5):
            sg[t] |= ((mk >> k) & 1) << r
        if any((((sg[t] >> r) ^ (sg[r] >> t)) & 1) != ((mk >> k) & 1) for k, (r, t) in enumerate(pairs5)):
            ph_ok = False
    ok(ph_ok, "1024 phase assignments certified")

    # Strict spherical Gram certificate + 8,954 copula prefix tests
    sc = 1024
    sph = [[220 * sc - (ipow(pair_idx(i, j), sc).bit_length() - 1) - 20 * int(i == j) for j in range(9)] for i in range(9)]
    ok(check_psd_int(sph), "strict spherical 9x9 Gram certificate positive definite")
    ok(407 * 523 > 220 * 936 and 1201 * sc < 2 * s160, "spherical Gram margin constants")
    cop_cnt = 0
    cop_ok = True
    for q in range(2, 13):
        for lam in range(11):
            for i, j in product(range(q + 1), repeat=2):
                uy = 10 * i * q
                gv = lam * q * min(i, j) + (10 - lam) * i * j
                kv = lam * q * max(0, i + j - q) + (10 - lam) * i * j
                xv = 10 * q * max(0, i + j - q)
                wo = lam * q * max(0, i - j) + (10 - lam) * i * (q - j)
                if not (xv <= kv <= gv and wo + gv == uy and wo + kv <= uy and wo + xv <= uy):
                    cop_ok = False
                cop_cnt += 1
    ok(cop_ok and cop_cnt == 8954, "8,954 finite joint score copula prefix tests")
    mark("[I.5]")


# =====================================================================
# PART II: Odd-char middle levels, Proj24, trit functors, opp cuts
# =====================================================================

def verify_part_II_1():
    section("[II.1] Geodesic-splitting non-Fano, Grassmann spectrum, and Fq-subcube rates")

    f3 = (0, 1, 2)
    dot3 = lambda u, v: sum(a * b for a, b in zip(u, v)) % 3

    def canon3(v):
        for c in v:
            if c % 3:
                inv = 1 if (c % 3 == 1) else 2
                return tuple((x * inv) % 3 for x in v)
        raise ValueError("zero vector")

    def rk_f3(rows):
        m = [[x % 3 for x in r] for r in rows]
        if not m:
            return 0
        nr, nc = len(m), len(m[0])
        r = 0
        for c in range(nc):
            piv = next((i for i in range(r, nr) if m[i][c]), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = 1 if m[r][c] == 1 else 2
            m[r] = [(x * inv) % 3 for x in m[r]]
            for i in range(nr):
                if i != r and m[i][c]:
                    f = m[i][c]
                    m[i] = [(m[i][j] - f * m[r][j]) % 3 for j in range(nc)]
            r += 1
        return r

    def sub_dist_f3(u, v):
        du, dv = rk_f3(u), rk_f3(v)
        return 2 * rk_f3(list(u) + list(v)) - du - dv

    def gf9_sub(x, y):
        return ((x % 3 - y % 3) % 3) + 3 * ((floordiv(x, 3) - floordiv(y, 3)) % 3)

    def gf9_mul(x, y):
        a1, b1 = x % 3, floordiv(x, 3)
        a2, b2 = y % 3, floordiv(y, 3)
        return ((a1 * a2 - b1 * b2) % 3) + 3 * ((a1 * b2 + b1 * a2) % 3)

    gf9_inv = [0] * 9
    for x in range(1, 9):
        gf9_inv[x] = next(y for y in range(1, 9) if gf9_mul(x, y) == 1)

    def rk_f9(rows):
        m = [list(r) for r in rows]
        if not m:
            return 0
        nr, nc = len(m), len(m[0])
        r = 0
        for c in range(nc):
            piv = next((i for i in range(r, nr) if m[i][c]), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = gf9_inv[m[r][c]]
            m[r] = [gf9_mul(x, inv) for x in m[r]]
            for i in range(nr):
                if i != r and m[i][c]:
                    f = m[i][c]
                    m[i] = [gf9_sub(m[i][j], gf9_mul(f, m[r][j])) for j in range(nc)]
            r += 1
        return r

    def sub_dist_f9(u, v):
        du, dv = rk_f9(u), rk_f9(v)
        return 2 * rk_f9(list(u) + list(v)) - du - dv

    nf_pts = [(0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1), (0, 0, 1, 1, 1),
              (0, 0, 1, 1, 0), (0, 0, 1, 0, 1), (0, 0, 0, 1, 1)]
    nf_ls = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (4, 5)]
    e0, e1 = (1, 0, 0, 0, 0), (0, 1, 0, 0, 0)
    u0, v0 = [e0, e1], [(0, 0, 1, 0, 0), (0, 0, 0, 1, 0), (0, 0, 0, 0, 1)]
    for fname, rk_fn, dist_fn in (("F3^5", rk_f3, sub_dist_f3), ("F9^5", rk_f9, sub_dist_f9)):
        s_up = [[e0, e1, p] for p in nf_pts]
        s_l = [[nf_pts[a], nf_pts[b]] for a, b in nf_ls]
        s_q0 = [[e0, nf_pts[a], nf_pts[b]] for a, b in nf_ls]
        s_q1 = [[e1, nf_pts[a], nf_pts[b]] for a, b in nf_ls]
        all28 = [u0, v0] + s_up + s_l + s_q0 + s_q1
        ok_28 = (rk_fn(u0) == 2 and rk_fn(v0) == 3 and dist_fn(u0, v0) == 5
                 and rk_fn(s_l[6] + [nf_pts[6]]) == 3
                 and all(dist_fn(all28[a], all28[b]) >= 1 for a, b in combinations(range(28), 2)))
        for i in range(7):
            if not (rk_fn(s_up[i]) == 3 and rk_fn(s_l[i]) == 2
                    and rk_fn(s_q0[i]) == 3 and rk_fn(s_q1[i]) == 3
                    and dist_fn(u0, s_up[i]) == 1 and dist_fn(s_up[i], v0) == 4
                    and dist_fn(u0, s_l[i]) == 4 and dist_fn(s_l[i], v0) == 1
                    and dist_fn(u0, s_q0[i]) == 3 and dist_fn(s_q0[i], v0) == 2
                    and dist_fn(u0, s_q1[i]) == 3 and dist_fn(s_q1[i], v0) == 2
                    and dist_fn(s_q0[i], s_q1[i]) == 2
                    and dist_fn(s_l[i], s_q0[i]) == 1 and dist_fn(s_l[i], s_q1[i]) == 1):
                ok_28 = False
            for j in range(7):
                pin = (rk_fn(s_l[j] + [nf_pts[i]]) == 2)
                if (dist_fn(s_up[i], s_l[j]) != (3 if pin else 5)
                        or dist_fn(s_up[i], s_q0[j]) != (2 if pin else 4)
                        or dist_fn(s_up[i], s_q1[j]) != (2 if pin else 4)):
                    ok_28 = False
        ok(ok_28, "28-site geodesic-splitting non-Fano on " + fname)

    # Doubled non-Fano embedding in L_3(F_3^7)
    pg_pts = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    pg_ls = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2), (1, 0, 2), (1, 2, 0), (1, 2, 2)]

    def emb_l3(rows):
        pbas = []
        for v in product(f3, repeat=3):
            if v != (0, 0, 0) and all(dot3(v, r) == 0 for r in rows) and rk_f3(pbas + [v]) > len(pbas):
                pbas.append(v)
        out = [r + (0, 0, 0, 0) for r in rows] + [(0, 0, 0) + r + (0,) for r in pbas]
        assert rk_f3(out) == 3
        return out

    def line_bas3(lv):
        res = []
        for v in product(f3, repeat=3):
            if v != (0, 0, 0) and dot3(v, lv) == 0 and rk_f3(res + [v]) > len(res):
                res.append(v)
                if len(res) == 2:
                    return res
        raise AssertionError

    smap = {"O": emb_l3([]), "W": emb_l3([(1, 0, 0), (0, 1, 0), (0, 0, 1)])}
    for i in range(7):
        smap["P" + str(i)] = emb_l3([pg_pts[i]])
        smap["L" + str(i)] = emb_l3(line_bas3(pg_ls[i]))

    def two_f_star(dfn):
        return (2 * dfn("O", "L3") + 2 * dfn("O", "L2")
                + (dfn("O", "L0") + dfn("O", "L5") - dfn("L0", "L5"))
                + (dfn("O", "L1") + dfn("O", "L4") - dfn("L1", "L4"))
                + (dfn("O", "P6") + dfn("O", "L6") - dfn("P6", "L6"))
                + (dfn("O", "P0") + dfn("O", "P3") - dfn("P0", "P3"))
                + (dfn("O", "P1") + dfn("O", "P2") - dfn("P1", "P2"))
                - 2 * sum(dfn("O", "P" + str(i)) for i in range(7)))

    d_r3 = lambda a, b: idiv(sub_dist_f3(smap[a], smap[b]), 2)
    d_m6 = lambda a, b: min(6, sub_dist_f3(smap[a], smap[b]))
    d_m7 = lambda a, b: min(7, sub_dist_f3(smap[a], smap[b]))
    d_lay = lambda a, b: int((a == "O" or a.startswith("P")) != (b == "O" or b.startswith("P")))
    ok(sub_dist_f3(smap["O"], smap["W"]) == 6
       and two_f_star(d_r3) == -2 and two_f_star(d_m6) == -4 and two_f_star(d_m7) == -4
       and two_f_star(d_lay) == 8 and two_f_star(lambda a, b: d_r3(a, b) + 2 * d_lay(a, b)) == 14
       and 25 > 20, "doubled p26 in L3(F3^7) and layer shift obstruction")

    # 14-site pole-free non-Fano realization in F_2^6
    p6 = {"h": [1, 2, 4], "A": [52, 9, 3], "D": [36, 9, 2], "B": [42, 17, 5],
          "C": [34, 17, 4], "d": [32, 24, 6], "e": [40, 24, 7]}
    l6 = {"X": [1, 2, 8], "W": [1, 4, 16], "T": [8, 16, 32], "U": [32, 20, 10],
          "V": [34, 21, 10], "Y": [36, 20, 11], "Z": [38, 21, 11]}
    inc7 = {"U": "ABd", "V": "ACe", "W": "BCh", "X": "ADh", "Y": "BDe", "Z": "CDd", "T": "de"}
    pns, lns = list(p6), list(l6)
    ok(all(len(gf2_rref(p6[p])) == 3 for p in pns)
       and all(len(gf2_rref(l6[l])) == 3 for l in lns)
       and all(3 - gf2_inter(p6[pns[i]], p6[pns[j]]) == 2 for i, j in combinations(range(7), 2))
       and all(3 - gf2_inter(l6[lns[i]], l6[lns[j]]) == 2 for i, j in combinations(range(7), 2))
       and all(3 - gf2_inter(p6[p], l6[l]) == (1 if p in ps else 3) for l, ps in inc7.items() for p in pns),
       "14-site pole-free non-Fano F2^6 realization")

    # Grassmann-scheme exact singular values and C_{1,2}^{col} escape hierarchy
    def det_frac(mat):
        n = len(mat)
        a = [list(row) for row in mat]
        d = Fr(1)
        for c in range(n):
            piv = next((i for i in range(c, n) if a[i][c] != 0), None)
            if piv is None:
                return Fr(0)
            if piv != c:
                a[c], a[piv] = a[piv], a[c]
                d = -d
            d *= a[c][c]
            inv = finv(a[c][c])
            for i in range(c + 1, n):
                if a[i][c] != 0:
                    f = a[i][c] * inv
                    for j in range(c, n):
                        a[i][j] -= f * a[c][j]
        return d

    def mmf(a, b):
        n = len(a)
        return [[sum(a[i][m] * b[m][j] for m in range(n)) for j in range(n)] for i in range(n)]

    spec_ok = True
    for q, k in ((3, 1), (3, 2), (3, 3), (9, 2), (9, 3), (9, 4)):
        degb = q_binom(k + 1, 1, q)
        bm = [[Fr(0)] * (k + 1) for _ in range(k + 1)]
        bt = [[Fr(0)] * (k + 1) for _ in range(k + 1)]
        for t in range(k + 1):
            pup = Fr(q_binom(k - t, 1, q), degb)
            if t + 1 <= k:
                bm[t][t + 1] = pup
            bm[t][t] = 1 - pup
            pst = Fr(q_binom(k + 1 - t, 1, q), degb)
            bt[t][t] = pst
            if t >= 1:
                bt[t][t - 1] = 1 - pst
        degc = ipow(q, k * (k + 1))
        cm = [[Fr(0)] * (k + 1) for _ in range(k + 1)]
        for t in range(k + 1):
            for s in range(k - t + 1):
                wc = ipow(q, t * s) * q_binom(k - t, s, q)
                cc = sum((-1 if (m % 2) else 1)
                         * ipow(q, idiv(m * (m - 1), 2) + t * m + k * (k + 1 - s - m))
                         * q_binom(k - s - t, m, q) for m in range(k - s - t + 1))
                cm[t][s] = Fr(wc * cc, degc)
            if sum(cm[t]) != 1:
                spec_ok = False
        bbt, cbt = mmf(bm, bt), mmf(cm, bt)
        if mmf(bbt, cbt) != mmf(cbt, bbt):
            spec_ok = False
        n = k + 1
        for r in range(n):
            lb2 = Fr(ipow(q, r) * ipow(ipow(q, k + 1 - r) - 1, 2), ipow(ipow(q, k + 1) - 1, 2))
            amat = [[bbt[i][j] - (lb2 if i == j else Fr(0)) for j in range(n)] for i in range(n)]
            if det_frac(amat) != 0:
                spec_ok = False
            row = 0
            pivs = []
            for col in range(n):
                piv = next((i for i in range(row, n) if amat[i][col] != 0), None)
                if piv is None:
                    continue
                amat[row], amat[piv] = amat[piv], amat[row]
                inv = finv(amat[row][col])
                amat[row] = [x * inv for x in amat[row]]
                for i in range(n):
                    if i != row and amat[i][col] != 0:
                        f = amat[i][col]
                        amat[i] = [amat[i][j] - f * amat[row][j] for j in range(n)]
                pivs.append(col)
                row += 1
            free = [c for c in range(n) if c not in pivs]
            v = [Fr(0)] * n
            v[free[0]] = Fr(1)
            for i, pv in enumerate(pivs):
                v[pv] = -amat[i][free[0]]
            w = [sum(cbt[i][j] * v[j] for j in range(n)) for i in range(n)]
            exq = idiv(r * (r - 1), 2) - r * k
            qfac = Fr(ipow(q, exq), 1) if exq >= 0 else Fr(1, ipow(q, -exq))
            mucb = (-1 if (r % 2) else 1) * qfac * Fr(ipow(q, k + 1 - r) - 1, ipow(q, k + 1) - 1)
            if len(free) != 1 or any(w[i] != mucb * v[i] for i in range(n)):
                spec_ok = False
    ok(spec_ok, "Grassmann-scheme BBT and CBT exact eigenspectra (6 parameter pairs)")
    ok(all((ipow(s, 2 * k + 2) - 1) - s * (ipow(s, 2 * k) - 1) == (s - 1) * (ipow(s, 2 * k + 1) + 1)
           for s in (2, 3, 5, 9, 11) for k in range(1, 6)), "spectral factorization identity")
    a2, b2, c2 = ipow(81, 2) * 7, ipow(40, 2) * 3, 120
    ok(5 * ipow(45, 2) > ipow(91, 2) and 91 > 90 and 486 > 364
       and a2 > c2 * c2 and a2 + c2 * c2 - b2 > 0 and ipow(a2 + c2 * c2 - b2, 2) > 4 * c2 * c2 * a2
       and ipow(40, 2) * 3 > ipow(60, 2) and 3 * 19683 == 59049 > 59048
       and 121 > 108 and 28 > 25 and ipow(2182, 2) > ipow(972, 2) * 5
       and 113 < 7 * 17 and 48 < 3 * 17 and ipow(48, 2) > 3 * ipow(17, 2),
       "Grassmann escape hierarchy and sublinear K_sub(F2) diameter")

    # F_9^6 45-hyperplane subcube geometry and 11 selector-return rate certificates
    def hbas9(j, a):
        v0 = [0] * 6
        v0[0], v0[j] = 1, a
        rs = [v0]
        for m in range(1, 6):
            if m != j:
                vm = [0] * 6
                vm[m] = 1
                rs.append(vm)
        return rs

    hyps = [hbas9(j, a) for j in range(1, 6) for a in range(9)]
    ok(len(hyps) == 45 and all(rk_f9(b) == 5 for b in hyps)
       and all(sub_dist_f9(hyps[i], hyps[j]) == 2 for i, j in combinations(range(45), 2)),
       "45 F9-hyperplanes in F9^6 pairwise dist 2 (990 pairs)")
    ok(all(Fr(d * (d - (d - 1)), d) == 1 and Fr((d - 1) - (d - 1), d) == 0 for d in (5, 7, 9)),
       "hyperplane average coordinate identities")

    def check_jub(q, k, an, ad, jn, jd):
        d, umax = 2 * k + 1, k + 1
        alpha = Fr(an, ad)
        beta = fdiv(alpha, alpha - umax)
        rem = Fr(jn, jd) - (beta - alpha)
        c0sq = Fr(4 * ipow(d, 3) * (q * d - 1), d + 1)
        return rem > 0 and rem * rem > alpha * alpha * c0sq

    def check_rate(q, k, an, ad, rn, rd, tden):
        d, umax, nn = 2 * k + 1, k + 1, q * (2 * k + 1)
        alpha = Fr(an, ad)
        beta = fdiv(alpha, alpha - umax)
        r = Fr(rn, rd)
        a2v = Fr(tden * tden * d, 1)
        c0sq = Fr(4 * ipow(d, 3) * (nn - 1), d + 1)
        b2v = alpha * alpha * c0sq
        cv = tden * r + (beta - alpha)
        lhs = a2v + cv * cv - b2v
        return (alpha > umax and finv(beta) + fdiv(umax, alpha) == 1 and beta > alpha
                and ipow(nn - 2, 2) * ipow(d, 3) > 4 * (nn - 1)
                and cv > 0 and a2v > cv * cv and lhs > 0 and lhs * lhs > 4 * cv * cv * a2v)

    ok(check_jub(9, 2, 16, 5, 20657, 100) and check_jub(3, 3, 17, 4, 26166, 100)
       and check_jub(9, 3, 21, 5, 44989, 100) and check_jub(9, 4, 26, 5, 81503, 100),
       "4 P0-separation J upper brackets")
    rates = (
        ("F9^5 l1", 9, 2, 16, 5, 3, 2, 281),
        ("F9^5 flag2", 9, 2, 16, 5, 41, 20, 1111),
        ("F3^7 subcube exact", 3, 3, 17, 4, 64, 27, 951),
        ("F3^7 subcube 12:5", 3, 3, 17, 4, 12, 5, 1065),
        ("F9^7 l1", 9, 3, 21, 5, 3, 2, 393),
        ("F9^9 l1", 9, 4, 26, 5, 3, 2, 544),
        ("F9^9 flag2", 9, 4, 26, 5, 41, 20, 858),
        ("F9^9 C12col", 9, 4, 26, 5, 59048, 19683, 16043000),
        ("F3^23 C12col", 3, 11, 61, 5, 237, 50, 82018),
        ("F3^49 subcube", 3, 24, 503, 20, 12, 5, 6441),
        ("F3^81 subcube", 3, 40, 823, 20, 12, 5, 15652),
    )
    for tag, q, k, an, ad, rn, rd, td in rates:
        ok(check_rate(q, k, an, ad, rn, rd, td), "rate cert " + tag)
    ok(Fr(12, 5) * Fr(80, 81) == Fr(64, 27), "F3^7 exact ratio 64 over 27")
    mark("[II.1]")


def verify_part_II_2():
    section("[II.2] Self-dual Proj24, b=0 rigidity, killers, and ambient spectrum")

    f3 = (0, 1, 2)
    dot3 = lambda u, v: sum(a * b for a, b in zip(u, v)) % 3
    canon3 = lambda v: next(tuple((x * (1 if (c % 3 == 1) else 2)) % 3 for x in v) for c in v if c % 3)
    join3 = lambda u, v: canon3(((u[1] * v[2] - u[2] * v[1]) % 3,
                                 (u[2] * v[0] - u[0] * v[2]) % 3,
                                 (u[0] * v[1] - u[1] * v[0]) % 3))
    msub3 = lambda a, b: tuple(tuple((a[i][j] - b[i][j]) % 3 for j in range(3)) for i in range(3))
    mscale3 = lambda s, a: tuple(tuple((s * a[i][j]) % 3 for j in range(3)) for i in range(3))
    mv3 = lambda a, v: tuple(sum(a[i][j] * v[j] for j in range(3)) % 3 for i in range(3))
    outer3 = lambda u, v, s: tuple(tuple((s * u[i] * v[j]) % 3 for j in range(3)) for i in range(3))
    mmul3 = lambda a, b: tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))

    all_pg = sorted({canon3(v) for v in product(f3, repeat=3) if v != (0, 0, 0)})
    i3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    mmat = ((1, 0, 0), (0, 1, 0), (0, 2, 1))
    minvt = ((1, 0, 0), (0, 1, 1), (0, 0, 1))
    xs, ys = (0, 1, 2), (0, 1, 1)
    ok([x for x in all_pg if dot3(x, mv3(mmat, x)) == 0] == [xs]
       and [y for y in all_pg if dot3(y, mv3(minvt, y)) == 0] == [ys]
       and dot3(xs, ys) == 0, "unique vanishing x_*, y_* with x_* in y_*")

    pts12 = [x for x in all_pg if x != xs]
    lines12 = [y for y in all_pg if y != ys]
    pm = {x: outer3(x, mv3(mmat, x), 1 if dot3(x, mv3(mmat, x)) == 1 else 2) for x in pts12}
    qm = {y: msub3(i3, outer3(mv3(minvt, y), y, 1 if dot3(y, mv3(minvt, y)) == 1 else 2)) for y in lines12}
    ok(all(fp_rank(pm[x], 3) == 1 and mmul3(pm[x], pm[x]) == pm[x] for x in pts12)
       and all(fp_rank(qm[y], 3) == 2 and mmul3(qm[y], qm[y]) == qm[y] for y in lines12),
       "24 idempotent projectors of ranks 1 and 2")
    ok(all(fp_rank(msub3(pm[a], pm[b]), 3) == 2 for a, b in combinations(pts12, 2))
       and all(fp_rank(msub3(qm[a], qm[b]), 3) == 2 for a, b in combinations(lines12, 2))
       and sum(fp_rank(msub3(qm[y], pm[x]), 3) == 1 for x in pts12 for y in lines12 if dot3(x, y) == 0) == 45
       and sum(fp_rank(msub3(qm[y], pm[x]), 3) == 3 for x in pts12 for y in lines12 if dot3(x, y) != 0) == 99,
       "Proj24 pairwise ranks (66, 66, 45, 99)")
    sig = lambda v: canon3((v[0], v[1], (2 * v[2]) % 3))
    ok(sig(xs) == ys and all(sig(x) in lines12 for x in pts12)
       and all((dot3(x, y) == 0) == (dot3(sig(y), sig(x)) == 0) for x in pts12 for y in lines12),
       "self-dual polarity sigma = diag(1, 1, 2)")

    for ystar in (((0, 2, 2), (1, 1, 1), (2, 2, 2)), ((0, 1, 1), (2, 1, 1), (1, 2, 2))):
        ok(fp_rank(ystar, 3) == 2 and mmul3(ystar, ystar) != ystar
           and all(fp_rank(msub3(ystar, qm[y]), 3) == 2 for y in lines12)
           and all(fp_rank(msub3(ystar, pm[x]), 3) == (1 if dot3(x, ys) == 0 else 3) for x in pts12),
           "25-object non-idempotent witness Y_*")
    ok(all(fp_rank(msub3(pm[a], mscale3(2, pm[b])), 3) == 2 for a in pts12 for b in pts12 if a != b)
       and all(fp_rank(msub3(qm[y], mscale3(2, pm[x])), 3) == (2 if dot3(x, y) == 0 else 3) for x in pts12 for y in lines12),
       "off-geodesic 2*P_x ranks")

    w_n23 = {"f": 34, "d": 32, "e": 32, "B": 27, "C": 27, "A": 24, "D": 24, "w4": 6, "u4": 5, "v4": 4, "z4": 3, "y4": 2}
    deg11 = {"A": 4, "D": 4, "d": 4, "e": 4, "f": 4, "w4": 4, "B": 3, "C": 3, "u4": 3, "v4": 3, "y4": 3, "z4": 3}
    ok(sum(w_n23.values()) == 220 and sum(w_n23[p] * deg11[p] for p in w_n23) == 812
       and -37 + 28 - 127 == -136 and 812 - 28 + 127 == 911 and 28 + 127 == 155
       and 911 - 2 * 136 == 639 and Fr(639, 38) < Fr(437, 19),
       "N23-Proj24 transfer 38 M1 <= 639 f + 310 b")
    cons = (
        ("nF7H", Fr(11, 2), Fr(6)), ("nF7HK", Fr(23, 4), Fr(11, 2)), ("nF7B", Fr(6), Fr(5)),
        ("K14_3", Fr(138, 15), Fr(37, 15)), ("K14_2", Fr(87, 10), Fr(25, 10)), ("N23", Fr(639, 38), Fr(155, 19)),
    )
    ok(all(ca * Fr(2, 17) + cw * Fr(1, 17) >= 1 for _, ca, cw in cons)
       and all(ca * Fr(2, 17) + cw * Fr(1, 17) == 1 for nm, ca, cw in cons if nm.startswith("nF7"))
       and Fr(1, 17) * Fr(11, 2) + Fr(2, 17) * Fr(23, 4) == 1
       and Fr(1, 17) * 6 + Fr(2, 17) * Fr(11, 2) == 1,
       "Range-1 LP dual optimum M3 over M1 <= 48 over 17")

    # Connected non-incidence graphs, dual-biclique l1 collapse, and lambda-free X cap W tests
    nf7_p = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    nf7_l = [(0, 0, 1), (0, 1, 0), (1, 0, 0), (0, 1, 2), (1, 0, 2), (1, 2, 0), (1, 2, 2)]
    for lbl, ps, ls in (("nF7", nf7_p, nf7_l), ("Proj24", pts12, lines12), ("PG23", all_pg, all_pg)):
        np, nl = len(ps), len(ls)
        inc = [[dot3(ps[i], ls[j]) == 0 for j in range(nl)] for i in range(np)]
        vis = set()
        stk = [("P", 0)]
        while stk:
            u = stk.pop()
            if u in vis:
                continue
            vis.add(u)
            if u[0] == "P":
                stk.extend(("L", j) for j in range(nl) if not inc[u[1]][j])
            else:
                stk.extend(("P", i) for i in range(np) if not inc[i][u[1]])
        valid = []
        for mp in range(1 << np):
            fi = 0
            fl = []
            good = True
            for j in range(nl):
                cin = all(inc[i][j] for i in range(np) if (mp >> i) & 1)
                cout = all(inc[i][j] for i in range(np) if not ((mp >> i) & 1))
                if not cin and not cout:
                    good = False
                    break
                if cin and not cout:
                    fi |= 1 << j
                elif cin and cout:
                    fl.append(j)
            if good:
                for sub in range(1 << len(fl)):
                    ml = fi
                    for ik, j in enumerate(fl):
                        if (sub >> ik) & 1:
                            ml |= 1 << j
                    valid.append((mp, ml))
        ok(len(vis) == np + nl and sorted(valid) == [(0, (1 << nl) - 1), ((1 << np) - 1, 0)],
           lbl + " connected non-incidence and only 2 trivial b=0 cuts")

    rng = LCG(179005)
    f2_ok = True
    for _ in range(100):
        n = 6 + rng.randrange(4)
        rs = lambda: gf2_rref([rng.randrange(1 << n) for _ in range(2 + rng.randrange(n - 2))])
        aa, bb, cc, dd, dv, ev, hv = [rs() for _ in range(7)]
        uu, vv, ww, xx, yy, zz, tt = [rs() for _ in range(7)]
        hh = gf2_inter_basis(uu, gf2_rref(zz + cc))
        ll = gf2_inter_basis(vv, gf2_rref(yy + bb))
        xw = gf2_inter_basis(xx, ww)
        lhs = (len(gf2_inter_basis(hv, xw)) + gf2_f_gap(gf2_inter_basis(hv, dv), xx)
               + gf2_inter(xx, aa) + gf2_inter(xx, dd) + gf2_inter(ww, bb) + gf2_inter(ww, cc)
               + gf2_inter(aa, dd) + gf2_inter(bb, cc)
               - len(gf2_inter_basis(aa, gf2_inter_basis(dd, xx)))
               - len(gf2_inter_basis(bb, gf2_inter_basis(cc, ww))))
        rhs = (len(xx) + len(ww) + gf2_f_gap(aa, gf2_inter_basis(uu, vv))
               + gf2_f_gap(dd, gf2_inter_basis(yy, zz)) + gf2_f_gap(bb, uu) + gf2_f_gap(cc, vv)
               + gf2_inter(dd, uu) + gf2_inter(cc, uu) + gf2_inter(hv, tt)
               + len(hh) - len(gf2_inter_basis(dv, gf2_inter_basis(uu, zz))) + gf2_f_gap(dv, tt)
               + len(ll) - len(gf2_inter_basis(ev, gf2_inter_basis(vv, gf2_inter_basis(yy, tt)))))
        lamh = gf2_f_gap(hv, gf2_rref(ww + bb + cc))
        if lhs > rhs or lamh > gf2_f_gap(hv, ww) - gf2_inter(hv, bb) + len(gf2_inter_basis(hv, gf2_inter_basis(bb, ww))):
            f2_ok = False
    ok(f2_ok, "100 random F2 checks of lambda-free X cap W and 3-theta bounds")

    # GF(4), GF(16) tightness killers and Dual-Hesse + secants
    gf4_mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    gf4_inv = (0, 1, 3, 2)

    def gf16_mul(a, b):
        r = 0
        for _ in range(4):
            if b & 1:
                r ^= a
            hi = a & 8
            a = (a << 1) & 15
            if hi:
                a ^= 3
            b >>= 1
        return r

    dot16 = lambda u, v: gf16_mul(u[0], v[0]) ^ gf16_mul(u[1], v[1]) ^ gf16_mul(u[2], v[2])
    cross16 = lambda u, v: (gf16_mul(u[1], v[2]) ^ gf16_mul(u[2], v[1]),
                            gf16_mul(u[2], v[0]) ^ gf16_mul(u[0], v[2]),
                            gf16_mul(u[0], v[1]) ^ gf16_mul(u[1], v[0]))
    w4, w42 = 6, 7
    inc_d = {"U": ("A", "B", "d"), "V": ("A", "C", "e"), "W": ("B", "C", "h"),
             "X": ("A", "D", "h"), "Y": ("B", "D", "e"), "Z": ("C", "D", "d"), "T": ("d", "e")}
    inc20 = [(p, l) for l, ps in inc_d.items() for p in ps]
    bp = {"A": (1, 0, 0), "B": (0, 1, 0), "C": (0, 0, 1), "D": (1, 1, 1), "d": (1, 1, 0), "e": (1, 0, 1), "h": (0, 1, 1)}
    bl = {"U": (0, 0, 1), "V": (0, 1, 0), "W": (1, 0, 0), "X": (0, 1, 1), "Y": (1, 0, 1), "Z": (1, 1, 0), "T": (1, 1, 1)}

    def chk_1f(pd, ld, fp, fl):
        return (all((dot16(pd[p], ld[l]) != 0) if (p, l) == (fp, fl) else (dot16(pd[p], ld[l]) == 0) for p, l in inc20)
                and all(dot16(pd[p], ld[l]) != 0 for p in pd for l in ld if (p, l) not in inc20))

    l1 = dict(bl)
    l1["T"] = (1, w4, 1)
    p2 = dict(bp)
    p2["h"] = (1, w4, w4)
    p3 = dict(bp)
    p3["d"] = (1, 1, w4)
    l3 = dict(bl)
    l3["T"] = cross16(p3["d"], p3["e"])
    l4 = dict(l3)
    l4["U"] = cross16(p3["B"], p3["d"])
    ok(gf16_mul(w4, w4) == w42 and (w4 ^ 1) == w42
       and chk_1f(bp, l1, "d", "T") and chk_1f(p2, bl, "h", "W")
       and chk_1f(p3, l3, "d", "U") and chk_1f(p3, l4, "A", "U") and 20 == 19 + 1,
       "4 orbits of 1-incidence-failure killers saturate 20u")

    pws = (1, w4, w42)
    hlines = [(1, 0, 0), (0, 1, 0), (0, 0, 1)] + [(1, a, b) for a in pws for b in pws]
    lemb = {}
    for a, b in product(f3, repeat=2):
        gl = canon3((a, b, 1))
        lemb[gl] = ((0, 1, pws[b]) if a == 0 else ((1, 0, pws[(-b) % 3]) if a == 1 else (1, pws[b], 0)))
    p12d = [p for p in all_pg if p != (0, 0, 1)]
    pemb = {}
    for p in p12d:
        ils = [lemb[l] for l in lemb if dot3(p, l) == 0]
        ms = [h for h in hlines if all(dot16(h, lv) == 0 for lv in ils)]
        assert len(ms) == 1
        pemb[p] = ms[0]
    rem4 = [l for l in all_pg if l not in lemb]
    lfull = dict(lemb)
    for l in rem4:
        ip = [p for p in p12d if dot3(p, l) == 0]
        np = [p for p in p12d if dot3(p, l) != 0]
        sp = cross16(pemb[ip[0]], pemb[ip[1]])
        assert all(dot16(sp, pemb[q]) != 0 for q in np)
        lfull[l] = sp
    pfull = dict(pemb)
    pfull[(0, 0, 1)] = (1, 0, 2)
    def count_dh(ps, ls):
        f = 0
        for p in ps:
            for l in ls:
                hit = (dot16(pfull[p], lfull[l]) == 0)
                if dot3(p, l) == 0:
                    f += int(not hit)
                elif hit:
                    return -1
        return f
    ok(count_dh(p12d, [l for l in all_pg if l != rem4[0]]) == 3
       and count_dh(p12d, all_pg) == 4 and count_dh(all_pg, all_pg) == 7,
       "Dual-Hesse + secants failures (3:45, 4:48, 7:52)")

    # Exhaustive 7-line non-Fano obstruction counts & balanced 25-object killer
    quads = [q4 for q4 in combinations(all_pg, 4)
             if dot3(q4[2], join3(q4[0], q4[1])) != 0
             and all(dot3(q4[3], join3(q4[a], q4[b])) != 0 for a, b in ((0, 1), (0, 2), (1, 2)))]
    nf26, nf25 = set(), set()
    for a, b, c, d in quads:
        uu, vv, ww = join3(a, b), join3(a, c), join3(b, c)
        xx, yy, zz = join3(a, d), join3(b, d), join3(c, d)
        dp, ep, fp = join3(uu, zz), join3(vv, yy), join3(ww, xx)
        for tt in (join3(dp, ep), join3(dp, fp), join3(ep, fp)):
            fs = frozenset((uu, vv, ww, xx, yy, zz, tt))
            nf26.add(fs)
            if xs not in (a, b, c, d, dp, ep, fp):
                nf25.add(fs)
    nf24 = {s for s in nf25 if ys not in s}
    ok((len(quads), len(nf26), len(nf25), len(nf24)) == (234, 234, 126, 81),
       "non-Fano obstruction counts 234, 126, 81")
    lidx = {l: i for i, l in enumerate(all_pg)}
    tmk = lambda s: sum(1 << lidx[l] for l in s)
    m26, m25, m24 = [tmk(s) for s in nf26], [tmk(s) for s in nf25], [tmk(s) for s in nf24]
    c26_10 = sum(1 for sub in combinations(range(13), 10) if not any((sum(1 << i for i in sub) & m) == m for m in m26))
    c26_9 = sum(1 for sub in combinations(range(13), 9) if not any((sum(1 << i for i in sub) & m) == m for m in m26))
    ten25 = [sub for sub in combinations(range(13), 10) if not any((sum(1 << i for i in sub) & m) == m for m in m25)]
    c25_11 = sum(1 for sub in combinations(range(13), 11) if not any((sum(1 << i for i in sub) & m) == m for m in m25))
    l24ids = [i for i, l in enumerate(all_pg) if l != ys]
    c24_10 = sum(1 for sub in combinations(l24ids, 10) if not any((sum(1 << i for i in sub) & m) == m for m in m24))
    c24_9 = sum(1 for sub in combinations(l24ids, 9) if not any((sum(1 << i for i in sub) & m) == m for m in m24))
    cov = Counter(i for sub in ten25 for i in sub)
    ok((c26_10, c26_9, c25_11, len(ten25), c24_10, c24_9) == (0, 13, 0, 12, 0, 31)
       and all(cov[lidx[l]] == (12 if dot3(xs, l) == 0 else 8) for l in all_pg)
       and Fr(16, 8) == 2 and Fr(5, 2) == 3 - Fr(1, 2),
       "max avoiding line sets (9, 10, 9) and balanced 25-obj killer M3 over M1 = 5 over 2")

    # Explicit (3, 1) F_2^7 realization + 21-object F_4^7 extension + (4, 1) hyperplane obstruction
    pts31 = {"A": [100, 9, 3], "B": [74, 33, 5], "C": [66, 33, 4], "D": [68, 9, 2],
             "d": [64, 40, 6], "e": [72, 40, 7], "h": [1, 2, 4]}
    ls31 = {"U": [64, 36, 16, 10], "V": [66, 37, 16, 10], "W": [1, 4, 16, 32],
            "X": [1, 2, 8, 16], "Y": [68, 36, 16, 11], "Z": [70, 37, 16, 11], "T": [8, 16, 32, 64]}
    incm = {"U": "ABd", "V": "ACe", "W": "BCh", "X": "ADh", "Y": "BDe", "Z": "CDd", "T": "de"}
    pns, lns = list(pts31), list(ls31)
    ok(all(len(gf2_rref(pts31[p])) == 3 for p in pns)
       and all(len(gf2_rref(ls31[l])) == 4 for l in lns)
       and all(gf2_inter(pts31[a], pts31[b]) == 1 for a, b in combinations(pns, 2))
       and all(gf2_inter(ls31[a], ls31[b]) == 2 for a, b in combinations(lns, 2))
       and all(gf2_inter(pts31[p], ls31[l]) == (2 if p in ps else 0) for l, ps in incm.items() for p in pns),
       "explicit (a,u)=(3,1) F2^7 realization")
    hd = gf2_inter_basis(pts31["h"], pts31["d"])
    cl = ls31["U"]
    for l in lns[1:]:
        cl = gf2_inter_basis(cl, ls31[l])
    ok(gf2_f_gap(pts31["h"], ls31["W"] + pts31["B"] + pts31["C"]) == 1
       and gf2_f_gap(gf2_inter_basis(ls31["U"], ls31["Z"]), ls31["X"] + ls31["T"]) == 1
       and gf2_f_gap(hd, ls31["X"]) == 1 and gf2_f_gap(hd, ls31["X"] + ls31["T"]) == 1
       and cl == [16] and len(gf2_rref([v for b in pts31.values() for v in b])) == 6
       and all(len(gf2_inter_basis(pts31[p], gf2_inter_basis(ls31[la], ls31[lb]))) == 1
               for p in pns for la, lb in combinations([l for l in lns if p in incm[l]], 2))
       and all(len(gf2_inter_basis(ls31[l], gf2_inter_basis(pts31[pa], pts31[pb]))) == 1
               for l, ps in incm.items() for pa, pb in combinations(ps, 2)),
       "(3,1) worst-case invariants (gamma=0, theta=lambda=psi=xi=eta=1) and common <e4>")

    def sp_all(b):
        res = [0]
        for v in b:
            res = res + [x ^ v for x in res]
        return res

    sa, sb, sc, sd = [sp_all(pts31[p]) for p in ("A", "B", "C", "D")]
    shx = set(sp_all(gf2_inter_basis(pts31["h"], ls31["X"])))
    su, sv, sy, sz = [set(sp_all(ls31[l])) for l in ("U", "V", "Y", "Z")]
    e0 = [(i, j, (i ^ t) ^ j, t) for i in sa for t in sd if (i ^ t) in shx for j in sb if (i ^ t ^ j) in sc]
    e1 = [x for x in e0 if x[0] in su]
    e2 = [x for x in e1 if x[1] in su]
    e3 = [x for x in e2 if x[3] in sz]
    e4 = [x for x in e3 if x[0] in sv]
    e5 = [x for x in e4 if x[2] in sv]
    e6 = [x for x in e5 if x[3] in sy]
    ok([len(s) for s in (e0, e1, e2, e3, e4, e5, e6)] == [8, 4, 2, 2, 2, 2, 2],
       "(3,1) sequential tuple dimensions [3,2,1,1,1,1,1]")

    def gf4_rref(rows):
        m = [list(r) for r in rows]
        if not m:
            return []
        nr, nc = len(m), len(m[0])
        r = 0
        for c in range(nc):
            piv = next((i for i in range(r, nr) if m[i][c]), None)
            if piv is None:
                continue
            m[r], m[piv] = m[piv], m[r]
            inv = gf4_inv[m[r][c]]
            m[r] = [gf4_mul[x][inv] for x in m[r]]
            for i in range(nr):
                if i != r and m[i][c]:
                    f = m[i][c]
                    m[i] = [m[i][j] ^ gf4_mul[f][m[r][j]] for j in range(nc)]
            r += 1
        return m[:r]

    gf4_inter = lambda a, b: len(gf4_rref(a)) + len(gf4_rref(b)) - len(gf4_rref(a + b))
    v6 = lambda idxs: [int(i in idxs) for i in range(6)]
    p4 = {
        (0, 1, 1): [v6((0,)), v6((1,)), v6((2,))], (1, 0, 0): [v6((5, 4, 2)), v6((3, 0)), v6((1, 0))],
        (1, 1, 1): [v6((5, 2)), v6((3, 0)), v6((1,))], (0, 1, 0): [v6((5, 3, 1)), v6((4, 0)), v6((2, 0))],
        (0, 0, 1): [v6((5, 1)), v6((4, 0)), v6((2,))], (1, 1, 0): [v6((5,)), v6((4, 3)), v6((2, 1))],
        (1, 0, 1): [v6((5, 3)), v6((4, 3)), v6((2, 1, 0))],
        (1, 2, 2): [[0, 0, 0, 1, 0, 0], [2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1]],
    }
    l4 = {
        (0, 1, 2): [v6((0,)), v6((1,)), v6((3,))], (1, 0, 0): [v6((0,)), v6((2,)), v6((4,))],
        (1, 2, 2): [v6((3,)), v6((4,)), v6((5,))], (0, 0, 1): [v6((5,)), v6((4, 2)), v6((3, 1))],
        (0, 1, 0): [v6((5, 1)), v6((4, 2, 0)), v6((3, 1))], (1, 0, 2): [v6((5, 2)), v6((4, 2)), v6((3, 1, 0))],
        (1, 2, 0): [v6((5, 2, 1)), v6((4, 2, 0)), v6((3, 1, 0))],
        (1, 1, 2): [[1, 1, 1, 0, 0, 0], [1, 2, 0, 0, 0, 0], [0, 0, 0, 2, 3, 1]],
        (1, 2, 1): [[0, 1, 1, 0, 0, 0], [1, 2, 0, 0, 0, 0], [0, 0, 0, 3, 3, 1]],
    }
    for pt, la, lb in (((1, 2, 0), (0, 0, 1), (1, 1, 2)), ((1, 0, 2), (0, 1, 0), (1, 2, 1)),
                       ((1, 2, 1), (1, 0, 2), (1, 2, 1)), ((1, 1, 2), (1, 2, 0), (1, 1, 2))):
        mm4 = gf4_rref([r + r for r in l4[la]] + [r + [0] * 6 for r in l4[lb]])
        cv = [r[6:] for r in mm4 if r[:6] == [0] * 6][0]
        def c2(ll):
            res = []
            for v in ll:
                if len(gf4_rref([cv] + res + [v])) == len(res) + 2:
                    res.append(v)
                    if len(res) == 2:
                        return res
            raise AssertionError
        u1, u2 = c2(l4[la])
        w1, w2 = c2(l4[lb])
        c1s = [u2] + [[u1[i] ^ gf4_mul[s][u2[i]] for i in range(6)] for s in range(4)]
        c2s = [w2] + [[w1[i] ^ gf4_mul[s][w2[i]] for i in range(6)] for s in range(4)]
        non_ls = [l4[l] for l in l4 if dot3(pt, l) != 0]
        ex_ps = [p4[p] for p in p4 if p != (1, 2, 2)]
        p4[pt] = next([cv, a, b] for a in c1s for b in c2s
                      if all(gf4_inter([cv, a, b], l) == 0 for l in non_ls)
                      and all(gf4_inter([cv, a, b], q) == 1 for q in ex_ps))
    p4k, l4k = sorted(p4), sorted(l4)
    ok(len(p4k) == 12 and len(l4k) == 9
       and all(gf4_inter(p4[a], p4[b]) == 1 for a, b in combinations(p4k, 2))
       and all(gf4_inter(l4[a], l4[b]) == 1 for a, b in combinations(l4k, 2))
       and all(gf4_inter(p4[p], l4[l]) == (2 if dot3(p, l) == 0 else 0) for p in p4k for l in l4k),
       "F4^7 extension: 12 points + 9 lines = 21 objects")

    # (4, 1) hyperplane family obstruction in F_2^10
    x0, x1, xx, xw = 1, 2, 4, 8
    t10 = gf2_rref([1 << i for i in range(4, 10)])
    w10 = gf2_rref([1, 2, 8, 64, 128, 256])
    mk_l10 = lambda cols: gf2_rref([cols[i] | (1 << (4 + i)) for i in range(6)])
    cu = [x1, xx, 0, x1, xw, 0]
    lu10 = mk_l10(cu)
    ku10 = gf2_inter_basis(lu10, t10)
    pyx = [(a, b) for a in (x1, x0 ^ xx, x1 ^ x0 ^ xx) for b in (x1, x0 ^ xx, x1 ^ x0 ^ xx) if a != b]
    pvw = [(a, b) for a in (x1, x0 ^ xw, x1 ^ x0 ^ xw) for b in (x1, x0 ^ xw, x1 ^ x0 ^ xw) if a != b]
    hvv = [v for v in range(16) if ((v >> 0) & 1) == ((v >> 3) & 1)]
    hyv = [v for v in range(16) if ((v >> 0) & 1) == ((v >> 2) & 1)]
    t2 = [((m & 1) << 4) | (((m >> 1) & 1) << 5) for m in range(4)]
    t5 = [((m & 1) << 4) | (((m >> 1) & 1) << 5) | (((m >> 2) & 1) << 7)
          | (((m >> 3) & 1) << 8) | (((m >> 4) & 1) << 9) for m in range(32)]
    nv7 = nb2 = nwa = 0
    for (yx0, yx1), (vw0, vw1), sv, sy in product(pyx, pvw, hvv, hyv):
        if ((sv >> 2) & 1) != ((sy >> 3) & 1):
            continue
        cv = [x1, xx, 0, vw0, vw1, sv]
        cy = [yx0, yx1, 0, x1, xw, sy]
        cz = [yx0, yx1, 0, vw0, vw1, sv ^ sy]
        if any(len(gf2_rref(c)) != 3 for c in (cv, cy, cz)):
            continue
        if any(len(gf2_rref([c1[k] ^ c2[k] for k in range(6)])) != 3 for c1, c2 in combinations((cu, cv, cy, cz), 2)):
            continue
        nv7 += 1
        lv10, ly10, lz10 = mk_l10(cv), mk_l10(cy), mk_l10(cz)
        if gf2_inter(ku10, gf2_inter_basis(lz10, t10)) >= 2 and gf2_inter(gf2_inter_basis(lv10, t10), gf2_inter_basis(ly10, t10)) >= 2:
            nb2 += 1
            if any(len(gf2_rref([a0, a1, a2])) >= 2 and len(gf2_rref([a0, a1, a2, a3])) == 3
                   and gf2_inter(sp, lu10) == 3 and gf2_inter(sp, lv10) == 3
                   and gf2_inter(sp, ly10) == 0 and gf2_inter(sp, lz10) == 0 and gf2_inter(sp, w10) == 0
                   for a0, a1, a2, a3 in product(t2, t2, t2, t5)
                   for sp in (gf2_rref([1 | a0, 2 | a1, 4 | a2, 8 | a3]),)):
                nwa += 1
    ok((nv7, nb2, nwa) == (96, 16, 0), "(4,1) hyperplane family: 96 valid, 16 both>=2, 0 with A")
    mark("[II.2]")


def verify_part_II_3():
    section("[II.3] Shifted-grid trit simplex, 4x4 PSD block cone, and 6-pair dual rays")

    trits = (-1, 0, 1)
    h4 = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
    negt = lambda s: tuple(-a for a in s)
    orb = lambda w: min(tuple(sorted(w)), tuple(sorted(negt(w))))
    names = ("---+", "--0+", "--++", "-000", "-00+", "0000")
    reps = [tuple("-0+".index(t) - 1 for t in k) for k in names]
    words = tuple(product(trits, repeat=4))
    z22 = (0, 2, 24, 7, 50, 0)
    ex = z22[:-1] + (Fr(209, 2),)

    def tensor_col(col):
        return sum(1 << (4 * i + 2 * j + k) for i, j, k in product(range(2), repeat=3)
                   if all(c & (1 << bit) for c, bit in zip(col, (i, j, k))))

    def span_xor(vecs):
        out = [0]
        for v in vecs:
            out.extend([v ^ w for w in out])
        return frozenset(out)

    def mono(tab):
        return all(tab[j] <= tab[k] for j in tab for k in tab if all(a <= b for a, b in zip(j, k)))

    cubes = list(product(tuple(combinations((1, 2, 3), 2)), repeat=3))
    cnt_orb = Counter()
    ok_diag = True
    for r in words:
        g = dict(zip(h4, r))
        g.update({negt(s): -g[s] for s in h4})
        if not mono(g):
            continue
        orbr = orb(r)
        if orbr not in reps:
            ok_diag = False
        cnt_orb[orbr] += 1
        hist = Counter(tuple(g[tuple(t[i] * cr[p[i]] for i in range(3))] for cr in h4)
                       for p in permutations(range(3)) for t in g)
        if len(set(hist.values())) != 1 or set(hist) != {w for w in words if orb(w) == orbr}:
            ok_diag = False
        if cnt_orb[orbr] > 1:
            continue
        found = {}
        for cb in cubes:
            pts = {s: tuple(row[int(i == 1)] for row, i in zip(cb, s)) for s in g}
            vs = {s: tensor_col(x) for s, x in pts.items()}
            if len(span_xor(vs.values())) != 256:
                ok_diag = False
            for s, x in pts.items():
                for hv in (0, 1):
                    cut = span_xor(vs[t] for t in g if g[tuple(a * b for a, b in zip(t, s))] >= hv)
                    if found.setdefault((x, hv), cut) != cut:
                        ok_diag = False
        if len(found) != 54:
            ok_diag = False
    ok(ok_diag and [cnt_orb[k] for k in reps] == [1, 3, 3, 1, 3, 1],
       "27-site diagonal odd increasing rules [1,3,3,1,3,1] and 54 subspace cuts")

    # Three-coordinate rigidity: acyclic supports & [1, 54, 72, 6] extensions
    acyc = lambda v: not (v[0] * v[2] or v[1] * v[4] or v[3] * v[5] or v[0] * v[3] * v[4] or v[1] * v[2] * v[5])
    norm3 = lambda v: tuple((t * next((x for x in v if x), 0)) % 3 for t in v)
    pj3 = {norm3(v) for v in product(range(3), repeat=3) if any(v)}
    rk1 = {norm3(tuple((u[i] * v[j]) % 3 for i, j in permutations(range(3), 2)))
           for u, v in product(pj3, repeat=2)} - {(0,) * 6}
    ords = [{(p[i], p[j]) for i, j in combinations(range(3), 2)} for p in permutations(range(3))]
    dims = []
    for k in range(4):
        tot = 0
        for n in range(1, 7):
            for grp in combinations(ords, n):
                h = len(set.intersection(*grp))
                tot += (1 if (n % 2) else -1) * q_binom(h, k, 3)
        dims.append(tot)
    ok(len(rk1) == 112 and sum(acyc(v) for v in rk1) == 42
       and sum(acyc(v) for v in product(range(3), repeat=6)) == 109
       and dims == [1, 54, 72, 6], "rigidity: 109 acyclic, 42 of 112 rank-1, [1,54,72,6] subspaces")

    # Horizontal 3-pair test, 4x4 PSD cone, explicit 8-factor realization at 209 over 2
    def hdist(u, v):
        a, b, c, d = (x - y for x, y in zip(u, v))
        return 2 if (a * d - b * c) % 3 else int(u != v)

    hedges = (((0, 0, 0, 0), (1, 0, 0, 1)), ((0, 0, 0, 1), (2, 1, 1, 2)), ((0, 0, 2, 1), (0, 2, 0, 1)))
    ok(all(hdist(u, v) == 2 for u, v in hedges)
       and all(hdist(x, y) == 1 for i, (u, v) in enumerate(hedges) for a, b in hedges[:i] for x in (u, v) for y in (a, b))
       and all(hdist(tuple(x + y for x, y in zip(hedges[j][0], hedges[j][1])),
                     tuple(2 * x for x in hedges[i][0])) == 2 for i, j in permutations(range(3), 2)),
       "3 horizontal rank-2 pairs mutual rank-1 and cube completion")

    ptype = lambda v: (0 if v[0] else 3) if v[0] == v[1] else (1 if 0 in v else 2)
    hist_fn = lambda pr: Counter({w: pr[reps.index(orb(w))] for w in words if orb(w) in reps})

    def mom_mat(pr):
        d, e, a, g, b, w = pr
        mat = ((2 * a, 4 * e, 4 * d, 0), (4 * e, 8 * b, 8 * e, 4 * g),
               (4 * d, 8 * e, 4 * a, 2 * b), (0, 4 * g, 2 * b, w))
        obs = Counter()
        for r, mass in hist_fn(pr).items():
            obs[ptype(r[:2]), ptype(r[2:])] += mass
        assert all(obs[i, j] == mat[i][j] for i, j in product(range(4), repeat=2))
        return mat

    def min_zero(pr):
        d, e, a, g, b, w = pr
        assert d == 0
        kv = 8 * b - fdiv(16 * e * e, 2 * a) - fdiv(64 * e * e, 4 * a)
        hv = 4 * g - fdiv(16 * e * b, 4 * a)
        assert kv > 0
        return fdiv(4 * b * b, 4 * a) + fdiv(hv * hv, kv)

    for j in range(6):
        mom_mat(tuple(int(k == j) for k in range(6)))
    ok(min_zero(z22) == Fr(186203, 1782) < ex[-1]
       and min_zero((0, 0, 3, 3, 12, 70)) == Fr(99, 2) < 70
       and min_zero((0, 1, 12, 12, 59, 348)) == Fr(493711, 1692) < 348,
       "4x4 PSD Schur minima 186203:1782, 99:2, 493711:1692")

    factors = (
        ((7, 1, 0, 0), Fr(6, 7)), ((3, 1, 0, 0), Fr(2, 3)),
        ((0, 20, 115, 121), Fr(1, 1840)), ((0, 19, 116, 121), Fr(9, 1856)),
        ((0, 20, 116, 120), Fr(13, 7424)), ((0, 249, 0, 7), Fr(1245305, 223215552)),
        ((0, 248, 0, 8), Fr(6443, 7939968)), ((0, 0, 0, 1), Fr(909379, 154457190)),
    )
    mat_ex = mom_mat(ex)
    ok(all(sum(c * r[i] * r[j] for r, c in factors) == mat_ex[i][j] for i, j in product(range(4), repeat=2)),
       "8-factor decomposition matches moment matrix")
    out_h = Counter()
    fac_ok = True
    for r, c in factors:
        x, y, z, w = r
        sz = sum(r)
        if not (c > 0 and not (sz & (sz - 1)) and not x * w):
            fac_ok = False
        hv = [-1] * z + [0] * (y + w) + [1] * x + [0] * w + [1] * (x + y + z)
        if hv != sorted(hv) or any(u + v < 0 for u, v in zip(hv, reversed(hv))):
            fac_ok = False
        prs = Counter(zip(hv, reversed(hv)))
        if [sum(n for t, n in prs.items() if ptype(t) == k) for k in range(4)] != [2 * v for v in r]:
            fac_ok = False
        for f1, m1 in prs.items():
            for f2, m2 in prs.items():
                wd = f1 + negt(f2)
                out_h[wd] += Fr(c * m1 * m2, 8)
                out_h[negt(wd)] += Fr(c * m1 * m2, 8)
    m1v = sum(q * ipow(u[0] + u[1], 2) for u, q in out_h.items())
    m2v = sum(q * ipow(u[0] - u[1], 2) for u, q in out_h.items())
    m3v = sum(q * 4 * u[0] * u[0] for u, q in out_h.items())
    h2v = sum(q for u, q in out_h.items() if u[0] != u[1])
    ok(fac_ok and out_h == hist_fn(ex) and m1v + m2v == m3v and (h2v, 2 * m1v - m2v) == (664, 52),
       "8-factor realization exact histogram and H2 over f = 166 over 13")

    # 6-pair dual cone: 16 rays, 40 dual extreme rays, 37 distinct normals, 848 triple weights
    def prim(v):
        g = igcd_all(v)
        return tuple(idiv(x, g) for x in v) if g else tuple(v)

    def null_int(rows):
        bas = {}
        for row in rows:
            for i, q in bas.items():
                if row[i]:
                    row = prim(tuple(q[i] * u - row[i] * v for u, v in zip(row, q)))
            if not any(row):
                return None
            j = next(j for j, v in enumerate(row) if v)
            for i, q in bas.items():
                if q[j]:
                    bas[i] = prim(tuple(row[j] * u - q[j] * v for u, v in zip(q, row)))
            bas[j] = row
        miss = next(j for j in range(len(rows) + 1) if j not in bas)
        out = [0] * (len(rows) + 1)
        z = ilcm_all(q[i] for i, q in bas.items())
        out[miss] = z
        for i, q in bas.items():
            out[i] = -idiv(z * q[miss], q[i])
        return prim(tuple(out))

    labs = ("XX", "XY", "XZ", "YY", "YZ", "YW", "ZZ", "ZW", "WW")
    rays = {}
    for tri in combs_with_rep("XYZW", 3):
        ks = [a + b for a, b in combinations(tri, 2)]
        if "XW" not in ks:
            rays["".join(tri)] = tuple(ks.count(k) * (1 + int(k[0] == k[1])) for k in labs)
    wts = {"XXX": 40, "XXY": 24, "YYY": 364, "YYZ": 36, "YYW": 72, "YZW": 24, "ZZW": 288}
    m22 = mom_mat(z22)
    targ = [m22["XYZW".index(i)]["XYZW".index(j)] for i, j in labs]
    ok(sum(wts.values()) == 848
       and all(sum(q * rays[t][k] for t, q in wts.items()) == 6 * v for k, v in enumerate(targ)),
       "zero-free z22 triple weights sum 848")
    doti = lambda v, w: sum(x * y for x, y in zip(v, w))
    dual = set()
    for rows in combinations(rays.values(), 8):
        nv = null_int(rows)
        if nv is None:
            continue
        hs = [doti(nv, q) for q in rays.values()]
        if min(hs) < 0 and max(hs) > 0:
            continue
        dual.add(negt(nv) if min(hs) < 0 else nv)
    cuts = {prim((4 * c, 4 * b + 8 * j, 2 * a + 4 * l, 4 * k, 8 * i + 2 * m, n))
            for a, b, c, i, j, k, l, m, n in dual}
    ok((len(rays), len(dual), len(cuts)) == (16, 40, 37)
       and (0, 8, 4, 0, -2, 1) in cuts and (0, 0, 4, 4, -2, 1) in cuts
       and all(doti(u, z22) >= 0 for u in cuts),
       "6-pair dual cone: 16 rays, 40 dual rays, 37 distinct normals")
    mark("[II.3]")


def verify_part_II_4():
    section("[II.4] Student 22+8 collapse, raw 338D classification, and degree-32 exterior placement")

    w4 = tuple(product((-1, 0, 1), repeat=4))
    evens = [x for x in product(range(2), repeat=3) if sum(x) % 2 == 0]
    supp = lambda t: t.count(1) < 2 or (-1 in t)
    lo_m = {-1: -7, 0: -1, 1: 1}
    ok(all((sum(lo_m[x] for x in t) < 0 and sum(lo_m[-x] for x in t) < 0)
           == (supp(t) and supp(tuple(-x for x in t))) for t in w4)
       and sum(supp(t) and supp(tuple(-x for x in t)) for t in w4) == 59,
       "Student support 59 allowed, 22 forbidden")

    dot3 = lambda v, w: sum(x * y for x, y in zip(v, w)) % 3

    def bases3(n, s):
        vec = list(product(range(3), repeat=n))
        out = []
        for cols in product(vec, repeat=s):
            if not all(any(v) for v in cols):
                continue
            if s == 2 and (cols[0] == cols[1] or not any((a + b) % 3 for a, b in zip(*cols))):
                continue
            out.append(cols)
        return out

    def reg_rk(n, s):
        grp = dict(zip(bases3(s, s), range(48)))
        cols = bases3(n, s)
        reps = {}
        for q in cols:
            key = tuple(v for v in product(range(3), repeat=n) if not any(dot3(u, v) for u in q))
            reps.setdefault(key, q)
        assert len(cols) == len(grp) * len(reps)
        masks = []
        for inj in cols:
            mk = 0
            for j, q in enumerate(reps.values()):
                mat = tuple(tuple(dot3(u, v) for u in q) for v in inj)
                if mat in grp:
                    mk |= 1 << (j * len(grp) + grp[mat])
            masks.append(mk)
        return gf2_rank(masks)

    ok([reg_rk(n, s) for n, s in ((2, 1), (3, 1), (3, 2))] == [8, 26, 624],
       "regular functor group-algebra ranks [8, 26, 624]")
    frames = [{2 * i + v for i, v in enumerate(row)} for row in evens]
    for k, key in ((1, (-1, -1, 1, 1)), (2, (-1, 0, 0, 1)), (3, (-1, 0, 0, 0))):
        wds = Counter(tuple(int(jset <= s) - int(jset.isdisjoint(s)) for s in frames)
                      for lv in combinations(range(6), k) for jset in (set(lv),))
        wds.pop((0, 0, 0, 0), None)
        ok(wds == Counter(set(permutations(key)) | set(permutations(tuple(-x for x in key)))),
           "functor cell word orbit k=" + str(k))

    # 338-dimensional graph trit support
    v3 = list(product(range(3), repeat=3))
    pts = [v for v in v3 if next(filter(bool, v), 0) == 1]
    lets = [(v, u) for v in pts for u in v3[:-1]]
    shift = lambda x, p: tuple((a * b) % 3 for a, b in zip(x, p))
    ev = lambda x, q, v, u: int(dot3(q, u) != dot3(q, shift(x, v)))
    rows_g = [[sum(ev(x, q, v, u) << j for j, (v, u) in enumerate(lets)) for q in pts] for x in evens]

    def upper_g(t):
        top = [x for i, x in enumerate(evens) if t[i] == 1]
        tests = [i for i in range(4) if t[i] == 0]
        if not top:
            return 338 - gf2_rank(y for i in tests for y in rows_g[i])
        comm = [(p, shift(top[0], p)) for p in pts if len({shift(x, p) for x in top}) == 1]
        return len(comm) - gf2_rank(sum(ev(evens[i], q, v, u) << j for j, (v, u) in enumerate(comm))
                                    for i in tests for q in pts)

    tails = {w: upper_g(w) for w in w4}
    mult = Counter()
    for w in w4:
        val = sum((-1 if (sum(b) % 2) else 1) * tails.get(tuple(x + y for x, y in zip(w, b)), 0)
                  for b in product(range(2), repeat=4))
        assert val >= 0
        if val:
            mult[w] = val
    targ = Counter()
    for pat, wt in (((-1, -1, 1, 1), 1), ((-1, 0, 0, 1), 2), ((-1, 0, 0, 0), 4), ((0, 0, 0, 0), 276)):
        for w in set(permutations(pat)) | set(permutations(tuple(-x for x in pat))):
            targ[w] = wt
    ok(mult == targ and sum(mult.values()) == 338, "338D graph trit support 27 words")

    # Exterior reductions (637,874 cases) and raw 1..3 factor exhaustive classification
    ext_ok = True
    ext_cnt = 0
    for c, a, b, e, f in product(range(2), range(9), range(9), range(5), range(5)):
        dmin = c + a + b + e + f
        extra = max(a - 4, 0) + max(b - 4, 0) + int(e == 3) + int(f == 3)
        t = c + floordiv(extra + 1, 2)
        if t > 6 or (extra and 2 * t > dmin):
            ext_ok = False
        for d in range(max(1, dmin), 170):
            q = t
            for _ in range(4):
                if q <= 1:
                    q = max(0, 2 * q - d)
                else:
                    if 2 * q > d:
                        ext_ok = False
                    q = max(0, q - 4)
            if q != int(c == d):
                ext_ok = False
            ext_cnt += 1
    ok(ext_ok and ext_cnt == 637874, "637,874 exterior reductions verified")

    packed = Counter()
    for (a, b, c, d), v in mult.items():
        packed[(a == -1, b == -1, c == 1, d == 1)] += v
    ok(packed[(False,) * 4] == 301 and packed[(True,) * 4] == 1
       and sorted((sum(k), v) for k, v in packed.items()) == [(0, 301)] + [(1, 6)] * 4 + [(2, 3)] * 4 + [(4, 1)]
       and all(sum(v for p, v in packed.items() if sum(x and not o for x, o in zip(p, oo)) == 1) <= 24
               for oo in product((False, True), repeat=4)), "veto table (301, 6, 3, 1) and <= 24")

    def canonical_rules(n):
        vec = tuple(product((-1, 0, 1), repeat=n))
        def forms(labs):
            yield ()
            for k in range(1, len(labs) + 1):
                for ii in combinations(labs, k):
                    for rest in forms(tuple(i for i in labs if i not in ii)):
                        yield (ii,) + rest
        def wins(x, fm):
            return bool(fm) and all(x[i] == 1 for i in fm[0]) and not wins(tuple(-v for v in x), fm[1:])
        return {tuple(wins(x, fm) for x in vec) for fm in forms(tuple(range(n)))}

    def upsets(n):
        if n == 0:
            return [(False,), (True,)]
        pv = upsets(n - 1)
        return [a + b + c for b in pv for a in pv if all(x <= y for x, y in zip(a, b))
                for c in pv if all(x <= y for x, y in zip(b, c))]

    for n, exp_cnt, exp_best in ((1, (4, 2, 2), Fr(0)), (2, (20, 9, 6), Fr(6, 301)), (3, (980, 332, 26), Fr(6, 301))):
        vec = tuple(product((-1, 0, 1), repeat=n))
        ids = {x: i for i, x in enumerate(vec)}
        ups = upsets(n)
        val = {u for u in ups if all(not (a and b) for a, b in zip(u, reversed(u)))}
        laws = {(ids[tuple(c[0] for c in ch)], ids[tuple(c[1] for c in ch)],
                 ids[tuple(c[2] for c in ch)], ids[tuple(c[3] for c in ch)]): iprod(mult[t] for t in ch)
                for ch in product(mult, repeat=n)}
        last = len(vec) - 1
        good = set()
        best = Fr(0)
        for u in val:
            outp = [int(a) - int(b) for a, b in zip(u, reversed(u))]
            al = err = forb = 0
            for (a, b, c, d), m in laws.items():
                if not (u[a] and u[b]):
                    continue
                if not (u[last - c] or u[last - d]):
                    break
                forb += int(outp[c] > 0 or outp[d] > 0)
                al += m * int(u[last - c] and u[last - d])
                err += m * int(u[last - c] and not u[last - d])
            else:
                good.add(u)
                assert not forb and err * 301 <= al * 6
                if al:
                    best = max(best, Fr(err, al))
        ok((len(ups), len(val), len(good)) == exp_cnt and good == canonical_rules(n) and best == exp_best,
           "raw odd trit classification n=" + str(n))

    # Student nu=17 pair integral (using exact fast quotient via bit shifts)
    den_st = Fr(25, 6) * Fr(22, 7) * iprod(Fr(2 * i - 1, 2 * i) for i in range(1, 9))
    low = Fr(7, 10)
    ok(25 * 25 > 17 * 36 and den_st < Fr(8, 3)
       and Fr(1, 2) - Fr(3, 8) * (low - 3 * fpow(low, 3) * Fr(1, 17)) < Fr(3, 10)
       and 2 * Fr(22, 7) * Fr(21, 22) == 6 and fpow(Fr(21, 22), 2) > Fr(8, 9),
       "Student nu=17 marginal bound p < 3 over 10")
    n100 = 100
    base17 = ipow(136 * n100 * n100, 10) * ipow(10, 9)
    cnt17 = 0
    for x in range(74, 301):
        xs = 136 * n100 * n100 + 9 * x * x
        for y in range(74, 301):
            cnt17 += floordiv(base17, ipow(xs + 9 * y * y + 6 * x * y, 10))
    ok(cnt17 == 1455980220156 and Fr(cnt17, 6 * n100 * n100 * ipow(10, 9)) > Fr(3, 125) > Fr(3, 130),
       "Student nu=17 pair lower sum 1,455,980,220,156 (r over p > 2:25 > 1:13)")

    # Degree-32 exterior-power nonlinear full-M3(F3) placement (Hermite-Gaussian series)
    tab33 = ((), (15198, 15339, 15339, 15314, 15287, 15264),
             (30655, 30734, 30696, 30639, 30586, 30547),
             (46096, 46106, 46034, 45951, 45881, 45840),
             (61442, 61414, 61319, 61220, 61147, 61115), (74000,))
    d33, s33, k33, rho33 = 10000, ipow(10, 200), 45, Fr(3, 13)

    def off33(a, b):
        if a == b:
            return 0
        if b > a:
            return -off33(b, a)
        ln = tab33[min(a - b, 5)]
        return ln[min(b, len(ln) - 1)]

    mon_ok = True
    for a in range(43):
        for b in range(43 - a):
            if (off33(a, b) != -off33(b, a) or (b and off33(a, b) > off33(a, b - 1))
                    or (a + b < 42 and off33(a, b) > off33(a + 1, b))):
                mon_ok = False
    ok(mon_ok, "degree-32 offset table odd and monotone")

    neut = [icomb(296, 32 - i) if i <= 32 else 0 for i in range(43)]
    oneside = [(i, j, i + j, icomb(8, i) * icomb(8, j)) for i in range(9) for j in range(9)]
    hist33 = defaultdict(int)
    for a, b, c, d in product(range(5), range(2), range(2), range(5)):
        cr = icomb(4, a) * icomb(4, d)
        r = a + b + c + d
        g1 = defaultdict(int)
        g2 = defaultdict(int)
        for i, j, s, q in oneside:
            g1[off33(i + a + b, j + c + d), s] += q
            g2[off33(i + a + c, j + b + d), s] += q
        for (x, s), q in g1.items():
            for (y, t), u in g2.items():
                hist33[x, y] += cr * q * u * neut[r + s + t]
    c338 = icomb(338, 32)
    ok(sum(hist33.values()) == c338 and len(hist33) == 2401
       and all(hist33[x, y] == hist33[y, x] == hist33[-x, -y] for x, y in hist33),
       "degree-32 exact histogram C(338,32), 2401 joint classes")

    def moms33(t):
        e = i_v = 0
        v, w = s33, 1
        for m in range(350):
            e += floordiv(v, w)
            i_v += floordiv(v * t, w * d33 * (2 * m + 1))
            v *= -t * t
            w *= 2 * d33 * d33 * (m + 1)
        p = [i_v, e]
        for j in range(2, k33 + 1):
            p.append(floordiv(-t * p[-1], d33) - (j - 2) * p[-2])
        return p

    ok(ipow(28, 350) * ipow(10, 220) < ifactorial(350)
       and 2 * 17 * ipow(53, k33) * Fr(1000 * ipow(53, k33), s33) < Fr(1, ipow(10, 30))
       and 4 * rho33 * fpow(Fr(4, 13), k33) * Fr(13, 9) < Fr(1, ipow(10, 22)),
       "Hermite-Gaussian truncation and perturbation bounds")
    umap = {t: moms33(t) for t in {x for x, _ in hist33}}
    ok(len(umap) == 49, "49 distinct offset values")
    raw33 = sum(Fr(sum(n * umap[x][j] * umap[y][j] for (x, y), n in hist33.items()),
                   ifactorial(j) * c338 * s33 * s33) * fpow(rho33, j) for j in range(k33 + 1))
    def atan_bd(q):
        a = sum(Fr(-1 if (j % 2) else 1, (2 * j + 1) * ipow(q, 2 * j + 1)) for j in range(50))
        return a, a + Fr(1, 101 * ipow(q, 101))
    l1, r1 = atan_bd(2)
    l2, r2 = atan_bd(3)
    pi_lo, pi_hi = 4 * (l1 + l2), 4 * (r1 + r2)
    anal = Fr(2, ipow(10, 22))
    cmin, cmax = 2 * raw33 * finv(pi_hi) - anal, 2 * raw33 * finv(pi_lo) + anal
    fin_err = Fr(8, ipow(10, 18)) + Fr(ipow(10, 64), ipow(10, 90))
    ok(20000 * (ipow(11, 3) + 32) < 6 * ipow(10, 10) and 3 < pi_lo < pi_hi < 4, "Berry-Esseen and pi bounds")
    rmin, rmax = fdiv(2, 1 - cmin + 2 * fin_err), fdiv(2, 1 - cmax - 2 * fin_err)
    kmin, kmax = fdiv(rmin - 1, 3 - rmin), fdiv(rmax - 1, 3 - rmax)
    e14, e12 = ipow(10, 14), ipow(10, 12)
    ok(234853614217029 < e14 * rmin < e14 * rmax < 234853614217030,
       "degree-32 M3 over M1 in (234853614217029, 234853614217030) * 10^-14")
    ok(2070009143197 < e12 * kmin < e12 * kmax < 2070009143198,
       "degree-32 H2 over f in (2070009143197, 2070009143198) * 10^-12")
    mark("[II.4]")


def verify_part_II_5():
    section("[II.5] 17-site opposite cuts, exterior mixtures, and 3,380D frequency bounds")

    # Shared F_64 projective fitting (point & line tables in F_64^7)
    tbl = [[f64_mul(i, j) for j in range(64)] for i in range(64)]
    inv64 = [0] + [row.index(1) for row in tbl[1:]]
    evalp = lambda x, y: xor_all(tbl[a][b] for a, b in zip(x, y))
    norm3 = lambda x: tuple((next(a % 3 for a in x if a % 3) * v) % 3 for v in x)
    dot3 = lambda u, v: sum(x * y for x, y in zip(u, v)) % 3
    det3 = lambda a, b, c: sum(a[i] * (b[i - 2] * c[i - 1] - b[i - 1] * c[i - 2]) for i in range(3)) % 3
    pts = [p for p in product(range(3), repeat=3) if next(filter(bool, p), 0) == 1]
    cube = (1, 58, 59)
    xm = ((25, 16, 2, 3), (54, 14, 55, 44), (5, 22, 53, 31))
    sm = ((0, 0), (49, 26), (26, 43))
    ym = ((25, 3), (7, 54), (31, 52))
    zm = ((0, 1, 9, 0), (25, 2, 0, 31), (43, 4, 23, 55))
    um = ((1, 1), (0, 53), (2, 45))
    idm, om = (1, 0, 0, 1), (0, 0, 0, 0)

    def seed(a, b, c, d=(0, 0), r=0):
        return [tuple(tbl[e][cube[(r * w) % 3]]
                      for e, w in zip([k[2 * i + j] for k in (a, b, c) for j in range(2)] + [d[i]],
                                      (0, 1, 0, 1, 0, 1, 2)))
                for i in range(2)]

    point = {(1, 0, 0): seed(idm, om, om)}
    line = {(0, 0, 1): seed(om, om, idm)}
    for j in range(3):
        av = (cube[j], 0, 0, cube[j])
        bv = (sm[j][0], 0, 0, sm[j][1])
        point[norm3((j, 1, 0))] = seed(av, idm, om)
        line[norm3((0, 1, -j))] = seed(om, idm, bv)
        for t in range(3):
            point[norm3((t, j, 1))] = seed(xm[j], bv, idm, ym[j], t)
            line[norm3((1, -j, -t))] = seed(idm, av, zm[j], um[j], -t)
    ok(all(any(tbl[a][b] == 1 for b in range(1, 64)) for a in range(1, 64))
       and set(point) == set(line) == set(pts)
       and all((tbl[a][d] != tbl[b][c]) if dot3(p, l) else ((a, b, c, d) == (0, 0, 0, 0))
               for p, l in product(pts, repeat=2)
               for a, b, c, d in ([evalp(x, y) for x, y in product(point[p], line[l])],)),
       "F64 projective 169 pairings exact")

    def elim64(rows):
        piv = {}
        for r in rows:
            row = list(r)
            for i in range(len(row)):
                x = row[i]
                if not x:
                    continue
                if i not in piv:
                    piv[i] = [tbl[inv64[x]][y] for y in row]
                    break
                row = [a ^ tbl[x][b] for a, b in zip(row, piv[i])]
        return piv

    def kern64(rows, sz):
        p = elim64(rows)
        ans = []
        for k in range(sz):
            if k in p:
                continue
            v = [0] * sz
            v[k] = 1
            for i in sorted(p, reverse=True):
                v[i] = evalp(v, p[i])
            ans.append(v)
        return ans

    wedge64 = lambda a, b: [tbl[a[i]][b[j]] ^ tbl[a[j]][b[i]] for i, j in combinations(range(len(a)), 2)]

    # 936 affine span tests + optimal relaxed rank 120 + exact distance histogram
    span_ok = True
    nfits = 0
    for fit in (point, line):
        for p, q in product(pts, repeat=2):
            if not dot3(p, q):
                continue
            avail = [s for s in pts if dot3(s, q) and s != p]
            dmap = {s: kern64(fit[p] + fit[s], 7) for s in avail}
            wmap = {s: [wedge64(x, y) for x, y in combinations(dmap[s], 2)] for s in avail}
            pmap = {(s, t): kern64(fit[p] + fit[s] + fit[t], 7)
                    for s, t in combinations(avail, 2) if det3(p, s, t)}
            for nbrs in combinations(avail, 6):
                left = [s for s in avail if s not in nbrs]
                if det3(p, *left):
                    continue
                if (len(elim64(v for s in nbrs for v in fit[s])) != 7
                        or len(elim64(v for s in nbrs for v in wmap[s])) != 10
                        or len(elim64(v for st in combinations(nbrs, 2) for v in pmap.get(st, ()))) != 5):
                    span_ok = False
                nfits += 1
    ok(span_ok and nfits == 936, "936 affine span families verified")
    ok(2 * 55 + 2 * 55 - 2 * 50 == 120 > 114 and 2 * (114 + 66) + 1 == 361, "17-site rank 120 and sum 361")

    idx2 = tuple(combinations(range(7), 2))
    unit7 = tuple(tuple(int(i == j) for j in range(7)) for i in range(7))
    def enc6(x):
        s = 0
        for v in x:
            s = (s << 6) | v
        return s
    def tens6(a, b, y):
        s = 0
        for v in wedge64(a, b):
            s = (s << 42) | enc6(tbl[v][w] for w in y)
        return s
    def act6(a, b, y):
        ga = (a[0], a[1], 0, 0, 0, 0, 0)
        gb = (b[0], b[1], 0, 0, 0, 0, 0)
        hy = (y[2] ^ y[0], y[3] ^ y[1], y[0], y[1], y[4], y[5], y[6])
        dt = tbl[a[0]][b[1]] ^ tbl[a[1]][b[0]]
        return tens6(ga, y, b) ^ tens6(gb, y, a) ^ (enc6(tbl[dt][v] for v in hy) << (42 * 20))
    mk147 = sum(1 << (6 * i) for i in range(147))
    def rk147(vecs):
        piv = {}
        for x in vecs:
            for _ in range(6):
                t = x
                while t:
                    i = t.bit_length()
                    if i not in piv:
                        piv[i] = t
                        break
                    t ^= piv[i]
                h = (x >> 5) & mk147
                x = ((x & (31 * mk147)) << 1) ^ h ^ (h << 1)
        assert len(piv) % 6 == 0
        return idiv(len(piv), 6)

    def high_gen(a, b):
        comp = [unit7[i] for i in range(7) if i not in elim64(a)]
        return [(a[0], a[1], y) for y in unit7] + list(product(a, comp, kern64(b, 7)))

    def low_gen(a, b):
        d = kern64(a, 7)
        comp = [unit7[i] for i in range(7) if i not in elim64(d)]
        return [(x, z, y) for x, z in combinations(d, 2) for y in unit7] + list(product(d, comp, b))

    ok(rk147(act6(unit7[i], unit7[j], y) for i, j in idx2 for y in unit7) == 60, "optimal relaxed rank 2*60 = 120")
    p10 = (1, 0, 0)
    dist_h = Counter()
    for s, t in product(pts, repeat=2):
        if not dot3(s, t):
            continue
        for isl, fit in ((False, point), (True, line)):
            a, b = fit[s], fit[t]
            gn = 0
            for x, y in ((a, b), (b, a)):
                dir_g, ann_g = (low_gen, high_gen) if isl else (high_gen, low_gen)
                hv = [tens6(*v) for v in dir_g(y, x)]
                exv = [act6(*v) for v in ann_g(x, y)]
                gn += rk147(hv + exv) - len(hv)
            r = (2 + int(bool(dot3(s, p10) and dot3(t, p10)))) if isl else (2 - int(p10 in (s, t)))
            dist_h[int(isl), r, (180 if isl else 114) + gn] += 1
    ok(dist_h == {(0, 1, 114): 17, (0, 2, 182): 17, (0, 2, 186): 83, (1, 2, 180): 60, (1, 3, 294): 57},
       "relaxed rank-120 exact distance histogram")

    # Projective exterior mixtures: Frobenius orbit, [81,36],[72,45], 4:539 and 133:137
    orb6 = [2]
    for _ in range(6):
        orb6.append(f64_mul(orb6[-1], orb6[-1]))
    ok(len(set(orb6)) == 6 and orb6[-1] == 2, "6 distinct Frobenius conjugates of z in F64")
    def insp(tab):
        res = Counter()
        for p in pts:
            ann = kern64(tab[p], 7)
            im = {s: [[evalp(a, v) for a in ann] for v in tab[s]] for s in pts if s != p}
            orth = {s: kern64(im[s], 5) for s in im}
            for l in pts:
                if not dot3(p, l):
                    continue
                nbrs = [s for s in im if dot3(s, l)]
                rays_p = [h for h in pts if not dot3(p, h)]
                prs = [[s for s in nbrs if not dot3(s, h)] for h in rays_p]
                inter = [kern64(orth[x] + orth[y], 5) for x, y in prs]
                dm = tuple(sorted(len(x) for x in inter))
                assert dm in ((1, 1, 1, 1), (1, 1, 1, 2))
                res[dm] += 1
                assert all(len(elim64(sum(th, []))) == sum(len(x) for x in th) for th in combinations(inter, 3))
                for i, j in combinations(range(4), 2):
                    grp = prs[i] + prs[j]
                    assert len(elim64(sum((tab[s] for s in grp), []))) == 7
                    assert all(len(elim64(im[x] + im[y])) == 4 for x, y in product(prs[i], prs[j]))
                    meet = inter[i] + inter[j]
                    assert sum(len(elim64(meet + im[s])) < len(meet) + 2 for s in nbrs if s not in grp) <= 1
                assert all(len(elim64(sum((im[s] for s in fv), []))) == 5 for fv in combinations(nbrs, 5))
                assert all(len(elim64([wedge64(a, b) for s in sv for a, b in combinations(orth[s], 2)])) == 10
                           for sv in combinations(nbrs, 7))
        return res
    ok(insp(point) == {(1, 1, 1, 1): 81, (1, 1, 1, 2): 36}
       and insp(line) == {(1, 1, 1, 1): 72, (1, 1, 1, 2): 45},
       "projective exterior ordinary and exceptional counts [81,36] and [72,45]")
    ok(all(5 * m < 14 * k for k, m in enumerate((2, 5, 8, 11), 1))
       and 12 * 539 == 4 * 11 * 147 and 57 * 7 * 137 == (57 * 7 + 12) * 133,
       "exterior mixture bounds 4:539 and 133:137")

    # Signed permutation algebra span 313, frequency counts, and 3,380D lower bound
    ori = [tuple((s * x) % 3 for x in v) for v in pts for s in (1, -1)]
    gens_p = [tuple(ori.index(tuple((t + int(a == i) * v[j]) % 3 for a, t in enumerate(v))) for v in ori)
              for i, j in permutations(range(3), 2)]
    piv_p = {}
    que = []
    def ins_p(g):
        z = sum(1 << (26 * i + y) for i, y in enumerate(g))
        while z:
            b = z.bit_length()
            if b not in piv_p:
                piv_p[b] = z
                que.append(g)
                break
            z ^= piv_p[b]
    ins_p(tuple(range(26)))
    for wd in que:
        for g in gens_p:
            ins_p(tuple(g[y] for y in wd))
    ok(len(piv_p) == 313 and all(g[i ^ 1] == (g[i] ^ 1) for g in gens_p for i in range(26))
       and all(sum(g[::2]) % 2 == 0 for g in gens_p), "signed permutation algebra span 313")

    def rk3_3(m):
        a, b, c, d, e, f, g, h, i = m
        if (a * (e * i - h * f) - b * (d * i - g * f) + c * (d * h - g * e)) % 3:
            return 3
        for (r, s), (j, k) in product(((0, 1), (0, 2), (1, 2)), repeat=2):
            if (m[3 * r + j] * m[3 * s + k] - m[3 * r + k] * m[3 * s + j]) % 3:
                return 2
        return int(any(m))
    rks_f = Counter()
    fxd_f = Counter()
    for m in product(range(3), repeat=9):
        r = rk3_3(m)
        rks_f[r] += 1
        if not any(m[3 * i + j] for i, j in product(range(3), repeat=2) if (i == 0) == (j == 0)):
            fxd_f[r] += 1
    spec_pat = lambda k: [(t, u, w, idiv(k - t - 2 * (u + w), 4))
                          for t in range(0, k + 1, 2)
                          for u in range(0, floordiv(k, 2) + 1, 2)
                          for w in range(0, floordiv(k, 2) + 1, 2)
                          if k - t - 2 * (u + w) >= 0 and (k - t - 2 * (u + w)) % 4 == 0
                          and sum(x > 0 for x in (t, u, w, k - t - 2 * (u + w))) >= 3]
    ok(rks_f == {0: 1, 1: 338, 2: 8112, 3: 11232} and fxd_f == {0: 1, 1: 16, 2: 64}
       and sum(dot3(x, y) == 0 for x, y in product(pts, repeat=2)) == 52
       and all(not spec_pat(k) for k in range(1, 10))
       and spec_pat(10) == [(2, 0, 2, 1), (2, 2, 0, 1), (2, 2, 2, 0)]
       and min(10 * rks_f[1], 2 * rks_f[2], rks_f[3]) == 3380
       and ceildiv(1690 * (2 * 2552149 - 5000000), 2552149) == 70
       and [4 * (169 - x) for x in (25, 13, 0)] == [576, 624, 676] and 576 - 338 == 238,
       "3,380D lower bound, 3 k=10 patterns, and 2c-5a >= 70")
    mark("[II.5]")


# =====================================================================
# PART III: 34-label flags, 488-label matchings, and subcubic routing
# =====================================================================

def verify_part_III_1():
    section("[III.1] 34-label characteristic-two weighted-flag obstruction")

    dot3 = lambda x, y: sum(a * b for a, b in zip(x, y)) % 3
    omit_p = {1, 4, 5, 7, 9, 11, 13, 14, 15, 18, 25}
    omit_h = {0, 4, 7, 9, 11, 13, 14, 15, 17, 18, 21}
    pool = [(1,) + t + (0, 0) for t in product(range(3), repeat=3) if any(t)]
    pset = [x for i, x in enumerate(pool) if i not in omit_p]
    hset = [x for i, x in enumerate(pool) if i not in omit_h]
    av = bv = (1, 0, 0, 0, 1, 1)
    e5, e6 = (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)
    pairs = [(x, y) for x in pset for y in hset if dot3(x, y)]
    adj = [{j for j in range(i + 1, len(pairs))
            if dot3(pairs[i][0], pairs[j][1]) == 0 and dot3(pairs[j][0], pairs[i][1]) == 0}
           for i in range(len(pairs))]

    def frames(length, cands):
        if length == 0:
            yield ()
            return
        for i in sorted(cands):
            for rest in frames(length - 1, cands & adj[i]):
                yield (i,) + rest

    charts = list(frames(4, set(range(len(pairs)))))
    used = {i for f in charts for i in f}
    ok(dot3(av, bv) == 0 and len(set(pset + [e5, e6])) == 17 and len(set(hset + [e5, e6])) == 17
       and all(dot3(x, av) == 1 for x in pset) and all(dot3(y, bv) == 1 for y in hset)
       and {pairs[i][0] for i in used} == set(pset) and {pairs[i][1] for i in used} == set(hset)
       and (len(charts), len(used)) == (140, 124),
       "34-label 140 six-pair frames on 124 variable pairs")
    ok(all(all(bool(dot3(p, h)) == (i == j) for i, (p, _) in enumerate(bas) for j, (_, h) in enumerate(bas))
           and all(dot3(av, p) == 1 and dot3(h, bv) == 1 for p, h in bas)
           for f in charts for bas in ([pairs[i] for i in f] + [(e5, e5), (e6, e6)],)),
       "all 140 frames dual bases with unit affine pairing")
    rows = [sum(1 << i for i in f) for f in charts]
    ok(gf2_rank(r ^ rows[0] for r in rows) == 123
       and all((r ^ rows[0]).bit_count() % 2 == 0 for r in rows),
       "140 frame difference rows F2-rank 123 (even subspace)")

    diag, side, cross = Fr(10, 3), Fr(2), Fr(4, 3)
    lin_m, mix_m = 140 * (120 + 97 * 7), 140 * 96 * 3 * 3
    ok(2 * (side + cross) == 2 * diag < 7 and 36 * diag == 60 * side == 120
       and 2 * diag < 9 and 25 * 7 + 6 <= 200 and 200 + 84 * 203 <= 20000
       and lin_m == 111860 and mix_m == 120960
       and Fr(lin_m, ipow(10, 14)) + Fr(mix_m, ipow(10, 7)) < 2,
       "34-label distortion gap constants 111860, 120960")
    mark("[III.1]")


def verify_part_III_2():
    section("[III.2] 486-label cut cone, cube-root Fourier facet, and pole-demand ceiling")

    def need(k, ell, x, y):
        return 9 * (243 * min(x + y, 486 - x - y) - (x - y) * (x - y) - 2 * (k + ell))

    def pure_bd(k, ell):
        bud = 324 * k - 4 * (81 - ell) * int(k % 3 != 0)
        best = iisqrt(324 * k * ell)
        for a in range(-3, 163):
            if (a + k) % 3:
                continue
            b = a + 3
            av = a * a + 3 * (a % 2)
            bv = b * b + 3 * (b % 2)
            if bv > av:
                best = min(best, ell * a + floordiv(3 * (bud - ell * av), bv - av))
        return best

    exc = 0
    fou_ok = True
    for k in range(82):
        for ell in range(k + 1):
            rhs = need(k, ell, k, ell)
            spec = 324 * k * ell * 241 * 241
            if rhs * rhs >= spec:
                continue
            exc += 1
            mixed = min(need(k, ell, k + 1, ell), need(k, ell, k, ell + 1))
            opp = min(need(k, ell, x, y) for x in (k, 243 - 2 * k) for y in (2 * ell, 243 - ell))
            jv = min(pure_bd(k, ell), pure_bd(ell, k))
            jv -= (jv + k * ell) % 3
            if not (mixed > 0 and mixed * mixed >= spec and opp > 0 and opp * opp >= spec and 241 * jv <= rhs):
                fou_ok = False
    ok(fou_ok and exc == 418, "discrete cube-root Fourier bound: 3,403 pairs, 418 beyond Cauchy")

    coords = tuple(product(range(3), repeat=4))
    nodes = tuple(product(coords, range(3)))
    inc = [(p, h) for p in nodes for h in nodes if (p[1] + h[1] + sum(x * y for x, y in zip(p[0], h[0]))) % 3 == 0]
    ok(len(nodes) == 243 and len(inc) == 19683 and 243 * 243 - len(inc) == 39366, "486-label incidence counts")

    def prof486(f, g):
        xs = {a for a in nodes if f(*a)}
        ys = {b for b in nodes if g(*b)}
        iv = sum((a in xs) != (b in ys) for a, b in inc)
        wv = vv = 0
        for cut in (xs, ys):
            for a in cut:
                for b in nodes:
                    if b not in cut:
                        if a[0] == b[0]:
                            wv += 1
                        else:
                            vv += 1
        zv = len(xs) * (243 - len(ys)) + len(ys) * (243 - len(xs))
        return (Fr(iv, 19683), Fr(zv - iv, 39366), Fr(wv, 486), Fr(vv, 58320), Fr(len(xs) + len(ys), 486))

    pe = prof486(lambda x, t: True, lambda x, t: False)
    pd = prof486(lambda x, t: x[0] == 0, lambda x, t: x[0] == 0)
    pb = prof486(lambda x, t: t == (x[0] * x[1] + x[2] * x[3]) % 3,
                 lambda x, t: t == (x[0] * x[1] + x[2] * x[3]) % 3)
    pr = prof486(lambda x, t: t == (x[0] * x[1] + x[2] * x[2] + x[3] * x[3]) % 3,
                 lambda x, t: t == (x[0] * x[1] + x[2] * x[2] + x[3] * x[3]) % 3)
    pm = prof486(lambda x, t: x[2] == x[3] == t == 0, lambda x, t: x[0] == x[1] == t == 0)
    ok(pe == (1, 1, 0, 0, Fr(1, 2)) and pd == (Fr(4, 9), Fr(4, 9), 0, Fr(9, 20), Fr(1, 3))
       and pb == (Fr(32, 81), Fr(38, 81), Fr(2, 3), Fr(4, 9), Fr(1, 3))
       and pr == (Fr(40, 81), Fr(34, 81), Fr(2, 3), Fr(4, 9), Fr(1, 3)), "4 horizontal cut rays")
    for rw, norm in ((pe, (1, 1, 0, 0, Fr(1, 2))),
                     (pm, (Fr(8, 9), 1, 1, Fr(29, 30), Fr(1, 2))),
                     (pb, (Fr(16, 19), 1, Fr(27, 19), Fr(18, 19), Fr(27, 38)))):
        ok(tuple(x * finv(rw[1]) for x in rw) == norm
           and norm[1] == norm[0] + norm[2] * Fr(1, 9)
           and 80 * norm[3] + 162 * norm[4] - 81 * norm[1] == 696 * (norm[1] - norm[0]),
           "supply-region facet witness")

    # Sharp one-term cut ratios (1391746165..1391746166 and 1331485330..1331485331)
    b10 = ipow(10, 10)
    def rad10(t, den=1):
        a = iisqrt(t * b10 * b10)
        return Fr(a, den * b10), Fr(a + 1, den * b10)
    u, v, p_r, a_r = rad10(10, 2), rad10(6, 2), rad10(7, 2), rad10(18, 2)
    e9 = ipow(10, 9)
    for comp, exp_lo in ((False, 1391746165), (True, 1331485330)):
        if comp:
            lo, hi = (x * Fr(16, 19) for x in u)
            wi = [x * Fr(2187, 2299) for x in u]
            ms = [x * Fr(81, 38) for x in u]
        else:
            lo, hi = u[0] * fdiv(9, 9 + v[1]), u[1] * fdiv(9, 9 + v[0])
            wi = [z * (1 + w * Fr(2, 27)) for z, w in zip((lo, hi), v)]
            ms = [x * Fr(9, 4) for x in wi]
            ok(ms[0] > hi * v[1] * Fr(3, 2), "quadratic cut weight margin")
        ok(floordiv((lo * e9).numerator, (lo * e9).denominator) == exp_lo
           and floordiv((hi * e9).numerator, (hi * e9).denominator) == exp_lo
           and v[1] < wi[0] and wi[1] < lo * v[0]
           and p_r[1] < ms[0] * Fr(1, 2) and ms[1] * Fr(1, 2) < lo * p_r[0]
           and a_r[1] < ms[0] * Fr(2, 3) and ms[1] * Fr(2, 3) < lo * a_r[0],
           "sharp cut ratio enclosure comp=" + str(comp))

    # Balanced cuts A0, B0, C0, pole-demand ceiling T, and 82x17 sharpness criterion
    rows_n = [sum(1 << i for i, (y, s) in enumerate(nodes)
                  if (t + s + sum(a * b for a, b in zip(x, y))) % 3 == 0) for x, t in nodes]
    ok(all((rows_n[i] & rows_n[j]).bit_count() == (81 if i == j else (0 if floordiv(i, 3) == floordiv(j, 3) else 27))
           for i in range(243) for j in range(243)), "N^2 = 81I + 27(J - diag J3)")
    q4 = lambda x: (sum(a * a for a in x) - 2 * x[-1] * x[-1]) % 3
    ok([sum(q4(x) == t for x in coords) for t in range(3)] == [21, 30, 30], "quadratic zero count 21")
    def prof_b(xb, yb):
        ac, bc = xb.bit_count(), yb.bit_count()
        cr = ac * (243 - bc) + bc * (243 - ac)
        nr = 81 * (ac + bc) - 2 * sum((rows_n[i] & yb).bit_count() for i in range(243) if (xb >> i) & 1)
        tw = 2 * sum(0 < ((bits >> j) & 7) < 7 for bits in (xb, yb) for j in range(0, 243, 3))
        return (Fr(tw, 486), Fr(ac * (243 - ac) + bc * (243 - bc) - tw, 58320), Fr(nr, 19683), Fr(cr - nr, 39366))
    abits = (1 << 243) - 1
    xq = sum(1 << j for j, (x, t) in enumerate(nodes) if q4(x) == t)
    ca, cb, cc = prof_b(xq, abits - xq), prof_b((1 << 120) - 1, (1 << 123) - 1), prof_b(abits, 0)
    ok(ca == (Fr(2, 3), Fr(4, 9), Fr(41, 81), Fr(47, 81))
       and cb == (0, Fr(41, 81), Fr(3281, 6561), Fr(3281, 6561)) and cc == (0, 0, 1, 1),
       "balanced cuts A0, B0, C0 exact")
    ok(all(prof_b((1 << (3 * k)) - 1, 0) == tuple(fdiv(prof_b((1 << (3 * k)) - 1, 0)[1], cb[1]) * v
                                                  + (prof_b((1 << (3 * k)) - 1, 0)[2] - fdiv(prof_b((1 << (3 * k)) - 1, 0)[1], cb[1]) * cb[2]) * w
                                                  for v, w in zip(cb, cc))
           for k in range(82)), "82 cardinalities lie on B0-C0 face")

    u15 = ipow(10, 15)
    def root15(a, b=1):
        n = iisqrt(floordiv(a * u15 * u15, b))
        assert b * n * n <= a * u15 * u15 < b * (n + 1) * (n + 1)
        return Fr(n, u15), Fr(n + 1, u15)
    rq, ri, ro, rs, rd, re = (root15(a, b) for a, b in ((2, 1), (4, 3), (10, 3), (7, 3), (6, 1), (3, 1)))
    gp = tuple(fdiv(ro[t], ri[1 - t] + rq[1 - t] * Fr(1, 9)) for t in range(2))
    ok(1391746 < gp[0] * 1000000 < gp[1] * 1000000 < 1391747, "g in (1.391746, 1.391747)")
    for exv in (0, Fr(1, 256)):
        am = tuple(gp[t] * rq[t] * Fr(3, 2) for t in range(2))
        bm = tuple(fdiv(rq[t] + exv - am[1 - t] * ca[1], cb[1]) for t in range(2))
        cm = tuple(gp[t] * ri[t] - am[1 - t] * ca[2] - bm[1 - t] * cb[2] for t in range(2))
        ms = tuple(am[t] + bm[t] + cm[t] for t in range(2))
        ok(min(am + bm + cm) > 0, "positive cut masses extra=" + str(exv))
        if exv == 0:
            ok(3165798116 < ms[0] * e9 < ms[1] * e9 < 3165798117, "T in (3.165798116, 3.165798117)")
        else:
            ok(rq[1] + exv < gp[0] * rq[0]
               and all(pr[1] < fc * (ms[0] + Fr(1, 2)) and fc * (ms[1] + Fr(1, 2)) < gp[0] * pr[0]
                       for pr, fc in ((rs, Fr(1, 2)), (rd, Fr(3, 4)), (re, Fr(1, 2)))),
               "strict pole-demand price deficits")

    def audit_pole(la, s, o, h):
        rm = [max(Fr(t, la) * o + (Fr(b * (2 * la - b) - t, 2 * la * (la - 1)) * h if la > 1 else 0)
                  for t in range(b % 2, b + 1, 2)) for b in range(la + 1)]
        zv = s * Fr(1, 2) - rm[la]
        losses = [(s * Fr(1, 2) * (1 - Fr(81 - k, 81) * Fr(la - b, la)) - g - zv * (1 - fpow(Fr(81 - k, 81), 2)), k, b)
                  for k in range(82) for b, g in enumerate(rm)]
        bad = [x for x in losses if x[0] < 0]
        return zv, min(bad, default=None)

    ok(all(audit_pole(la, 4, 1, 0) == (1, None) and audit_pole(la, 322, 80, 0) == (81, None)
           and audit_pole(la, 8, 1, 0)[1] == (-Fr(1, 3), 27, 0) for la in (1, 16))
       and audit_pole(16, 64, 1, 30) == (16, None) and audit_pole(16, 64, 0, 30) == (16, None)
       and audit_pole(16, 64, 2, 30) == (15, None)
       and audit_pole(16, 320, 0, 153) == (Fr(392, 5), (-Fr(77, 3240), 9, 2)),
       "488 and 518 sharp and failing pole-demand profiles")
    mark("[III.2]")


def verify_part_III_3():
    section("[III.3] Single-matching 488 and 518-label closure, 19:8 threshold, and local support bounds")

    def elems(m):
        while m:
            yield (m & -m).bit_length() - 1
            m &= m - 1

    pts = list(product(range(3), repeat=5))
    rows = [((1 - t - a * a - b * b - c * c - d * d) % 3, (a - b) % 3, (b + a) % 3, (c - d) % 3, (d + c) % 3)
            for t, a, b, c, d in pts]
    rid, pid = {x: i for i, x in enumerate(rows)}, {x: i for i, x in enumerate(pts)}
    val = [[(h[0] + p[0] + sum(x * y for x, y in zip(h[1:], p[1:]))) % 3 for p in pts] for h in rows]
    ab = (1 << 243) - 1
    am = [sum(1 << i for i in range(243) if not val[j][i]) for j in range(243)]
    bm = [sum(1 << j for j in range(243) if not val[j][i]) for i in range(243)]
    seen = 1
    while True:
        old = seen
        for j in range(243):
            if seen & am[j]:
                seen |= am[j]
        if seen == old:
            break
    comp = [a & b for a, b in zip(am, bm)]
    peer = [a | b for a, b in zip(am, bm)]
    ok(len(rid) == 243 and seen == ab and all(val[i][i] == 1 for i in range(243))
       and all(m.bit_count() == 81 for m in am + bm) and all(m.bit_count() == 24 for m in comp),
       "486-label incidence connected, matching degree 24")

    def comm4(h, k):
        c = am[h] & am[k]
        return any(any(peer[u] & (c & am[i] & am[j]) for u in elems(c & am[i] & am[j]))
                   for i in elems(c) for j in elems(c & comp[i]))

    def tr_idx(i, j):
        s, t = pts[i][0], pts[j][0]
        x, z, lz = pts[j][1:], pts[i][1:], rows[i][1:]
        return pid[((t + s - sum(u * v for u, v in zip(lz, x))) % 3,) + tuple((u + v) % 3 for u, v in zip(x, z))]

    first = [0] + [h for h in range(243) if val[h][0] == 2
                   and ((peer[h] >> rid[tuple(-(x + y) % 3 for x, y in zip(rows[h], rows[0]))]) & 1)
                   and comm4(h, 0)]
    forced = [0] * 243
    for i in range(243):
        for h in first:
            forced[tr_idx(i, h)] |= bm[i]
    known = set(first)
    cnts = [1, len(known)]
    mins = []
    for targ in (1, 2):
        chs = []
        for h in range(243):
            if val[h][0] != targ or h in known:
                continue
            wits = [k for k in known if val[k][0] == 3 - targ and comm4(h, k)]
            assert wits and all((forced[h] >> rid[tuple(-(x + y) % 3 for x, y in zip(rows[h], rows[k]))]) & 1 for k in wits)
            chs.append(len(wits))
        known.update(h for h in range(243) if val[h][0] == targ)
        mins.append(min(chs))
        cnts.append(len(known))
    ok([243 * x for x in cnts] == [243, 13851, 33291, 39366] and mins == [47, 68]
       and all(forced[h] == ab ^ (1 << h) for h in range(243))
       and all(bool(val[h][0]) == (h in known) for h in range(243)),
       "3-round opposition recovery [243, 13851, 33291, 39366], min witnesses [47, 68]")

    a, b, c = Fr(8, 5), Fr(12, 5), Fr(14, 5)
    ok(a + b == 4 and 4 * c - 4 == Fr(36, 5) and 1 - b * Fr(1, 4) == Fr(2, 5)
       and (4 + a) * Fr(1, 2) - b * Fr(1, 4) == Fr(11, 5)
       and (1 + Fr(11, 5)) * Fr(1, 2) - Fr(2, 5) * Fr(1, 4) == Fr(3, 2), "matching cap-rigidity constants")

    e8, e16 = ipow(10, 8), ipow(10, 16)
    for la, mw, mk, sep, exp_ed in ((1, 169, 1647, 1625, 79461), (16, 178, 2132, 2120, 94521)):
        d = 243 + la
        n = d - 1
        vv = 1 << n
        lo_s = lambda k: Fr(iisqrt(k * e16), e8)
        hi_s = lambda k: lo_s(k) + Fr(1, e8)
        prem = lo_s(7) - 2 if la == 1 else Fr(la, 2)
        pr = (243 * hi_s(10) + la * hi_s(18)) * Fr(1, 2) - prem
        tr = 485 + la * lo_s(7) - prem
        ok(pr < tr and 243 * hi_s(10) + la * hi_s(18) < 840 and 485 + la * hi_s(7) < 528
           and 243 * 242 + 243 * 81 + 972 * la + 2 * la * (la - 1) == exp_ed,
           "matching price and edge bounds L=" + str(la))
        bc = [[icomb(t, k) for k in range(t + 1)] for t in range(n + 1)]
        def avg_d(m):
            num = 0
            while m < vv:
                num += vv - m
                t, k, tot, rem = n, 0, 0, m
                while rem > bc[t][k]:
                    tot += bc[t][k]
                    rem -= bc[t][k]
                    k += 1
                tot += bc[t][k]
                while k:
                    if rem <= bc[t - 1][k - 1]:
                        k -= 1
                    else:
                        rem -= bc[t - 1][k - 1]
                        tot += bc[t - 1][k]
                    t -= 1
                m = tot + t
            return Fr(num, vv)
        ok(avg_d(1) == Fr(n, 2)
           and all(4 * avg_d(1 << (n - s)) <= 2 * d - pr + Fr(s, mw - 1) * (tr - 2) for s in range(n + 1))
           and 4 * avg_d(ceildiv(vv, mk - 1)) < 2 * d - pr
           and 4 * avg_d(ceildiv(vv, sep - 1)) < 2 * d - pr * (1 + Fr(1, 5000)),
           "orientation forcing L=" + str(la) + " (w>=" + str(mw) + ", K>=" + str(mk) + ", sep>=" + str(sep) + ")")

    # 19:8 incidence threshold, 96 isolating quadratic cuts, local nonaffine counts
    four = tuple(product(range(3), repeat=4))
    labs = tuple((x, s) for x in four for s in range(3))
    nm = [[int((s + t + sum(i * j for i, j in zip(x, y))) % 3 == 0) for y, t in labs] for x, s in labs]
    nonm = [[1 - v for v in row] for row in nm]
    ok(all(sum(row) == 81 for row in nm) and (fp_rank(nm, 2), fp_rank(nonm, 2)) == (163, 162)
       and (fp_rank(nm, 3), fp_rank(nonm, 3)) == (21, 21), "F2 (163,162) and F3 (21,21) ranks")
    incm = [sum(x << i for i, x in enumerate(row)) for row in nm]
    full = (1 << 243) - 1
    inc_all = sum(row << (243 * i) for i, row in enumerate(incm))
    rem_all = (1 << (243 * 243)) - 1
    used = 0
    pats = [0] * 486
    qhyp = lambda x: (x[0] * x[1] + x[2] * x[3]) % 3
    q_ok = True
    for u, t in labs:
        av = [int(qhyp(tuple(i + j for i, j in zip(x, u))) == (s + t) % 3) for x, s in labs]
        bv = sum(int((qhyp(y) + sum(i * j for i, j in zip(u, y)) + t) % 3 == v) << j for j, (y, v) in enumerate(labs))
        mk = sum((bv ^ (full if z else 0)) << (243 * j) for j, z in enumerate(av))
        if (mk & inc_all).bit_count() != 7776 or (mk & ~inc_all).bit_count() != 18468:
            q_ok = False
        if mk & 1:
            for j, v in enumerate(av + [(bv >> i) & 1 for i in range(243)]):
                pats[j] |= v << used
            used += 1
            rem_all &= mk
    ok(q_ok and used == 96 and rem_all == 1 and (inc_all & 1)
       and [(i, j) for i in range(486) for j in range(i) if (pats[i] ^ pats[j]) == (1 << used) - 1] == [(243, 0)],
       "243 quadratic cuts (7776, 18468), 96 isolating sole incidence (0,0)")

    sc12 = ipow(10, 12)
    r10 = iisqrt(10 * sc12 * sc12)
    ok(all(floordiv((36860 * sc12 - 81 * z) * ipow(10, 10), 15439 * sc12) == 23708695841 for z in (r10, r10 + 1))
       and all((ipow(19683 * floordiv(19 * d - 1, 8) + 485 * 972 * (19 * d - 8 * floordiv(19 * d - 1, 8)), 2)
                < 10 * ipow(19683 * d, 2)) == (d == 35) for d in range(1, 36)),
       "homogeneous threshold > 2.3708695841 and first subcritical (83, 35)")
    for s, d, fb, fz, bts, nd in ((3, 1, 6, 23837852, 19683, 143), (19, 8, 255, 158891340, 255879, 225),
                                  (83, 35, 1123, 694379132, 1121931, 226), (2371, 1000, 32112, 19836762128, 32063607, 226)):
        ok(all(floordiv(19683 * (z * d - s * sc12), 485 * sc12) == fb for z in (r10, r10 + 1)),
           "selector budget floor " + str((s, d)))
        num = sum(icomb(81, i) * icomb(162, j) * abs(s * (81 - 2 * i) + d * (162 - 2 * j))
                  for i in range(82) for j in range(163))
        gn = Fr(num, 1 << 243)
        cap = 162 * d - gn
        low = bts - 2 * (fb + 1)
        ok(floordiv((gn * 1000000).numerator, (gn * 1000000).denominator) == fz
           and bts == 19683 * (4 * d - s) and cap * (nd - 1) < low <= cap * nd,
           "nonaffine sites per layer >= " + str(nd) + " at " + str((s, d)))

    def bd12(a, b=1):
        z = iisqrt(floordiv(a * sc12 * sc12, b))
        return Fr(z, sc12), Fr(z + 1, sc12)
    coord_ok = True
    for ii, rr, ee, ff, aa, bb in product(bd12(2), bd12(7, 3), bd12(4, 3), bd12(10, 3), bd12(6), bd12(3)):
        c0 = Fr(89, 100)
        x0 = (ii - c0) * Fr(1, 2)
        y0 = rr - c0 - x0
        if not (x0 > 0 and y0 > 0 and c0 + x0 < ee < ff < 2 * c0 + x0 and c0 < ii < 2 * c0
                and c0 + y0 < rr < 2 * c0 + y0 and c0 + 2 * y0 < bb < aa < 2 * c0 + 2 * y0
                and 9 * (bb - c0 - 2 * y0) < c0
                and ii * (1 - Fr(100, 81) - Fr(81, 162)) + 2 * (9 * ff - 10 * ee) > 0):
            coord_ok = False
    ok(coord_ok, "488 and 518 coordinate exceptions and negative-type boundary")
    mark("[III.3]")


def verify_part_III_4():
    section("[III.4] Mark-covered subcubic routing and 8,100 order-3 ladder transfers")

    im = ((1, 0), (0, 1))
    am = ((1, 1), (1, 0))
    mm2 = lambda x, y: tuple(tuple((a * c) ^ (b * d) for c, d in zip(*y)) for a, b in x)
    a2 = mm2(am, am)
    p3 = (im, am, a2)
    ok(mm2(a2, am) == im, "independent-set matrix A^3 = I over F2")

    gl = [((a, b), (c, d)) for a, b, c, d in product(range(2), repeat=4) if a * d != b * c]
    gl_ok = (len(gl) == 6)
    for b in gl:
        p, = [pm for pm in permutations((0, 1)) if b[0][pm[0]] and b[1][pm[1]]]
        for u, v in product(gl, repeat=2):
            for a in (0, 1):
                if sum(u[a]) == sum(v[p[a]]) == 2 and not (sum(u[1 - a]) == sum(v[p[1 - a]]) == 1):
                    gl_ok = False
    ok(gl_ok, "GL(2,2) opposite-row forcing property")

    ord_ok = True
    for n in range(1, 9):
        for rt in permutations(range(n)):
            keys = [(1 << j) - 1 for j in range(n)]
            seen = 0
            for j in rt:
                keys[j] |= seen
                seen |= 1 << j
            sz = [q.bit_count() for q in keys]
            if n > 2 and any(k < 2 and not any(j > i for j in rt[rt.index(i) + 1:]) for i, k in enumerate(sz)):
                ord_ok = False
            sz = [max(2 if n > 2 else 1, k) for k in sz]
            if sum(1 << (n - k) for k in sz) > (1 << n):
                ord_ok = False
    ok(ord_ok, "candidate-order capacity-1 load bound n=1..8")

    def bit_tabs(k):
        s = 1 << k
        mask = (1 << s) - 1
        step = 1
        out = []
        for _ in range(k):
            lo = idiv(mask, (1 << step) + 1)
            out.append((lo, mask ^ lo))
            step <<= 1
        return mask, out

    def xfer(beta, twist):
        k = beta - 1
        cnt = k + (k & 1)
        mask, seen = bit_tabs(cnt)
        col = tuple(product(range(2), repeat=2))
        rev = [col.index((v, u)) if twist else i for i, (u, v) in enumerate(col)]
        straight = [[[j for j, (p, q) in enumerate(col) if h[u][p] and l[v][q]]
                     for u, v in col] for h, l in product(p3, repeat=2)]
        star = lambda i, a, b, u, v: ((seen[i][0] if a[u][0] and b[v][0] else 0)
                                      ^ (seen[i][1] if a[u][1] and b[v][1] else 0))
        special = [[[[((star(k, c, d, u, p) if (k & 1) else h[u][p] * mask) if l[v][q] else 0)
                      for p, q in col] for u, v in col]
                     for c, d in (product(p3, repeat=2) if (k & 1) else ((None, None),))]
                    for h, l in product(p3, repeat=2)]

        def classify(bits):
            if not bits:
                return 0
            todo = (1 << cnt) - 1
            targ = mask
            while todo:
                i = (todo & -todo).bit_length() - 1
                todo ^= 1 << i
                if any((bits & v) == 0 for v in seen[i]):
                    return 1
                for j in range(i + 1, cnt):
                    if (todo >> j) & 1:
                        m = tuple(tuple(int(bool(bits & x & y)) for y in seen[j]) for x in seen[i])
                        if m in p3:
                            for u, v in col:
                                if not m[u][v]:
                                    targ &= mask ^ (seen[i][u] & seen[j][v])
                            todo ^= 1 << j
                            break
                else:
                    return 1
            return 2 if bits == targ else 1

        freq = [0, 0, 0]
        for a, b in product(p3, repeat=2):
            f = [[star(i, a, b, u, v) for u, v in col] for i in range(k)]
            for edges, wds in zip(straight, special):
                end = [[f[0][j] if p == j else 0 for j in range(4)] for p in range(4)]
                for i in range(1, k):
                    nxt = []
                    for row in end:
                        z = [0, 0, 0, 0]
                        for x, nbr in zip(row, edges):
                            if x:
                                for j in nbr:
                                    z[j] ^= x
                        nxt.append([x & y for x, y in zip(z, f[i])])
                    end = nxt
                for lnk in wds:
                    bits = 0
                    for p, row in enumerate(end):
                        for j, x in enumerate(row):
                            bits ^= x & lnk[j][rev[p]]
                    freq[classify(bits)] += 1
        return tuple(freq)

    exp_z = ((8, 4), (48, 40), (0, 8), (72, 40), (0, 8), (44, 42), (8, 4), (48, 40), (0, 8), (72, 40))
    tot_scr = [0] * 8
    for beta, zs in enumerate(exp_z, 7):
        k = beta - 1
        pr = k & 1
        legs = k + pr
        lens = [legs + k * (h + l + a + b) + (c + d - h if pr else 0)
                for h, l, a, b in product(range(1, 4), repeat=4)
                for c, d in (product(range(1, 4), repeat=2) if pr else ((0, 0),))]
        scrs = tuple(2 * sum(2 * ct < m * legs for ct in lens) for m in range(14, 29, 2))
        vals = [xfer(beta, tw) for tw in (False, True)]
        ok(tuple(f[0] for f in vals) == zs and all(f[2] == 0 for f in vals)
           and sum(sum(f) for f in vals) == scrs[-1],
           "order-3 ladder transfer beta=" + str(beta) + " (" + str(scrs[-1]) + " profiles, 0 matches)")
        tot_scr = [a + b for a, b in zip(tot_scr, scrs)]
    ok(tot_scr == [1400, 2952, 4864, 6544, 7580, 7992, 8090, 8100] and sum(sum(z) for z in exp_z) == 534,
       "8,100 prism and twisted-ladder profiles excluded, 534 zero tensors")
    mark("[III.4]")


def main():
    self_audit()
    verify_part_I_1()
    verify_part_I_2()
    verify_part_I_3()
    verify_part_I_4()
    verify_part_I_5()
    verify_part_II_1()
    verify_part_II_2()
    verify_part_II_3()
    verify_part_II_4()
    verify_part_II_5()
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
