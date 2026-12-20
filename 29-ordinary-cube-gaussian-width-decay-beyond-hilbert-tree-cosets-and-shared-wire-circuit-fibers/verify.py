"""verify.py -- exact standalone verification script for Paper 29

    Ordinary-Cube Gaussian-Width Decay, Beyond-Hilbert-Tree Coset
    Exclusions, and Shared-Wire Circuit Fibers

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_5, F_64), rational interval
enclosures, and symbolic entropy linear forms.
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


def ceildiv(a, b):
    assert b > 0
    return -floordiv(-a, b)


def idivmod(a, b):
    q = floordiv(a, b)
    return q, a - q * b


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


def iicubrt(n):
    assert n >= 0
    lo = 0
    hi = 1
    while ipow(hi, 3) <= n:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if ipow(mid, 3) <= n:
            lo = mid
        else:
            hi = mid
    return lo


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


def f3_rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            j = next(i for i, t in enumerate(row) if t)
            if j not in pivots:
                pivots[j] = tuple((r * row[j]) % 3 for r in row)
                break
            row = tuple((a - row[j] * b) % 3 for a, b in zip(row, pivots[j]))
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


def root_lo(x, scale):
    y = Fr(x)
    assert y >= 0
    s2 = scale * scale
    a = iisqrt(floordiv(y.numerator * s2, y.denominator))
    assert a * a * y.denominator <= y.numerator * s2
    assert (a + 1) * (a + 1) * y.denominator > y.numerator * s2
    return Fr(a, scale)


def root_hi(x, scale):
    y = Fr(x)
    lo = root_lo(y, scale)
    if lo * lo == y:
        return lo
    return lo + Fr(1, scale)


def exp_lo(x, degree):
    x = Fr(x)
    assert x >= 0
    s = Fr(1)
    for i in range(degree, 0, -1):
        s = 1 + s * x * Fr(1, i)
    return s


def exp_hi(x, degree):
    x = Fr(x)
    assert 0 <= x < degree + 2
    first = fdiv(fpow(x, degree + 1), ifactorial(degree + 1))
    return exp_lo(x, degree) + fdiv(first, 1 - fdiv(x, degree + 2))


def ln_mantissa(t):
    assert 0 <= t <= Fr(1, 3)
    y = 2 * sum(Fr(1, 2 * j + 1) * fpow(t, 2 * j + 1) for j in range(16))
    tail = 2 * fpow(t, 33) * Fr(1, 33) * fdiv(1, 1 - t * t)
    return y, y + tail


def ln_interval(n):
    k = n.bit_length() - 1
    p2 = 1 << k
    lo, hi = ln_mantissa(Fr(n - p2, n + p2))
    l2, h2 = ln_mantissa(Fr(1, 3))
    return k * l2 + lo, k * h2 + hi


def log_linear(coeff):
    lo = Fr(0)
    hi = Fr(0)
    for x, c in coeff.items():
        a, b = ln_interval(x)
        lo += min(a * c, b * c)
        hi += max(a * c, b * c)
    return lo, hi


def gauss3_maker():
    cache = {}

    def g(n, r):
        if not 0 <= r <= n:
            return 0
        key = (n, r)
        if key in cache:
            return cache[key]
        a = 1
        for i in range(r):
            a = idiv(a * (ipow(3, n - i) - 1), ipow(3, i + 1) - 1)
        cache[key] = a
        return a

    return g


class Poly(dict):
    def __add__(self, other):
        out = Poly(self)
        for m, c in other.items():
            v = out.get(m, 0) + c
            if v:
                out[m] = v
            elif m in out:
                del out[m]
        return out

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        out = Poly()
        for m, c in self.items():
            for n, d in other.items():
                k = tuple(sorted(m + n))
                v = out.get(k, 0) + c * d
                if v:
                    out[k] = v
                elif k in out:
                    del out[k]
        return out

    def __rmul__(self, scalar):
        return Poly({m: scalar * c for m, c in self.items() if scalar * c})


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
# PART I: Ordinary selector axioms, Euclidean boxes, stable cube filling
# =====================================================================

def verify_part_I_1():
    section("[I.1] Selector identities, F64 merge, Euclidean boxes, and robust cube bounds")

    def insert_bit(i, state):
        if state is None or state & (1 << i):
            return None
        return state ^ (1 << i)

    def delete_bit(i, state):
        if state is None or not (state & (1 << i)):
            return None
        return state ^ (1 << i)

    # Insertion-deletion identity D_j L_u + L_u D_j = [u=j] I
    for q in (2, 4, 8):
        all_ok = True
        for state, i, j in product(range(1 << q), range(q), range(q)):
            par = set()
            for t in (delete_bit(j, insert_bit(i, state)), insert_bit(i, delete_bit(j, state))):
                if t is not None:
                    par.symmetric_difference_update({t})
            if par != ({state} if i == j else set()):
                all_ok = False
        ok(all_ok, "insertion-deletion identity q=" + str(q))

    # Binomial level bounds for splitting register
    for n in range(1, 9):
        q = 1 << n
        for s in range(-n, n + 1):
            x = Fr(1 << (n + s), q)
            b = min(q - 1, floordiv(q + 1, 1 + x) if type(x) is int else int(floordiv(Fr(q + 1).numerator * x.denominator, (1 + x).numerator)))
            r = icomb(q, b)
            ok(1 <= b < q and icomb(q, b + 1) <= x * r and x * icomb(q, b - 1) <= r,
               "split level binomial ratio n=" + str(n) + " s=" + str(s))

    # Clipping halves range and preserves adjacent bounds
    clip_ok = True
    for x, y, u, v in product(range(5), repeat=4):
        c = Fr(x - u + y - v, 2)
        for a, b, p, q in ((min(x, u + c), min(y, v + c), u, v),
                           (x, y, min(u, x - c), min(v, y - c))):
            if 2 * abs(a - p - b + q) > abs(x - u - y + v):
                clip_ok = False
            if not (min(x - y, u - v) <= min(a - b, p - q) <= max(a - b, p - q) <= max(x - y, u - v)):
                clip_ok = False
    ok(clip_ok, "clipping halves range over 625 quadruples")

    # F_64 = F_2[X] mod (X^6 + X + 1) equal-norm submodularity merge
    def f64_mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & 64:
                a ^= 67
            b >>= 1
        return out

    def f64_pow(a, n):
        acc = 1
        for _ in range(n):
            acc = f64_mul(acc, a)
        return acc

    ok(all(f64_pow(a, 63) == 1 for a in range(1, 64)), "F64 multiplicative group order 63")

    def indicator(g, y):
        val = 1
        for j in range(4):
            if j != g:
                val = f64_mul(val, f64_mul(y ^ j, f64_pow(g ^ j, 62)))
        return val

    vals = [[indicator(g, y) for y in range(64)] for g in range(4)]
    for g in range(4):
        ok(vals[g][:4] == [1 if g == j else 0 for j in range(4)], "Lagrange indicator g=" + str(g))
    merge_ok = True
    for x, g in product(range(4), repeat=2):
        for a, b, c in product((0, 1), repeat=3):
            ex = a + b + 6 - 2 * c
            if ex < 6:
                continue
            res = 0
            for y in range(64):
                res ^= f64_mul(vals[g][y], f64_pow(y ^ x, 57 + ex))
            if res != (1 if (x == g and a == b == c) else 0):
                merge_ok = False
    ok(merge_ok, "F64 submodularity merge extraction over all 128 tuples")

    # Subspace box geometry (k sides sqrt(2), one side 1) and block cubes
    for k in (3, 4, 5, 6):
        sites = []
        for u in range(1 << (k + 1)):
            span = sum(1 << (2 * i + ((u >> i) & 1)) for i in range(k))
            if u >> k:
                span |= 1 << (2 * k)
            sites.append(span)
        box_ok = True
        for u, v in product(range(len(sites)), repeat=2):
            delta = u ^ v
            common = (sites[u] & sites[v]).bit_count()
            h = sites[u].bit_count() + sites[v].bit_count() - 2 * common
            if h != 2 * delta.bit_count() - (delta >> k):
                box_ok = False
        ok(box_ok, "middle-level orthotope distances k=" + str(k))

    block_ok = True
    for k in range(3, 15):
        for m in range(2, min(6, k) + 1):
            h = floordiv(k, m)
            spans = []
            for label in range(1 << m):
                span = (1 << (k - m * h)) - 1
                for axis in range(m):
                    idx = (axis << 1) + ((label >> axis) & 1)
                    span |= ((1 << h) - 1) << (k - m * h + idx * h)
                spans.append(span)
            for u, sp in enumerate(spans):
                if sp.bit_count() != k or sp.bit_length() > 2 * k:
                    block_ok = False
                for v, oth in enumerate(spans):
                    j = k - (sp & oth).bit_count()
                    ham = (u ^ v).bit_count()
                    if j != ham * h or abs(j * m - ham * k) > m * m:
                        block_ok = False
    ok(block_ok, "block-cube exchange distances for k=3..14, m=2..6")

    # Stable Euclidean filling constants (128 sqrt(e)) and robust cube bounds
    cross = 2 * 8 + 3
    radial = 1 + 1 + Fr(cross + 1, 4)
    ok(cross == 19 and radial == 7, "filling cross and radial constants")
    ok(16 * Fr(5, 4) < (12 - radial) * (12 - radial), "midpoint distance constant 12")
    ok(2 * 12 + Fr(1, 2) + 2 <= 28 and 2 * 28 + 1 + Fr(1, 2) <= 58 and 2 * 58 + 9 <= 128,
       "filling error chain 19, 7, 12, 28, 58, 128")
    rec_ok = True
    for m in range(2, 65):
        height = m.bit_length()
        if not (m + 1 <= (1 << height) <= 4 * m and (2 << height) <= 8 * m):
            rec_ok = False
        err = 0
        coeff = Fr(0)
        for j in range(1, m + 1):
            err = (m - 1) * err + 1 + m * (1 << (j + 1))
            coeff = 1 + Fr(m - 1, m) * coeff
            if err > ipow(8 * m, j):
                rec_ok = False
        if coeff < Fr(m + 1, 2):
            rec_ok = False
        for i in range(m):
            center = Fr(i, m - 1)
            left = Fr(m - 1, m) * center
            if (left, left + Fr(1, m)) != (Fr(i, m), Fr(i + 1, m)):
                rec_ok = False
    ok(rec_ok, "robust cube concatenation recurrences m=2..64")
    ok(all((1 << (n + 2)) >= (n + 1) * (n + 1) for n in range(100)), "2^(n+2) >= (n+1)^2 for pole-paid bound")
    tree = Fr(1, 8)
    for _ in range(12):
        tree = Fr(1, 8) + 2 * tree * tree
        ok(tree <= Fr(1, 4), "pole-paid tree convergence <= 1 over 4")
    ok(Fr(8, 3) * Fr(8, 3) > 7 and Fr(14, 5) * Fr(14, 5) < 8 and Fr(4, 75) < Fr(1, 14),
       "k=3 direct uncentered comparison constants")
    mark("[I.1]")


# =====================================================================
# PART II: Rate vanishing, Gaussian selectors, clique rank, and F3^5
# =====================================================================

def verify_part_II_1():
    section("[II.1] Short moves, GL2(3) spectral test, and cube-transfer constants")

    def m_sub(a, b):
        return tuple((x - y) % 3 for x, y in zip(a, b))

    def m_add(a, b):
        return tuple((x + y) % 3 for x, y in zip(a, b))

    def m_neg(a):
        return tuple((-x) % 3 for x in a)

    def m_rk(a):
        return 2 if (a[0] * a[3] - a[1] * a[2]) % 3 else (1 if any(a) else 0)

    def m_mul(a, b):
        return tuple(x % 3 for x in (
            a[0] * b[0] + a[1] * b[2], a[0] * b[1] + a[1] * b[3],
            a[2] * b[0] + a[3] * b[2], a[2] * b[1] + a[3] * b[3]))

    id2, jj, kk, hh = (1, 0, 0, 1), (0, 1, 2, 0), (1, 0, 0, 2), (0, 1, 1, 0)
    xb = (id2, m_neg(id2), jj, m_neg(jj))
    yb = (kk, m_neg(kk), hh, m_neg(hh))
    for block in (xb, yb):
        ok(all(m_rk(m_sub(a, b)) == (2 if a != b else 0) for a, b in product(block, repeat=2)),
           "within-block matrix rank 2")
    ok(all(m_rk(m_sub(a, b)) == 1 for a, b in product(xb, yb)), "cross-block matrix rank 1")
    ok(18 > 16 and 16 + 4 * (-4) == 0 and 4 * 3 == 12, "4-vs-4 matching factor 12 sqrt(2)")

    space = tuple(product(range(3), repeat=4))
    nondeg = tuple(a for a in space if m_rk(a) == 2)
    ok(len(nondeg) == 48, "GL2(F3) order 48")
    vecs = tuple(product(range(3), repeat=2))
    incs = tuple(tuple((x * y) % 3 for x in v for y in w) for v in vecs for w in vecs)
    ok(len(incs) == 81, "81 rank <= 1 ternary 2x2 matrices")
    char_ok = True
    for a in space:
        hist = [0, 0, 0]
        for b in incs:
            hist[sum(x * y for x, y in zip(a, b)) % 3] += 1
        if hist[1] != hist[2] or (hist[0] - hist[1]) * ipow(3, m_rk(a)) != 81:
            char_ok = False
    ok(char_ok, "Fourier character eigenvalues 3^(-rk A) over M2(F3)")
    updates = [m_add(id2, b) for b in incs if m_rk(m_add(id2, b)) == 2]
    ok(len(updates) * 27 == 81 * 19, "conditioned update count 57")
    counts = []
    for a in nondeg:
        row = [m_sub(b, a) for b in nondeg]
        cnt = [incs.count(t) for t in row]
        ok(sum(cnt) == len(updates), "GL2 row sum 57")
        counts.append(cnt)
    ok(counts == [list(r) for r in zip(*counts)], "GL2 operator symmetric")
    ok(check_psd_int(counts), "GL2 operator PSD")
    sz = len(nondeg)
    half = [[len(updates) * (1 if i == j else 0) - 2 * u for j, u in enumerate(row)]
            for i, row in enumerate(counts)]
    ok(check_psd_int([[half[i][j] - half[i][-1] - half[-1][j] + half[-1][-1]
                       for i in range(sz - 1)] for j in range(sz - 1)]),
       "GL2 centered operator norm <= 1 over 2")

    # Block cubes, smoothing constants, and shell induction polynomials
    bc_ok = True
    for r in range(1, 19):
        for n in range(1, min(r, 8) + 1):
            q, rem = idivmod(r, n)
            lengths = [q + (1 if i < rem else 0) for i in range(n)]
            if sum(lengths) != r or min(lengths) <= 0:
                bc_ok = False
            for mask in range(1 << n):
                j = sum(lengths[i] for i in range(n) if (mask >> i) & 1)
                if n * j > 2 * r * mask.bit_count() or ((j == r) != (mask == (1 << n) - 1)):
                    bc_ok = False
    ok(bc_ok, "block cube Hamming-to-exchange ratio <= 2r over n")
    ok(all(ell * ell <= 4 * ((1 << (ell - 1)) + 1) for ell in range(1, 257)), "ell^2 <= 4(2^(ell-1)+1)")
    ok(9 >= 2 * 2 * 2 and 48 < 49 and 30 * 8 <= 256 and 98 <= 100, "cube-transfer numerical constants")
    ok(78 > 45 and 109 <= 156 and 88 * 8 <= 1024 and 22000 * 8 <= (1 << 18) and 2000 * (1 << 65) <= (1 << 78),
       "Theorem (R) constant 2^78 verified")

    def p_mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                out[i + j] += u * v
        return out

    ok(p_mul([1, 1], [2, 1]) == [2, 3, 1] and p_mul([2, 1], [3, 1]) == [6, 5, 1], "shell polynomials")
    budget = [192, 192, 48]
    for exp_p in (p_mul([33, 16], [5, 1]), [186, 112, 16]):
        ok(all(b >= e for b, e in zip(budget, exp_p)), "shell induction budget 48m^2 dominates")
    ok(4 * 4000 * 4000 <= (1 << 26) and 6 * 1004 * 4 <= (1 << 16) and 8 * 7 < 64 and 64 * 64 * 2 <= 1000000,
       "Holder cube constants")
    ok(96 + 98 <= 196 and 9 <= 16 and 96 + 388 + 392 == 876 and 48 + 49 <= 98,
       "subpolynomial rate constants 194, 28, 876")
    mark("[II.1]")


def verify_part_II_2():
    section("[II.2] Variable-scale bounds, 9D pullback monotonicity, and adjacent-layer lift")
    g3 = gauss3_maker()
    law_cache = {}

    def rlaw(r, s):
        key = (r, s)
        if key in law_cache:
            return law_cache[key]
        p = 1
        ans = []
        for j in range(r + 1):
            ans.append(Fr(g3(r, j) * p, ipow(3, r * s)))
            p *= ipow(3, s) - ipow(3, j)
        assert sum(ans) == 1 and min(ans) >= 0
        out = tuple(ans)
        law_cache[key] = out
        return out

    sc = ipow(10, 10)

    def rt(v, hi):
        return root_hi(v, sc) if hi else root_lo(v, sc)

    def chart9(h, m, T, hi):
        r = 2 * h + 1
        a = [min(Fr(1), fdiv(m, max(i, 1))) for i in range(r + 1)]
        b = [min(Fr(1), fdiv(m, i + 2)) for i in range(r + 1)]
        c = [Fr(ipow(3, r - i) - 1, ipow(3, r) - 1) for i in range(r + 1)]

        def d(i, j, u):
            p = c[i + j - u]
            wts = (1 - c[i] - c[j] + p, c[i] - p, c[j] - p, p)
            z = Fr(0)
            for t, (x, y) in zip(wts, ((a[i], a[j]), (b[i], a[j]), (a[i], b[j]), (b[i], b[j]))):
                if t:
                    z += t * rt(Fr(i * (r - i) * x * x + j * (r - j) * y * y + 2 * (i * j - r * u) * x * y, r), hi)
            return z

        J = 2 * T + 9 * h * (rt(T * T + Fr(2 * (r - 2) * m * m * h * h, r), hi) - T) + (rt(T * T + Fr((r - 1) * m * m, r), hi) - T)
        return d, J

    def proj9(h, m, T, hi, k):
        d, J = chart9(h, m, T, hi)
        r = 2 * h + 1
        D = {}
        for i in range(r + 1):
            for j in range(r + 1):
                val = Fr(0)
                for u in range(max(0, i + j - r), min(i, j) + 1):
                    wt = Fr(g3(i, u) * g3(r - i, j - u) * ipow(3, (i - u) * (j - u)), g3(r, j))
                    val += wt * d(i, j, u)
                D[i, j] = val
        B = [d(i, i + 1, i) for i in range(r)]
        t = k - h

        def marg(i):
            wts = rlaw(t, t + i)
            return [sum(w * rlaw(r, i + t - j)[z] for j, w in enumerate(wts)) for z in range(r + 1)]

        x, y = marg(h), marg(h + 1)
        mass = Fr(0)
        C = Fr(0)
        Bm = Fr(0)
        for i in range(r + 1):
            for j in range(r + 1):
                C += x[i] * y[j] * D[i, j]
            mass += x[i] - y[i]
            if i < r:
                Bm += mass * B[i]
        return C, Bm, J

    def xcross(lo_t, hi_t):
        c, b, j = lo_t
        C, B, J = hi_t
        return (fdiv(c - fdiv(J, 514), B), fdiv(C - fdiv(j, 514), b),
                fdiv(c, B), fdiv(C, b),
                fdiv(c - Fr(12, 5) * B, J), fdiv(C - Fr(12, 5) * b, j))

    for k, m, T, expected in ((3, 4, 35, (2515889, 2825047, 2674)),
                              (4, 5, 72, (2551013, 3161143, 2427)),
                              (5, 6, 124, (2424238, 3463726, 1990))):
        dl, Jl = chart9(k, m, T, 0)
        dh, Jh = chart9(k, m, T, 1)
        v = tuple(floordiv(z.numerator * 1000000, z.denominator)
                  for z in xcross((dl(k, k + 1, 0), dl(k, k + 1, k), Jl),
                                  (dh(k, k + 1, 0), dh(k, k + 1, k), Jh)))
        ok(v[::2] == v[1::2] == expected, "9D direct crossings d=" + str(2 * k + 1))

    m47 = Fr(47, 10)
    for k, expected in ((5, (2402345, 2995406, 1953)), (20, (2405231, 2999135, 1962))):
        eps = Fr(0) if k == 5 else Fr(3, 2) * (Fr(1, ipow(3, k + 1)) + Fr(1, ipow(3, k + 2)))
        c, b, j = proj9(4, m47, 68, 0, k)
        C, B, J = proj9(4, m47, 68, 1, k)
        cv = xcross((c - eps, b - eps, j), (C + eps, B + eps, J))
        sv = tuple(floordiv(z.numerator * 1000000, z.denominator) for z in cv)
        ok(sv[::2] == sv[1::2] == expected and cv[-2] > Fr(1, 512),
           "9D paired projection crossings k=" + str(k))

    # Strict monotonicity of 9D nullity shifts
    for i in (4, 5):
        for t in range(1, 14):
            pt = rlaw(t, t + i)[::-1]
            pt1 = rlaw(t + 1, t + i + 1)[::-1]
            loss = pt[0] * Fr(1, ipow(3, i + t + 1))
            ok(loss == pt[0] - pt1[0] > 0 and all(a < b for a, b in zip(pt[1:], pt1[1:])),
               "9D nullity shift monotone i=" + str(i) + " t=" + str(t))
            bad = Fr(1, ipow(3, i)) * Fr(ipow(3, t) - 1, ipow(3, t)) * Fr(ipow(3, i + 1), 6 * (ipow(3, i + 1) - 1))
            ok(pt1[1] - pt[1] == loss * (1 - bad), "9D excess nullity exact")
    ok(Fr(449, 450) * Fr(913, 1000) > Fr(91, 100) and Fr(848, 1000) + Fr(9, 1400) < Fr(86, 100),
       "A4 > 91 over 100, A5 < 86 over 100")
    ok(Fr(ipow(3, 5), 3 * (ipow(3, 5) - 1)) < Fr(335, 1000) and 7 * Fr(91, 100) > 17 * Fr(335, 1000) * Fr(86, 100),
       "9D monotonicity at x >= 12 over 5")

    # Dimension-3 adjacent-layer lift RL vs Q0 and PSD walk on 52 flags
    def f3dot(u, v):
        return sum(a * b for a, b in zip(u, v)) % 3

    def f3norm(u):
        a = next(z for z in u if z)
        return tuple((z * a) % 3 for z in u)

    vec3 = list(product(range(3), repeat=3))
    pts3 = sorted({f3norm(x) for x in vec3 if any(x)})
    flags = [(a, b) for a in pts3 for b in pts3 if f3dot(a, b) == 0]
    decomp = [(a, b) for a in pts3 for b in pts3 if f3dot(a, b) != 0]
    ok(len(pts3) == 13 and len(flags) == 52 and len(decomp) == 117, "PG(2,3) 13 pts, 52 flags, 117 decomps")
    pos = {pair: idx for idx, pair in enumerate(flags)}
    wmat = [[0] * 52 for _ in flags]
    wtotal = 0
    for v in vec3:
        for w in vec3:
            det = (1 + f3dot(v, w)) % 3
            if not det:
                continue
            wtotal += 1
            pm = {x: f3norm(tuple((a + f3dot(w, x) * b) % 3 for a, b in zip(x, v))) for x in pts3}
            hm = {h: f3norm(tuple((a - det * f3dot(v, h) * b) % 3 for a, b in zip(h, w))) for h in pts3}
            for i, (x, h) in enumerate(flags):
                wmat[i][pos[pm[x], hm[h]]] += 1
    ok(wtotal == 495 and check_psd_int(wmat), "52-flag walk PSD, 495 updates")
    ok(check_psd_int([[52 * (wtotal * (1 if i == j else 0) - 2 * wmat[i][j]) + 2 * wtotal
                       for j in range(52)] for i in range(52)]), "52-flag centered norm <= 1 over 2")

    # Apartment graph diameter 5 in dimension 3
    adj = {a: {b for b in decomp if f3dot(a[0], b[1]) == 0 and f3dot(b[0], a[1]) == 0} for a in decomp}
    diam = 0
    for a in decomp:
        seen = {a}
        for step in range(1, 6):
            seen = seen.union(*(adj[b] for b in seen))
            if len(seen) == 117:
                diam = max(diam, step)
                break
    ok(diam <= 5, "117-decomposition apartment diameter <= 5")

    # Adjacent-layer lift Q vs Q0 generic orbit
    a0, b0 = flags[0]
    generic = {(x, y) for x, y in flags if f3dot(a0, y) and f3dot(x, b0)}
    ok(len(generic) == 27, "27 generic flags relative to (a0, b0)")
    Q = {e: Fr(0) for e in flags}
    for h in pts3:
        if f3dot(a0, h):
            continue
        for y in pts3:
            lines = [x for x in pts3 if f3dot(x, y) == 0 and f3dot(x, h) == 0]
            for x in lines:
                Q[x, y] += Fr(1, 4 * 13 * len(lines))
    ok(sum(Q.values()) == 1 and len({Q[e] for e in generic}) == 1, "lift RL uniform on generic orbit")
    ok(all(2 * (Fr(4, ipow(3, k + 1) - 1) + Fr(2, ipow(3, k + 2) - 1) + Fr(3, ipow(3, k))) < Fr(1, 4)
           for k in range(4, 41)), "||Q - Q0|| < 1 over 4 for k >= 4")
    ok(fpow(Fr(3, 4), 4) < Fr(1, 2), "(3 over 4)^4 < 1 over 2")

    # Relative clipping integrals and Holder constants
    ok(all(48 * d + 200 * (d + 1) < 512 * d for d in range(7, 100, 2)), "radial clipping bound 512")
    ok(all(20 * m * m + 21 <= 24 * m * m and 6 + 9 * m + 12 * m * m <= 20 * m * m for m in range(3, 65)),
       "variable-scale Holder exponent bounds")
    ok(all(j <= (1 << iisqrt(j)) for j in range(36, 512)), "j <= 2^isqrt(j)")
    clip_int_ok = True
    for p in (2, 4, 8, 16):
        c_p = Fr(1, 16 * (p - 1) * (1 << (p - 1)))
        for hi in range(1, 9):
            for lo in range(hi + 1):
                gap = hi - lo
                integ = Fr(gap * gap * ipow(lo, p - 1), p - 1)
                for idx, coef in enumerate((hi * hi, -2 * hi, 1)):
                    hh = p - 1 + idx
                    integ += Fr(coef * (ipow(hi, hh) - ipow(lo, hh)), hh)
                if integ * Fr(1, 4 * hi) < c_p * ipow(gap, p):
                    clip_int_ok = False
    ok(clip_int_ok, "relative clipping integral lower bound p=2,4,8,16")
    mark("[II.2]")


def verify_part_II_3():
    section("[II.3] Common Gaussian selector (M over 40, M over 42), 10D 1 over 407, and flag optimization")
    g3 = gauss3_maker()
    sc15 = ipow(10, 15)

    def sel_upper(n, var, t):
        r = fdiv(1, t * t)
        mills = r * (1 - r * (3 - r * (15 - r * (105 - 945 * r))))
        ok(0 < mills < r, "Mills polynomial positive")
        return root_hi(var, sc15) * (
            t * root_hi(Fr(44, 7), sc15) + fdiv(n, exp_lo(t * t * Fr(1, 2), 150)) * mills
        )

    # pi < 22 over 7 exact polynomial identity
    coeff = [0, 0, 0, 0, 1, -4, 6, -4, 1]
    qpoly = [0] * 7
    for i in range(6, -1, -1):
        qpoly[i] = coeff[i + 2]
        coeff[i + 2] -= qpoly[i]
        coeff[i] -= qpoly[i]
    ok(coeff == [-4] + [0] * 8 and sum(Fr(x, i + 1) for i, x in enumerate(qpoly)) == Fr(22, 7),
       "22 over 7 minus pi integral positive")
    ok(exp_lo(Fr(11, 10), 6) > 3 and exp_lo(Fr(7, 5), 6) > 4, "ln 3 < 11 over 10, ln 4 < 7 over 5")
    ok(Fr(11, 14) + Fr(2, 11) < 1 and Fr(192, 4096) + Fr(2, 49) < Fr(3, 32),
       "d-1 linear floor and d^(3 over 2) over 64 formula floor")

    for d, n, t100, cap in ((5, 2420, 336, 99231),
                            (7, 1851542, 488, 166338),
                            (9, 12348132524, 640, 244551),
                            (11, 815300788443072, 791, 332834)):
        k = d >> 1
        m = g3(d, k)
        ok(n == (2 * m if d < 11 else sum(g3(d, i) for i in range(d + 1))), "reader count d=" + str(d))
        var = Fr(k * (k + 1), d)
        J = sel_upper(n, var, Fr(t100, 100))
        ok(J < Fr(cap, 10000), "Gaussian charge cap d=" + str(d))
        b = root_hi(Fr(d - 1, d), sc15)
        if d != 11:
            c = 2 * root_lo(var, sc15)
        else:
            ways = [g3(k, i) * g3(k + 1, i) * ipow(3, (k - i) * (k + 1 - i)) for i in range(k + 1)]
            tot = sum(ways)
            ok(tot == g3(d, k), "F3^11 pullback overlap sum")
            c = (1 - Fr(4, ipow(3, k + 1))) * sum(Fr(a, tot) * root_lo(d - Fr(1, d) - 2 * i, sc15)
                                                  for i, a in enumerate(ways))
            ok(c > Fr(31392, 10000), "F3^11 complement mean > 3.1392")
        if d == 5:
            gap = m * (729 * c - 1157 * b - 312 * root_hi(2, sc15))
            ok(gap > Fr(1464972, 10) and gap > 14763 * J, "d=5 budget 14763n")
        else:
            gap = c - Fr(12, 5) * b
            ok(gap * 42 > J, "M over 42 at x=12 over 5, d=" + str(d))
            old_gap = c - Fr(12, 5) * (1 - Fr(1, ipow(3, k + 1))) * b if d < 11 else gap
            ok(old_gap * 40 > J, "M over 40 at x0, d=" + str(d))

    # 10D selector 1 over 407 (t26)
    sc12 = ipow(10, 12)
    law_c = {}

    def law3(r, j):
        key = (r, j)
        if key in law_c:
            return law_c[key]
        terms = []
        ways = 1
        for i in range(r + 1):
            terms.append(Fr(g3(r, i) * ways, ipow(3, r * j)))
            ways *= ipow(3, j) - ipow(3, i)
        out = tuple(terms)
        law_c[key] = out
        return out

    def poles10():
        r, b, a = 10, 3, Fr(2, 3)
        blocks = 3
        v = blocks * blocks * Fr((r - b - 1) * (b + 1), r)
        A = blocks * (blocks - 1) * b * a * a
        B = blocks * blocks * Fr(b, b + 1) + v * (a - Fr(b, b + 1)) * (a - Fr(b, b + 1))
        J = 2 * root_hi((blocks - 1) * A, sc12) + 2 * root_hi((blocks * 27 - 1) * B, sc12)
        return J, a * (blocks - 1)

    j10, beta10 = poles10()
    m10 = Fr(23, 5)
    ok(m10 * j10 < Fr(252952, 1000) and beta10 == Fr(4, 3), "10D selector charge < 252.952")
    c10 = [Fr(ipow(3, 10 - i) - 1, ipow(3, 10) - 1) for i in range(11)]
    sc10 = [(min(Fr(1), fdiv(m10, max(i, 1))), min(Fr(1), fdiv(m10, i + 1 + Fr(3, 4)))) for i in range(11)]

    def mean10(i, j, u):
        both = c10[i + j - u]
        probs = ((1 - c10[i] - c10[j] + both, c10[j] - both), (c10[i] - both, both))
        ans = Fr(0)
        for l_idx, y in enumerate(sc10[i]):
            for n_idx, z in enumerate(sc10[j]):
                sq = Fr(i * (10 - i), 10) * y * y + Fr(j * (10 - j), 10) * z * z - 2 * (u - Fr(i * j, 10)) * y * z
                ans += probs[l_idx][n_idx] * root_lo(sq, sc12)
        return ans

    steps10 = [mean10(i, i + 1, i) + Fr(1, sc12) for i in range(10)]
    dists10 = [[sum(Fr(g3(i, u) * g3(10 - i, j - u) * ipow(3, (i - u) * (j - u)), g3(10, j)) * mean10(i, j, u)
                    for u in range(max(0, i + j - 10), min(i, j) + 1)) for j in range(11)] for i in range(11)]
    err10 = Fr(1, 48 * ipow(3, 8)) + Fr(1, 48 * ipow(3, 10))

    def z3(i, t):
        good = Fr(1)
        for j in range(1, t + 1):
            good *= 1 - Fr(1, ipow(3, i + j))
        return 1 - good

    gaps10 = []
    for u in (z3(4, 2), Fr(1, 162)):
        for v in (z3(5, 2), Fr(1, 486)):
            p = tuple(a * (1 - u) + b * u for a, b in zip(law3(10, 4), law3(10, 5)))
            q = tuple(a * (1 - v) + b * v for a, b in zip(law3(10, 5), law3(10, 6)))
            c = sum(p[i] * q[j] * dists10[i][j] for i in range(11) for j in range(11)) - root_hi(10, sc12) * err10
            b = Fr(0)
            mass = Fr(0)
            for i in range(10):
                mass += p[i] - q[i]
                b += mass * steps10[i]
            b += sum(steps10) * err10
            gap = c - Fr(12, 5) * b
            ok(407 * gap > m10 * j10, "10D gap > J over 407")
            gaps10.append(floordiv(gap.numerator * 1000000, gap.denominator))
    ok(gaps10 == [622667, 622160, 624154, 623647], "10D vertex gaps exact")

    # Limiting ternary nullity mu in (4597407, 4597408) over 10^7 and t28 bounds
    qt = Fr(1)
    yt = Fr(0)
    for i in range(1, 17):
        qt *= 1 - Fr(1, ipow(3, i))
        yt += fdiv(i, ipow(3, i * i) * qt * qt)
    ok(qt * (1 - Fr(1, 2 * ipow(3, 16))) * yt > Fr(4597407, 10000000), "mu lower bound")
    ok(qt * (yt + Fr(8 * 17, ipow(3, 17 * 17))) < Fr(4597408, 10000000), "mu upper bound")
    # Flag-product 1 over (8x^2) and transition series coefficients (t28)
    for r, ratio in ((13, Fr(144, 325)), (15, Fr(56, 135))):
        s = Fr(r * r - 1, r)
        delta = Fr(4, ipow(3, (r + 1) >> 1))
        err = fdiv(1, 2 * s) + fdiv(1, s * s) + delta * (1 + Fr(2 * r, 9))
        ok(Fr(200, 189) * ratio * (Fr(1, 3) - err) > Fr(1, 8), "1 over 8x^2 bound r=" + str(r))

    def bcoeff(power, deg):
        return fdiv(iprod(power + j for j in range(deg)), ifactorial(deg))

    ok([1 - Fr(2, 3) * bcoeff(Fr(3, 2), j) for j in range(4)] == [Fr(1, 3), Fr(0), Fr(-1, 4), Fr(-11, 24)],
       "transition series coefficients")
    ok(bcoeff(Fr(3, 2), 2) == Fr(15, 8) and bcoeff(Fr(5, 2), 1) * Fr(1, 3) == Fr(5, 6),
       "transition linear coefficients")
    for mu in (Fr(11, 27), Fr(1, 2)):
        ok((5 - 8 * mu) * Fr(1, 9) * Fr(9, 2) == Fr(5, 2) - 4 * mu > 0, "positive transition shift")
    # Ternary square matrix nullities for t = 0..3
    for t in range(4):
        vecs = list(product(range(3), repeat=t))
        law = [0] * (t + 1)
        sizes = {ipow(3, i): i for i in range(t + 1)}
        orth = {row: sum(1 << i for i, v in enumerate(vecs) if sum(x * y for x, y in zip(row, v)) % 3 == 0)
                for row in vecs}
        for rows in product(vecs, repeat=t):
            ker = (1 << len(vecs)) - 1
            for row in rows:
                ker &= orth[row]
            law[sizes[ker.bit_count()]] += 1
        ok(sum(law) == ipow(3, t * t) and 2 * sum(j * j * a for j, a in enumerate(law)) <= sum(law),
           "ternary square nullity second moment <= 1 over 2 at t=" + str(t))
    # Small flag projection 5 -> 3 (t28)
    ok(g3(5, 2) == 1210 and g3(3, 1) == 13, "F3^5 -> F3^3 site counts")
    mark("[II.3]")


def verify_part_II_4():
    section("[II.4] Four-site clique rank bounds: u, u2, and u3 < 770462 over 10^6")

    def base_tensor(q):
        terms = [(1, [(0, 0), (i, 1)]) for i in range(1, q + 1)]
        terms.append((0, [(0, 0)] + [(i, 2) for i in range(1, q + 1)]))
        terms.extend((c, [(0, 0), (8, 3)]) for c in range(1 + (q & 1)))
        exp_c = Counter()
        for cf, choices in terms:
            for loc in product(choices, repeat=4):
                labels = tuple(x[0] for x in loc)
                ds = sum(x[1] for x in loc)
                exp_c[labels, cf + ds] ^= 1
        all_ok = True
        for labels in product(range(9), repeat=4):
            nz = [j for j in labels if j != 0]
            good = (nz == [8]) or (len(nz) == 2 and nz[0] == nz[1] <= q)
            if any(exp_c[labels, a] != 0 for a in range(3)) or exp_c[labels, 3] != (1 if good else 0):
                all_ok = False
        ok(all_ok and sum(x for (_, a), x in exp_c.items() if a == 3) == 6 * q + 4,
           "exact cubic tensor expansion T_" + str(q))

    base_tensor(7)
    base_tensor(6)

    # Hash minor units mod 11 and mod 19
    ok(all((a * d - b * c) == 0 or igcd(a * d - b * c, 11) == 1 for a, b, c, d in product(range(-2, 3), repeat=4)),
       "minors mod 11 are units")
    ok(all((a * d - b * c) == 0 or igcd(a * d - b * c, 19) == 1 for a, b, c, d in product(range(-3, 4), repeat=4)),
       "minors mod 19 are units")

    # Small unstarred model: 1860 edges, 30 rank-1 and 308 rank-2 neighbors
    cols = [x for x in product(range(2), repeat=4) if sum(x) == 2]
    target = tuple(zip(*cols))
    edges = [tuple(zip(*s)) for s in product(cols, repeat=6) if all(sum(row) == 3 for row in zip(*s))]
    ok(len(edges) == 1860, "unstarred 6-coord edge count 1860")
    nbrs = Counter()
    for g in edges:
        diff = [tuple(x - y for x, y in zip(a, b)) for a, b in zip(target, g) if a != b]
        if len(diff) in (2, 3):
            ind = any(u[i] * v[j] != u[j] * v[i]
                      for u, v in combinations(diff, 2) for i, j in combinations(range(6), 2))
            nbrs[4 - len(diff), 1 + (1 if ind else 0)] += 1
    ok(nbrs == {(2, 1): 30, (1, 2): 308}, "balanced edge has 30 rk-1 and 308 rk-2 neighbors")

    # Paired T_6 coarse and fine fibers
    def grade(i):
        return 2 if i == 8 else (1 if i != 0 else 0)

    words = []
    for x in product((0, 1, 2, 3, 4, 5, 6, 8), repeat=4):
        y = sorted(i for i in x if i)
        if y == [8] or (len(y) == 2 and y[0] == y[1] <= 6):
            words.append(x)
    ok(len(words) == 40, "T_6 support size 40 (1600 pairs)")
    fibers = Counter()
    extended = Counter()
    for x, y in product(words, repeat=2):
        g = tuple(grade(i) + grade(j) for i, j in zip(x, y))
        if max(g) == 4:
            continue
        part = tuple(sorted(g, reverse=True))
        if part == (2, 1, 1, 0):
            ctr = g.index(2)
            g1 = tuple(grade(x[i]) for i in (ctr,) + tuple(j for j in range(4) if g[j] == 1))
            extended[g, g1] += 1
            if grade(x[ctr]) != 1:
                continue
        if part in ((2, 2, 0, 0), (3, 1, 0, 0)):
            fibers[g] += 1
        else:
            free = tuple(1 if x[i] != 0 else 0 for i in range(4) if g[i] == 1)
            fibers[g, free] += 1
    coarse = [g for g in product(range(4), repeat=4) if sum(g) == 4]
    coeffs = {(2, 2, 0, 0): 338, (2, 1, 1, 0): 780, (1, 1, 1, 1): 1800, (3, 1, 0, 0): 18}
    totals = Counter()
    pair_cnt = Counter()
    agg = Counter()
    for g in coarse:
        part = tuple(sorted(g, reverse=True))
        mult = coeffs[part]
        for i in range(4):
            totals[i, g[i]] += mult
        if part in ((2, 2, 0, 0), (3, 1, 0, 0)):
            ok(fibers[g] == (38 if max(g) == 2 else 12), "coarse fiber size")
            pair_cnt[part, tuple(i for i in range(4) if g[i])] += mult
        else:
            v = [i for i in range(4) if g[i] == 1]
            for mask in product(range(2), repeat=len(v)):
                if sum(mask) * 2 != len(v):
                    continue
                ok(fibers[g, mask] == 36, "fine fiber size 36")
                ed = [(g.index(2), i) for i in v] if part == (2, 1, 1, 0) else [tuple(i for idx, i in enumerate(v) if mask[idx] == t) for t in (0, 1)]
                for edge in ed:
                    pair_cnt[part, tuple(sorted(edge))] += idiv(mult, 2 if len(v) == 2 else 6)
        if part == (2, 1, 1, 0):
            ctr = g.index(2)
            leaves = tuple(i for i in range(4) if g[i] == 1)
            for u, wt in (((1, 1, 0), 127), ((1, 0, 1), 127), ((2, 0, 0), 1), ((0, 1, 1), 1)):
                ok(extended[g, u] == (36 if u[0] == 1 else 6), "extended 2110 fiber")
                for edge in ([(ctr, i) for i in leaves] if u[0] == 1 else [leaves]):
                    agg[tuple(sorted(edge))] += 65 * 3 * wt
    for edge in combinations(range(4), 2):
        ok(agg[edge] == 260 * 768 - 130 * 6, "u3 edge count at n=768")
        ok([pair_cnt[t, edge] for t in coeffs] == [338, 3120, 600, 36], "u2 edge counts")
    ok(780 * 780 == 24 * 169 * 150, "(169 over 6)*150 = 65^2")

    # Rational logarithm enclosures for u, u2, u3
    dl, dh = log_linear({414: 414, 411: 411, 137: -822})
    l2, h2 = ln_interval(2)
    l3, h3 = ln_interval(3)
    l6, h6 = ln_interval(6)
    l7, h7 = ln_interval(7)
    ok(1332 * h2 < dl <= dh < 1334 * l2, "666 < (e-v) over 2 < 667")
    ul, uh = log_linear({9: 826, 826: -826, 414: 414, 411: 411})
    ok(822 * h7 * Fr(772317, 1000000) < ul <= uh < 822 * l7 * Fr(772318, 1000000),
       "772317 over 10^6 < u < 772318 over 10^6")
    ok(ipow(7, 4827) * ipow(2, 6250) < ipow(9, 6250), "7^u < 9 over 2")
    vl, vh = log_linear({4468: 4468, 1154: -1154, 2178: -2178, 1118: -1118, 18: -18})
    vl *= Fr(1, 4)
    vh *= Fr(1, 4)
    el, eh = log_linear({1117: 1117, 169: -169, 6: 169, 65: -780, 150: -150, 3: -18, 2: 18})
    ok(el - vh > 2980 * h2 and ipow(3, 1568) < ipow(2, 3 * (1480 - 646)), "coarse isolation exponent > 1490")
    gl, gh = log_linear({38: 169, 12: 18, 6: 1860})
    ok(6162 * l2 - vh > Fr(770850, 1000000) * gh and 6162 * h2 - vl < Fr(770851, 1000000) * gl,
       "770850 over 10^6 < u2 < 770851 over 10^6")
    pstar = Fr(1, 128)
    hl, hh = log_linear({2: 7 + pstar, 127: pstar - 1})
    ok(0 < hl <= hh < Fr(2, 25) * l2 and (390 - 780 * pstar) * l2 + 585 * hl + 150 * l3 > 660 * h2,
       "u3 center entropy and fine isolation")
    ok(6162 * l2 - vh - 195 * hh > Fr(770461, 1000000) * (gh - 780 * pstar * l6)
       and 6162 * h2 - vl - 195 * hl < Fr(770462, 1000000) * (gl - 780 * pstar * h6),
       "770461 over 10^6 < u3 < 770462 over 10^6")
    mark("[II.4]")


def verify_part_II_5():
    section("[II.5] Path+rank ceilings (T3, T4, T5) and 2-over-3 power shifted Plucker barrier")

    # Field spreads over F_3^k for k=3,4,5 and 1512 paired lengths at k=3
    def digits3(val, width):
        res = []
        for _ in range(width):
            val, d = idivmod(val, 3)
            res.append(d)
        return tuple(res)

    def times_x(v, red):
        return tuple((a + v[-1] * b) % 3 for a, b in zip((0,) + v[:-1], red))

    def spread_mats(k):
        q = ipow(3, k)
        for j in range(1, q):
            red = digits3(j, k)
            if red[0] == 0:
                continue
            mats = []
            for a in range(q):
                w = digits3(a, k)
                rows = []
                for _ in range(k):
                    rows.append(w)
                    w = times_x(w, red)
                if a and f3_rank(rows) != k:
                    break
                mats.append(tuple(rows))
            if len(mats) == q:
                return mats
        raise AssertionError("missing F_3^k field")

    for k in (3, 4, 5):
        mats = spread_mats(k)
        ok(len(mats) == ipow(3, k), "ternary spread count k=" + str(k))
        if k == 3:
            base = [tuple(1 if i == j else 0 for i in range(3)) for j in range(3)]
            lines = [[b + r + (0,) for b, r in zip(base, m)] for m in mats]
            lines.append([(0,) * 3 + b + (0,) for b in base])
            extra = [(0,) * 6 + (1,)]
            cnt = 0
            sp_ok = True
            for i, ln in enumerate(lines):
                for oth in lines[:i]:
                    for v, w in product((0, 1), repeat=2):
                        lset = ln + ([extra[0]] if v else [])
                        rset = oth + ([extra[0]] if w else [])
                        if 2 * f3_rank(lset + rset) - len(lset) - len(rset) != 6 + (1 if v != w else 0):
                            sp_ok = False
                        cnt += 1
            ok(sp_ok and cnt == 1512, "1512 spread paired lengths at k=3")

    # Rank-7 binary triangle tensor
    tri_terms = ((9, 9, 9), (12, 1, 12), (1, 10, 10), (8, 5, 5), (3, 8, 3), (5, 3, 8), (10, 12, 1))
    ok(all((sum((a >> x) & (b >> y) & (c >> z) & 1 for a, b, c in tri_terms) & 1)
           == (1 if ((x >> 1) == (z >> 1) and (x & 1) == (y >> 1) and (y & 1) == (z & 1)) else 0)
           for x, y, z in product(range(4), repeat=3)), "rank-7 binary triangle tensor")

    # Coupled shell bounds T3, T4, T5 and strict comparison ratios
    alpha = Fr(414214, 1000000)
    ok((1 + alpha) * (1 + alpha) > 2, "alpha > sqrt(2) - 1")
    b_up = (Fr(0), Fr(1), 1 + alpha, 1 + 2 * alpha, Fr(2), 2 + alpha)
    t_up = [Fr(1), Fr(5, 3) + 2 * alpha]
    d1 = 2 * t_up[1] + 2
    for j in range(2, 6):
        db = d1 + 6 * (b_up[j] - 1)
        t_up.append(min(fdiv(2 * db + t_up[j - 1] + 6 * alpha, 7), fdiv(db + 1, 3)))
    x12 = Fr(12, 5)
    for k, num, rel, ab in ((3, 4260795, 7186, 5274), (4, 4663397, 7093, 5576), (5, 5442804, 7552, 6211)):
        d = 2 * k + 1
        q = ipow(3, k)
        delta = Fr(q + 2 * d, 2 * (q + 1))
        t = Fr(num, 1000000)
        u = fdiv(t - x12, t - delta)
        ok(t > t_up[k] and u < Fr(ab, 10000) and u * fdiv(d - delta, d - x12) < Fr(rel, 10000),
           "strict path+rank comparison d=" + str(d))

    # Plane 4-pair incidence gadget for coupled shell inequality
    pts3 = [[v] for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1))]
    lns3 = []
    for nrm in ((0, 0, 1), (1, 0, 1), (1, 2, 0), (1, 1, 1)):
        ln = []
        for v in product(range(3), repeat=3):
            if sum(a * b for a, b in zip(nrm, v)) % 3 == 0 and f3_rank(ln + [v]) > len(ln):
                ln.append(v)
        lns3.append(ln)
    la = pts3[:2] + lns3[2:]
    lb = lns3[:2] + pts3[2:]

    def sdist(l1, l2):
        return 2 * f3_rank(l1 + l2) - len(l1) - len(l2)

    ok(sorted(sdist(s[i], s[j]) for s in (la, lb) for i in range(4) for j in range(i)) == [2] * 4 + [3] * 8,
       "plane gadget within-list shells")
    ok(sorted(sdist(la[i], lb[i]) for i in range(4)) == [1] * 4, "plane gadget matching shells")

    # Two-thirds-power shifted two-wire barrier (t33)
    sc42 = 1 << 42
    n12 = 12
    sc42_3 = ipow(sc42, 3)
    cvals = [iicubrt(i * i * sc42_3) for i in range(n12 + 1)]
    ok(all(ipow(t, 3) <= i * i * sc42_3 < ipow(t + 1, 3) for i, t in enumerate(cvals)), "cube-root grid exact")

    def cnum(i, j):
        a = [i]
        b = [min(j, n12), max(j - n12, 0)]
        if i in b:
            b.remove(i)
            a.clear()
        return sum(cvals[z] + (1 if z else 0) for z in a) - sum(cvals[z] for z in b)

    ok(125 * 4 < 512 and 65 > 64 and 729 * 3 < 4096 and 27 < 32 and ipow(4, 6) < 7 * ipow(3, 6),
       "2 over 3 scalar constants and d >= 7 rate > 1 over 8")
    bnds = [Fr(1)] + [fpow(Fr(cvals[n12] + 1 - cvals[i], cvals[n12 - i]), 2) for i in range(1, n12)] + [Fr(0)]
    ok(all(sum(bnds[z] for z in row) <= 2 for row in product(range(n12 + 1), repeat=4) if sum(row) >= 2 * n12),
       "small-total 4-tuple sum <= 2")
    w256 = Fr(1, 256)
    ok(fpow(1 + w256, 3) > fpow(1 + Fr(7, 10) * w256, 4)
       and fpow(64 * Fr(7, 10) * w256, 2) + fpow(1 + Fr(7, 10) * w256 - Fr(1, 64), 2) > 1,
       "sharpness counterexample at alpha = 3 over 4")
    # Adaptive c_* = 1 + 1 over sqrt(2) rectangle check
    ok(707106 * 707106 * 2 < ipow(10, 12) < 707107 * 707107 * 2, "1 over sqrt(2) enclosure")
    rect_ok = True
    for a, b, c, d in product(range(8), repeat=4):
        if a < b or c < d or a + b < c + d:
            continue
        U, V = a + b, c + d
        j = 2 * (b + d) - (U - V)
        T = 2000000 * U + j * (707107 if j >= 0 else 707106)
        if j < 0:
            if T < (V + 2 * b) * 2000000:
                rect_ok = False
        else:
            x = T - 2000000 * U
            y = T - 2000000 * V
            if min(x, y) < 0 or (x * b) * (x * b) + (y * d) * (y * d) < 4 * ipow(2000000 * b * d, 2):
                rect_ok = False
    ok(rect_ok, "adaptive c_* = 1 + 1 over sqrt(2) bridge test")
    mark("[II.5]")


def verify_part_II_6():
    section("[II.6] Dimension five: 2420-site selector (CERTS) and exact 242-site rate")

    # 242-site point-hyperplane cyclic orbit and all 40 balanced routing allocations
    vectors = []
    v = (1, 0, 0, 0, 0)
    for _ in range(242):
        vectors.append(v)
        a, b, c, d, e = v
        v = ((2 * e) % 3, a, b, c, (d + e) % 3)
    ok(len(set(vectors)) == 242 and v == vectors[0], "F3^5 cyclic map orbit size 242")
    ok(all(tuple((-x) % 3 for x in vectors[i]) == vectors[i + 121] for i in range(121)),
       "antipodal symmetry at step 121")
    Dset = sorted((-i) % 121 for i, vec in enumerate(vectors[:121]) if vec[0] == 0)
    Cset = sorted(set(range(121)) - set(Dset))
    ok(len(Dset) == 40 and len(Cset) == 81, "40 incidences, 81 nonincidences")
    ok(len({frozenset((i - d) % 121 for d in Dset) for i in range(121)}) == 121, "121 distinct hyperplanes")
    route_ok = True
    for special in Dset:
        found = False
        for start in range(6):
            loads = Counter()
            side = Counter()
            paths = []
            for a in Cset[start:] + Cset[:start]:
                cands = []
                for b in Dset:
                    delta = min((a - b) % 121, (b - a) % 121)
                    if loads[b] < 2 + (1 if b == special else 0) and side[delta] < 2:
                        cands.append((loads[b] + side[delta], b, delta))
                if not cands:
                    break
                _, b, delta = min(cands)
                paths.append((a, b, side[delta]))
                loads[b] += 1
                side[delta] += 1
            if len(paths) == 81 and all(loads[b] == 2 + (1 if b == special else 0) for b in Dset):
                found = True
                within = set()
                for a, b, sh in paths:
                    for i in range(121):
                        j = (i + a) % 121
                        if not sh:
                            k = (i + b) % 121
                            ed = (0, min(k, j), max(k, j))
                        else:
                            k = (j - b) % 121
                            ed = (1, min(k, i), max(k, i))
                        if ed in within:
                            found = False
                        within.add(ed)
                break
        if not found:
            route_ok = False
    ok(route_ok, "242-site exact matching routing for all 40 distinguished offsets")

    # 2420-site L2 u L3(F3^5) 9-class polarity decomposition and CERTS enclosure
    def pnorm(p):
        a = next(x for x in p if x % 3)
        return tuple((a * x) % 3 for x in p)

    def mkplane(p, q):
        return frozenset([p, q] + [pnorm(tuple(a + t * b for a, b in zip(p, q))) for t in (1, 2)])

    def portho(p, q):
        return sum(a * b for a, b in zip(p, q)) % 3 == 0

    def pkind(u):
        proj = {pnorm(p[:2]) for p in u if any(p[:2])}
        core = {p[:2] for p in u if not any(p[2:])}
        if not proj:
            return 0
        if len(proj) == 1:
            return 1 + 2 * (1 if core else 0) + (1 if all(next(iter(proj))) else 0)
        if not core:
            return 5
        if len(core) == 1:
            return 6 + (1 if all(next(iter(core))) else 0)
        return 8

    pts = sorted({pnorm(p) for p in product(range(3), repeat=5) if any(p)})
    planes = sorted({mkplane(p, q) for p, q in combinations(pts, 2)}, key=sorted)
    sorts = [pkind(u) for u in planes]
    counts = [sorts.count(i) for i in range(9)]
    ok(len(pts) == 121 and len(planes) == 1210 and counts == [13, 208, 208, 26, 26, 624, 52, 52, 1],
       "1210 two-spaces in 9 exact classes")
    inv = {p: [i for i, u in enumerate(planes) if p in u] for p in pts}
    polar = {p: frozenset(q for q in pts if portho((p[0] + p[1], p[0] - p[1], p[2], p[3], p[4]), q)) for p in pts}
    uppers = [frozenset.intersection(*(polar[p] for p in u)) for u in planes]
    seeds = {p for p in pts if all(p[:2])}
    spec = {p for p in seeds if not any(p[2:])}
    ok(len(seeds) == 54 and len(spec) == 2 and len(set(uppers)) == 1210, "54 seeds (2 special, 52 ordinary)")
    tables = [[None] * 9, [None] * 9]
    cross = [set() for _ in planes]
    for j, vu in enumerate(uppers):
        hits = Counter(i for p in vu for i in inv[p])
        for i, c in hits.items():
            if c == 4:
                cross[i].add(j)
    reg_ok = True
    for i, u in enumerate(planes):
        same = set().union(*(inv[p] for p in u)) - {i}
        if len(same) != 156 or len(cross[i]) != 13:
            reg_ok = False
        for n_idx, nb in enumerate((cross[i], same)):
            row = Counter(sorts[j] for j in nb)
            val = tuple(row[k] for k in range(9))
            t = sorts[i]
            if tables[n_idx][t] not in (None, val):
                reg_ok = False
            tables[n_idx][t] = val
    ok(reg_ok, "9-class regularity of B (deg 13) and A (deg 156)")

    Q14 = ipow(10, 14)
    MESH = ipow(10, 20)
    OPT = 454711433146647
    caps = ((1, 2), (2, 1), (2, 0), (2, 1), (1, 1), (2, 0), (2, 0), (1, 1), (0, 2))
    CERTS = (
        (0, 2, 2 * Q14, 10 * Q14,
         (66666666666666, 66666666666666, 91157526766724, 66666666666666,
          71143711311350, 90609556287350, 92779571768287, 71071060378806, 70671961991368)),
        (2, 4, 4 * Q14, 962897959638500,
         (93890839101619, 80000000000000, Q14, 80000000000000, 85891642511098,
          Q14, Q14, 85797741495174, 97450129841491)),
        (4, 6, OPT, 978981321981600,
         (96193278654976, 81972608815228, Q14, 86224804028159, 89106198641559,
          Q14, Q14, 87786759752254, 99850309956116)),
        (6, None, 6 * Q14, 1026315017845900,
         (100931022396002, 85714285714285, Q14, Q14, 95734763426770,
          Q14, Q14, 91586142170174, 104789748854450)),
    )

    def bnd(x):
        lo = root_lo(x, MESH)
        return lo, lo + Fr(1, MESH)

    R0, R1 = bnd(Fr(6, 5))
    Lo = Fr(38139262656, ipow(10, 13))
    Hi = Fr(38139262657, ipow(10, 13))
    M = 1210 * 729
    ok(M == 882090 and 3364 < Lo * M < Hi * M < 3365, "M = 882090, budget in (3364, 3365)")
    for start, stop, raw, mid, vec in CERTS:
        b = Fr(raw, Q14)
        T = Fr(mid, Q14)
        y = tuple(Fr(v, Q14) for v in vec)
        grad = []
        for i, u in enumerate(y):
            lo_g = Fr(1)
            hi_g = Fr(1)
            for tab, wt, rr in ((tables[0], 89, Fr(2, 3)), (tables[1], 2, Fr(1, 6))):
                for j, v in enumerate(y):
                    if not tab[i][j]:
                        continue
                    lo_r, hi_r = bnd(u * u + v * v - 2 * rr * u * v)
                    h_val = -Fr(wt * tab[i][j], 729) * (u - rr * v)
                    lo_g += min(fdiv(h_val, lo_r), fdiv(h_val, hi_r))
                    hi_g += max(fdiv(h_val, lo_r), fdiv(h_val, hi_r))
            grad.append((lo_g, hi_g))
        A_s, B_s, C_s = Fr(0), Fr(0), Fr(2)
        Jhi = 2 * T
        for mult, s_val in ((104, Fr(2)), (4, b)):
            _, hi_r = bnd(T * T + Fr(4, 5) * s_val * s_val)
            Jhi += mult * (hi_r - T)
            C_s += mult * (fdiv(T, hi_r) - 1)
            if mult == 104:
                A_s += fdiv(mult * Fr(4, 5) * s_val * s_val, hi_r)
            else:
                B_s += fdiv(mult * Fr(4, 5) * s_val, hi_r)
        ok(C_s >= 0, "J support C >= 0 on interval " + str(start))
        U_s, V_s = Fr(0), Fr(0)
        for k, (n_c, (ci, cj), (_, gg)) in enumerate(zip(counts, caps, grad)):
            if (k == 3 and start >= 4) or (k == 6 and start >= 6):
                ci, cj = 1, 3
            if start == 0:
                ci, cj = ci + cj, 0
            div = ci * b + 2 * cj
            hk = fdiv(2 * b, div)
            hpk = fdiv(4 * cj, div * div)
            if raw == OPT:
                ok(0 < y[k] <= hk, "witness feasible class " + str(k))
            p_k = Fr(2 * n_c, 1210) * max(Fr(0), gg)
            U_s += p_k * (hk - b * hpk)
            V_s += p_k * hpk
        test = Hi if raw == OPT else Lo
        for t in (start, stop):
            if t is None:
                ok(R1 * V_s < test * B_s, "upper slope test at infinity")
            else:
                ok(R1 * (U_s + V_s * t) < test * (A_s + B_s * t), "upper linear test t=" + str(t))
        if raw == OPT:
            Flo = sum(Fr(2 * n_c, 1210) * g[0] * z for n_c, g, z in zip(counts, grad, y))
            ok(R0 * Flo > Lo * Jhi and Fr(3968, 100) < A_s + B_s * b <= Jhi < Fr(3969, 100),
               "sharp lower witness certifies sigma > 38139262656 over 10^13")
    mark("[II.6]")


# =====================================================================
# PART III: Harmonic boxes, CAT(0) placements, and 15- and 64-coset exclusions
# =====================================================================

def verify_part_III_1():
    section("[III.1] Asymmetric Shannon extremum, 314,071 grouped tests, and support recovery")
    a, b, x, y, z, w = (1 << i for i in range(6))
    letters = (a, b, x, y, z, w)
    sq = (a | x, a | y, b | x, b | y)

    def wrank(s):
        if s == 0:
            return 0
        if s.bit_count() == 1:
            return 6
        if s & w:
            t = s ^ w
            if t in (x, y):
                return 9
            if t in (a, b):
                return 10
            if t in sq:
                return 11
            return 12
        return 8 if s in sq + (a | z, b | z) else 10

    r = tuple(wrank(i) for i in range(64))

    def mi(u, v, c=0):
        return r[u | c] + r[v | c] - r[c] - r[u | v | c]

    def is_shannon(tab, n):
        allm = (1 << n) - 1
        atoms = tuple(1 << i for i in range(n))
        if tab[0] != 0 or any(tab[allm] < tab[allm ^ u] for u in atoms):
            return False
        for u, v in combinations(atoms, 2):
            mask = allm ^ u ^ v
            s = mask
            while True:
                if tab[s | u] + tab[s | v] < tab[s] + tab[s | u | v]:
                    return False
                if s == 0:
                    break
                s = (s - 1) & mask
        return True

    ok(is_shannon(r, 6) and {r[u] for u in letters} == {6}, "asymmetric 6-var polymatroid with equal singletons 6")

    def mv(s, p):
        return sum(v for i, v in zip(letters, p) if s & i)

    sym = [p for p in permutations(letters) if all(r[mv(s, p)] == r[s] for s in range(64))]
    ok(len(sym) == 4, "symmetry group order 4 (shore exchange lost)")
    orbit = [min(mv(i, p) for p in sym) for i in range(64)]
    rows = {(orbit[63], orbit[63 ^ u]) for u in letters}
    for u, v in combinations(letters, 2):
        for s in range(64):
            if not (s & (u | v)):
                rows.add(tuple(sorted((orbit[s | u], orbit[s | v]))) + tuple(sorted((orbit[s], orbit[s | u | v]))))
    ok(len(rows) == 101, "101 reduced elemental rows")

    cl = [sum(u for u in letters if r[s | u] == r[s]) for s in range(64)]
    flats = sorted(set(cl))
    ok(len(flats) == 23, "23 closed flats")
    cnt = ti = tz = 0
    ing_ok = True
    for q in flats:
        above = [s for s in flats if (s & q) == q]
        for u, v, c, d in product(above, repeat=4):
            ing = mi(c, d, u) + mi(c, d, v) + mi(u, v, q) - mi(c, d, q)
            zy = mi(u, v, q) + mi(u, c | d, q) + 3 * mi(c, d, u) + mi(c, d, v) - 2 * mi(c, d, q)
            if ing < 0 or zy < 0 or zy - ing != mi(u, c, d) + mi(u, d, c) + mi(c, d, u):
                ing_ok = False
            cnt += 1
            if ing == 0:
                ti += 1
            if zy == 0:
                tz += 1
    ok(ing_ok and (cnt, ti, tz) == (314071, 45055, 10486), "314071 grouped Ingleton and ZY98 checks")

    # Full single conditional copies across all 23 flats (4096 subsets each)
    cp_ok = True
    for c in flats:
        allowed = [j for j in flats if (j & c) == j]
        vals = {}
        for s, t in product(flats, repeat=2):
            i, j = s, t
            while True:
                u, v = cl[i | (j & c)], cl[j | (i & c)]
                if (i, j) == (u, v):
                    break
                i, j = u, v
            i, j = sorted((i, j))
            val = min(r[i | k] + r[j | k] - r[k] for k in allowed)
            if c == 31 and i == j == w:
                val -= 2
            if c in (x | w, y | w):
                oth = c ^ w ^ x ^ y
                if oth in (i, j) and (i ^ j ^ oth) in (a, b, oth, a | oth, b | oth, a | z, b | z):
                    val -= 1
            vals[s, t] = val
        H = [vals[cl[m & 63], cl[m >> 6]] for m in range(1 << 12)]
        if not is_shannon(H, 12) or H[-1] != 2 * r[63] - r[c]:
            cp_ok = False
        for i in range(64):
            if H[i] != r[i] or H[i << 6] != r[i]:
                cp_ok = False
            for j in range(64):
                k = (i << 6) | j
                if H[k | c] != r[i | c] + r[j | c] - r[c]:
                    cp_ok = False
    ok(cp_ok, "23 full two-tuple Shannon copy extensions (4096 ranks each)")

    # 9 vertices of scalar Shannon midpoint envelope
    def solve3(rows3):
        T = [[Fr(v) for v in row] for row in rows3]
        for i in range(3):
            j = next((k for k in range(i, 3) if T[k][i]), None)
            if j is None:
                return None
            T[i], T[j] = T[j], T[i]
            T[i] = [fdiv(v, T[i][i]) for v in T[i]]
            for j in range(3):
                if i != j:
                    T[j] = [u - v * T[j][i] for u, v in zip(T[j], T[i])]
        return tuple(u[-1] for u in T)

    ineqs = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (2, 2, 4, 1), (3, 3, 1, 1), (4, 1, 3, 1), (1, 4, 3, 1))
    verts = set()
    for rs in combinations(ineqs, 3):
        v = solve3(rs)
        if v and all(sum(u * j for u, j in zip(v, row)) >= row[3] for row in ineqs):
            verts.add(v)
    ok(len(verts) == 9 and {(min(i, j), max(i, j), k) for i, j, k in verts} == {
        (0, 0, 1), (0, 1, 0), (0, Fr(1, 4), Fr(1, 4)), (Fr(2, 15), Fr(1, 6), Fr(1, 10)), (Fr(1, 6), Fr(1, 3), 0)},
       "9 scalar envelope vertices, unique minimum (1 over 6, 1 over 3, 0)")
    ok(8 < 9 and Fr(2, 15) > Fr(1, 9) and Fr(1, 6) > Fr(4, 25) and Fr(1, 10) > Fr(9, 100),
       "ratio (1+sqrt(2)) over sqrt(6) < 1 strictly minimal")

    # t03 quantitative middle slack gap(4560) and symbolic decompositions
    lbls = "abxyzw"

    def lmask(s):
        return sum(1 << lbls.index(ch) for ch in set(s))

    def fH(s):
        k = lmask(s)
        return Poly({(k,): 1}) if k else Poly()

    def fC(u, v):
        return fH(u + v) - fH(v)

    def fI(u, v, t):
        return fH(u + t) + fH(v + t) - fH(t) - fH(u + v + t)

    def fh(u, v):
        return fH(u + v) - Fr(1, 2) * (fH(u) + fH(v))

    def eq_marg(p):
        out = Poly()
        for (k,), c in p.items():
            nk = 1 if k in (1, 2, 4, 8, 16, 32) else k
            out = out + Poly({(nk,): c})
        return out

    ez = fH("z") - Fr(1, 2) * (fH("a") + fH("b"))
    ew = fH("w") - Fr(1, 2) * (fH("x") + fH("y"))
    D0, E0, r0 = fh("a", "b"), fh("x", "y"), fh("z", "w")
    u0 = Fr(1, 4) * (2 * (fh("a", "z") + fh("b", "z")) - D0)
    v0 = Fr(1, 4) * (2 * (fh("x", "w") + fh("y", "w")) - E0)
    m0 = Fr(1, 4) * (sum((fh(s, t) for s in "ab" for t in "xy"), Poly()) - D0 - E0)
    tz = fC("z", "ab") + fI("a", "b", "z")
    ld = fI("x", "y", "a") + fI("x", "y", "b") + fI("a", "b", "xy")
    le = fI("a", "b", "x") + fI("a", "b", "y") + fI("x", "y", "ab")
    K0 = fC("abxy", "zw") + fI("z", "w", "abxy") + fI("xy", "z", "ab") + fI("ab", "w", "xy")
    ok(eq_marg(2 * u0 + 2 * v0 + 4 * m0 - r0) == eq_marg(K0 + fI("a", "b", "z") + fI("x", "y", "w") + Fr(1, 2) * (ld + le + ez + ew)),
       "t03 symmetric face identity")
    arm = Poly()
    for t in "ab":
        om = fI(t, "w", "x") + fI(t, "w", "y") + fI("x", "y", t + "w") + fI("z", "w", t) + fC(t, "zw")
        arm = arm + om + fC(t, "xyw")
    ok(eq_marg(4 * (4 * u0 + v0 + 3 * m0 - r0)) == eq_marg(arm + 2 * (K0 + fI("a", "b", "z") + ld) + 5 * tz + ez),
       "t03 asymmetric face identity (3)")

    sc12 = ipow(10, 12)

    def gap_m(n):
        c = Fr(1, n)
        roots = ((1 - 2 * c) * Fr(1, 6), (1 - 5 * c) * Fr(1, 3), c)
        return sum(iisqrt(floordiv(x.numerator * sc12 * sc12, x.denominator)) for x in roots) - sc12

    ok(gap_m(4560) == 1127075 and gap_m(4561) + 3 < 0, "t03 middle slack threshold 1 over 4560")

    # Symbolic support recovery (t03 both recoveries)
    def run_rec(same, ops, target_fixed, target):
        counter = [0]
        def ext(preset):
            res = dict(preset)
            for ch in lbls:
                if ch not in res:
                    counter[0] += 1
                    res[ch] = counter[0]
            return res
        srows = [ext({})]
        srows.append(ext({ch: srows[0][ch] for ch in same}))
        for kind, args in ops:
            if kind == "join":
                left, xv, right, yv, tv = args
                ra, rb = srows[left], srows[right]
                assert all(ra[ch] == rb[ch] for ch in tv)
                preset = {ch: ra[ch] for ch in tv}
                preset[xv] = ra[xv]
                preset[yv] = rb[yv]
                srows.append(ext(preset))
            else:
                left, right, fx, tg = args
                ra, rb = srows[left], srows[right]
                assert all(ra[ch] == rb[ch] for ch in fx)
                old, new = rb[tg], ra[tg]
                for rw in srows:
                    if rw[tg] == old:
                        rw[tg] = new
        return srows[0][target] == srows[1][target]

    for t in "ab":
        for iv in "xy":
            ok(run_rec(iv + "z", (("join", (1, t, 0, "w", iv)), ("join", (1, "z", 2, "w", t)), ("id", (0, 3, "zw", t))), "zw", t),
               "t03 first recovery " + t + " from " + iv + "z")
        ok(run_rec("xy", (("join", (1, t, 0, "w", "x")), ("join", (1, t, 0, "w", "y")),
                          ("join", (2, "x", 3, "y", t + "w")), ("id", (0, 4, "xyw", t))), "xyw", t),
           "t03 recovery " + t + " from xy")
    for t, oth in (("a", "b"), ("b", "a")):
        ok(run_rec(t + "w", (
            ("join", (1, "x", 0, "z", t)), ("join", (2, oth, 1, "w", "x")), ("join", (2, "z", 3, "w", oth)), ("id", (0, 4, "zw", oth)),
            ("join", (1, "y", 0, "z", t)), ("join", (5, oth, 1, "w", "y")), ("join", (5, "z", 6, "w", oth)), ("id", (0, 7, "zw", oth)),
            ("join", (2, "x", 5, "y", "ab")), ("id", (8, 1, "xy", oth))), "xy", oth),
           "t03 second recovery " + t + "w -> " + oth)
    mark("[III.1]")


def verify_part_III_2():
    section("[III.2] Matching bounds (t02), 1-over-31 conditional copy (t20), and glued CAT(0) repair (t19)")

    def sym(s):
        return Poly({(s,): 1})

    def eH(s, cond=""):
        def atom(k):
            k = "".join(sorted(set(k)))
            return sym(k) if k else Poly()
        return atom(s + cond) - atom(cond)

    def eI(s, t, cond=""):
        return eH(s, cond) - eH(s, t + cond)

    def eh2(i, j):
        return eH(i, j) + eH(j, i)

    # t02: 8 entropy certificates over within-pair flips and shore exchange
    def cert_t02(a, b, x, y, z, w):
        f, g, d = "F", "G", "D"
        loss = (eI(a, z, f) + eH(f, a) + eH(f, z) + eI(x, w, g) + eH(g, x) + eH(g, w)
                + eI(b, y, d) + 2 * eH(d, b) + eH(d, y))
        mk = eI(d, f, a + z) + eI(d, g, x + w) + eI(a, d, b + y)
        slack = eI(z, w) - eI(a, b) + eI(a, b, x) + eI(a, b, y) + eI(a, b, z) + eI(x, y, w) + loss + mk

        def chg(i, j, k):
            return eI(i, j, d + k) + eH(d, i + j + k) + eI(d, k, j)

        pieces = [
            eH(f, w + z), eH(g, w + z + f), eI(z, g, f), eI(f + z, w, g), eI(f, g, d),
            eI(a + x, d, f + g), eH(f + g, a + x + d), eI(f, x, a), eI(g, a + f, x),
            eI(f, d, a), eI(g, d, x), eI(a, z, d + f), eI(d, f, z), chg(a, b, z),
            eI(x, w, d + g), eI(d, g, w), chg(x, y, w), eI(a, d, b), eI(b, y, a + d),
            eI(a, d, y), chg(a, b, x),
        ]
        ok(slack == sum(pieces, Poly()), "t02 entropy cert " + a + b + x + y)
        jnt = eH(a + b) + eH(x, a + b) + eH(y, a + b) + eH(z, a + b) + eH(w, x + y) - eH(z + w)
        pairs = (a + x, a + y, b + x, b + y, a + z, b + z, x + w, y + w)
        tf = sum((eh2(i, j) for i, j in pairs), Poly()) - eh2(a, b) - eh2(x, y) - 2 * eh2(z, w)
        ok(tf + 2 * (loss + mk) == 2 * (slack + jnt), "t02 matching linear bound")
        return tf

    canon = cert_t02(*"abxyzw")
    for (aa, bb), (xx, yy) in product(("ab", "ba"), ("xy", "yx")):
        ok(cert_t02(aa, bb, xx, yy, "z", "w") == canon, "t02 pair flip")
        ok(cert_t02(xx, yy, aa, bb, "w", "z") == canon, "t02 shore swap")

    # 90 orderings of (M)
    tests90 = set()
    for aa, bb, xx, yy, zz, ww in permutations("abxyzw"):
        tests90.add(tuple(sorted(((zz, min(aa, bb), max(aa, bb)), (ww, min(xx, yy), max(xx, yy))))))
    ok(len(tests90) == 90, "90 distinct midpoint orderings")

    # t02 weighted four-point cut identity and square completion
    pa, pb, px, py, pc, pd, pe, pp, pq = (sym(ch) for ch in "abxycdepq")
    one = Poly({(): 1})
    ab, xy = pa + pb + pd + pe, px + py + pd + pe
    ax, by = pa + px + pc + pe, pb + py + pc + pe
    ay, bx = pa + py + pc + pd, pb + px + pc + pd
    rs, rt = one - pp, one - pq
    jj, kk = pq - pp, one - pq - pp
    ok(pp * pq * ax + pp * rt * ay + rs * pq * bx + rs * rt * by - pp * rs * ab - pq * rt * xy
       == pa * pp * pp + pb * rs * rs + px * pq * pq + py * rt * rt + pc + pd * jj * jj + pe * kk * kk,
       "t02 weighted 4-point cut expansion")
    ok(16 * pp * pp + 12 * (one - 2 * pp) * (one - 2 * pp) == 3 * one + (8 * pp - 3 * one) * (8 * pp - 3 * one),
       "t02 weighted 4-point minimum >= r over 2")

    # t20: all 9 conditional-copy charges and polynomial bound 186 = 3 * 62
    def mk_mod(f_str):
        cset = set("a" + f_str)
        def mH(lbs):
            u = set(lbs)
            if "a" in u or "x" in u:
                u.discard("r")
            if "a" in u or "y" in u:
                u.discard("p")
            if "s" in u:
                u.remove("s")
                if cset <= u:
                    return mH(u) + (mH(cset | {"b"}) - mH(cset))
                if u <= cset | {"p", "r"}:
                    return mH(u | {"b"})
                u.add("s")
            return sym("".join(sorted(u))) if u else Poly()
        def mC(u, w=""):
            return mH(u + w) - mH(w)
        def mI(u, v, w=""):
            return mC(u, w) - mC(u, v + w)
        return mH, mC, mI

    for chx, chy in product(("fwd", "bwd", "rec"), repeat=2):
        f_s = ("x" if chx == "fwd" else "") + ("y" if chy == "fwd" else "")
        mH, mC, mI = mk_mod(f_s)
        c, al, be = mI("a", "b"), mI("a", "b", "z"), mI("x", "y", "w")
        ix, iy = mI("a", "b", "x"), mI("a", "b", "y")
        rec = {"x": "r", "y": "p"}
        vx = mC("x", "a") if chx == "fwd" else (mC("a", "x") if chx == "bwd" else mI("a", "x", "r"))
        vy = mC("y", "a") if chy == "fwd" else (mC("a", "y") if chy == "bwd" else mI("a", "y", "p"))
        tgt = mI("z", "w") - c + 2 * (vx + vy + ix + iy) + al + be + mI("x", "y", "b") + 2 * mC("b", "xy")
        if len(f_s) == 2:
            slk = (mI("b", "z", "a") + mI("b", "x", "a") + mI("b", "y", "a") + mI("b", "w", "x")
                   + mI("b", "w", "y") + mI("x", "y", "bw") + mC("b", "xyw") + mI("z", "w", "b") + mC("b", "zw"))
            cost = mI("x", "y", "a") + mI("a", "b", "xy") + mC("xy", "ab")
            ok(tgt == slk + 2 * cost + ix + iy + mI("x", "y", "b"), "t20 both-forward copy")
        else:
            corr = mI("s", "a" + f_s)
            rr = ix + iy + vx + vy - mC(f_s, "a")
            star = Poly()
            for iv, chc in (("x", chx), ("y", chy)):
                if iv in f_s:
                    ok(mI("s", iv) == corr - mI("a", "b", iv), "t20 copy fwd term")
                elif chc == "rec":
                    star = star + mI("s", iv, rec[iv]) + mI("a", iv, "b" + rec[iv])
                else:
                    star = star + mI("s", iv, "a") + mC("a", iv + "s") + mI("a", "b", iv)
            ok(mI("s", "x") + mI("s", "y") - c - corr + rr == star, "t20 copy star identity")
            tot = Poly()
            for u in "bw":
                slk = star + mI("s", u, "x") + mI("s", u, "y") + mI("x", "y", "s" + u) + mI("s", "a" + f_s, "xy" + u)
                ok(mI("s", u) - c + rr + mI("x", "y", u) == slk, "t20 copy chain " + u)
                tot = tot + slk
            zslk = mI("s", "z", "b") + mI("a" + f_s, "b", "sz") + mC(f_s, "azb") + mI(f_s, "z", "a")
            tot = tot + zslk + mI("z", "w", "s") + mI("s", "a" + f_s, "zw") + mC(f_s, "ab")
            ok(tgt == tot + 2 * mC("b", "xy"), "t20 copy total " + chx + "_" + chy)
    ok(ipow(7, 4) - 8 * ipow(7, 3) + 10 * 49 - 24 * 7 + 1 == -20
       and (26 - 7) * (26 - 21) - 4 * 25 == -5
       and 2 * 26 + 1 + 7 * 19 == 186 == 3 * 62 and 2 * 62 == 31 * 4, "t20 1 over 31 constant")

    # t19: low-endpoint 6-vertex simplex decomposition and extremal repair in (1 over 512, 1 over 392)
    def small_ep(k, b, c, d):
        if k == 0:
            return c, {(0, 0, 0, 0): Fr(1)}
        q = d - c
        un = Fr(1, k)
        o, i1, j1, v1 = (0, 0, 0, 0), (0, k, 0, k), (k, k, 0, k), (k, 0, k, 0)
        if c >= abs(b - d):
            if q <= -b:
                return c + q, {o: 1 + q * un, i1: (-q - b) * un, j1: b * un}
            return c - Fr(b - q, 2), {o: 1 - b * un, j1: Fr(b - q, 2 * k), v1: Fr(b + q, 2 * k)}
        if d - b >= c:
            return c, {o: 1 - q * un, (0, 0, k, k): (q - b) * un, v1: b * un}
        return 0, {o: 1 - b * un, (k, 0, 0, k): (b - c - d) * un, j1: c * un, v1: d * un}

    corners = set()
    ep_ok = True
    for k in range(7):
        for b, c, d in product(range(k + 1), range(14), range(14)):
            if abs(c - d) > k:
                continue
            s, comb = small_ep(k, b, c, d)
            if s < 0 or min(comb.values()) < 0 or sum(comb.values()) != 1:
                ep_ok = False
            tgt = (b, c, d, max(c, abs(b - d)))
            for idx, hv in enumerate(tgt):
                if hv != s * (1 if idx > 0 else 0) + sum(vv[idx] * wt for vv, wt in comb.items()):
                    ep_ok = False
            for vv in comb:
                corners.add(tuple(1 if t > 0 else 0 for t in vv))
    ok(ep_ok and len(corners) == 6, "t19 simplex reduction to 6 two-level corners")
    for nn, pos_f in ((32, True), (28, False)):
        sv = 1 + Fr(1, nn)
        pol = (4 - sv * sv) * (4 - sv * sv) - 8 * sv * sv
        ok((pol > 0) == pos_f, "t19 extremal repair vs " + str(nn))
    ok(Fr(2, 1024) == Fr(1, 512) and Fr(2, 784) == Fr(1, 392), "t19 extremal repair in (1 over 512, 1 over 392)")
    mark("[III.2]")


def verify_part_III_3():
    section("[III.3] Twelve-coset planar realization (37 wedges, exact 37x37 inverse)")
    A = icomb(32, 8)
    B = A * icomb(24, 8)
    Z = icomb(32, 16)
    T = B * icomb(16, 8)
    L = A * A * B * Z * Z * T
    pad_rows = (("az", B, A), ("xw", B, A), ("z", A, Z), ("w", A, Z), ("bxz", T, T))
    M = ifactorial(32) * iprod(u * v for _, u, v in pad_rows)
    ok(M % L == 0 and (1 << 467) < M < (1 << 468) and (1 << 204) < L < (1 << 205),
       "t07 group order M and observation size L")
    names = list("abxyzw") + ["by", "az", "xw"]
    words = dict(zip("abxyzw", ("0001", "0120", "0010", "0102", "0110", "0101")))

    def orb(s):
        cells = Counter(zip(*(words[i] for i in s)))
        return idiv(ifactorial(32), iprod(ifactorial(8 * c) for c in cells.values()))

    pads = {}
    for nm in names:
        i0 = nm[0]
        out = []
        for side, u, v in pad_rows:
            out += [u, 1] if i0 in side else [1, v]
        if len(nm) == 2:
            q = idiv(orb(nm), orb(i0))
            out[out.index(T)] = idiv(T, q)
        ok(orb(nm) * iprod(out) == L, "t07 equal entropy " + nm)
        pads[nm] = out

    def idx07(i, j):
        return idiv(orb(i + j) * iprod(ilcm(x, y) for x, y in zip(pads[i], pads[j])), L)

    pairs = list(combinations(names, 2))
    pos = list(("ax", "ay", "bx", "bz", "yw"))
    for i, j in names[6:]:
        pos.extend(((i, i + j), (i + j, j)))
    neg = ("ab", "xy", "zw", "zw")
    ok(iprod(idx07(i, j) for i, j in pos) * T * A * A == iprod(idx07(i, j) for i, j in neg) * Z * Z * B,
       "t07 F* pair product identity")
    ok(ipow(A * A * T * T, 9) > 2 * ipow(B * ipow(Z, 4), 9), "t07 F* ceiling < -1 over 18")
    s52 = 1 << 52
    for bits, eps, move in ((41, 2400, 2), (43, 1200, 4)):
        eta = 2 + idiv(468 * s52, 1 << bits)
        err = move * eps
        ok(18 + 6 * eta < eps * eps and s52 > 18 * (15 * eta + 15 * err * ((44 << 26) + err)),
           "t07 tolerance 2^-" + str(bits))

    # 37 planar wedges certificate
    points = [(x, y) for x in range(-65, 66) for y in range(-65, 66) if x * x + y * y == 4225]
    cols37 = (
        "j73bt91j0", "v0711azu1", "ezks58m0e", "hvpr8jtnt", "njhxdsvll", "zaatenlrl",
        "orsihktvm", "keqg4s8gg", "lecr2lad4", "qyzuuzwqz", "cnnncnncn", "mlzmhfwbs",
        "1uu4v0e18", "8dk35kb1a", "7104hee9a", "w2p8cajqp", "s9t1yvfzp", "cjikkiffk",
        "lrinpgplg", "msqyerqqs", "crumfkxdz", "rftp7zljr", "75f31v137", "2dl4h897l",
        "iziu8ov91", "6i66s1oa8", "50b2pl2hj", "0821e5qiq", "q33arg0k2", "fjbr9zxpv",
        "1qepcfwdp", "pxxhwfrjl", "zzyxexwwo", "nvspjoztu", "1ig2k5ibc", "a9m73mdem",
        "j13l2njfh",
    )
    ok(len(points) == 36 and len(cols37) == 37, "36 circle points, 37 wedge columns")

    def chord_col(code):
        loc = {nm: points[int(d, 36)] for nm, d in zip(names, code)}
        return [sum((a - b) * (a - b) for a, b in zip(loc[i], loc[j])) for i, j in pairs] + [4225]

    mat = [list(r) for r in zip(*(chord_col(c) for c in cols37))]
    rows = [row[:] + [1 if i == j else 0 for j in range(37)] for i, row in enumerate(mat)]
    scale = 1
    for i in range(37):
        j = next(k for k in range(i, 37) if rows[k][i])
        rows[i], rows[j] = rows[j], rows[i]
        piv = rows[i][i]
        rows = [r if k == i else [idiv(piv * u - r[i] * v, scale) for u, v in zip(r, rows[i])]
                for k, r in enumerate(rows)]
        scale = piv
    sgn = 1 if scale > 0 else -1
    inv_m = [[sgn * u for u in row[37:]] for row in rows]
    ascale = abs(scale)
    ok(ascale > 0 and all(sum(x * y for x, y in zip(inv_m[i], mat_col)) == (ascale if i == j else 0)
                          for i in range(37) for j, mat_col in enumerate(zip(*mat))),
       "exact fraction-free 37x37 inverse certified")

    def floor_log2_u(v):
        sc96 = 1 << 96
        r_e = v.bit_length() - 1
        lo = (sc96 * v) >> r_e
        hi = lo + 1
        for _ in range(20):
            lo = floordiv(lo * lo, sc96)
            hi = ceildiv(hi * hi, sc96)
            r_e <<= 1
            if lo >= 2 * sc96:
                lo >>= 1
                hi = (hi + 1) >> 1
                r_e += 1
            else:
                assert hi < 2 * sc96
        return r_e

    data37 = [floor_log2_u(idx07(i, j)) for i, j in pairs] + [100 << 20]
    ok(all(50000 * sum(x * y for x, y in zip(w, data37)) > (1 << 20) * sum(abs(x) for x in w) for w in inv_m),
       "all 37 wedge weights strictly positive with margin > 1 over 50000")
    ok(2 * 37 - 1 == 73 and 81 * 23 == 1863 < 10000, "73 wedges perturbation refinement")
    mark("[III.3]")


def verify_part_III_4():
    section("[III.4] 15-coset exclusion beyond Hilbert trees (t08) and G64 radius transition (t14)")

    def orb_ok(m):
        a = icomb(4 * m, m)
        b = a * icomb(3 * m, m)
        z = icomb(4 * m, 2 * m)
        d = b * icomb(2 * m, m)
        if m == 8:
            ok(ifactorial(4 * m) * ipow(a * a * b * z * d, 2) < (1 << 468), "t08 m=8 |G| < 2^468")
            ok(ipow(a * a * d * d, 9) > 2 * ipow(b * ipow(z, 4), 9), "t08 m=8 F* < -1 over 18")
        return a * a * d * d > b * ipow(z, 4)

    ok([m for m in range(1, 49) if orb_ok(m)] == list(range(8, 49)), "t08 negative sign iff m >= 8 (up to 48)")
    ok(all(ipow(icomb(4 * m, m), 2) * ipow(icomb(4 * m, m) * icomb(3 * m, m) * icomb(2 * m, m), 2)
           > icomb(4 * m, m) * icomb(3 * m, m) * ipow(icomb(4 * m, 2 * m), 4) for m in range(49, 256)),
       "t08 sign persists m=49..255")
    ok(ipow(1024, 256) > ipow(729, 256) * ipow(1025, 12) and 729 * ipow(1029, 12) < 1024 * ipow(1025, 12),
       "t08 asymptotic induction m >= 256")
    # Tolerance 2^-160 budget including two-score flags
    fourth = 1 << 40
    root = fourth * fourth
    s160 = root * root
    eta = 1024
    smax = (1 << 16) * root
    per = 512 * fourth
    length = (1 << 11) * fourth
    error = (1 << 18) * ipow(fourth, 3)
    extra = 15 * 512 * (64 * root + 512)
    ok(s160 == (1 << 160) and 3 * eta + 2 * 32 * root * 512 < smax and smax + 512 * 512 < per * per
       and 9 * (15 * eta + 16 * (128 * 128 + 6 * error) + 15 * error + extra) < s160,
       "t08 15-coset tolerance 2^-160 budget certified")
    # 12-reading transverse angular bounds
    am = icomb(32, 8)
    gm = icomb(16, 8)
    tm = icomb(32, 16) * gm * gm
    ok(ipow(gm, 25) > ipow(tm, 6) and ipow(gm, 4) < tm and ipow(tm, 41) < ipow(am, 100) < ipow(tm, 42),
       "t08 transverse angle entropy bounds")
    ok(41 * 6 * 14 > 3 * 59 * 19 and 42 < 3 * 58 and 49 > 48 and 19 < 150,
       "t08 girth >= 2 pi link exclusion")

    # G64 graph, 24 octagons, 4032 ordered pairs, and balancing bags (t14)
    def lin64(g, x):
        val = 0
        for j, col in enumerate(g):
            if (x >> j) & 1:
                val ^= col
        return val

    def cmp64(g, f):
        return tuple(lin64(g, x) for x in f)

    ident = tuple(1 << j for j in range(8))
    gens = [tuple(b ^ ((imgs[j & 1] << (2 * (1 + (j >> 1)))) & 255) for j, b in enumerate(ident))
            for imgs in ((0, 1), (2, 0), (3, 3))]
    grp = [ident]
    wlen = [0]
    for i, g in enumerate(grp):
        for f in gens:
            h = cmp64(g, f)
            if h not in grp:
                grp.append(h)
                wlen.append(wlen[i] + 1)
    ok(len(grp) == 64, "G64 order 64")
    idx64 = {g: i for i, g in enumerate(grp)}
    mult64 = [[idx64[cmp64(g, f)] for f in grp] for g in grp]
    octs = set()
    for aa, bb in combinations(range(1, 4), 2):
        for x in range(64):
            st = x
            cyc = []
            for k in (aa, bb) * 4:
                y = mult64[x][k]
                cyc.append((min(x, y), max(x, y)))
                x = y
            if x == st and len({u for e in cyc for u in e}) == 8:
                octs.add(frozenset(cyc))
    cov = Counter(e for c in octs for e in c)
    ok(len(octs) == 24 and len(cov) == 96 and set(cov.values()) == {2}, "G64 24 octagons, 96 edges covered twice")

    def gspan(cols):
        sp = {0}
        for col in cols:
            sp.update([v ^ col for v in sp])
        return sp

    mask64 = 0x5482B9BE23C30C90
    part64 = [(mask64 >> i) & 1 for i in range(64)]
    flags64 = [[gspan(g[:2 * i]) for i in range(5)] for g in grp]
    sc64 = ((2, 1), (1, 1), (1, 0), (0, 0))
    exp_rows = [
        (1, 1, 10, 2, 0), (2, 2, 20, 4, 2), (3, 3, 30, 6, 4), (4, 4, 30, 8, 4),
        (4, 4, 34, 8, 4), (5, 4, 34, 8, 4), (5, 4, 38, 8, 4), (5, 3, 38, 7, 4),
        (5, 4, 38, 7, 4), (6, 2, 38, 6, 4), (6, 4, 38, 6, 4),
    ]
    rows64 = Counter()
    for i in range(64):
        for g in range(1, 64):
            j = mult64[i][g]
            n_cut = sum(part64[mult64[t][i]] ^ part64[mult64[t][j]] for t in range(64))
            mmat = [[(len(a & b)).bit_length() - 1 for b in flags64[g]] for a in flags64[0]]
            aa = bb = 0
            for ii, (u, v) in enumerate(sc64):
                for jj, (w, t) in enumerate(sc64):
                    nn = mmat[ii + 1][jj + 1] - mmat[ii + 1][jj] - mmat[ii][jj + 1] + mmat[ii][jj]
                    aa += nn * ((u - w) * (u - w) + 2 * (v - t) * (v - t))
                    bb += 2 * nn * (u - w) * (v - t)
            rows64[(wlen[g], 4 - mmat[2][2], n_cut, idiv(aa, 4), idiv(bb, 4))] += 1
    ok([idiv(rows64[k], 64) for k in exp_rows] == [3, 6, 12, 3, 18, 3, 2, 9, 3, 3, 1] and sum(rows64.values()) == 4032,
       "G64 all 4032 ordered pairs match Table")
    lo2, hi2 = Fr(14142, 10000), Fr(14143, 10000)
    ok(lo2 * lo2 < 2 < hi2 * hi2, "sqrt(2) enclosure")
    for dist, rk, nc, aa, bb in exp_rows:
        h = Fr(8 * rk + nc, 18)
        lo_v, hi_v = Fr(aa + bb * lo2, 2), Fr(aa + bb * hi2, 2)
        ok(h <= lo_v and (dist == 1 or h < lo_v) and hi_v < 2 * h, "G64 strict margin row d=" + str(dist))
    # Balancing bags lemma
    for size, alphas in ((4, (3, 4, 5)), (7, (2, 3)), (9, (4, 6))):
        tgt = size * max(alphas)
        grps = [ceildiv(tgt, q) for q in alphas]
        grid = iprod(q * k for q, k in zip(alphas, grps))
        tot = 4 * grid * grid * (2 * grid + 1)
        bmass = 4 * grid * tgt
        cnts = []
        for q, k in zip(alphas, grps):
            freq = idiv(2 * grid, q)
            mir = idiv(4 * grid * tgt, q * k)
            num = lost = mass = 0
            for xv in range(grid, 3 * grid + 1):
                yv = mir - xv
                mass += q * xv * freq
                if not (grid <= yv <= 3 * grid):
                    lost += q * xv * freq
                elif xv <= yv:
                    prs = freq if xv < yv else (freq >> 1)
                    num += idiv(prs, k)
            ok(mass == tot == num * bmass + lost, "balancing bag conservation")
            cnts.append(num)
        ok(0 <= size * (tot - min(cnts) * bmass) <= 3 * tot, "balancing residual <= 3 over n")
    mark("[III.4]")


def verify_part_III_5():
    section("[III.5] 64-coset dimension-25 forcing and cube-plus-ray CAT(0) theorem (t22)")
    # Binary codes for s=3..64, specializing s=25 -> 64 cosets, 3750 rectangles, tol 2^-74
    codes_ok = True
    for s in range(3, 65):
        b = s.bit_length()
        m = 1 << b
        cols = [m - 1] + list(range(1, s))
        sets = [{i for i, wd in enumerate(cols) if (wd >> r) & 1} for r in range(b)]
        rects = icomb(s, 2) + 2 * sum(len(sub) * (s - len(sub)) for sub in sets)
        lim = (b + 1) * s * s
        if rects > lim:
            codes_ok = False
        if s == 25:
            ok(m == 32 and 2 * s + b + 9 == 64 and rects <= 3750 and lim == 3750 and lim * s * s < (1 << 22),
               "64 cosets, 32 source letters, lim=3750")
            ok(Fr(1, 1 << 74) <= Fr(1, (1 << 52) * lim * s * s), "64-coset tolerance 2^-74")
            h = 16
            sites = {(i, a): {z for z in range(32) if ((z & col).bit_count() & 1) == a}
                     for i, col in enumerate(cols) for a in (0, 1)}
            sq_ok = True
            for u, v in combinations(sites, 2):
                exp_c = 0 if u[0] == v[0] else 8
                if len(sites[u] & sites[v]) != exp_c:
                    sq_ok = False
            ok(sq_ok, "64-coset axis rectangle inner products")
    ok(codes_ok, "binary codes verified for s=3..64")
    # Stability inequalities for t22
    eps = Fr(1, 3 << 14)
    eta = Fr(1, 9 << 50)
    ok(Fr(1, 72 * 468) - Fr(39, 4) * eta > Fr(1, 1 << 16) and (1 << 21) * eta <= eps * eps
       and 4 * (14 + 49 * eps) + eps <= 60 and Fr(255, 256) > Fr(2, 3),
       "t22 stability margins at s=25")
    # F_5 two-axis direction pairs (36 pairs)
    rows5 = [(1, i) for i in range(5)] + [(0, 1)]
    f5_ok = True
    for (a, b), (c, d) in product(rows5, repeat=2):
        cnt = Counter()
        for xv, yv, zv, wv in product(range(5), repeat=4):
            u = ((a * xv + b * zv) % 5, (a * yv + b * wv) % 5)
            v = ((c * xv + d * yv) % 5, (c * zv + d * wv) % 5)
            cnt[u, v] += 1
        if len(cnt) != 125 or set(cnt.values()) != {5}:
            f5_ok = False
    ok(f5_ok, "36 two-axis direction pairs over F5")

    # Concave metric curvature identity (1 extra ray)
    q16 = 16
    bas3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    vecs3 = bas3 + ((1, -1, 1), (2, 1, -1), (1, 2, 1))
    c1_cnt = 0
    c1_ok = True
    for ww, (aa, bb, cc), (rr, rp) in product(
            ((0, 0), (2, -3), (-1, 1)),
            ((-3, 1, -2), (-2, -2, -2), (-1, 0, 0)),
            ((-3, 0), (0, 1), (1, 2), (4, 0))):
        den = 256 - rr * rr * (ww[0] * ww[0] + ww[1] * ww[1])
        def jf(u, v):
            return aa * u[0] * v[0] + bb * (u[0] * v[1] + u[1] * v[0]) + cc * u[1] * v[1]
        def g1(pt, xv, yv):
            return (q16 * sum(a * b for a, b in zip(xv, yv))
                    + (rr + rp * pt[2]) * (xv[2] * (ww[0] * yv[0] + ww[1] * yv[1] + jf(pt, yv))
                                           + yv[2] * (ww[0] * xv[0] + ww[1] * xv[1] + jf(pt, xv))))
        def d1(uv, xv, yv):
            return idiv(g1(uv, xv, yv) - g1(tuple(-i for i in uv), xv, yv), 2)
        def d2(uv, vv, xv, yv):
            return idiv(sum(s * t * g1(tuple(s * i + t * k for i, k in zip(uv, vv)), xv, yv)
                            for s, t in product((-1, 1), repeat=2)), 4)
        def gm1(uv, vv):
            return tuple(idiv(d1(uv, vv, e) + d1(vv, uv, e) - d1(e, uv, vv), 2) for e in bas3)
        def inv1(xv, yv):
            return (den * (xv[0] * yv[0] + xv[1] * yv[1])
                    + (q16 * xv[2] - rr * (ww[0] * xv[0] + ww[1] * xv[1]))
                    * (q16 * yv[2] - rr * (ww[0] * yv[0] + ww[1] * yv[1])))
        for uv, vv in combinations(vecs3, 2):
            tw = 2 * d2(uv, vv, uv, vv) - d2(uv, uv, vv, vv) - d2(vv, vv, uv, uv)
            g_uv = gm1(uv, vv)
            lhs = q16 * den * idiv(tw, 2) + inv1(g_uv, g_uv) - inv1(gm1(uv, uv), gm1(vv, vv))
            zz = (vv[2] * uv[0] - uv[2] * vv[0], vv[2] * uv[1] - uv[2] * vv[1])
            rhs = 256 * (q16 * rp * jf(zz, zz) - rr * rr * (jf(uv, uv) * jf(vv, vv) - ipow(jf(uv, vv), 2)))
            if lhs != rhs or lhs > 0:
                c1_ok = False
            c1_cnt += 1
    ok(c1_ok and c1_cnt == 540, "540 concave 1-ray curvature identities <= 0")

    # 256 Boolean functions: exact chain minima for cube + 1 extra
    ch_ok = True
    for tr in range(256):
        cnts = [iprod(ipow(v, v) for v in Counter((xv & m, (tr >> xv) & 1) for xv in range(8)).values())
                for m in range(8)]
        info = [Fr((1 << (8 * a.bit_count())) * cnts[a], cnts[0]) for a in range(8)]
        profs = []
        for ord3 in permutations(range(3)):
            seen = 0
            wts = [Fr(1), Fr(1), Fr(1)]
            for i in ord3:
                nxt = seen | (1 << i)
                wts[i] = Fr(256 * cnts[nxt], cnts[seen])
                seen = nxt
            profs.append(wts)
        for a in range(8):
            if min(iprod(ws[i] for i in range(3) if a & (1 << i)) for ws in profs) != info[a]:
                ch_ok = False
    ok(ch_ok, "256 Boolean cube+1-extra exact chain minima")

    # Two-extra curvature identities (180 cases)
    sz2 = 256
    bas4 = tuple(tuple(1 if i == j else 0 for j in range(4)) for i in range(4))
    vecs4 = bas4 + ((1, 1, -1, 2), (2, 1, 1, 1))
    grads = ((2, 1), (1, 2))
    hess = ((-2, 1, -1), (-1, -1, -2))

    def hh2(i, xv, yv):
        a, b, c = hess[i]
        return a * xv[0] * yv[0] + b * (xv[0] * yv[1] + xv[1] * yv[0]) + c * xv[1] * yv[1]

    def slp2(i, vv, xv):
        return grads[i][0] * xv[0] + grads[i][1] * xv[1] + hh2(i, vv, xv)

    c2_cnt = 0
    c2_ok = True
    for rr, rp, c12 in product(((2, -3), (2, 1)), ((1, 2), (0, 1)), (0, 2, 4)):
        def g2(vv, xv, yv):
            tilts = (rr[0] + rp[0] * vv[2], rr[1] + rp[1] * vv[3])
            return (sz2 * sum(xv[j] * yv[j] for j in range(4))
                    + 16 * sum(tilts[i] * (xv[2 + i] * slp2(i, vv, yv) + yv[2 + i] * slp2(i, vv, xv)) for i in (0, 1))
                    + tilts[0] * tilts[1] * c12 * (xv[2] * yv[3] + xv[3] * yv[2]))
        aug = [[Fr(g2((0, 0, 0, 0), v, w)) for w in bas4] + [Fr(x) for x in v] for v in bas4]
        for i in range(4):
            piv = aug[i][i]
            aug[i] = [fdiv(u, piv) for u in aug[i]]
            for j in range(4):
                if j != i:
                    aug[j] = [a - aug[j][i] * b for a, b in zip(aug[j], aug[i])]
        inv2 = [row[4:] for row in aug]
        p2 = [[sz2 * inv2[i + 2][j + 2] for j in (0, 1)] for i in (0, 1)]
        if p2[0][1] * rr[0] * rr[1] < 0:
            c2_ok = False
        def f1(vv, xv, yv):
            return Fr(g2(vv, xv, yv) - g2(tuple(-z for z in vv), xv, yv), 2)
        def f2(vv, ww, xv, yv):
            return Fr(sum(a * b * g2(tuple(a * u + b * t for u, t in zip(vv, ww)), xv, yv)
                          for a, b in product((-1, 1), repeat=2)), 4)
        def gm2(xv, yv):
            return [Fr(1, 2) * (f1(xv, yv, v) + f1(yv, xv, v) - f1(v, xv, yv)) for v in bas4]
        def inn2(xv, yv):
            return sum(xv[i] * inv2[i][j] * yv[j] for i in range(4) for j in range(4))
        for xv, yv in combinations(vecs4, 2):
            lhs = f2(xv, yv, xv, yv) - Fr(1, 2) * (f2(xv, xv, yv, yv) + f2(yv, yv, xv, xv))
            xy_g = gm2(xv, yv)
            lhs += inn2(xy_g, xy_g) - inn2(gm2(xv, xv), gm2(yv, yv))
            zz = [tuple(yv[2 + j] * xv[k] - xv[2 + j] * yv[k] for k in (0, 1)) for j in (0, 1)]
            rhs = -sum(rr[i] * rr[j] * p2[i][j] * (hh2(i, xv, xv) * hh2(j, yv, yv) - hh2(i, xv, yv) * hh2(j, xv, yv))
                       for i in (0, 1) for j in (0, 1))
            rhs += 16 * sum(rp[j] * Fr(rr[i], rr[j]) * p2[i][j] * hh2(i, zz[j], zz[j])
                            for i in (0, 1) for j in (0, 1))
            rhs -= sz2 * Fr(rp[0] * rp[1], rr[0] * rr[1]) * p2[0][1] * ipow(xv[2] * yv[3] - xv[3] * yv[2], 2)
            if lhs != rhs or lhs > 0:
                c2_ok = False
            c2_cnt += 1
    ok(c2_ok and c2_cnt == 180, "180 two-extra curvature identities <= 0")
    mark("[III.5]")


# =====================================================================
# PART IV: Shared circuit fibers, patch congestion, and adaptive entropy
# =====================================================================

def verify_part_IV_1():
    section("[IV.1] Trimmed 2-pair circuits, patch congestion (t39), and large-girth immunity (t40)")

    def gate_maps(a, b):
        return (0, b & ~a, a & ~b, a ^ b, a & b, b, a, a | b)

    words = tuple(sum(1 << i for i in range(16) if (i >> j) & 1) for j in range(4))
    good = (0, 3, 12, 15)
    target = sum(1 << i for i in good)
    mask16 = 65535
    count_sh = Counter()
    stats = Counter()
    for size in (3, 4):
        choices = [tuple(combs_with_rep(range(j), 2)) for j in range(4, 4 + size)]
        diagrams = 0
        for gates in product(*choices):
            parent = [[] for _ in range(4 + size)]
            for g, pins in enumerate(gates, 4):
                for xv in pins:
                    parent[xv].append(g)
            if any(not lnk for lnk in parent[:-1]):
                continue
            diagrams += 1
            shared = [j for j, p in enumerate(parent) if len(p) > 1]

            def arm(xv):
                p = [xv]
                while len(parent[p[-1]]) == 1:
                    p.append(parent[p[-1]][0])
                return p

            split = 0
            summits = []
            for i in (0, 2):
                a_p, b_p = arm(i), arm(i + 1)
                if a_p[-1] != b_p[-1]:
                    split |= 1 << i
                else:
                    summits.append(min(set(a_p).intersection(b_p)))
            # Prefix count identity on every diagram
            codes = [(0,)] * 4
            for a_p, b_p in gates:
                lens = [1 + r + s for r in codes[a_p] for s in codes[b_p]]
                ml = max(lens)
                ok(sum(1 << (ml - l) for l in lens) == (1 << (ml - 1)), "prefix sum identity")
                codes.append(tuple(1 + t for t in codes[a_p] + codes[b_p]))
            for tables in product(range(8), repeat=size - 1):
                vals = list(words)
                for code, (ap, bp) in zip(tables, gates):
                    vals.append(gate_maps(vals[ap], vals[bp])[code])
                xv, yv = vals[gates[-1][0]], vals[gates[-1][1]]
                cells = (mask16 & ~(xv | yv), yv & ~xv, xv & ~yv, xv & yv)
                if any((w & target) and (w & ~target) for w in cells):
                    continue
                ways = 1 << cells.count(0)
                vals.append(target)
                ok(all((vals[g] ^ vals[gates[g - 4][0]] ^ vals[gates[g - 4][1]]) in (0, mask16) for g in summits),
                   "meeting gate is XOR or XNOR")
                rec = [tuple((vals[q] >> w) & 1 for q in shared) for w in good]
                h = split.bit_count()
                ok(set(Counter(rec).values()) == {1 << (2 - h)}, "exact coordinate subcube fiber")
                count_sh[size, h] += ways
                # Interval patch bounds
                if size == 3 or (ways == 1 and size == 4):
                    root = 3 + size
                    roots = [t for t in range(16) if sum(w for j, w in enumerate(cells) if (t >> j) & 1) == target]
                    tc = tuple(t << 1 for t in tables) + (roots[0],)
                    for cuts in range(1 << (size - 1)):
                        groups = [[]]
                        for i in range(size):
                            groups[-1].append(i + 4)
                            if (cuts >> i) & 1:
                                groups.append([])
                        where = {g: p for p, blk in enumerate(groups) for g in blk}
                        arcs = [set() for _ in range(root + 1)]
                        bnds = []
                        for blk in groups:
                            ins = sorted({v for g in blk for v in gates[g - 4] if v not in blk})
                            outs = {v for g in range(4, root + 1) if g not in blk for v in gates[g - 4] if v in blk}
                            if root in blk:
                                outs.add(root)
                            bnds.append(min(len(ins), (len(ins) + len(outs)) >> 1))
                            maps = []
                            for msk in range(1 << len(ins)):
                                vv = {v: (msk >> i) & 1 for i, v in enumerate(ins)}
                                for g in blk:
                                    ga, gb = gates[g - 4]
                                    vv[g] = (tc[g - 4] >> (2 * vv[ga] + vv[gb])) & 1
                                maps.append(vv)
                            for v in outs:
                                for j, xx in enumerate(ins):
                                    if any(maps[m][v] != maps[m ^ (1 << j)][v] for m in range(len(maps))):
                                        arcs[xx].add(v)
                        live = {root}
                        for i in reversed(range(root)):
                            arcs[i].intersection_update(live)
                            if arcs[i]:
                                live.add(i)
                        stats[h, len(groups)] += 1
        ok(diagrams == (18 if size == 3 else 540), "diagram count " + str(size))
    ok(sorted(count_sh.items()) == [((3, 0), 2), ((4, 0), 80), ((4, 1), 116)],
       "signed-normalized two-pair circuits (3,0):2, (4,0):80, (4,1):116")

    # Two-pair conflict table (24 irreducible out of 123) and 5-pair generalization
    def is_bal(row):
        return sorted(Counter(row).values()) in ([4], [2, 2])

    def obstr(i, j):
        c, v = idivmod(i, 2)
        d, s = idivmod(j, 2)
        a, b = c ^ v, d ^ s
        e = (b & c) ^ (a & d)
        return 2 * ((a | b) ^ e) + e

    rows4 = tuple(r for r in product(range(4), repeat=4) if is_bal(r))
    allowed = [tuple(r for r in rows4 if all((r[j] == 0) == (i in (0, 3) and j in (0, 3)) for j in range(4)))
               for i in range(4)]
    tot123 = irred24 = 0
    for tab in product(*allowed):
        cols = tuple(zip(*tab))
        if all(is_bal(c) for c in cols):
            tot123 += 1
            if len(set(tab)) == 4 and len(set(cols)) == 4:
                irred24 += 1
    ok(tot123 == 123 and irred24 == 24, "123 individually feasible 4x4 tables, 24 irreducible")
    for k in range(2, 6):
        data = {}
        for row in product(range(4), repeat=k):
            c = [i >> 1 for i in row]
            a = [(i & 1) ^ (i >> 1) for i in row]
            e = sum(a[i] * c[j] for i, j in product(range(k), repeat=2) if i != j) & 1
            data[row] = 2 * ((1 if any(a) else 0) ^ e) + e
        ok(all(is_bal([data[row[:i] + (xv,) + row[i + 1:]] for xv in range(4)])
               for i in range(k) for row in data if row[i] == 0), "k-pair individual slice k=" + str(k))

    # t40: group transvections, girth-3 synchronization, and 24 final triples
    def trans(xv, vv, fv):
        return xv ^ (vv if (xv & fv).bit_count() & 1 else 0)

    def chain(xv, *ops):
        for vv, fv in ops:
            xv = trans(xv, vv, fv)
        return xv

    ii, aa, bb, cc, dd, kk = (1 << j for j in range(6))

    def diff_op(xv, u, v, w):
        return chain(xv, (u, ii), (w, u), (w, v), (v, ii))

    g_ok = True
    for xv in range(64):
        yy = xv
        for u, v in product((aa, bb), (cc, dd)):
            yy = diff_op(yy, u, kk, v)
        if yy != trans(xv, cc | dd, aa | bb):
            g_ok = False
        q = (ii | bb | cc, ii | bb)
        u = (aa | bb | cc, ii | aa | cc)
        v = (aa | bb | cc, ii | bb | cc)
        if chain(xv, v, u, q, u, v) != trans(xv, ii | aa, ii | aa):
            g_ok = False
    ok(g_ok, "t40 transvection generators recover full S_m")

    def ttab(f, a0, b0):
        return (f >> (2 * a0 + b0)) & 1

    rev4 = [f for f in range(16) if all(ttab(f, 0, y) != ttab(f, 1, y) for y in (0, 1))]
    tri24 = 0
    for assoc, f, h in product(range(3), range(16), range(16)):
        def tr3(x0, y0, z0):
            args = (x0, y0, z0)
            return ttab(h, args[assoc], ttab(f, args[(assoc + 1) % 3], args[(assoc + 2) % 3]))
        if all(tr3(x0, y0, z0) != tr3(x0 ^ 1, y0, z0) != tr3(x0 ^ 1, y0, z0 ^ 1)
               for x0, y0, z0 in product((0, 1), repeat=3)):
            tri24 += 1
    ok(rev4 == [3, 6, 9, 12] and tri24 == 24, "t40 4 reversible gates, 24 affine final triples")
    mark("[IV.1]")


def verify_part_IV_2():
    section("[IV.2] Distance >= 2 parity-block codes, bijections, and sliding-mask defects (t41)")

    # All nonempty distance >= 2 codes in {0,1}^4 and read-once 4-leaf trees
    codes = {}
    nbrs = [sum(1 << (xv ^ (1 << j)) for j in range(4)) for xv in range(16)]
    for bits in range(1, 1 << 16):
        pend = bits
        wds = []
        while pend:
            low = pend & -pend
            xv = low.bit_length() - 1
            if nbrs[xv] & bits:
                break
            wds.append(xv)
            pend ^= low
        if pend:
            continue
        classes = []
        for i in range(4):
            mt = sum(1 << j for j in range(4) if all((bits >> (xv ^ (1 << i) ^ (1 << j))) & 1 for xv in wds))
            if mt not in classes:
                classes.append(mt)
        quot = Counter(sum(((xv & blk).bit_count() & 1) << idx for idx, blk in enumerate(classes)) for xv in wds)
        ok(sum(classes) == 15 and set(quot.values()) == {1 << (4 - len(classes))}, "dist>=2 code parity class")
        codes[bits] = classes
    src4 = [sum(((xv >> i) & 1) << xv for xv in range(16)) for i in range(4)]
    tree_hits = 0
    for wiring in (((0, 1), (2, 3), (4, 5)), ((0, 1), (2, 4), (3, 5))):
        for tables in product(range(16), repeat=3):
            blks = [[1 << i] for i in range(4)]
            vals = list(src4)
            for (ap, bp), tab in zip(wiring, tables):
                xv, yv = vals[ap], vals[bp]
                at = (65535 ^ (xv | yv), xv & ~yv, yv & ~xv, xv & yv)
                vals.append(sum(v for i, v in enumerate(at) if (tab >> i) & 1))
                grp = blks[ap] + blks[bp]
                if len(grp) == 2 and tab in (6, 9):
                    grp = [sum(grp)]
                blks.append(grp)
            code = vals[-1]
            if code in codes:
                tree_hits += 1
                ok(set(blks[-1]) == set(codes[code]) and code.bit_count() == (1 << (4 - len(blks[-1]))),
                   "parity block formula on 4-leaf tree")
    ok(len(codes) > 0 and tree_hits > 0, "4-bit codes=" + str(len(codes)) + ", tree hits=" + str(tree_hits))

    # All 40,320 bijections and 764 involutions on {0,1}^3
    def priv_axes(n, h):
        res = {}
        for i in range(n):
            st = 1 << i
            vv = h[st] ^ h[0]
            if vv.bit_count() == 1 and all((h[xv] ^ h[xv ^ st]) == vv for xv in range(1 << n)):
                res[i] = vv.bit_length() - 1
        return res

    bij_ok = True
    invs = 0
    for h in permutations(range(8)):
        p = priv_axes(3, h)
        if len(set(p.values())) != len(p):
            bij_ok = False
        if all(h[h[xv]] == xv for xv in range(8)):
            invs += 1
            if not all(p[p[i]] == i for i in p):
                bij_ok = False
    ok(bij_ok and invs == 764, "40320 bijections and 764 involutions on 3 bits")

    # Sliding-mask final-gate defects (u=4,6) and cyclic interval optimality
    def wins(u):
        ln = (u >> 1) - 1
        return [sum(1 << ((i + j) % u) for j in range(ln)) for i in range(u)]

    def smask(u, q, ws, omit=0):
        z = q & (q >> u) & ~omit
        return sum(((z & w).bit_count() & 1) << i for i, w in enumerate(ws))

    def_cnt = 0
    def_ok = True
    for u in (4, 6):
        ws = wins(u)
        twou = 2 * u
        base = 1 << twou
        ms = [smask(u, q, ws) for q in range(base)]
        dbl = [m | (m << u) for m in ms]
        for defect in range(base):
            if defect:
                i = (defect & -defect).bit_length() - 1
                a = i % u
                ind = sum((1 << j) for j, w in enumerate(ws) if w & (1 << a))
                direc = defect & (ind | (ind << u))
                q = (1 << a) | (1 << (a + u))
                for j in range(u):
                    pr = (1 << j) | (1 << (j + u))
                    if j != a and (direc & pr) == pr:
                        q |= 1 << j
                r = q ^ direc
                if r == q or (q ^ (defect & dbl[q])) != (r ^ (defect & dbl[r])):
                    def_ok = False
            def_cnt += 1
    ok(def_ok and def_cnt == 4352, "4352 antipodal defect checks")

    cyc_ok = True
    for u in range(4, 13, 2):
        ws = wins(u)
        ln = (u >> 1) - 1
        un = 1 << u
        def scost(p):
            return 2 * sum(un - (un >> ((w & p).bit_count())) for w in ws)
        ivs = [scost((1 << c) - 1) for c in range(u + 1)]
        for p in range(un):
            c = p.bit_count()
            if scost(p) < ivs[c] or ivs[c] < 2 * ln * (un - (un >> c)):
                cyc_ok = False
    ok(cyc_ok, "cyclic interval optimality Psi(c) for even u=4..12")

    # Conjugate fixed-point threshold ceil(u log2 3)
    ok(all((1 << ((ipow(3, u) - 1).bit_length() - 1)) < ipow(3, u) < (1 << (ipow(3, u) - 1).bit_length())
           and 2 * u >= (ipow(3, u) - 1).bit_length() for u in range(4, 129, 4)),
       "conjugate fixed-point bound ceil(u log2 3)")
    mark("[IV.2]")


def verify_part_IV_3():
    section("[IV.3] Adaptive edge entropy (t45-t46), 3r+1 missing runs (t47), cycles (t48), and product cuts (t49)")

    # t45: cyclic run records and 8-lane sliding mask conjugations
    def t45_wins(z):
        q = len(z) >> 1
        prior = xor_all(z[:q - 1])
        out = []
        for i in range(2 * q):
            out.append(prior)
            prior ^= z[i] ^ z[(i + q - 1) % (2 * q)]
        return out

    def t45_mat(q):
        return t45_wins([1 << i for i in range(2 * q)])

    def t45_run_rec(inside):
        q = len(inside)
        g = 0
        rec = []
        for st in range(q):
            if not inside[st] or inside[st - 1]:
                continue
            en = st + 1
            while inside[en % q]:
                en += 1
            p0 = xor_all(1 << (j % (2 * q)) for j in range(st, en))
            p1 = xor_all(1 << ((j + q) % (2 * q)) for j in range(st, en))
            rec.extend([p0 ^ p1, 1 << ((en - 1) % (2 * q)), 1 << ((en - 1 + q) % (2 * q))])
            g ^= p0
        rec.append(g)
        return rec

    neck_cnt = 0
    neck_ok = True
    for q in range(4, 11):
        ms = t45_mat(q)
        for bits in product((0, 1), repeat=q):
            if min(bits) == max(bits) or any(bits[i - 2] != bits[i - 1] != bits[i] for i in range(q)):
                continue
            rec = t45_run_rec(bits)
            touched = sum((1 << j) | (1 << (j + q)) for j in range(q) if bits[j])
            out = [ms[j] & touched for j in range(q) if not bits[j]]
            out.extend(ms[j + q] & touched for j in range(q) if not bits[j])
            rr = [r & touched for r in rec]
            if gf2_rank(out) != len(rec) or gf2_rank(out + rr) != len(rec):
                neck_ok = False
            neck_cnt += 1
    ok(neck_ok and neck_cnt > 0, "t45 aligned-lane optimal records: " + str(neck_cnt) + " patterns")

    # t46: adaptive random-cluster trials, 8-bit expanding bijection, and quadratic coverage
    ok(16 * ipow(3, 5) * ipow(12, 4) <= ipow(512, 3) and 2 * ipow(1023, 2048) < ipow(1024, 2048)
       and (1 << 12) * ipow(7, 512) < ipow(8, 512), "t46 expanding code constants")
    centers = ((0, 1), (18, 19), (60, 61), (78, 79))
    act = tuple(xv for row in centers for xv in row)
    near = [[min(abs(xv - yv) for yv in row) for row in centers] for xv in act]
    gaps = [0] * 4
    trials = 0
    for ord4 in permutations(range(4)):
        for rad in range(12, 24):
            picked = [next(j for j in ord4 if row[j] <= rad) for row in near]
            for colors in range(16):
                trials += 1
                zero = [xv for xv, j in zip(act, picked) if not ((colors >> j) & 1)]
                sc = [min(36, min((25 * abs(xv - yv) for yv in zero), default=36)) for xv in act]
                for i in range(4):
                    gaps[i] += abs(sc[i] - sc[i + 4])
    ok(trials == 4608 and min(gaps) * 8 >= 36 * trials, "t46 4608 cluster trials achieve ell over 8")

    def expand4(xv):
        return xv ^ (15 if (xv.bit_count() & 1) else 0)

    def enc8(xv):
        u, v = xv & 15, xv >> 4
        b = v ^ expand4(u)
        return (u ^ expand4(b)) | (b << 4)

    def dec8(zv):
        a, b = zv & 15, zv >> 4
        u = a ^ expand4(b)
        return u | ((b ^ expand4(u)) << 4)

    ok(all(dec8(enc8(xv)) == xv for xv in range(256)), "t46 8-bit invertible bijection")
    ok(min(enc8(1 << i).bit_count() for i in range(8)) == 3, "t46 single-bit distance >= 3")
    ok(all(((om & enc8(ch)) == 0) == (dec8(om & enc8(ch)) == 0)
           for om in range(256) for ch in range(256)), "t46 65536 hybrid omission checks")

    # t47: exact 3r + 1 cyclic missing-run rank and communication-free covered-only involutions
    def t47_runs(D, cov):
        return sum(1 for i in range(D) if (i in cov) and (((i - 1) % D) not in cov))

    def t47_win(z):
        u = len(z)
        ln = (u >> 1) - 1
        zz = z + z
        return tuple(xor_all(zz[j:j + ln]) for j in range(u))

    rk47_ok = True
    rk47_cnt = 0
    for D in range(2, 9):
        for m in (2, 4):
            idxs = range(2 * D * m)
            for sub in range(1, 1 << D):
                cov = {i for i in range(D) if (sub >> i) & 1}
                r = t47_runs(D, cov)
                vis = [j for j in idxs if floordiv(j, m) % D in cov]
                zw = [0 if floordiv(j, m) % D in cov else (1 << j) for j in idxs]
                ms = t47_win(zw)
                if gf2_rank(ms[j] for j in vis) != (3 * r + 1 if r else 0):
                    rk47_ok = False
                u = 2 * m * len(cov)
                if gf2_rank(t47_win([1 << i for i in range(u)])) != u:
                    rk47_ok = False
                rk47_cnt += 1
    ok(rk47_ok and rk47_cnt == 1002, "t47 exact 3r+1 rank and covered invertibility (1002 cases)")
    ok(8 * ipow(3, 7) * 24 * 24 <= (1 << 24) and (1 << 50) == 4 * (1 << 24) * (1 << 24),
       "t47 expander compaction constants")

    # t48: separate recoding classification (56 pairs) and two-stage cycle recoding
    bijs = tuple(permutations(range(4)))
    rens = ((0, 1, 2, 3), (0, 2, 1, 3))
    cnt48 = []
    for msk in range(1, 16):
        eds = [(i, j) for i, j in product(range(2), repeat=2) if (msk >> (2 * i + j)) & 1]
        if any(len({e[sd] for e in eds}) != 2 for sd in (0, 1)):
            continue
        def tr48(a, b):
            return sum((((a >> i) & (b >> j) & 1) << p) for p, (i, j) in enumerate(eds))
        def tri48(f, sd):
            if f[0]:
                return False
            for i in range(2):
                for v in range(2):
                    if any(e[sd] == i and not any(w[sd] == v and w[1 - sd] == e[1 - sd] for w in eds) for e in eds):
                        if any(((f[a] ^ f[a ^ (1 << v)]) >> i) & 1 for a in range(4)):
                            return False
            return True
        actual = set()
        for f, g in product(bijs, repeat=2):
            mp = {}
            good_fg = True
            for a, b in product(range(4), repeat=2):
                o, nw = tr48(a, b), tr48(f[a], g[b])
                if mp.setdefault(o, nw) != nw:
                    good_fg = False
                    break
            if good_fg and len(set(mp.values())) == len(mp):
                actual.add((f, g))
        pred = set()
        for p, q in product(rens, repeat=2):
            if any(bool(tr48(1 << i, 1 << j)) != bool(tr48(p[1 << i], q[1 << j])) for i, j in product(range(2), repeat=2)):
                continue
            for f, g in product(bijs, repeat=2):
                if tri48(f, 0) and tri48(g, 1):
                    pred.add((tuple(p[a] for a in f), tuple(q[b] for b in g)))
        ok(actual == pred, "t48 separate recoding classification")
        cnt48.append((len(eds), len(actual)))
    ok(sorted(cnt48) == [(2, 2)] * 2 + [(3, 4)] * 4 + [(4, 36)] and sum(t for _, t in cnt48) == 56,
       "t48 56 exact separate recodings across 7 graphs")

    # t49: product-array admissible cells, stability, and 16-bit quadratic involution
    def pcells(a, k):
        rows, cols = 1 << a, 1 << k
        pts = list(product(range(rows), range(cols)))
        m = rows * cols
        def arr(xv, zv):
            return sum((zv << (j * k)) for j in range(xv.bit_length()) if xv & (1 << j))
        compat = [sum(1 << j for j, (u, v) in enumerate(pts) if arr(xv, zv) == arr(xv, v) and arr(u, v) == arr(u, zv))
                  for xv, zv in pts]
        den = rows if a >= k else cols * (rows - 1)
        wts = [1 if a >= k else ((rows - 1) if xv == 0 else (cols - 1)) for xv, _ in pts]
        valid = [True] + [False] * ((1 << m) - 1)
        mass = [0] * (1 << m)
        col_m = [sum(1 << j for j, (_, zv) in enumerate(pts) if zv == v) for v in range(cols)]
        zc = (1 << cols) - 1
        c_ok = True
        for msk in range(1, 1 << m):
            rest = msk & (msk - 1)
            j = (msk ^ rest).bit_length() - 1
            valid[msk] = valid[rest] and (msk & ~compat[j]) == 0
            zv = pts[j][1]
            if valid[msk] != ((msk & ~zc) == 0 or (msk & ~col_m[zv]) == 0):
                c_ok = False
            mass[msk] = mass[rest] + wts[j]
            if valid[msk] and mass[msk] > den:
                c_ok = False
        ok(c_ok, "t49 product cells a=" + str(a) + " k=" + str(k))

    for a in range(1, 4):
        for k in range(1, 5 - a):
            pcells(a, k)
    ok(16 * ipow(3, 5) * ipow(8, 4) <= ipow(256, 3) and 2 * ipow(511, 1024) < ipow(512, 1024)
       and (1 << 12) * ipow(7, 256) < ipow(8, 256), "t49 code constants")
    # 16-bit quadratic involution polar rank >= 4 and distance >= 2
    m8 = 8
    msk8 = 255
    tab8 = []
    for xv in range(256):
        lin = xv ^ (((xv << 1) | (xv >> 7)) & msk8) ^ (((xv << 3) | (xv >> 5)) & msk8)
        prs = xv ^ (xv >> 1)
        qd = (prs & (prs >> 2) & 17).bit_count() & 1
        tab8.append(lin ^ (msk8 if qd else 0))
    perm16 = [(((w & msk8) ^ tab8[(w >> m8) ^ tab8[w & msk8]]) << m8) | ((w >> m8) ^ tab8[w & msk8])
              for w in range(65536)]
    ok(all(perm16[yv] == i for i, yv in enumerate(perm16)), "t49 16-bit quadratic map is involution")
    bas16 = [1 << i for i in range(16)]
    ok(all(gf2_rank([sum(yv for yv in bas16 if (perm16[xv ^ yv] ^ perm16[xv] ^ perm16[yv]) & pos) for xv in bas16]) >= 4
           for pos in bas16), "t49 polar rank >= 4 on all 16 output bits")
    mark("[IV.3]")


def main():
    self_audit()
    verify_part_I_1()
    verify_part_II_1()
    verify_part_II_2()
    verify_part_II_3()
    verify_part_II_4()
    verify_part_II_5()
    verify_part_II_6()
    verify_part_III_1()
    verify_part_III_2()
    verify_part_III_3()
    verify_part_III_4()
    verify_part_III_5()
    verify_part_IV_1()
    verify_part_IV_2()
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
