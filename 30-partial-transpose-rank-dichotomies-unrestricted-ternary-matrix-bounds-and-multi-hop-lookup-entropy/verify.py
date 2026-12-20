"""verify.py -- exact standalone verification script for Paper 30

    Partial-Transpose Rank Dichotomies, Unrestricted Ternary Matrix Bounds,
    and Multi-Hop Lookup Circuit Entropy

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_4, F_8, F_16, F_64), rational
interval enclosures, exterior-algebra rank tests, binary symbol elimination,
canonical graph exhaustion, and exact finite circuit and code audits.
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


def ifact(n):
    assert n >= 0
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def cwr(seq, r):
    pool = tuple(seq)
    n = len(pool)
    if not n and r:
        return
    idx = [0] * r
    yield tuple(pool[i] for i in idx)
    while True:
        for i in reversed(range(r)):
            if idx[i] != n - 1:
                break
        else:
            return
        idx[i:] = [idx[i] + 1] * (r - i)
        yield tuple(pool[j] for j in idx)


def self_product(n):
    out = 1
    for _ in range(n):
        out *= n
    return out


def gf2_basis(vectors, init=None):
    piv = {} if init is None else init.copy()
    for x in vectors:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return piv


def gf2_rank(vectors):
    return len(gf2_basis(vectors))


def gf2_meet(basis_a, basis_b):
    piv = {x.bit_length(): (x, x) for x in basis_a if x}
    for z in basis_b:
        x = z
        m = 0
        while x and x.bit_length() in piv:
            u, v = piv[x.bit_length()]
            x ^= u
            m ^= v
        if x:
            piv[x.bit_length()] = (x, m)
        elif m:
            yield m


def gf2_mod(x, piv):
    r = 0
    while x:
        j = x.bit_length()
        if j in piv:
            x ^= piv[j]
        else:
            y = 1 << (j - 1)
            r ^= y
            x ^= y
    return r


def iter_bits(x):
    while x:
        lsb = x & -x
        yield lsb.bit_length() - 1
        x ^= lsb


def f3_rank_3x3(x):
    a, b, c, d, e, f, g, h, i = x
    if (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3:
        return 3
    for r, s in combinations((0, 3, 6), 2):
        for t, u in combinations(range(3), 2):
            if (x[r + t] * x[s + u] - x[r + u] * x[s + t]) % 3:
                return 2
    return 1 if any(x) else 0


def root_lo(q, scale):
    q = Fr(q)
    return Fr(iisqrt(floordiv(q.numerator * scale * scale, q.denominator)), scale)


def root_hi(q, scale):
    q = Fr(q)
    r = iisqrt(floordiv(q.numerator * scale * scale, q.denominator))
    if r * r * q.denominator == q.numerator * scale * scale:
        return Fr(r, scale)
    return Fr(r + 1, scale)


def f_ceil_scale(x, scale):
    x = Fr(x)
    return Fr(ceildiv(x.numerator * scale, x.denominator), scale)


def exp_lo_series(x, deg):
    x = Fr(x)
    term = Fr(1)
    total = Fr(1)
    for j in range(1, deg + 1):
        term = term * fdiv(x, j)
        total += term
    return total


def atan_interval(x, nterms=48):
    x = Fr(x)
    assert 0 < x < 1
    p = x
    s = Fr(0)
    mx2 = -x * x
    for i in range(nterms):
        s += p * Fr(1, 2 * i + 1)
        p *= mx2
    return s, s + p * Fr(1, 2 * nterms + 1)


def log_unit_interval(x, max_odd=41):
    x = Fr(x)
    assert 1 <= x <= 2
    y = fdiv(x - 1, x + 1)
    y2 = y * y
    term = y
    z = Fr(0)
    j = 1
    while j <= max_odd:
        z += fdiv(2 * term, j)
        term *= y2
        j += 2
    return z, z + 3 * term


def log_ge1_interval(x, max_odd=41):
    x = Fr(x)
    assert x >= 1
    k = 0
    while x > 2:
        x *= Fr(1, 2)
        k += 1
    a, c = log_unit_interval(x, max_odd)
    u, v = log_unit_interval(Fr(2), max_odd)
    return a + k * u, c + k * v


def make_gf2_table(modulus):
    order = 1 << (modulus.bit_length() - 1)
    tbl = []
    for a in range(order):
        row = []
        for b in range(order):
            x = a
            y = b
            c = 0
            while y:
                if y & 1:
                    c ^= x
                x <<= 1
                if x & order:
                    x ^= modulus
                y >>= 1
            row.append(c)
        tbl.append(row)
    return tbl


def self_audit():
    section("[0] AST and raw-text zero-float self-audit")
    path = sys.argv[0]
    fh = open(path, "r", encoding="utf-8")
    src = fh.read()
    fh.close()
    raw_bad = 0
    for ch in (chr(47), chr(92)):
        ok(ch not in src, "no forbidden char code " + str(ord(ch)))
        if ch in src:
            raw_bad += 1
    dstar = chr(42) + chr(42)
    ok(dstar not in src, "no double-star token")
    if dstar in src:
        raw_bad += 1
    tree = ast.parse(src)
    allowed_mod = {"ast", "sys", "fractions", "itertools", "collections"}
    allowed_from = {
        "fractions": {"Fraction"},
        "itertools": {"combinations", "permutations", "product"},
        "collections": {"Counter", "defaultdict", "deque"},
    }
    banned_names = {
        "float", "complex", "round", "pow", "eval", "exec",
        "compile", "__import__", "from_float", "fromhex",
    }
    top_names = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("fl" + "oat", "com" + "plex"),
               "no inexact numeric literal")
        elif isinstance(node, ast.Import):
            for al in node.names:
                ok(al.name in allowed_mod, "allowed import " + al.name)
        elif isinstance(node, ast.ImportFrom):
            ok(node.module in allowed_from and node.level == 0, "allowed from-import")
            if node.module in allowed_from:
                for al in node.names:
                    ok(al.name in allowed_from[node.module],
                       "allowed symbol " + al.name)
        elif isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)),
               "no forbidden arithmetic operator")
        elif isinstance(node, ast.Name):
            ok(node.id not in banned_names, "no banned name " + node.id)
        elif isinstance(node, ast.Attribute):
            ok(node.attr not in banned_names, "no banned attribute " + node.attr)
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_names.append(stmt.name)
        elif isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name):
                    top_names.append(tgt.id)
    ok(len(top_names) == len(set(top_names)), "no duplicate top-level names")
    say("   AST nodes: " + str(nodes) + ", top-level names: " + str(len(top_names))
        + ", raw violations: " + str(raw_bad))
    mark("[0]")


# =====================================================================
# Part I -- Partial-transpose rank dichotomies, octahedral bounds,
#           exterior-rank obstruction, five-site and eight-site floors
# =====================================================================

def verify_part_I_1():
    section("[I.1] Weighted flags, partial-transpose square exclusions, and R_21")

    # Commuting basis binary weighted flags: all 729 ordered pairs of range-2 flags in R^3
    pts3 = list(product(range(3), repeat=3))
    ok(len(pts3) == 27, "27 range-2 score points in R^3")
    flag_ok = True
    for p, q in product(pts3, repeat=2):
        # Level sets F_i(p) = {k : p_k >= i} for i in {1, 2}
        tr = sum(sum(1 for k in range(3) if p[k] >= i and q[k] >= j)
                 for i in (1, 2) for j in (1, 2))
        dot = sum(p[k] * q[k] for k in range(3))
        if tr != dot:
            flag_ok = False
        np = sum(sum(1 for k in range(3) if p[k] >= i and p[k] >= j)
                 for i in (1, 2) for j in (1, 2))
        nq = sum(sum(1 for k in range(3) if q[k] >= i and q[k] >= j)
                 for i in (1, 2) for j in (1, 2))
        sq = sum((p[k] - q[k]) * (p[k] - q[k]) for k in range(3))
        if np + nq - 2 * tr != sq:
            flag_ok = False
    ok(flag_ok, "729 ordered pairs of range-2 commuting flags realize squared L2")

    # Octahedron realization by six 2-subsets of 4 coords and 4 transversal cuts
    labels6 = [i for i in range(16) if i.bit_count() == 2]
    ok(len(labels6) == 6, "six 2-subsets of four coordinates")
    oct_adj = [(i, j) for i, j in combinations(labels6, 2) if i & j]
    ok(len(oct_adj) == 12, "twelve non-matching edges of octahedron")
    ok(all((i ^ j).bit_count() == (0 if i == j else (2 if i & j else 4))
           for i, j in product(labels6, repeat=2)),
       "2-subset gaps match octahedron squared distances 0,2,4")
    ok(all(sum(1 for k in range(4) if (i ^ j) & (1 << k)) == 2 for i, j in oct_adj),
       "each non-matching edge crosses exactly two transversals")

    # Two-matrix partial-transpose subspace check: p + q >= (3M-4) over (2M-2) times N
    ok(all(Fr(3 * m - 4, 2 * m - 2) >= Fr(1) for m in range(2, 10)),
       "subspace sum coefficient >= 1 for M >= 2")
    ok(Fr(3 * 2 - 4, 2 * 2 - 2) == Fr(1) and Fr(3 * 3 - 4, 2 * 3 - 2) == Fr(5, 4),
       "M=2 gives 1, M=3 gives 5 over 4")

    # Exact dual certificates for square n = 1..7
    scale = ipow(10, 9)
    root2 = 1414213563
    ok((root2 - 1) * (root2 - 1) < 2 * scale * scale < root2 * root2,
       "sqrt(2) upper bracket at 10^9")
    seven = (
        (254, 420652), (232, 543892), (136, 468950), (110, 67254), (108, 535653),
        (78, 422095), (76, 64408), (52, 429593), (32, 133748), (38, 327490),
        (30, 53150), (44, 115966), (26, 379266), (15, 217832), (13, 193652),
        (11, 202319), (9, 343145), (7, 265476), (5, 572683), (3, 362689),
        (2, 446481), (1, 398358), (0, 582674),
    )

    def power_half(d):
        t, rem = idivmod(d, 2)
        if t >= 0:
            return Fr((root2 if rem else scale) << t, scale)
        return Fr(root2 if rem else scale, scale << (-t))

    def coeff_sq(a, b, f, d):
        u, v = (a * a, idiv(b * (b + 1), 2)) if f else (idiv(a * (a + 1), 2), b * b)
        return min(power_half(d) * u, power_half(-d) * v) * Fr(1, a * b)

    expected_sq = (1777777, 2400000, 3282051, 4210526, 5135300, 6037571, 7547431)
    ok(99 * 99 > 2 * 70 * 70, "29 over 70 < sqrt(2) - 1")
    for n in range(1, 8):
        cap_n = 1 << n
        cert = seven if n == 7 else tuple(
            (2 * ((1 << k) - 1) + f, 1000000) for k in range(n + 1) for f in (0, 1))
        data = []
        for key, w in cert:
            a = floordiv(key, 2) + 1
            b = floordiv(cap_n, a)
            assert a * b <= cap_n and a * b * w > 0
            data.append((a, b, key & 1, Fr(w, 1000000)))
        denom = max(sum(w * coeff_sq(a, b, f, d) for a, b, f, w in data)
                    for d in range(-2 * n, 2 * n + 1))
        bound = fdiv(sum(w for _, _, _, w in data), denom)
        ok(fpow(bound, 70) > (1 << (29 * n)), "square cert n=" + str(n) + " > 2^(29n over 70)")
        ok(floordiv(bound.numerator * 1000000, bound.denominator) == expected_sq[n - 1],
           "square lower bound millionths n=" + str(n))

    # Threshold arithmetic for R_21 <= 2^21 refuting E_2
    ok(2 * ipow(10, 12) < ipow(1414214, 2) and ipow(1414213, 2) < 2 * ipow(10, 12),
       "sqrt(2) bracket at 10^6")
    ok(ipow(1732050, 2) < 3 * ipow(10, 12) < ipow(1732051, 2),
       "sqrt(3) bracket at 10^6")
    ok(20 * (2 * 1414214 - 1000000 - 1732050) < 2000000, "R_20 threshold below 2")
    ok(21 * (2 * 1414213 - 1000000 - 1732051) > 2000000, "R_21 threshold exceeds 2")
    ok(17 * 17 > 2 * 12 * 12, "(n-1) over 2 >= (sqrt(2)-1)n for n >= 6")

    # Three-difference square exclusion for n = 8..16 via Fourier-Motzkin elimination
    def threshold_n(n):
        lo, hi = 0, scale
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if (ipow(mid, 70) << (29 * n)) < ipow(scale, 70):
                lo = mid
            else:
                hi = mid
        return lo

    def fm_feasible(i, j, k, table, target):
        pos = [(1, 0, 0)]
        neg = [(-1, -1, -1)]
        lo = (0, 1)
        hi = (1, 1)

        def tighten(v, p):
            nonlocal lo, hi
            if v == 0:
                return p <= 0
            if v > 0 and v * lo[0] < p * lo[1]:
                lo = (p, v)
            if v < 0 and (-v) * hi[0] > -p * hi[1]:
                hi = (-p, -v)
            return lo[0] * hi[1] <= hi[0] * lo[1]

        for c in table:
            p, q, r = c[i], c[j], c[k]
            if max(p, q, r) < target:
                return False
            v, w, s = p - r, q - r, target - r
            if w == 0:
                if not tighten(v, s):
                    return False
            elif w > 0:
                pos.append((w, v, s))
            else:
                neg.append((w, v, s))
        for w, v, s in pos:
            for a, b, c in neg:
                if not tighten(w * b - a * v, w * c - a * s):
                    return False
        return True

    for n in range(8, 17):
        tgt = threshold_n(n)
        cap_n = 1 << n
        pairs = set()
        for k in range(2 * n + 1):
            a = iisqrt(1 << k)
            for x in range(a, min(a + 2, cap_n + 1)):
                b = floordiv(cap_n, x)
                pairs.add((x, b))
                pairs.add((b, x))
        ds = list(range(-2 * n, 2 * n + 1))
        table = []
        for a, b in sorted(pairs):
            for f in (0, 1):
                table.append([ceildiv(coeff_sq(a, b, f, d).numerator * scale,
                                      coeff_sq(a, b, f, d).denominator) for d in ds])
        for k in range(4 * n + 1):
            z = iisqrt(iisqrt(1 << k))
            m = floordiv(cap_n, z)
            if m < 3:
                continue
            lam = Fr(2 * m - 2, 3 * m - 4)
            row = []
            for d in ds:
                val = min(z * power_half(d), power_half(-d) * Fr(1, z)) * lam
                row.append(ceildiv(val.numerator * scale, val.denominator))
            table.append(row)
            table.append(row[::-1])
        cnt = 0
        all_excl = True
        for i, d in enumerate(ds):
            if d >= -n:
                break
            for k, e in enumerate(ds):
                if e <= n:
                    continue
                for j in range(i + 1, k):
                    if fm_feasible(i, j, k, table, tgt):
                        all_excl = False
                    cnt += 1
        ok(all_excl and cnt == 3 * ipow(n, 3), "3-diff square excluded n=" + str(n))
    mark("[I.1]")


def verify_part_I_2():
    section("[I.2] Octahedral crossing bounds, triangle_envelope, C_*, Q_2(4,4,1), (5,12)")

    # Covering obstruction on 46 tests
    def probe(i, j, t, n):
        return tuple(3 * n - t if k == i else (n + t if k == j else abs(n - t))
                     for k in range(4))

    pairs4 = tuple(combinations(range(4), 2))
    tests = sorted({probe(i, j, t, 4) for i, j in pairs4 for t in range(9)})
    ok(len(tests) == 46, "46 octahedral covering test vectors")

    def maximal_rows(budget):
        rows = {}
        for x in product(range(13), repeat=4):
            if sum(x) != budget:
                continue
            mask = sum(1 << t for t, v in enumerate(tests)
                       if all(a >= b for a, b in zip(x, v)))
            if mask:
                rows[mask] = x
        maximal = []
        for a in sorted(rows, key=int.bit_count, reverse=True):
            if not any((a & b) == a for b in maximal):
                maximal.append(a)
        return len(rows), maximal

    full = (1 << len(tests)) - 1
    sz33, max33 = maximal_rows(33)
    ok(sz33 == 560 and len(max33) == 432, "B=34 has 560 distinct, 432 maximal rows")
    pair_masks = sorted({a | b for a in max33 for b in max33})
    ok(len(pair_masks) == 77070, "B=34 has 77070 pair unions")
    hits = [0] * len(tests)
    for i, a in enumerate(pair_masks):
        bit = 1 << i
        for t in iter_bits(a):
            hits[t] |= bit
    all_pairs = (1 << len(pair_masks)) - 1
    no_four = True
    for a in pair_masks:
        needed = full ^ a
        cands = all_pairs
        while cands and needed:
            lsb = needed & -needed
            cands &= hits[lsb.bit_length() - 1]
            needed ^= lsb
        if cands:
            no_four = False
            break
    ok(no_four, "no 4 profiles cover at B=34")

    def coverable(maximal_sets, count):
        through = [(1 << i, [a for a in maximal_sets if (a >> i) & 1])
                   for i in range(len(tests))]
        indexed = [sum(1 << j for j, a in enumerate(maximal_sets) if (a >> i) & 1)
                   for i in range(len(tests))]
        through.sort(key=lambda item: len(item[1]))
        size_bound = maximal_sets[0].bit_count()
        memo = {}

        def search(rest, left):
            if not rest:
                return True
            if size_bound * left < rest.bit_count():
                return False
            key = (rest, left)
            if key in memo:
                return memo[key]
            if left == 1:
                cands = (1 << len(maximal_sets)) - 1
                tmp = rest
                while tmp and cands:
                    lsb = tmp & -tmp
                    cands &= indexed[lsb.bit_length() - 1]
                    tmp ^= lsb
                res = bool(cands)
                memo[key] = res
                return res
            choices = next(ms for flag, ms in through if flag & rest)
            kept = []
            cands = sorted({a & rest for a in choices}, key=int.bit_count, reverse=True)
            for w in cands:
                if not any((w & u) == w for u in kept):
                    kept.append(w)
                    if search(rest ^ w, left - 1):
                        memo[key] = True
                        return True
            memo[key] = False
            return False

        return search(full, count)

    targets = ((34, 4), (32, 5), (30, 6), (29, 7), (28, 9), (27, 10),
               (26, 13), (25, 17))
    exp_max = (352, 254, 206, 172, 142, 106, 62)
    for (target, count), em in zip(targets[1:], exp_max):
        _, masks = maximal_rows(target - 1)
        ok(len(masks) == em and not coverable(masks, count),
           "no cover B=" + str(target) + " H=" + str(count))

    # Small-width rounding DP for n = 1..23
    ok(ipow(1414214, 2) > 2 * ipow(1000000, 2), "sqrt(2) upper")
    ok(ipow(65, 40) < 2 * ipow(64, 40), "alphabet rounding error <= 1 over 80")
    ok(20 * (2 * 2585786 - 4000000) > 8 * 2585786, "(2C-4) over (8C) > 1 over 20")
    ok(17 * 17 > 18 * 16, "17 over 4 > 3 sqrt(2)")

    def exp_hundredths(target, n, c):
        return floordiv((target * n - 8 * c) * 12500000, 2585786) + 1

    unit = 1 << 90
    lw_cache = {}

    def lower_weight(target, n, c):
        key = (target, n, c)
        if key in lw_cache:
            return lw_cache[key]
        d = exp_hundredths(target, n, c)
        lo, hi = 0, unit
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            if (ipow(mid, 100) << d) < (1 << 9000):
                lo = mid
            else:
                hi = mid
        lw_cache[key] = lo
        return lo

    exceptions = []
    rank_cases = []
    for n in range(1, 24):
        logs = []
        for y in range(5):
            lo, hi = 1, 1 << n
            while lo < hi:
                mid = (lo + hi) >> 1
                if ipow(mid * (mid + 1), 2) < (1 << (y * n)):
                    lo = mid + 1
                else:
                    hi = mid
            logs.append((ipow(lo, 100) - 1).bit_length())
        lower = [v - 1 for v in logs] + [200 * n - v for v in logs[-2::-1]]
        lower += [200 * n + v - 1 for v in logs[1:]]
        fewest = 1
        for target, count in targets:
            top = floordiv(target * n - 1, 8)
            for c in range(top + 1):
                d = exp_hundredths(target, n, c)
                cost = [max(0, floordiv(v - d + 99, 100)) for v in lower]
                dp = [0] * (2 * c + 1)
                for _ in range(4):
                    dp = [max(dp[t - w] + j for j, w in enumerate(cost) if w <= t)
                          for t in range(2 * c + 1)]
                if dp[-1] < target:
                    continue
                exceptions.append((target, n, c))
                u = lower_weight(target, n, c)
                if u + (fewest - 1) * lower_weight(target, n, 0) >= unit:
                    continue
                b = -1
                for j in range(top + 1):
                    if lower_weight(target, n, j) + u < unit:
                        b = j
                rank_cases.append((target, n, c, b))
                ok(floordiv(c, 2) < 3 * n, "rank slack floor(c over 2) < 3n")
                if b >= 0:
                    v = lower_weight(target, n, b)
                    ok((v << floordiv(c, 2)) + ((unit - u) << b) < (v << (3 * n)),
                       "rank contradiction " + str((target, n, c, b)))
            fewest = count + 1
    ok(len(exceptions) == 27 and rank_cases == [
        (34, 1, 4, -1), (34, 2, 8, 0), (34, 5, 21, 11),
        (28, 5, 17, 9), (28, 7, 23, 20), (28, 11, 38, 30)],
       "27 small-width exceptions and 6 rank-comparison cases")

    # Five numerical profiles at n=44, cost 180 covering all 6 segments
    cuts = [sum(1 << (2 * i + v) for i, v in enumerate((0, a, b)))
            for a, b in product(range(2), repeat=2)]

    def xcross(x, u, v):
        return ((x >> u) ^ (x >> v)) & 1

    menus = ((132, 64, 64, 100), (64, 132, 64, 100), (64, 64, 132, 100),
             (76, 76, 76, 132), (112, 112, 112, 24))
    menu_ok = True
    for x in menus:
        supplies = {}
        for u, v in combinations(range(6), 2):
            if floordiv(u, 2) == floordiv(v, 2):
                continue
            g, h = [i for i, cut in enumerate(cuts) if xcross(cut, u, v)]
            num = x[g] + x[h] - 120
            if num < 0 or (num & 3):
                menu_ok = False
            supplies[(u, v)] = floordiv(num, 4)

        def cap_fn(y):
            return sum(w * xcross(y, u, v) for (u, v), w in supplies.items())

        if sum(supplies.values()) != 180 or tuple(cap_fn(c) for c in cuts) != x:
            menu_ok = False
        for y in range(64):
            active = [i for i in range(3) if xcross(y, 2 * i, 2 * i + 1)]
            if len(active) == 1 and cap_fn(y) < 44:
                menu_ok = False
            elif len(active) == 2:
                rest = next(i for i in range(3) if i not in active)
                if 2 * cap_fn(y) != sum(cap_fn(y ^ (1 << (2 * rest + b))) for b in range(2)):
                    menu_ok = False
    for i, j in pairs4:
        ivs = []
        for x in menus:
            z = min(x[k] for k in range(4) if k != i and k != j)
            ivs.append((max(0, 132 - x[i], 44 - z), min(88, x[j] - 44, 44 + z)))
        pos = 0
        for a, b in sorted(ivs):
            if a <= pos:
                pos = max(pos, b)
        if pos != 88:
            menu_ok = False
    ok(menu_ok and 180 * 180 < 18 * 44 * 44, "5 profiles at n=44 cover all 6 segments")

    # triangle_envelope for <8 crossing vectors below 15n over 4
    def tri_support(p):
        x, y, z = sorted(p, reverse=True)
        return max(x + y + z, 2 * x, 2 * (x + y - z))

    def triangle_envelope(tri_miss, scale=4):
        edges = tuple(combinations(range(4), 2))
        boxes = tuple(tuple(i for i in range(len(tri_miss)) if tri_miss[i] not in e)
                      for e in edges)
        best = 0
        opts = [tuple(product(b, b)) if b else ((None, None),) for b in boxes]
        for w in product(*opts):
            var = [(e, i, j) for e, (i, j) in zip(edges, w) if i != j]
            r = [[0] * 4 for _ in tri_miss]
            for e, (i, j) in zip(edges, w):
                if i == j and i is not None:
                    for u in e:
                        r[i][u] += scale
            minval = 100000
            qopts = [range(scale + 1) if sum(1 for t in tri_miss if t not in e) == 2 else (0,)
                     for e, i, j in var]
            for qs in product(*qopts):
                p = [row[:] for row in r]
                for (e, i, j), q in zip(var, qs):
                    u, v = e
                    p[i][u] += scale
                    p[i][v] += q
                    p[j][v] += scale
                    p[j][u] += q
                a = sum(tri_support([val for u, val in enumerate(p[i]) if u != tri_miss[i]])
                        for i in range(len(tri_miss)))
                if a < minval:
                    minval = a
            if minval > best:
                best = minval
        return best

    t_pats = ((0, 0), (0, 1), (0, 0, 0), (0, 0, 1), (0, 1, 2))
    t_vals = tuple(triangle_envelope(t) for t in t_pats)
    ok(t_vals == (38, 44, 48, 64, 61), "triangle_envelope values (38,44,48,64,61)")
    ok(4 * Fr(3, 2) + Fr(7, 4) + Fr(44, 16) * Fr(3, 2) < 12, "two-triangle sum < 12")
    ok(2 * Fr(7, 4) + Fr(9, 4) < 6, "one-triangle sum < 6")
    ok(Fr(64, 16) * Fr(3, 2) == 6, "three-triangle bound <= 6")

    # Sharp selector C_*, Q_2(4,4,1) vs R, and integral (5,12) test
    sc12 = ipow(10, 12)
    l2, u2 = root_lo(2, sc12), root_hi(2, sc12)
    l3, u3 = root_lo(3, sc12), root_hi(3, sc12)
    a_lo, _ = atan_interval(Fr(u2.denominator, u2.numerator))
    _, b_hi = atan_interval(Fr(l2.denominator, l2.numerator))
    k_lo, k_hi = atan_interval(Fr(1, 2))
    u_lo, u_hi = atan_interval(Fr(1, 3))
    ok(12 * a_lo > 4 * (k_hi + u_hi) * Fr(235095, 100000), "C_* > 235095 over 100000")
    ok(12 * b_hi < 4 * (k_lo + u_lo) * Fr(235096, 100000), "C_* < 235096 over 100000")
    ok(Fr(235096, 100000) < 4 - u2, "C_* < 4 - sqrt(2)")
    ok(4 > 2 * u3 and 8 < 3 + 4 * l3 < 3 + 4 * u3 < 10 and 12 > 5 * u3,
       "unequal demand (4,2,1) and (12,3,2) comparisons")
    ok(16 + 9 == 25 and 144 + 25 == 169 and 2 + u3 < 3 * l2, "Pythagorean & plateau")

    alpha_lo = (l3 - 1) * Fr(u2.denominator, u2.numerator)
    alpha_hi = (u3 - 1) * Fr(l2.denominator, l2.numerator)
    ok(Fr(1, 2) < alpha_lo < alpha_hi < Fr(3, 5), "alpha in (1 over 2, 3 over 5)")
    ok(alpha_lo + l2 * Fr(1, 2) > Fr(9, 8), "projection lower margin")
    ok((u3 - 1) * (u3 - 1) + Fr(1, 4) + Fr(1, 128) < 1 and u3 - 1 < Fr(3, 4), "norm checks")
    ok(4 * (l3 - 1) > u2 * u3, "4(sqrt(3)-1) > sqrt(6)")
    m_lo = 8 * l2 + l3 - 1
    m_hi = 8 * u2 + u3 - 1
    r_sep = Fr(1204575935, 100000000)
    delta = Fr(1, 1000)
    ok(m_hi < r_sep < 13, "M < R < 13")
    ok(m_lo + delta * delta * Fr(1, 5) > r_sep * (1 + 9 * delta * delta * delta),
       "Q_2(4,4,1) > R under E_3")

    # (5,12) integral test and 2D C>1 test
    ok(25 + 144 == 169 and 2 * 12 + 3 * 5 == 39 and 2 * 20 > 39 and 12 + 4 * 5 == 32,
       "(5,12) integral test constants")
    diag_g, off_g = 144 + 25, 144 - 25
    ok(2 * (diag_g - off_g) == 100 and 2 * (diag_g + off_g) == 576
       and diag_g + 2 * off_g > 0 and diag_g > off_g, "(5,12) Gram identities")
    ok(all(4 * Fr(i, 3) - 4 * fpow(Fr(i, 3), 2) - (1 - fpow(Fr(i, 3), 2))
           == (1 - Fr(i, 3)) * (3 * Fr(i, 3) - 1) for i in range(5)), "h + s^2 over (12h) identity")
    ok(all((1 + Fr(i, 12)) * (1 + 2 * Fr(i, 12)) <= 1 + 4 * Fr(i, 12) for i in range(5)),
       "2D C>1 rectangle bound")

    # q_24 quartic derivative identities
    def q24(a, b, c):
        x, y, z = a * a, b * b, c * c
        return 16 + 8 * (x + y + z) - ipow(x - y, 2) - ipow(y - z, 2) - ipow(z - x, 2)

    q_ok = True
    for a, b, c in product(range(5), repeat=3):
        d1 = q24(a - 1, b, c + 1) - q24(a + 1, b, c - 1)
        d2 = q24(a - 2, b, c + 2) - q24(a + 2, b, c - 2)
        w, v = a + c, c - a
        if 8 * d1 - d2 != 12 * v * (16 + 4 * b * b - 7 * w * w - v * v):
            q_ok = False
    for x, y in product(range(5), repeat=2):
        z = 4 - y
        q = 16 + 8 * (x + y + z) - ipow(x - y, 2) - ipow(y - z, 2) - ipow(z - x, 2)
        if q - 48 != 6 * y * z - 2 * ipow(4 - x, 2):
            q_ok = False
        if z * ipow(z - x, 2) + y * ipow(y - x, 2) - 4 * y * z * x != 4 * (ipow(4 - x, 2) - 3 * y * z):
            q_ok = False
        if z * (z - x) + y * (y - x) != 4 * (4 - x) - 2 * y * z:
            q_ok = False
    ok(q_ok and all(ipow(4 - c, 2) - 3 * (4 - c * c) == 4 * ipow(c - 1, 2) for c in range(5)),
       "q_24 quartic derivative and boundary identities")
    mark("[I.2]")


def verify_part_I_3():
    section("[I.3] Exterior-rank 36-to-19 impossibility and 7-site 27-to-40 bounds")

    # Small Vandermonde exterior isomorphism checks H_{a,b} over F_2
    vdm_ok = True
    for aa in range(1, 10):
        for bb in range(1, 5):
            n = aa + bb - 1
            sets = list(combinations(range(n), bb))
            out_idx = {item: idx for idx, item in enumerate(sets)}
            cols = []
            for i in range(aa):
                for item in combinations(range(n), bb - 1):
                    col = 0
                    for j in range(bb):
                        if i + j not in item:
                            dest = tuple(sorted(item + (i + j,)))
                            col ^= 1 << (j * len(sets) + out_idx[dest])
                    cols.append(col)
            if gf2_rank(cols) != len(cols) or len(cols) != bb * len(sets):
                vdm_ok = False
    ok(vdm_ok, "Vandermonde exterior map H_{a,b} full rank (a<=9, b<=4)")

    def beta_ie(n, k, q):
        return sum((-1 if (h & 1) else 1) * icomb(q, h)
                   * fpow(Fr(icomb(n - h, k), icomb(n, k)), 2)
                   for h in range(q + 1))

    bie_ok = True
    for nn in range(3, 9):
        for kk in range(1, nn):
            sets_k = [set(s) for s in combinations(range(nn), kk)]
            for qq in range(1, min(4, nn) + 1):
                req = set(range(qq))
                ev = sum(1 for s in sets_k for u in sets_k if req <= (s | u))
                if beta_ie(nn, kk, qq) != Fr(ev, ipow(len(sets_k), 2)):
                    bie_ok = False
    ok(bie_ok, "inclusion-exclusion beta matches subset enumeration (n<=8)")

    # Main 36-to-19 impossibility
    m, q = 19, 2
    n, k = m * m + m - 1, m - 1
    ok(n == 379 and k == 18 and m * icomb(n, k) == icomb(n, k + 1), "379,18 binomial identity")
    lost = beta_ie(n, k, q)
    retained = 1 - lost
    ok(lost == Fr(530959, 63345681) and retained == Fr(62814722, 63345681),
       "exact beta = 530959 over 63345681")
    ok(ipow(19, 8) == 16983563041, "19^8 = 16983563041")
    ok(ipow(19, 8) - (1 << 34) * fpow(retained, 2) > 90000000,
       "19^8 > 2^34 (1-beta)^2 by > 90 million")
    ok((1 << 34) * retained > ipow(19, 8), "single-shore bound 2^34 (1-beta) > 19^8")
    ok(ipow(18, 8) <= (1 << 34) * fpow(1 - beta_ie(341, 17, 2), 2), "alphabet 18 survives")
    ok(ipow(19, 8) < (1 << 34) < ipow(20, 8), "19^8 < 2^34 < 20^8")
    ok(ipow(19, 1000) > (1 << 4243) and 4243 * 4243 > 18 * 1000 * 1000, "strict-gain design")

    # Powered strict-cut endpoints r=2,3 and optimality inequalities
    for r, top in ((2, 362), (3, 6888)):
        qr = 1 << r
        ok(ipow(top, 8) < ipow(qr, 34) < ipow(top + 1, 8), "top endpoint r=" + str(r))
        ok(ipow(top, 8) * (1 << 23) <= ipow(qr, 34) * ((1 << 23) - 1), "slack >= 2^-23 r=" + str(r))
    ok((Fr(1, 2) + Fr(1, 12)) * (1 + Fr(1, 12)) < Fr(2, 3), "optimality est 1")
    ok((Fr(2, 3) - Fr(1, 12)) * 3 >= 1 + Fr(1, 12), "optimality est 2")
    ok(fpow(1 - fpow(Fr(4, 5), 2), 2) >= Fr(1, 256), "single-summand fraction >= 1 over 256")
    ok((1 << 20) * (ipow(4, 34) - ipow(362, 8)) > ipow(4, 34), "q=4 slack > 2^-20")
    ok(2 * fdiv(ipow(8, 4), ipow(4, 17)) + Fr(512, ipow(4, 30)) < Fr(1, 1 << 20), "q=4 2d < 2^-20")
    ok(Fr(2, ipow(8, 9)) + Fr(512, ipow(8, 13)) < 1, "q=8 2d < 1")

    # Seven-site 27-to-40 cut slacks and 12 routing certificates
    slacks = []
    for x in range(16):
        for y in range(8):
            if (x, y) in ((0, 0), (15, 7)):
                continue
            i, j = x.bit_count(), y.bit_count()
            slacks.append(3 * (i - j) * (i - j - 1) + (4 - i if (y & 1) else i))
    ok(min(slacks) == 1 and slacks.count(1) == 24 and 90 * 90 > 5 * 40 * 40,
       "7-site 27-to-40 cut slacks min=1 (24 shores), 90 > 40 sqrt(5)")
    # Verify z(z-1) >= C(|z|,2) + C(|1-z|,2)
    ok(all(z * (z - 1) >= icomb(abs(z), 2) + icomb(abs(1 - z), 2) for z in range(-4, 5)),
       "7-site routing imbalance bound")
    routes_cert = (
        (1, 1, ""), (1, 2, "XA"), (1, 3, "XA X! YA"),
        (2, 1, "AX"), (2, 2, "AX XB"), (2, 3, "AY XB XAZ YB"),
        (3, 1, "AX A! BX"), (3, 2, "AX AY BY XC"),
        (3, 3, "AY AZ XB XC BZ YC"),
        (4, 1, "AX A! A! BX B! CXD"),
        (4, 2, "AX AY A! BY BXC CYD XD"),
        (4, 3, "AY AZ AXB BZ BYC XC XD CZD YD"),
    )
    rt_ok = True
    for x, y, spec in routes_cert:
        left_set = set("ABCD"[:x])
        right_set = set("XYZ"[:y])
        verts = left_set | right_set
        used_edges = set()
        out_cnt = {v: 0 for v in verts}
        in_cnt = {v: 0 for v in verts}
        disc_cnt = {v: 0 for v in verts}
        digraph = {v: set() for v in verts}
        for tok in spec.split():
            if tok.endswith("!"):
                v = tok[0]
                if v not in verts:
                    rt_ok = False
                disc_cnt[v] += 1
            else:
                for a, b in zip(tok, tok[1:]):
                    if a not in verts or b not in verts or (a in left_set) == (b in left_set):
                        rt_ok = False
                    e = (a, b) if a in left_set else (b, a)
                    if e in used_edges:
                        rt_ok = False
                    used_edges.add(e)
                s, t = tok[0], tok[-1]
                out_cnt[s] += 1
                in_cnt[t] += 1
                digraph[s].add(t)
        # Check vertex capacities, no discard on receiver, and total discards <= C(|x-y|,2)
        for v in verts:
            if disc_cnt[v] and in_cnt[v]:
                rt_ok = False
        if sum(disc_cnt.values()) > icomb(abs(x - y), 2):
            rt_ok = False
        # Check acyclicity and matching maximal out-degree profiles
        indeg = {v: 0 for v in verts}
        for v in verts:
            for w in digraph[v]:
                indeg[w] += 1
        dq = deque(v for v in verts if indeg[v] == 0)
        seen_v = 0
        while dq:
            u = dq.popleft()
            seen_v += 1
            for w in digraph[u]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    dq.append(w)
        if seen_v != len(verts):
            rt_ok = False
        l_out = sorted((out_cnt[v] + disc_cnt[v] for v in left_set), reverse=True)
        r_out = sorted((out_cnt[v] + disc_cnt[v] for v in right_set), reverse=True)
        if l_out != list(range(x - 1, -1, -1)) or r_out != list(range(y - 1, -1, -1)):
            rt_ok = False
    ok(rt_ok, "all 12 seven-site routing certificates acyclic and edge-disjoint")
    mark("[I.3]")


def verify_part_I_4():
    section("[I.4] Five-site tip-nullity (141, 2275) and eight-site (17,18) & (26,36)")

    # Small subspace orbit and pole checks
    sub4 = set()
    for x, y, z, w in product(range(16), repeat=4):
        sub4.add(tuple(sorted({
            0, x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z,
            w, x ^ w, y ^ w, x ^ y ^ w, z ^ w, x ^ z ^ w,
            y ^ z ^ w, x ^ y ^ z ^ w,
        })))
    ok(len(sub4) == 67, "67 subspaces of F_2^4")

    def img2(lft, rgt):
        return (rgt[0] if (lft & 1) else 0) ^ (rgt[1] if (lft & 2) else 0)

    orb_ok = True
    orb_tested = 0
    orb_exact = 0
    small_sub = [sp for sp in sub4 if len(sp) <= 4]
    for sp in sub4:
        h = 4 - gf2_rank(sp)
        if h > 2:
            continue
        for gens in small_sub:
            pieces = []
            for b in gens:
                pieces.append(b & 3)
                pieces.append(b >> 2)
            supp = gf2_rank(pieces)
            orb = []
            for b, hm in product(gens, sp):
                lo, hi = hm & 3, hm >> 2
                mb = (b & 3, b >> 2)
                orb.append(img2(lo, mb) | (img2(hi, mb) << 2))
            rk = gf2_rank(orb)
            bd = supp * (2 - h)
            if rk < bd:
                orb_ok = False
            orb_tested += 1
            if supp and rk == bd:
                orb_exact += 1
    ok(orb_ok and orb_exact > 0, "F_2^4 orbit rank bound (" + str(orb_tested) + " tests)")

    # Intermediate caps (49 at n=512, 350 at n=8192) and simultaneous caps (96, 1368)
    for n, cap, expected in ((512, 48, (26, 3, 79, 256, 9248, 74, 1)),
                             (8192, 349, (182, 11, 2003, 4706, 568034, 438, 1))):
        cc = floordiv(cap * (cap - 1), 2)
        jj = floordiv((cap - 1) * (cap - 1), 4)
        supp = floordiv(cap + 1, 2) + floordiv(cc, n)
        mrk = floordiv(cc + jj, n)
        mu = max(cap, 1 + supp * mrk)
        hh = 2 + 2 * mu + 2 * cap
        no_resp = all(ipow(floordiv(d * (d - 1), 2 * n), 2) < d for d in range(1, cap + 1))
        gaps = []
        for z in range(1, cap + 1):
            t = 1 + iisqrt(floordiv(n * n * z - 1, cap + z))
            gaps.append(((n - cap) * t - n * (cap + z), t, z))
        gap, t, z = min(gaps)
        ok(no_resp and gap > 0 and gap * gap > n * n * hh
           and (supp, mrk, mu, hh, gap, t, z) == expected,
           "intermediate cap n=" + str(n))

    for n, cap, exp_tail in ((512, 95, [196, 100, 81]),
                             (8192, 1367, [29929, 6400, 3025, 2401, 2209, 1089])):
        for d in range(2, cap + 1):
            cc = floordiv(d * (d - 1), 2)
            jj = floordiv((d - 1) * (d - 1), 4)
            p = floordiv(d + 1, 2) + floordiv(cc, n)
            u = 1 + p * floordiv(cc + jj, n)
            ups = []
            while u >= d:
                delta = iisqrt(n * n * (2 + 2 * u + 2 * d))
                s = 1
                while s < n:
                    t = s + 1
                    if t * floordiv(t * delta + n * d, n - d) >= n:
                        break
                    s = t
                b = floordiv(d, s)
                oo = min(cc, b * (b - 1))
                p = floordiv(oo + floordiv(d * (delta + d + oo), n - d), n)
                assert p * p < u
                u = p * p
                ups.append(u)
            assert u < d
        ok(ups == exp_tail, "simultaneous cap d>=" + str(cap + 1) + " n=" + str(n))

    # Linear tip-nullity theorem: d >= 141 (n=512), d >= 2275 (n=8192), q_0 in (1 over 4, 7 over 25)
    for n, cap, exp_cnt, exp_tail in (
        (512, 140, 185, [2493, 1600, 1225, 1024, 961, 900, 400, 169, 100]),
        (8192, 2274, 5574, [12769, 4624, 2116]),
    ):
        total_up = 0
        for d in range(2, cap + 1):
            cc = floordiv(d * (d - 1), 2)
            jj = floordiv((d - 1) * (d - 1), 4)
            u = 1 + (floordiv(d + 1, 2) + floordiv(cc, n)) * floordiv(cc + jj, n)
            ups = [u]
            while u >= d:
                delta = iisqrt(n * n * (2 + 2 * u + 2 * d))
                a1 = floordiv(delta + n * d, n - d)
                assert a1 < n
                s = 1
                while s < n:
                    al = floordiv(s * delta + n * d, n - d)
                    if (s + 1) * al < s * n:
                        s += 1
                    else:
                        break
                b = floordiv(d, s)
                oo = min(jj, b * (b - 1))
                p = floordiv(n * oo + d * (delta + d), n * (n - d))
                assert p * p < u
                u = p * p
                ups.append(u)
                total_up += 1
            assert u < d
        ok(total_up == exp_cnt and ups[-len(exp_tail):] == exp_tail,
           "linear tip-nullity d>=" + str(cap + 1) + " n=" + str(n) + " updates=" + str(exp_cnt))

    # Asymptotic root q_0 of (1-3q)(1-(1+sqrt(2))q) = (sqrt(2) over 2) q^2 in (1 over 4, 7 over 25)
    sc = 1000000000
    s2l, s2h = root_lo(2, sc), root_hi(2, sc)
    q1 = Fr(1, 4)
    q2 = Fr(7, 25)
    ok((1 - 3 * q1) * (1 - (1 + s2h) * q1) > Fr(1, 2) * s2h * q1 * q1, "q_0 > 1 over 4")
    ok((1 - 3 * q2) * (1 - (1 + s2l) * q2) < Fr(1, 2) * s2l * q2 * q2, "q_0 < 7 over 25")
    # Initial v^2 <= 3(1+q)q^3 over 8 implies sqrt(2)v + 2q < 1 at q = 7 over 25
    v2_hi = Fr(3, 8) * (1 + q2) * fpow(q2, 3)
    ok(2 * v2_hi < fpow(1 - 2 * q2, 2), "alpha_1 < n asymptotically at q=7 over 25")
    # s = 2 exclusion on (0, 1 over 4]
    ok((1 - Fr(5, 2) * q1) * (1 - (1 + s2h) * q1) > Fr(3, 4) * s2h * q1 * q1,
       "s=2 strict gap at q=1 over 4")

    # Eight-site (17,18) cancellation-resilient bounds
    even = (0, 3, 5, 6)
    odd = (1, 2, 4, 7)
    demands = tuple(combinations(even, 2)) + tuple(combinations(odd, 2))
    supplies = tuple(product(even, odd))
    cc_ok = True
    cc_cnt = 0
    for mates in permutations(odd):
        matching = set(zip(even, mates))
        labels = {x: x for x in even}
        labels.update({y: x ^ 7 for x, y in matching})
        shores = [{v for v, x in labels.items() if x & bit} for bit in (1, 2, 4)]
        for first in shores:
            cross = {(x, y) for x, y in supplies if (x in first) != (y in first)}
            if len(cross) != 8 or not (matching <= cross):
                cc_ok = False
            for other in shores:
                if first != other:
                    for part in (first & other, first - other):
                        if len(part) != 2 or len(part & set(even)) != 1:
                            cc_ok = False
        for x, y in demands:
            if sum(1 for part in shores if (x in part) != (y in part)) != 2:
                cc_ok = False
        cc_cnt += 1
    ok(cc_ok and cc_cnt == 24, "24 cube matchings and 3-cut geometry")

    counts4 = tuple(x.bit_count() for x in range(16))
    hist4 = [0] * 5
    blk_ok = True
    for a, b, c, d in product(range(16), repeat=4):
        r = gf2_rank((a, b, c, d))
        hist4[r] += 1
        t = max(1, counts4[a] + counts4[b])
        u = max(1, counts4[c] + counts4[d])
        m = counts4[a & 3] + counts4[b & 3]
        n_v = counts4[c & 12] + counts4[d & 12]
        if r * t * u < m * u + n_v * t:
            blk_ok = False
    ok(blk_ok and hist4 == [1, 225, 7350, 37800, 20160],
       "all 65536 binary 4x4 block-rank bounds")

    def ent_den(cnts):
        r = 1
        for amt in cnts.values():
            r *= self_product(amt)
        return r

    samples3 = tuple(product(range(2), repeat=3))
    ent_ok = True
    for lbl in range(256):
        cells = [[], []]
        for j, wd in enumerate(samples3):
            cells[(lbl >> j) & 1].append(wd)
        fac = max(1, len(cells[0])) * max(1, len(cells[1]))
        sz = 8 * fac
        ec = Counter()
        vec = Counter()
        aec = Counter()
        bec = Counter()
        abc = Counter()
        for bit, cell in enumerate(cells):
            for v, p, q in cell:
                ec[bit] += fac
                vec[(bit, v)] += fac
                aec[(bit, v, p)] += fac
                bec[(bit, v, q)] += fac
                step = idiv(fac, len(cell))
                for w, _, t in cell:
                    abc[(v, p, w, t)] += step
        lft = self_product(sz)
        rgt = ent_den(abc) * ent_den(ec)
        jnt = ent_den(vec) * ent_den(aec) * ent_den(bec)
        if ipow(lft, 3) * jnt < (ipow(rgt, 3) << (7 * sz)):
            ent_ok = False
    ok(ent_ok, "256 conditional-draw entropy inequalities")

    two61 = 1 << 61
    h0 = 3721 << 35
    b0 = 2 * h0
    ok(64 * 64 * b0 == (61 * 61 << 48), "b_0 = (61 over 64)^2 2^48")
    num = ipow(8 * (two61 - h0 + 1), 4)
    den = iprod(q * h0 + 4 for q in (1, 3, 5, 7))
    ok(ipow(num, 4) > (ipow(den, 4) << 247) and 247 * 3721 > (7 << 17),
       "binomial collision > 2^(7 * 2^48)")
    ok(2 * b0 + (2 << 72) < (b0 << 26), "group count < 2^26")
    ok(two61 + (1 << 56) == (33 << 56) and ipow(33, 3) < ipow(191, 2), "residual group bound")
    ok(61 * 64 + 191 == (1 << 12) - 1 and 108 + 84 == 26 + 166 == 192, "matching rank > 7*2^48")
    ok(sum(icomb(72, d) for d in range(16)) < (7 << 48), "degree <= 15 excluded")
    q18 = sum(icomb(18, d) for d in range(5))
    ok(q18 == 4048 and ipow(q18, 4) < (7 << 48), "per-packet degree <= 4 excluded")

    x_ill = 34078
    ok((x_ill + 1) * ipow(2 * x_ill + 3, 2) < (9 << 44) < (x_ill + 2) * ipow(2 * x_ill + 5, 2),
       "I > 34078 (17,18)")
    y_hist = 82191235
    ok((y_hist + 1) * (2 * y_hist + 3) < (3 << 52) < (y_hist + 2) * (2 * y_hist + 5),
       "T > 82191235 (17,18)")
    d120 = 1 << 120
    m180 = 1 << 180
    g59 = 1 << 59
    ok(m180 * m180 == ipow(d120, 3) and d120 * d120 * (d120 - 1) < ipow(m180 - g59, 2),
       "saturated cut bound p=24")
    ok((1 << 156) + (12 * g59 << 102) < m180 - g59 and (g59 << 24) == (2 << 82),
       "p=24 illegal pin pairs > 2^82")
    ok(7 * 204 - 9 * 144 == 3 * 44 and 5 * 204 - 6 * 144 == 3 * 52, "3D=44, 2D'=52")
    ok(7 * 26 - 9 * 18 - 8 == 12 and 5 * 26 - 6 * 18 - 5 == 17, "(26,36) exponents")

    # Eight-site (26,36) all-singular left-map theorem
    r7 = range(1, 8)
    lvls = (0, 8, 16, 24)

    def c47(d):
        return max(0, 3 * d - 6) if d >= 4 else 3 * d

    fours = [1]
    threes = [1]
    for _ in range(6):
        fours.append(fours[-1] * 4)
        threes.append(threes[-1] * 3)
    cyc_ok = True
    for p, q, r, s in product(r7, repeat=4):
        if p + r > 8 or q + s > 8:
            continue
        for t, u, w in product(range(4), repeat=3):
            if 24 * p * q + 8 * (8 - r) * (8 - s) + 8 * (r * u + s * w) < 512 + max(352 * t - 176, 6):
                continue
            e = 2 * t - u - w
            mv = p * q * (8 - r) * (8 - s)
            if not (mv * threes[max(e, 0)] * fours[max(-e, 0)]
                    > 256 * fours[max(e, 0)] * threes[max(-e, 0)]):
                cyc_ok = False
    ok(cyc_ok, "4- and 6-cycles excluded")

    def two_centers(a, b):
        opts = set()
        for p, q, r, s in product(r7, repeat=4):
            if p + q > 8 or 24 * p * r < (64 - a) * q or 24 * q * s < (64 - b) * p:
                continue
            u1 = r * (64 - 8 * floordiv(floordiv(24 * q * s - (64 - b) * p, 44) + 4, 8))
            u2 = s * (64 - 8 * floordiv(floordiv(24 * p * r - (64 - a) * q, 44) + 4, 8))
            opts.add((r, s, u1, u2))

        def need(r, z, x, y, t):
            return ceildiv(x + y - 8 * r * z + max(6, 44 * (t - 4)), 3 * (8 - r) * (8 - z))

        return min(need(r, z, x, y, a) + need(s, w, u, v, b)
                   for (r, s, x, u), (z, w, y, v) in cwr(sorted(opts), 2))

    tbl47 = tuple(tuple(two_centers(a, b) for b in lvls) for a in lvls)
    ok(tbl47 == ((10, 11, 12, 16), (11, 14, 14, 18), (12, 14, 14, 18), (16, 18, 18, 22)),
       "two-center minima all > 8")

    def bpair(p, q, a, b, t):
        return min(p * q, max(p, q) * floordiv(a + b, t), floordiv(a * q + b * p, t))

    def survives47(rows, levels):
        data = []
        for i in range(3):
            x, y = rows[i]
            j = (i + 1) % 3
            k = (i + 2) % 3
            p, q = 8 - x, 8 - y
            low = 512 - 8 * p * q - x * levels[j] - y * levels[k]
            f = ceildiv(low + max(44 * (levels[i] - 4), 6), 3)
            if f > 7 * p * q:
                return False
            a = c47(8 * x * rows[j][1])
            b = c47(8 * y * rows[k][0])
            data.append((p, q, f, a, b))
        widths = [1, 1, 1]
        for _ in range(7):
            d = (8 - widths[0]) * (8 - widths[1]) * (8 - widths[2])
            c = c47(d)
            vc = floordiv(d, 15)
            upd = []
            for p, q, f, a, b in data:
                va = floordiv(a + 6, 44)
                vb = floordiv(b + 6, 44)
                found = 0
                pq = p * q
                p64a = 64 * p + va
                p64b = 64 * q + vb
                ma = a if a < p64a else p64a
                mb = b if b < p64b else p64b
                bp_ab = bpair(p, q, a, b, 64 - vc)
                for z in r7:
                    mc = 64 * z + vc
                    if c < mc:
                        mc = c
                    score = ma * z * q + mb * p * z + mc * pq
                    if 128 * f > score:
                        continue
                    if bp_ab * z < f:
                        continue
                    if bpair(p, z, a, c, 64 - vb) * q < f:
                        continue
                    if bpair(q, z, b, c, 64 - va) * p < f:
                        continue
                    found = z
                    break
                if not found:
                    return False
                upd.append(found)
            if upd == widths:
                break
            widths = upd
        return True

    opts47 = [(x, y) for x, y in product(r7, repeat=2)
              if 512 - 8 * (8 - x) * (8 - y) - 24 * (x + y) + 6 <= 21 * (8 - x) * (8 - y)]
    cnt47 = 0
    one_ok = True
    for r0, r1, r2 in product(opts47, repeat=3):
        if not (r0[0] + r0[1] <= r1[0] + r1[1] <= r2[0] + r2[1]):
            continue
        rows = (r0, r1, r2)
        for levels in product(lvls, repeat=3):
            cnt47 += 1
            if survives47(rows, levels):
                one_ok = False
    ok(one_ok and len(opts47) == 28 and cnt47 == 353920,
       "7-active excluded (28 options, 353920 cases)")

    fees = (0, -99, -66, -23, 0, 23, 66, 99)
    all_ok = True
    all_cnt = 0
    for a, b, g in cwr(r7, 3):
        r, s, t = 8 - a, 8 - b, 8 - g
        vol = a * b * g
        for d in range(4, vol + 1):
            bgt = 3 * d - 6
            up_v = min(3 * bgt, 2 * bgt + r * s * t,
                       bgt + 8 * (r * s + r * t + s * t) - r * s * t,
                       64 * (r + s + t) + 21 * floordiv(d, 15))
            exc = up_v * vol - d * (64 * a + 64 * b)
            if d >= 34 and not (exc < (fees[a] + fees[b] + fees[g]) * vol):
                all_ok = False
            if b * g <= 18:
                pr = 14 * sum((1 if x >= 6 else 0) - (1 if x <= 2 else 0) for x in (a, b, g))
                if not (exc <= (pr + (5 if d < 41 else -16)) * vol):
                    all_ok = False
            all_cnt += 1
    ok(all_ok and all_cnt == 5631, "all-active weighted bounds (5631 cases)")
    mark("[I.4]")


# =====================================================================
# Part II -- Unrestricted M_3(F_3), 236-site [0,I] realization,
#            subcubic parity exclusions, and reflection budgets
# =====================================================================

def verify_part_II_1():
    section("[II.1] Unrestricted H_2 <= (166 over 13)f, 488- & 518-label compression, slope 150")

    def dot3(u, v):
        return sum(a * b for a, b in zip(u, v)) % 3

    def sub3(x, y):
        return tuple((a - b) % 3 for a, b in zip(x, y))

    def proj3(v, w):
        c = dot3(v, w)
        assert c != 0
        return tuple((c * a * b) % 3 for a in v for b in w)

    v13 = [v for v in product(range(3), repeat=3) if next(filter(bool, v), 0) == 1]
    pts = [(a, b, c) for a, b, c in v13 if (a * a + b * b + c * (c - b)) % 3]
    lns = [(a, b, c) for a, b, c in v13 if (a * a + b * (b + c) + c * c) % 3]
    facets = [{i for i, p in enumerate(pts) if dot3(p, y) == 0} for y in lns]
    eye3 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    pmat = [proj3((a, b, c), (a, b, (c - b) % 3)) for a, b, c in pts]
    qmat = [sub3(eye3, proj3((a, (b + c) % 3, c), (a, b, c))) for a, b, c in lns]
    ok(len(v13) == 13 and len(pmat) == 12 and len(qmat) == 12, "PG(2,3) 12 points and lines")
    ok(all(f3_rank_3x3(x) == 1 and f3_rank_3x3(sub3(eye3, x)) == 2 for x in pmat),
       "point projectors rank 1 and 2")
    ok(all(f3_rank_3x3(x) == 2 and f3_rank_3x3(sub3(eye3, x)) == 1 for x in qmat),
       "line projectors rank 2 and 1")

    line_map = {tuple(sorted(pair)): j for j, F in enumerate(facets) for pair in combinations(F, 2)}
    rows153 = []
    for row in combinations(range(12), 3):
        lbls = tuple((i, line_map.get(tuple(k for k in row if k != i), -1)) for i in row)
        if all(j >= 0 and i not in facets[j] for i, j in lbls):
            rows153.append(lbls)
    ok(len(rows153) == 153, "153 projective-triangle frames")

    def solve_elim(rows, words_by_row, root):
        tests_set = set()
        memberships = {}
        rel = []
        starts = []
        count = 0
        for f_idx, row in enumerate(rows):
            words = words_by_row[f_idx]
            starts.append(count)
            mask = ((1 << len(words)) - 1) << count
            if f_idx == 0:
                u0 = mask
            rel.append(u0 ^ mask)
            for t, (i, j) in enumerate(row):
                for b in (0, 1):
                    p = (i, b)
                    ln = (~j, b)
                    tests_set.add((p, ln))
                    memberships.setdefault(p, [])
                    memberships.setdefault(ln, [])
                    for k, w in enumerate(words):
                        memberships[p if w[t] >= 1 - b else ln].append(1 << (count + k))
            count += len(words)
        piv = gf2_basis(rel)
        for p in memberships:
            if p[0] >= 0:
                for ln in memberships:
                    if ln[0] < 0 and p[1] == ln[1] and f3_rank_3x3(sub3(pmat[p[0]], qmat[~ln[0]])) == 3:
                        tests_set.add((p, ln))
        tests_lst = sorted(tests_set)
        members = sorted(memberships)
        actions = []
        for p, ln in tests_lst:
            i, _ = p
            j = ~ln[0]
            for c in members:
                if c[0] == i or c[0] == ~j:
                    good = True
                elif c[0] >= 0:
                    good = (f3_rank_3x3(sub3(pmat[c[0]], qmat[j])) == 1)
                else:
                    good = (f3_rank_3x3(sub3(pmat[i], qmat[~c[0]])) == 1
                            and f3_rank_3x3(sub3(qmat[j], qmat[~c[0]])) == 2)
                if good and c != p and c != ln:
                    actions.append((p, ln, c))
        loose = {k: (k[0], 1 - k[1]) for k in members if (k[0] >= 0) == (k[1] == 1)}
        while True:
            cut = {p: list(gf2_basis(gf2_mod(z, piv) for z in memberships[p]).values())
                   for p in members}
            for p, tight in loose.items():
                cut[p] = list(gf2_basis(cut[p] + cut[tight]).values())
            nr = gf2_basis((v for p, ln in tests_lst for v in gf2_meet(cut[p], cut[ln])), piv)
            if len(nr) > len(piv):
                piv = nr
                if len(piv) == count:
                    break
                continue
            added = 0
            new = {p: [] for p in members}
            units = {}
            for p, ln, c in actions:
                pair = (ln, c)
                if pair not in units:
                    units[pair] = gf2_basis(cut[ln] + cut[c])
                new[c].extend(gf2_meet(cut[p], units[pair].values()))
            for c in members:
                n0 = len(cut[c])
                cut[c] = list(gf2_basis(cut[c] + new[c]).values())
                added += len(cut[c]) - n0
            if not added:
                break
            memberships = cut
        forced = [f_idx for f_idx in range(len(rows))
                  if all(not gf2_mod(1 << (starts[f_idx] + k), piv)
                         for k, w in enumerate(words_by_row[f_idx]) if root != 0 or any(w))]
        return count, len(piv), forced

    tests_t17 = (
        (1, ((0, 0, 1), (1, -1, 1)), 79, 236, (
            (2, 0), (2, 2), (2, 4), (2, 7), (2, 16),
            (3, 7), (3, 8), (3, 15),
            (5, 7), (5, 9), (5, 10), (5, 12), (5, 16),
            (10, 0), (10, 1), (10, 3), (10, 4), (10, 7), (10, 8), (10, 9),
            (14, 1), (14, 3), (14, 4), (14, 8), (14, 9), (14, 16),
            (24, 5), (24, 6), (24, 10), (24, 15),
            (28, 1), (28, 3), (65, 3), (65, 16), (85, 3), (89, 9),
        )),
        (0, ((1, -1, 0),), 89, 94, (
            (28, 0), (28, 6), (28, 7), (28, 9), (28, 13), (28, 15), (44, 1),
            (44, 10), (103, 0), (103, 2), (103, 9), (103, 14), (103, 15),
            (129, 10), (129, 17),
        )),
        (1, ((0, 0, 1),), 79, 146, (
            (14, 4), (14, 8), (14, 9), (24, 9), (28, 1), (45, 1), (45, 4),
            (45, 9), (45, 14), (47, 0), (47, 4), (47, 6), (47, 7), (47, 8),
            (47, 9), (60, 4), (60, 12),
        )),
    )
    domain = list(product((-1, 0, 1), repeat=3))

    def run_t17(root, initial, start, expected, items):
        opts = sorted([w for w in domain if abs(sum(w) - root) == 1],
                      key=lambda w: -sum(abs(z) for z in w))
        opts += sorted([w for w in domain if abs(sum(w) - root) >= 2],
                       key=lambda w: abs(sum(w) - root))
        dropped = {(i, opts[k]) for i, k in items}
        idxs = [start] + sorted({i for i, _ in items})
        words = [initial] + [[w for w in domain if (i, w) not in dropped] for i in idxs[1:]]
        cnt, dim, forced = solve_elim([rows153[r] for r in idxs], words, root)
        ok(cnt == dim == expected and forced == list(range(len(idxs))),
           "cert " + str(expected) + " symbols killed")
        return lambda t: (6 * (sum(1 for _, v in dropped if v == (-t[1], -t[2], -t[3]))
                               - (1 if (-t[1], -t[2], -t[3]) in initial else 0))
                          if t[0] == root else 0)

    fns = [run_t17(*s) for s in tests_t17]
    weights = {(-1, -1, 0, 1): 2, (-1, 0, 0, 0): 7, (-1, -1, 1, 1): 24, (-1, 0, 0, 1): 50}
    totals = [Fr(0) for _ in range(6)]
    slacks_ok = True
    for t in cwr((-1, 0, 1), 4):
        if t > tuple(-x for x in reversed(t)):
            continue
        orbit = [tuple(s * x for x in z) for z in permutations(t) for s in (1, -1)]
        hv = Fr(sum(1 for x, y, _, _ in orbit if x != y), 48)
        fv = Fr(sum(t) * sum(t), 2)
        rv, bv, cv = [Fr(sum(g(z) for z in orbit), 48) for g in fns]
        slack = Fr(166, 13) * fv - hv - Fr(2, 3) * rv - Fr(23, 39) * bv - Fr(16, 39) * cv
        if slack < 0:
            slacks_ok = False
        mass = weights.get(t, 0) * len(set(orbit))
        totals = [a + mass * b for a, b in zip(totals, (1, hv, fv, rv, bv, cv))]
    ok(slacks_ok and totals == [848, 664, 52, 0, 0, 0],
       "H_2 <= (166 over 13)f on all 9 orbits; tight formal ray 664 over 52")

    # Second realization of T with 8 opposite-site swaps (rank 3 from I)
    swaps = (
        (79, 8, (1, 1, 1, 1, 2, 1, 2, 0, 2)),
        (2, 1, (2, 0, 1, 0, 0, 0, 2, 0, 2)),
        (3, 0, (1, 2, 1, 2, 2, 1, 0, 0, 0)),
        (24, 9, (1, 1, 1, 1, 1, 1, 1, 1, 2)),
        (28, 1, (1, 0, 1, 0, 0, 0, 1, 0, 2)),
        (65, 4, (1, 1, 1, 0, 1, 2, 2, 2, 2)),
        (85, 8, (1, 0, 1, 1, 1, 1, 2, 1, 2)),
        (89, 9, (1, 1, 0, 1, 1, 0, 2, 2, 2)),
    )
    swap_ok = True
    for e, j, qv in swaps:
        if f3_rank_3x3(qv) != 2 or f3_rank_3x3(sub3(eye3, qv)) != 3 or qv in qmat:
            swap_ok = False
        qmat.append(qv)
        old = rows153[e]
        rows153[e] = tuple((k, l if l != j else len(qmat) - 1) for k, l in old)
        for (i, x), (u, y) in combinations(rows153[e], 2):
            if (f3_rank_3x3(sub3(pmat[i], qmat[y])) != 1
                    or f3_rank_3x3(sub3(pmat[u], qmat[x])) != 1
                    or f3_rank_3x3(sub3(qmat[x], qmat[y])) != 2
                    or f3_rank_3x3(sub3(pmat[i], pmat[u])) != 2):
                swap_ok = False
        if not all(f3_rank_3x3(sub3(pmat[i], qmat[l])) == 3 for i, l in rows153[e]):
            swap_ok = False
    idxs0 = {tests_t17[0][2]} | {i for i, _ in tests_t17[0][-1]}
    ps_set = {pmat[i] for r in idxs0 for i, _ in rows153[r]}
    qs_set = {qmat[j] for r in idxs0 for _, j in rows153[r]}
    ok(swap_ok and len(ps_set) == 7 and len(qs_set) == 15,
       "8 rank-3 swaps valid (7 point, 15 line sites)")
    run_t17(*tests_t17[0])

    # Affine basis BFS and stabilizer loop orbit lengths [81,78,72,54] (compression.md)
    w5 = list(product(range(3), repeat=5))
    affine5 = [x for x in w5 if sum(x) % 3 == 1]
    reg5 = {x for x in w5 if sum(x) % 3 == 0 and x.count(0) <= 1}
    ok(len(affine5) == 81 and len(reg5) == 40, "81 affine rows, 40 coefficient states")
    idx5 = {x: i for i, x in enumerate(affine5)}

    def act5(x, mv):
        i, j, is_sw = mv
        y = list(x)
        if is_sw:
            y[i], y[j] = x[j], x[i]
        else:
            y[i], y[j] = (-x[i]) % 3, (x[j] - x[i]) % 3
        return tuple(y)

    moves5 = [(i, j, True) for i, j in combinations(range(5), 2)]
    moves5 += [(i, j, False) for i, j in permutations(range(5), 2)]
    perm5 = {mv: tuple(idx5[act5(x, mv)] for x in affine5) for mv in moves5}
    id5 = tuple(range(81))

    def pmul(u, v):
        return tuple(v[i] for i in u)

    def pinv(u):
        w = [0] * 81
        for i, j in enumerate(u):
            w[j] = i
        return tuple(w)

    st = (2, 1, 1, 1, 1)
    pth = {st: id5}
    q5 = [st]
    gen5 = {}
    for x in q5:
        for mv in moves5:
            y = act5(x, mv)
            if y not in reg5:
                continue
            u = pmul(pth[x], perm5[mv])
            if y not in pth:
                pth[y] = u
                q5.append(y)
            gen5[pmul(u, pinv(pth[y]))] = None
    ok(set(pth) == reg5, "all 40 coefficient states connected")
    orb_lens = []
    for j in range(4):
        p0 = idx5[tuple(1 if i == j else 0 for i in range(5))]
        pth = {p0: id5}
        qq = [p0]
        nw = {}
        gens_cur = list(gen5)[:160]
        for a in qq:
            for g in gens_cur:
                u = pmul(pth[a], g)
                b = g[a]
                if b not in pth:
                    pth[b] = u
                    qq.append(b)
                if len(nw) < 160:
                    nw[pmul(u, pinv(pth[b]))] = None
        orb_lens.append(len(qq))
        gen5 = nw
    ok(orb_lens == [81, 78, 72, 54] and 2 * ipow(3, 5) + 2 == 488 and 2 * ipow(3, 5) + 32 == 518,
       "stabilizer orbit lengths [81,78,72,54] -> 488 and 518 labels")

    # Explicit slope-150 sequence arithmetic (central.py)
    p39 = ipow(3, 9)
    e1, e2, e3 = (idiv(p39 * c, 2) for c in (338, 8112, 11232))
    n80 = ipow(10, 80)
    lo2, hi2 = Fr(14142, 10000), Fr(14143, 10000)
    ok(4 < 3 * lo2 and lo2 * lo2 < 2 < hi2 * hi2 and 2 * hi2 < 3, "slope root brackets")
    ok((1 + hi2) * hi2 * (fdiv(3, lo2) + fdiv(11, 6 * lo2 - 8)) < 100, "slope constant < 100")
    ok(Fr(325, 3) - Fr(5411, 50) == Fr(17, 150) > Fr(1, 10) and 450 * e2 == 325 * e3,
       "slope 150 exact ratio")
    ok(ipow(p39, 4) * ipow(10, 25) <= ipow(10, 44) and ipow(p39, 2) * ipow(10, 22) <= ipow(10, 31)
       and 10 * ipow(10, 31) < ipow(10, 40) and ipow(ipow(10, 40), 2) == n80,
       "scale 10^80 dominant margin")

    def profitable(a, b, c, d):
        u = 2 * a * a + 3 * b * b - 6 * c * c - d * d
        v = 2 * (a * b - c * d)
        if u * v >= 0:
            return u + v > 0
        return (6 * v * v > u * u) if u < 0 else (u * u > 6 * v * v)

    da1 = iisqrt(floordiv(p39 * p39, 2))
    ok(2 * da1 * da1 <= p39 * p39 < 2 * (da1 + 1) * (da1 + 1), "da at scale n=1")
    lo_s, hi_s = 0, 10000 * n80
    ok(profitable(150 * n80 * e2, n80 * e3 + da1, p39, lo_s * e1)
       and not profitable(150 * n80 * e2, n80 * e3 + da1, p39, hi_s * e1), "s_1 bracket")
    while hi_s - lo_s > 1:
        mid = (lo_s + hi_s) >> 1
        if profitable(150 * n80 * e2, n80 * e3 + da1, p39, mid * e1):
            lo_s = mid
        else:
            hi_s = mid
    ok(lo_s > 0 and profitable(150 * n80 * e2, n80 * e3 + da1, p39, lo_s * e1)
       and not profitable(150 * n80 * e2, n80 * e3 + da1, p39, (lo_s + 1) * e1),
       "exact optimal s_1 at scale n=1")
    mark("[II.1]")


def verify_part_II_2():
    section("[II.2] 236-site [0,I] F_64 realization, kappa_1=15 over 4, and -E_11 obstruction")

    tbl64 = make_gf2_table(67)
    inv64 = [0] + [tbl64[a].index(1) for a in range(1, 64)]
    ok(all(tbl64[a][inv64[a]] == 1 for a in range(1, 64)), "F_64 multiplicative inverses")

    def ep64(x, y):
        t = 0
        for a, b in zip(x, y):
            t ^= tbl64[a][b]
        return t

    def norm3(x):
        lead = next(a % 3 for a in x if a % 3)
        return tuple((lead * a) % 3 for a in x)

    def dot3(u, v):
        return sum(x * y for x, y in zip(u, v)) % 3

    def diff3(u, v):
        return tuple((x - y) % 3 for x, y in zip(u, v))

    pts13 = [p for p in product(range(3), repeat=3) if next(filter(bool, p), 0) == 1]
    cube = (1, 58, 59)
    xm = ((25, 16, 2, 3), (54, 14, 55, 44), (5, 22, 53, 31))
    sm = ((0, 0), (49, 26), (26, 43))
    ym = ((25, 3), (7, 54), (31, 52))
    zm = ((0, 1, 9, 0), (25, 2, 0, 31), (43, 4, 23, 55))
    um = ((1, 1), (0, 53), (2, 45))
    id4, o4 = (1, 0, 0, 1), (0, 0, 0, 0)

    def seed64(a, b, c, d=(0, 0), r=0):
        rows = []
        wts = (0, 1, 0, 1, 0, 1, 2)
        for i in range(2):
            v = [k[2 * i + j] for k in (a, b, c) for j in range(2)] + [d[i]]
            rows.append(tuple(tbl64[e][cube[(r * w) % 3]] for e, w in zip(v, wts)))
        return rows

    pt_sp = {(1, 0, 0): seed64(id4, o4, o4)}
    ln_sp = {(0, 0, 1): seed64(o4, o4, id4)}
    for j in range(3):
        av = (cube[j], 0, 0, cube[j])
        bv = (sm[j][0], 0, 0, sm[j][1])
        pt_sp[norm3((j, 1, 0))] = seed64(av, id4, o4)
        ln_sp[norm3((0, 1, -j))] = seed64(o4, id4, bv)
        for t in range(3):
            pt_sp[norm3((t, j, 1))] = seed64(xm[j], bv, id4, ym[j], t)
            ln_sp[norm3((1, -j, -t))] = seed64(id4, av, zm[j], um[j], -t)

    pair_ok = True
    for p, ln in product(pts13, repeat=2):
        a, b, c, d = [ep64(x, y) for x, y in product(pt_sp[p], ln_sp[ln])]
        if dot3(p, ln):
            if tbl64[a][d] == tbl64[b][c]:
                pair_ok = False
        elif (a, b, c, d) != (0, 0, 0, 0):
            pair_ok = False
    ok(pair_ok and set(pt_sp) == set(ln_sp) == set(pts13), "all 169 F_64 pairings exact")

    zero9 = (0,) * 9
    eye9 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    projs = {(p, q): tuple((dot3(p, q) * x * y) % 3 for x, y in product(p, q))
             for p, q in product(pts13, repeat=2) if dot3(p, q)}
    pduals = {(q, p): diff3(eye9, x) for (p, q), x in projs.items()}
    sites = set(projs.values()) | set(pduals.values()) | {zero9, eye9}
    ok(len(projs) == 117 and len(pduals) == 117 and len(sites) == 236, "236 sites in [0, I]")
    ok(sum(1 for x in product(range(3), repeat=9)
           if f3_rank_3x3(x) + f3_rank_3x3(diff3(eye9, x)) == 3) == 236,
       "exact interval count rk X + rk(I-X) = 3 is 236")
    ok(all(f3_rank_3x3(diff3(projs[(p, q)], pduals[(ln, m)]))
           == 1 + (1 if dot3(p, ln) else 0) + (1 if dot3(q, m) else 0)
           for (p, q), (ln, m) in product(projs, pduals)),
       "cross-rank formula verified on all 13689 pairs")

    # (2,6) exterior grid counts and kappa_1 = 15 over 4
    def pats7(k):
        return Counter(tuple(sum(1 for x in sub if floordiv(x, 2) == b) for b in range(3))
                       for sub in combinations(range(7), k))

    def grid3(x, y, thr):
        return tuple(1 if a >= thr[2 - b] else 0 for a, b in product(x, y))

    def trans3(g):
        return tuple(g[3 * j + i] for i, j in product(range(3), repeat=2))

    def scores3(x, y):
        org = 6 * sum(x) + 6 * sum(y) - 51
        rw = tuple(6 * (3 * v - sum(x)) for v in x)
        cl = tuple(6 * (3 * v - sum(y)) for v in y)
        return tuple(org + a + b for a, b in product(rw, cl))

    gg = Counter()
    gpos_ok = True
    for u, a in pats7(2).items():
        for v, b in pats7(6).items():
            g = grid3(u, v, (1, 2, 3))
            scv = scores3(u, v)
            if not all(scv) or tuple(1 if t > 0 else 0 for t in scv) != g:
                gpos_ok = False
            gg[g] += a * b
    ok(gpos_ok and sum(gg.values()) == 147, "(2,6) grid has 147 tensors, all strict signs")
    ok([sum(w * g[0] * g[i] for g, w in gg.items()) for i in (0, 1, 3, 4)] == [57, 37, 20, 12],
       "grid overlap counts [57,37,20,12]")
    ok(all(sum(w for g, w in gg.items() if g[::4] == msk) == (12, 33, 12, 0)[sum(msk)]
           for msk in product(range(2), repeat=3)), "diagonal weights (12,33,12,0)")
    ok(Fr(180, 2 * 114 - 180) == Fr(15, 4) > Fr(34657, 10000)
       and Fr(294, 114) == Fr(49, 19) > Fr(2552150, 1000000),
       "kappa_1 = 15 over 4 > 3.4657, M_3 over M_1 = 49 over 19")

    # Classify all 1280 monotone exterior models
    diags = tuple(tuple(3 * i + p[i] for i in range(3)) for p in permutations(range(3)))
    pairs9 = list(combinations(range(9), 2))
    near9 = [(i, j) for i, j in pairs9 if floordiv(i, 3) == floordiv(j, 3) or i % 3 == j % 3]
    far9 = [(i, j) for i, j in pairs9 if (i, j) not in near9]
    classes = set()
    good_m = 0
    models = 0
    tight = []
    mon_ok = True
    for k, ln in product(range(8), repeat=2):
        ox, oy = pats7(k), pats7(ln)
        for thr in cwr(range(4), 3):
            models += 1
            gr = Counter()
            for x, y in product(ox, oy):
                gr[grid3(x, y, thr)] += ox[x] * oy[y]
            if any(all(g[i] for i in perm) for perm in diags for g in gr):
                continue
            good_m += 1
            nv = sum(w * sum(g) for g, w in gr.items())
            adj = sum(w * sum(g[i] * g[j] for i, j in near9) for g, w in gr.items())
            trv = sum(w * sum(g[i] * g[j] for i, j in far9) for g, w in gr.items())
            mv = sum(gr.values())
            classes.add((nv, adj, trv, mv))
            gap = 9 * mv - 3 * nv + trv + 2 * (adj - nv)
            if gap < 0:
                mon_ok = False
            elif gap == 0:
                if (nv, adj, trv, mv) != (513, 513, 216, 147):
                    mon_ok = False
                if not all((g in gg if k == 2 else trans3(g) in gg) for g in gr):
                    mon_ok = False
                tight.append((k, ln, thr))
    ok(mon_ok and (models, good_m, len(classes)) == (1280, 667, 114)
       and tight == [(2, 6, (1, 2, 2)), (2, 6, (1, 2, 3)),
                     (6, 2, (0, 2, 3)), (6, 2, (1, 2, 3))],
       "1280 monotone models classified, 4 tight equalities")

    # -E_11 extension obstruction over all 6 Frobenius twists
    def elim64(rows):
        piv = {}
        for r in rows:
            row = list(r)
            for i in range(len(row)):
                x = row[i]
                if not x:
                    continue
                if i not in piv:
                    piv[i] = [tbl64[inv64[x]][y] for y in row]
                    break
                row = [a ^ tbl64[x][b] for a, b in zip(row, piv[i])]
        return piv

    def kern64(rows, sz):
        piv = elim64(rows)
        ans = []
        for k in range(sz):
            if k in piv:
                continue
            v = [0] * sz
            v[k] = 1
            for i in sorted(piv, reverse=True):
                v[i] = ep64(v, piv[i])
            ans.append(v)
        return ans

    def twist64(a, t):
        out = list(a)
        for _ in range(t):
            out = [tbl64[v][v] for v in out]
        return out

    def outer64(a, b):
        return [tbl64[x][y] for x in a for y in b]

    def wedge64(a, b):
        return [tbl64[a[i]][b[j]] ^ tbl64[a[j]][b[i]]
                for i, j in combinations(range(len(a)), 2)]

    p0 = (1, 0, 0)
    extra = diff3(zero9, projs[(p0, p0)])
    nbrs = [s for s in pts13 if dot3(s, p0) and s != p0]
    ok(len(nbrs) == 8 and f3_rank_3x3(extra) == 1 and f3_rank_3x3(diff3(extra, eye9)) == 3
       and all(f3_rank_3x3(diff3(extra, projs[(p0, s)])) == 1
               and f3_rank_3x3(diff3(extra, projs[(s, p0)])) == 1 for s in [p0] + nbrs),
       "-E_11 rank-1 neighbor geometry")
    ok(len(elim64([v for s in nbrs for v in pt_sp[s]])) == 7, "sum A_s = V")
    ann = kern64(pt_sp[p0], 7)
    red = {s: [[ep64(a, v) for a in ann] for v in pt_sp[s]] for s in nbrs}
    orth = {s: kern64(red[s], 5) for s in nbrs}
    ok(len(ann) == 5 and all(len(orth[s]) == 3 for s in nbrs)
       and len(elim64([wedge64(a, b) for s in nbrs for a, b in combinations(orth[s], 2)])) == 10,
       "sum wedge^2 D_s = wedge^2 D")
    dims = []
    for t in range(6):
        fsp = [outer64(twist64(a, t), b) for s in nbrs for a in pt_sp[s] for b in orth[s]]
        dsp = [outer64(twist64(a, t), b) for s in nbrs for a, b in product(orth[s], repeat=2)]
        dims.append((35 - len(elim64(fsp)), 25 - len(elim64(dsp))))
    ok(dims == [(1, 0)] + [(0, 0)] * 5 and 3 * 25 + 4 * 7 == 103 < 114 < 120,
       "6 Frobenius twists block -E_11 (103 < 114 < 120)")
    mark("[II.2]")


def verify_part_II_3():
    section("[II.3] Subcubic independent-set parity exclusions (5d, beta<=6, even M>=14)")

    # local Pfaffian invariant, invertible links, and 4-cycle factorizations
    bits2 = (0, 1)
    gl2 = tuple(v for v in product(bits2, repeat=4) if (v[0] & v[3]) ^ (v[1] & v[2]))
    ok(len(gl2) == 6, "6 matrices in GL_2(F_2)")

    def r2(a, i):
        return a[2 * i:2 * i + 2]

    def forced2(a):
        return tuple((i, r2(a, i).index(1)) for i in bits2 if sum(r2(a, i)) == 1)

    shared = []
    for a, b in product(gl2, repeat=2):
        sts = tuple(tuple(r2(a, i)[h] * r2(b, j)[h] for h in bits2)
                    for i, j in product(bits2, repeat=2))
        if not all(any(z) for z in sts):
            continue
        (i, u), = forced2(a)
        (j, v), = forced2(b)
        if u == v and all(r2(c, 1 - k) == (1, 1) for c, k in ((a, i), (b, j))):
            shared.append((i, j, u))
    ok(sorted(shared) == list(product(bits2, repeat=3)), "OR forcing classification")

    cub_ok = True
    for a, b, c in product(gl2, repeat=3):
        yv = [sum(r2(a, i)[h] * r2(b, j)[h] * r2(c, k)[h] for h in bits2) % 2
              for i, j, k in product(bits2, repeat=3)]
        if sum(yv[i] * yv[7 - i] for i in range(4)) % 2 != 1:
            cub_ok = False
    for x, y, z, a, b, c in product(bits2, repeat=6):
        tv = [1, z, y, y * z + c, x, x * z + b, x * y + a,
              x * y * z + x * c + y * b + z * a]
        if sum(tv[i] * tv[7 - i] for i in range(4)) % 2 != 0:
            cub_ok = False
    ok(cub_ok, "216 cubic gauges Q=1 vs 64 monomer-pair models Q=0")

    edges4 = ((0, 1), (1, 2), (2, 3), (3, 0))
    words4 = list(product(bits2, repeat=4))
    adm = 0
    tbls = set()
    cyc_ok = True
    for pv in product(bits2, repeat=8):
        msks = [sum(1 << k for k, (i, j) in enumerate(edges4)
                    if t[i] == pv[2 * k] or t[j] == pv[2 * k + 1]) for t in words4]
        for bv, dv in product(gl2, repeat=2):
            fv = {}
            bad = False
            for (i, j, k, l), msk in zip(words4, msks):
                val = bv[2 * i + k] * dv[2 * j + l]
                if fv.setdefault(msk, val) != val:
                    bad = True
                    break
            if not bad:
                adm += 1
                tbls.add(tuple(sorted(fv.items())))
                if 15 not in fv:
                    cyc_ok = False
                for s in range(4):
                    if fv[15 ^ (1 << s)] == fv[15]:
                        cyc_ok = False
                    if {m >> s & 1 for m, y in fv.items() if y} != {0, 1}:
                        cyc_ok = False
    ok(cyc_ok and (adm, len(tbls)) == (144, 9), "4-cycle mask test (144 compatible, 9 tables)")

    # link algebra, F_4 eigenvectors, and 28 length-and-triangle patterns for even M >= 14
    a_mat = (1, 1, 1, 0)
    i_mat = (1, 0, 0, 1)

    def mm2(x, y):
        return tuple((x[2 * i] & y[j]) ^ (x[2 * i + 1] & y[2 + j])
                     for i, j in product(range(2), repeat=2))

    a2_mat = mm2(a_mat, a_mat)
    ok(mm2(a2_mat, a_mat) == i_mat and a2_mat == (0, 1, 1, 1), "A^3 = I over F_2")

    def mul4(x, y):
        out = 0
        if y & 1:
            out ^= x
        if y & 2:
            out ^= (x << 1) ^ (7 if (x & 2) else 0)
        return out

    ok(all(mul4(v, v) == (v ^ 1) and mul4(mul4(v, v), v) == 1 for v in (2, 3)),
       "F_4 cube-root eigenvalues")

    def side43(a, b, mid, bit):
        frc = [j == 2 - bit for j in (a, b)]
        if mid == 0:
            return 2 * sum(frc)
        if mid == 1 and bit == 0 and sorted([a, b]) == [1, 2]:
            frc = [True, True]
        return sum(frc) + (mid if any(frc) else 0)

    def opts43(a, b):
        return (0, 1 if ((a + b) & 1) else 2)

    trials43 = 0
    pat_ok = True
    for s in (2, 3):
        rl = a_mat if s == 2 else i_mat
        for a, b, c, d in product(range(1, 4), repeat=4):
            ls = (a, b, c, d)
            if sum(ls) - 4 > 2 * (3 - s):
                continue
            for h, j in product(opts43(a, b), opts43(c, d)):
                if 2 * (s + sum(ls) + 4) - (1 if h == 1 else 0) - (1 if j == 1 else 0) > 22:
                    continue
                if max(ls) > 2:
                    pat_ok = False
                best = max(s + sum(ls) + side43(a, b, h, u) + side43(c, d, j, v)
                           for u, v in product(range(2), repeat=2) if rl[2 * u + v])
                if best <= 11 and not (s == 2 and ls == (1, 1, 1, 1)):
                    pat_ok = False
                trials43 += 1
    ok(pat_ok and trials43 == 28, "even M >= 14 (28 residual length patterns)")

    # complete cycle-rank beta <= 6 classification
    def gen_graphs(n, m):
        def search(a_lst, t, p):
            if t < 0:
                return
            k = len(a_lst)
            if k == n:
                if not t:
                    yield tuple(a_lst)
                return
            u_lst = [i for i in range(k + 1, n) if p[i].bit_count() < 3]
            lo_d = max(0, 1 - p[k].bit_count())
            hi_d = min(t, 3 - p[k].bit_count())
            for d in range(lo_d, hi_d + 1):
                for nbrs in combinations(u_lst, d):
                    if any(i > k + 1 and p[i] == p[i - 1] and (i - 1) not in nbrs for i in nbrs):
                        continue
                    b = p[:]
                    for i in nbrs:
                        b[k] += 1 << i
                        b[i] += 1 << k
                    if sum(max(0, 1 - x.bit_count()) for x in b[k + 1:]) <= 2 * (t - d):
                        yield from search(a_lst + [b[k]], t - d, b)
        yield from search([], m, [0] * n)

    def g_comps(adj):
        rem = set(range(len(adj)))
        out = []
        while rem:
            seed = rem.pop()
            todo = [seed]
            for x in todo:
                for y in iter_bits(adj[x]):
                    if y in rem:
                        rem.remove(y)
                        todo.append(y)
            out.append(todo)
        return out

    def g_canon(adj):
        def refine(classes):
            while True:
                nw = []
                for cell in classes:
                    key = {}
                    for i in iter_bits(cell):
                        tag = tuple((adj[i] & x).bit_count() for x in classes)
                        key[tag] = key.get(tag, 0) | (1 << i)
                    nw.extend(key[t] for t in sorted(key))
                if len(classes) == len(nw):
                    break
                classes = nw
            for j, x in enumerate(classes):
                if x.bit_count() > 1:
                    return min(refine(classes[:j] + [1 << i, x ^ (1 << i)] + classes[j + 1:])
                               for i in iter_bits(x))
            return tuple(sum(1 << j for j, y in enumerate(classes) if adj[x.bit_length() - 1] & y)
                         for x in classes)
        return tuple(sorted(refine([sum(1 << i for i in c)]) for c in g_comps(adj)))

    def g_unique(n, m):
        seen = set()
        for adj in gen_graphs(n, m):
            key = g_canon(adj)
            if key not in seen:
                seen.add(key)
                yield adj

    def g_quads(adj):
        marks = [i for i, t in enumerate(adj) if t.bit_count() < 3]
        for grp in combinations(marks, 4):
            sub = sum(1 << i for i in grp)
            left = [i for i, t in enumerate(adj) if t.bit_count() + (1 if i in grp else 0) < 3]
            for b in grp[1:]:
                xm = (1 << grp[0]) | (1 << b)
                ym = sub ^ xm
                if any(adj[i] & ym for i in iter_bits(xm)):
                    continue
                def dfs(x, used):
                    for y in iter_bits(adj[x] & ~used & ~xm):
                        m = used | (1 << y)
                        if (ym >> y) & 1:
                            yield m
                        else:
                            yield from dfs(y, m)
                pv = sorted({v for i in iter_bits(xm) for v in dfs(i, 1 << i)}, key=int.bit_count)
                if not pv or any(all((v >> i) & 1 for v in pv) for i in left):
                    continue
                yield xm, ym, tuple(pv)

    def g_instances(adj, d):
        qs = list(g_quads(adj))
        qinfo = []
        for x in qs:
            um = x[0] | x[1]
            bs = tuple(iter_bits(um))
            qinfo.append((x, um, bs, bs[0]))
        def solve(stubs, chosen):
            if len(chosen) == d:
                yield tuple(x for x, _ in chosen)
                return
            i = next(idx for idx, t in enumerate(stubs) if t)
            for x, um, bs, jm in qinfo:
                if ((um >> i) & 1) and all(stubs[j] for j in bs):
                    if any(x < z for z, jz in chosen if i == jz):
                        continue
                    s = stubs[:]
                    for j in bs:
                        s[j] -= 1
                    yield from solve(s, chosen + [(x, jm)])
        yield from solve([3 - a.bit_count() for a in adj], [])

    def g_routes(qs):
        def solve(i, once, twice):
            if i == len(qs):
                return True
            pv = qs[i][2]
            np = len(pv)
            for ia in range(np):
                a = pv[ia]
                if twice & a:
                    continue
                for ib in range(ia, np):
                    b = pv[ib]
                    if (twice & b) or (a & b & once):
                        continue
                    ab = a | b
                    if solve(i + 1, once | ab, twice | (once & ab) | (a & b)):
                        return True
            return False
        return solve(0, 0, 0)

    def g_robust(qs):
        for k, (_, _, pv) in enumerate(qs):
            blk = [tuple(1 << j for j in iter_bits(x | y))
                   for h, (x, y, _) in enumerate(qs) if h != k]
            if len(blk) == 2:
                b0, b1 = blk
                for m0 in b0:
                    for m1 in b1:
                        bm = m0 | m1
                        if not any((v & bm) == 0 for v in pv):
                            return False
            else:
                for ch in product(*blk):
                    bm = 0
                    for mm in ch:
                        bm |= mm
                    if not any((v & bm) == 0 for v in pv):
                        return False
        return True

    def g_edge_routes(adj, qs):
        gadj = [[] for _ in range(len(adj) + 2 * len(qs))]
        ec = 0
        def add(i, j):
            nonlocal ec
            gadj[i].append((j, 1 << ec))
            gadj[j].append((i, 1 << ec))
            ec += 1
        for i, nbr in enumerate(adj):
            for j in iter_bits(nbr):
                if i < j:
                    add(i, j)
        for k, (xm, ym, _) in enumerate(qs):
            for h, tm in enumerate((xm, ym)):
                for j in iter_bits(tm):
                    add(len(adj) + 2 * k + h, j)
        def dfs(x, y, used, msk):
            if x == y:
                yield msk
                return
            for z, e in gadj[x]:
                if not ((used >> z) & 1):
                    yield from dfs(z, y, used | (1 << z), msk | e)
        opts = []
        for k in range(len(qs)):
            x = len(adj) + 2 * k
            pv = tuple(sorted(dfs(x, x + 1, 1 << x, 0), key=int.bit_count))
            opts.append((0, 0, pv))
        return g_routes(sorted(opts, key=lambda v: len(v[2])))

    def g_cuts(adj, qs):
        for msk in range(1, 1 << (len(adj) - 1)):
            c = sum((adj[v] & ~msk).bit_count() for v in iter_bits(msk))
            if c < len(qs):
                t = 0
                for xm, ym, _ in qs:
                    a = (xm & msk).bit_count()
                    b = (ym & msk).bit_count()
                    t += max((1 if x != y else 0) - abs(a - x) - abs(b - y)
                             for x in (0, 2) for y in (0, 2))
                if c < t:
                    return False
        return True

    exp38 = {
        (6, 3): (1, 0, 0, 0),
        (8, 3): (12, 156, 0, 0),
        (8, 4): (1, 0, 0, 0),
        (10, 3): (159, 18938, 507, 12),
        (10, 4): (14, 0, 0, 0),
        (10, 5): (1, 0, 0, 0),
    }
    for n in (6, 8, 10):
        for d in range(3, (n >> 1) + 1):
            m = idiv(3 * n, 2) - 2 * d
            gc = ic = rc = zc = 0
            cuts_ok = True
            for adj in g_unique(n, m):
                gc += 1
                for qs in g_instances(adj, d):
                    ic += 1
                    if not g_robust(qs):
                        continue
                    rc += 1
                    if not g_routes(qs) and not g_edge_routes(adj, qs):
                        zc += 1
                        if g_cuts(adj, qs):
                            cuts_ok = False
            ok(cuts_ok and (gc, ic, rc, zc) == exp38[(n, d)],
               "beta<=6 (n,d)=" + str((n, d)) + " " + str((gc, ic, rc, zc)))
    mark("[II.3]")


def verify_part_II_4():
    section("[II.4] Directed heat 74.0529, harmonic radial budgets, capped & triple sampling")

    m, d = 1438, 625
    h = 2 * m
    hh = 2 * m * (m - 1)
    n_big = ipow(3, d)
    b_new = Fr(740529, 10000)
    b_heat = Fr(272413, 5000)
    b_old = Fr(191, 4)
    s_time = Fr(3853742, 100000)
    t_time = Fr(861959, 10000)

    def entropy_upper(tm, dirs=m):
        x = fdiv(tm, dirs)
        terms = [Fr(1), Fr(0), Fr(0)]
        term = Fr(1)
        for j in range(1, 17):
            term *= fdiv(x, j)
            terms[j % 3] += term
        mass = sum(terms)
        tail = 2 * term * fdiv(x, 17)
        ent = Fr(0)
        for y in terms:
            lo = fdiv(y, mass + tail)
            hi = fdiv(y + tail, mass)
            ent += hi * log_ge1_interval(fdiv(1, lo))[1]
        return dirs * ent

    def coth_lo(x):
        z = exp_lo_series(2 * x, 24)
        return fdiv(z + 1, z - 1)

    budget = d * log_ge1_interval(3)[0]
    used = 2 * entropy_upper(s_time) + entropy_upper(t_time)
    ok(budget - used > Fr(1, 100000), "entropy slack > 10^-5 at b=74.0529")
    ok(4 - (coth_lo(fdiv(s_time, b_new)) + coth_lo(fdiv(t_time, 2 * b_new))) > Fr(1, 1000000),
       "coth slack > 10^-6 at b=74.0529")
    ok(Fr(417, m) * b_new > 6, "lambda * b > 6")
    for copies, k in ((334, -2), (335, 6), (390, 480), (391, 488), (417, 712)):
        z = copies * copies * b_new
        ok(ipow(h + k, 2) < z < ipow(h + k + 1, 2), "plain exponent n=" + str(copies))

    # 6 smaller sample rows
    def ball3(width, rad):
        return sum(icomb(width, i) << i for i in range(rad + 1))

    ok(coth_lo(Fr(520, 1000)) + coth_lo(Fr(11651, 20000)) < 4 - Fr(1, 10000),
       "sample coth slack > 10^-4")
    ok(Fr(256, 9 * 16) < 2, "lambda*b >= 6 suffices for R <= 2q")
    for dim, wd, hits, girth, cps, bits, rate, cap in (
        (444, 972, 178, 137, 266, 0, 12033, 54),
        (418, 940, 178, 127, 267, 5, 11932, 50),
        (149, 784, 278, 35, 417, 0, 9494, 0),
        (151, 787, 278, 35, 417, 6, 9515, 0),
        (173, 823, 278, 42, 417, 64, 9724, 0),
        (108, 1944, 972, 20, 1458, 237, 7412, 0),
    ):
        ord3 = ipow(3, dim)
        prob = Fr((ord3 - 1) * ball3(wd, hits - 1), 2 * ipow(3, wd))
        prob += Fr(ball3(wd, girth - 1) - 1, 2 * ord3)
        theta = Fr(rate * dim, 100000)
        gap = Fr(3 * hits, 2 * wd)
        h1 = entropy_upper(theta * Fr(520, 1000), wd)
        h2 = entropy_upper(theta * Fr(11651, 10000), wd)
        good_s = (prob < 1 and 8 * gap >= 2 and gap * theta > 6 and cps <= wd * gap
                  and ipow(2 * wd + bits, 2) < cps * cps * theta < ipow(2 * wd + bits + 1, 2)
                  and 2 * h1 + h2 + Fr(1, 1000) < dim * log_ge1_interval(3)[0])
        if cap:
            nonsh = 1 - Fr(ball3(wd, cap - 1), ord3)
            good_s = good_s and 35 * girth >= 88 * cap and cap * nonsh * nonsh > theta
        ok(good_s, "sample (d,m)=" + str((dim, wd)))

    # plain maximal K, 6 harmonic radial rows, and capped-75 and 76 tests
    sc18 = ipow(10, 18)

    def up18(x):
        return f_ceil_scale(x, sc18)

    def r_up18(x):
        return Fr(iisqrt(floordiv(x.numerator * sc18 * sc18, x.denominator)) + 1, sc18)

    def log_u1000(num, den):
        grid = 1 << 1000
        a = num - den
        b = num + den
        term = floordiv(a * grid, b)
        lo = 0
        j = 1
        while j <= 799:
            lo += floordiv(2 * term, j)
            term = floordiv(term * a * a, b * b)
            j += 2
        return lo, lo + 2001

    def check_plain_k(b, k_max):
        lo, hi = log_u1000(2, 1)
        k = k_max.bit_length() - 1
        _, top = log_u1000(k_max, 1 << k)
        bot, _ = log_u1000(k_max + 1, 1 << k)
        ok(ipow((h + k) * lo + top, 2) < 417 * 417 * b * lo * lo
           and ipow((h + k) * hi + bot, 2) > 417 * 417 * b * hi * hi,
           "exact max K at b=" + str(b))

    check_plain_k(b_old, 46)
    check_plain_k(b_heat, 6313580258892163414576641048544862448118894674593508080851205)
    check_plain_k(b_new, 29464254355086578459997956284200844583383525946077975945338051447311025760597889436461575183522514870074914989481071064958645280338365051041168534180877725530325794121782359317063663016852721880217180113192385968619)
    ok(834 * 8 * (n_big - 8) > h * n_big and all(u * (h + 1 - u) >= h for u in range(1, 8)),
       "ternary walk min-cut = 2876")

    def weights29(a):
        u = fdiv(1, h + 1 - a)
        for j in range(1, h + 1):
            u = up18(fdiv(u * j, j - a))
        w = [u]
        for j in range(1, h + 1):
            w.append(up18(fdiv(w[-1] * (j - a), j)))
        return w

    def exp_up29(x):
        y = Fr(1)
        z = Fr(1)
        for i in range(1, 25):
            z = fdiv(z * x, i)
            y += z
        return up18(y + fdiv(z, 12))

    def pow_up29(a):
        v = ipow(hh, a.numerator) * ipow(10000, a.denominator)
        lo, hi = 0, ipow(10, 8)
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            if ipow(mid, a.denominator) < v:
                lo = mid
            else:
                hi = mid
        return Fr(hi, 10000)

    def pow_lo29(z, a):
        lo, hi = 10000, 50000
        while lo + 1 < hi:
            mid = (lo + hi) >> 1
            if fpow(Fr(mid, 10000), a.denominator) > fpow(z, a.numerator):
                hi = mid
            else:
                lo = mid
        return Fr(lo, 10000)

    def radius29(b):
        if b < 50:
            rad, dev, l6, a0, x = Fr(156, 1000), Fr(78, 1000), Fr(55, 10000), Fr(97, 100), Fr(1384, 100)
        elif b < 60:
            rad, dev, l6, a0, x = Fr(112, 1000), Fr(51, 1000), Fr(14, 10000), Fr(77, 100), Fr(1579, 100)
        else:
            rad, dev, l6, a0, x = Fr(54, 1000), Fr(2, 100), Fr(5, 100000), Fr(46, 100), Fr(2147, 100)
        assert 6 < x < Fr(417, m) * b and 6 * fdiv(1, b) + Fr(9, m) < Fr(1, 4)
        mm = {2: Fr(1)}
        for nn in range(3, 13):
            cf = fdiv(nn * nn, 4 * (nn - 1) * x)
            if nn == 3:
                tm = Fr(1, 2 * iisqrt(floordiv(x.numerator, x.denominator)))
            else:
                tm = fdiv(mm[nn >> 1] * mm[(nn + 1) >> 1], x)
            mm[nn] = up18(fdiv(tm + cf * mm[nn - 1], 1 - cf))
        ll = {2: up18(fdiv(4 * fpow(2 + r_up18(mm[4]), 2), fpow(x - 2, 2)))}
        for nn in range(3, 7):
            cf = fdiv(nn * nn, 2 * (nn - 1) * x)
            if nn == 3:
                tm = fdiv(ll[2] * r_up18(fdiv(ll[2], x)), 2)
            else:
                tm = fdiv(ll[nn >> 1] * ll[(nn + 1) >> 1], x)
            cc = sum(icomb(nn, i) * (1 << (nn - i)) * mm[nn + i] for i in range(nn + 1))

            def exc(z):
                rem = (1 - cf) * z - tm
                return rem > 0 and fpow(rem, nn) > fpow(cf, nn) * cc * fpow(z, nn - 1)

            lo, hi = 0, ipow(10, 8)
            while lo + 1 < hi:
                mid = (lo + hi) >> 1
                if exc(Fr(mid, ipow(10, 8))):
                    hi = mid
                else:
                    lo = mid
            ll[nn] = Fr(hi, ipow(10, 8))
        assert ll[2] <= rad and ll[6] <= l6 and fdiv(rad + 3 * ll[3], 4) <= dev
        assert Fr(3, 5) * rad + fdiv(4 * (2 + r_up18(mm[4])) * r_up18(dev), 3) <= a0
        return rad, dev, l6, a0

    w_a = weights29(Fr(3, 20))
    pu_a = pow_up29(Fr(3, 20))

    def check_radial29(b, n, j0, clocks, thin, exp_k):
        a = Fr(3, 20)
        frac = Fr(3, 5)
        dv = fdiv(1, b)
        rho = 1 - dv
        u = fdiv(1, 1 + a)
        mu = fdiv(1, 1 - a)
        v = fdiv(1, 1 + 2 * a) - u * u
        c = rho - u
        z = 1 - u - frac * c
        p = up18(fdiv(z * exp_up29(1 - (fdiv(1, a) - 1) * z), a))
        pj = fpow(p, j0)
        alpha = pow_lo29(thin, a)
        ef = fdiv(clocks * thin, pow_lo29(clocks * thin, a))
        mu2 = mu * alpha
        u0 = fdiv(ef * pu_a, hh * (1 - a))
        u1 = fdiv(u0 - fdiv(ef, hh + 1 - a), a) - a * u0
        gv = (4 * dv * mu * mu + fdiv(1, 1 - 2 * a) - mu * mu) * alpha * alpha
        f0 = 2 * mu2 * mu2 * dv * dv
        c0 = mu2 * (1 - 2 * dv) - 1
        sq2 = r_up18(Fr(2)) - Fr(1, sc18)
        move = h * r_up18(2 * dv)
        rad, dev, l6, a0 = radius29(b)
        nu = n * sq2
        p0 = fdiv(mu + fdiv(1, c), rho)
        p1 = fdiv(v, rho * c * c * c * (1 - frac))
        aa0 = Fr(0)
        aa1 = Fr(0)
        for j in range(h, j0 - 1, -1):
            aa0 += up18(w_a[j] * Fr(h - j, j * (h - 1)))
            aa1 += up18(w_a[j] * Fr(h - j, j * j * (h - 1)))
        ws = sum(w_a[:j0])
        price = dv * (p0 * aa0 + p1 * aa1)
        pen = fdiv(2 * w_a[j0] * pj, 1 - p)
        var = f0 + fdiv(gv * u1, ws)
        base = price * (1 - dv * Fr(1, 2)) + pen + 2 * u0 + ws * (r_up18(c0 * c0 + var) - c0)
        lin = ws * r_up18(f0)
        quad = (a0 + dv * Fr(1, 2)) * price + fdiv(3 * mu * (mu - 1) * l6, 8) + dev * ws * (mu2 - 1) * Fr(1, 2)

        def good_k(k):
            ext = nu - move - k * base
            slk = move * Fr(1, 2) - nu * rad * Fr(1, 4) - k * quad
            return slk > 0 and ext > 0 and 4 * slk * ext > dev * fpow(k * lin, 2)

        ok(good_k(exp_k) and not good_k(exp_k + 1),
           "radial (b,n,s)=" + str((b, n, clocks)) + " k=" + str(exp_k))

    for b, n, thin, rows in (
        (b_old, 417, Fr(5, 2), ((2, 84, 2373), (1, 83, 2478))),
        (b_heat, 417, Fr(5, 2), ((2, 67, 92701), (1, 66, 96861))),
        (b_heat, 390, Fr(5, 2), ((2, 93, 1301), (1, 94, 1366))),
        (b_new, 417, Fr(17, 10), ((2, 64, 401868), (1, 63, 418933))),
        (b_new, 390, Fr(17, 10), ((2, 74, 279166), (1, 73, 291821))),
        (b_new, 335, Fr(17, 10), ((2, 94, 4223), (1, 94, 4443))),
    ):
        for clocks, j0, k in rows:
            check_radial29(b, n, j0, clocks, thin, k)

    # Capped-75 and 76 tests
    def doubled29(r, c, t):
        if r == 0:
            return 2 * r_up18(Fr(t))
        if r == 1:
            return 2 * r_up18(Fr(c))
        u, v = Fr(c, r >> 1), Fr(c, r - (r >> 1))
        return r_up18(u) + r_up18(v) - r_up18(u + v) + Fr(1, sc18)

    for t, bd, exps in ((75, 969676, (259, 5171, 7583)), (76, 963352, (461, 5438, 7882))):
        r = t >> 1
        beta = doubled29(r, 2, t)
        beta_lo = beta - Fr(3, sc18)
        prob = Fr(1, 2 * m + 1)
        mass = Fr(0)
        cost = Fr(0)
        for k in range(t):
            cost += prob * min(beta, doubled29(k, 1, t))
            mass += prob
            prob = fdiv(prob * 2 * (m - k), 2 * (m - k) - 1)
        cost += doubled29(t, 1, t) * (1 - mass)
        exc = sum(max(Fr(0), doubled29(i, 2, t) - beta_lo) for i in range(r))
        cost += fdiv(exc, 1 + icomb(m - 2 * (r - 1), 2))
        av = (r_up18(Fr(t)) - Fr(1, sc18)) * (1 - Fr(1, ipow(10, 100)))
        ok(cost < Fr(bd, ipow(10, 7)) and sum((1 << i) * icomb(m, i) for i in range(t)) * ipow(10, 100) < n_big
           and all(n * av > h + Fr(bd * k, ipow(10, 7)) for n, k in zip((335, 390, 417), exps)),
           "capped t=" + str(t))

    # direct (1875), sparse-reader girth>=151 (40B), girth>=7 (13M), and triple sampling (2.7M, 39M)
    cap75 = 75
    vol75 = sum((1 << j) * icomb(m, j) for j in range(cap75))
    target75 = 417 * root_lo(cap75, sc18) * Fr(n_big - vol75, n_big)

    def tri_q(x, y):
        return (root_hi(x, sc18) + root_hi(y, sc18) - root_lo(x + y, sc18)) * Fr(1, 2)

    c4, c5 = Fr(2072, 10000), Fr(1858, 10000)
    ok(tri_q(Fr(1, 2), Fr(1, 2)) < c4 and tri_q(Fr(1, 2), Fr(1, 3)) < c5, "c4, c5 bounds")
    psum = {}
    for kk in (4, 5):
        bd = 0
        for j in range(1, kk):
            cnt = (1 << (j - 1)) * icomb(m - 625, j)
            ch = max(sum(icomb(hv, i) * icomb(625 - hv, kk - i)
                         for i in range((hv + j >> 1) + 1, kk + 1))
                     for hv in range(j + 1, 2 * kk - j))
            bd += cnt * ch
        ok(bd == (925062565 if kk == 4 else 526307851503), "B_" + str(kk) + " exact")
        fails = icomb(1250, kk) - (1 << kk) * (icomb(625, kk) - bd)
        cur = Fr(1)
        tot = Fr(0)
        for rr in range(1251):
            if rr and rr % kk == 0:
                cur *= min(Fr(1), Fr(fails, icomb(1250 - rr + kk, kk)))
            tot += cur
        psum[kk] = tot
    direct = c5 + Fr(1, 1251) * (root_hi(cap75, sc18) - 1 + (1 - c4) * Fr(472, 100) + (c4 - c5) * 41)
    ok(psum[4] < Fr(472, 100) and psum[5] < 41 and direct < Fr(196, 1000)
       and target75 > 2 * m + Fr(392, 1000) * 1875, "direct 1875 test")

    ms = 8 * icomb(m - 72, 3)
    ns = 16 * icomb(m - 143, 4)
    ps = Fr(27, ms)
    ok(ms == 3391067680 and ps > Fr(25, ms + 1) + Fr(18, ns + 1) and ns * ps > 1000
       and 75 * (1 << 17) * ipow(10, 15) < exp_lo_series(500, 20), "sparse counts")
    poss = [(a, floordiv(cap75 - 3 * a, 4)) for a in range(26)]
    c_lst = [min(tri_q(Fr(12, 4 * x + 3 * y), Fr(12, 4 * (a - x) + 3 * (b - y)))
                 for x in range(a + 1) for y in range(b + 1) if 0 < 4 * x + 3 * y < 4 * a + 3 * b)
             for a, b in poss]
    v_lst = [Fr(12, 4 * a + 3 * b) for a, b in poss]
    c_lst = [min(c_lst[:j + 1]) for j in range(26)]
    v_lst = [min(v_lst[:j + 1]) for j in range(26)]
    f_lst = [root_hi(cap75, sc18), Fr(2)] + [
        tri_q(Fr(4, j >> 1), Fr(4, j - (j >> 1))) for j in range(2, 18)]
    ok(v_lst[25] == Fr(3, 25) and all(fj >= c_lst[25] for fj in f_lst), "mixed shells")
    mass = fdiv(1, exp_lo_series(27, 119))
    var = v_lst[25] + Fr(1, ipow(10, 15))
    for j in range(25):
        var += (v_lst[j] - v_lst[25]) * mass
        mass *= Fr(27 * ms, (j + 1) * (ms - 27))
    cost2 = 2 * (ps * c_lst[25] + sum(c_lst[j] - c_lst[25] for j in range(25)) * Fr(1, ms + 1)
                 + sum(f_lst[j] - c_lst[25] for j in range(18)) * Fr(1, ns + 1))
    margin40 = target75 - 2 * 417 * root_hi(var, sc18) - 2 * m * root_hi(1 + 2 * var, sc18)
    ok(var < Fr(123372, 1000000) and cost2 < Fr(2635, ipow(10, 12))
       and margin40 > 107 and margin40 > 40000000000 * cost2, "40B girth>=151 test")

    # 13M girth>=7 cone test
    h3 = 8 * icomb(m, 3)
    p3 = Fr(1000, h3)
    alp3 = Fr(6 * h3, ipow(2 * m, 3))
    dl = Fr(10000, 740529)
    var3 = Fr(998, 1000) * (1 - fpow(1 - dl, 6) - 24 * (1 - alp3) * dl) * fdiv(1, alp3)
    mv3 = 6 * dl - var3 + Fr(1, ipow(10, 30))
    ed3 = Fr(1004, 1000) * 14 * dl - 2 * var3 + Fr(2, ipow(10, 30))
    mg3 = 417 * (root_lo(2, sc18) * Fr(799, 800) - 2 * root_hi(mv3, sc18)) - 2 * m * root_hi(ed3, sc18)
    ok(h3 == 3956478688 and mg3 > Fr(667, 100) > 2 * p3 * 13000000, "13M girth>=7 test")

    # Repeated triple-destination sampling: 2.7M (rank-1) and 39M (girth>=7) at b=74.0529
    r_tri = 1 - Fr((m - 1) * (m - 2), m * m)
    ok(13 * 2 < 3 * 9 and 2 * icomb(4, 3) == 8 and fpow(Fr(46, 5) - 6 - Fr(1, 3), 2) > 8,
       "rank-1 triple multiplicity <= 8 and RMS bound")
    for tags, h_s, k_s, goal in ((8, 900, 2700000, 10), (1, 650, 39000000, 13)):
        e_s = Fr(2 if tags == 8 else 0, m - 2)
        f_s = r_tri + (1 - r_tri) * e_s
        hs_val = (1 - e_s) * 8 * icomb(m, 3)
        ps_val = fdiv(h_s, hs_val)
        infl = 1 + Fr(31, 10 * h_s)
        vs = (1 - Fr(2, h_s)) * (1 - fpow(1 - dl, 6) - (Fr(46, 5) * f_s - Fr(57, 10) * r_tri) * dl)
        mvs = 6 * dl * fdiv(1, 1 - e_s) - vs + Fr(1, ipow(10, 30))
        sts = infl * (12 * fdiv(1, 1 - e_s) + 2) * dl - 2 * vs + Fr(2, ipow(10, 30))
        mgs = 417 * (root_lo(2, sc18) * Fr(799, 800) - 2 * root_hi(mvs, sc18)) - 2 * m * root_hi(sts, sc18)
        ok(hs_val.denominator == 1 and (1 << h_s) > ipow(10, 30)
           and 6 - 15 * dl - 24 * f_s * fdiv(1, 1 - e_s) > Fr(57, 10)
           and 6 * e_s * fdiv(1, 1 - e_s) + 15 * dl + 24 * f_s * fdiv(1, 1 - e_s) < Fr(1, 3)
           and fdiv(hs_val, hs_val - 1) + fdiv(3, (hs_val - 1) * ps_val) < infl
           and mgs > goal > 2 * tags * ps_val * k_s,
           "triple sampling k=" + str(k_s) + " (tags=" + str(tags) + ")")
    mark("[II.4]")


# =====================================================================
# Part III -- Multi-hop lookup circuits, query-moving involutions,
#             and shared-record decoding
# =====================================================================

def verify_part_III_1():
    section("[III.1] Separate recodings, control entropy, and query-moving involutions")

    # 109 full-cover families against all 8! binary 3-cell bank permutations
    def incl_cols(d):
        return [sum(1 << (s - 1) for s in range(1, 1 << d) if s & (1 << i)) for i in range(d)]

    tally = [0] * 128
    for f in permutations(range(8)):
        out = [0, 0, 0]
        for j in range(3):
            for x in range(8):
                out[j] |= f[x] ^ f[x ^ (1 << j)]
        acc = 0
        for s in range(1, 8):
            if all((s & (1 << j)) or not (out[j] & s) for j in range(3)):
                acc |= 1 << (s - 1)
        tally[acc] += 1
    cols3 = incl_cols(3)
    fam3 = 0
    f3_ok = True
    for m in range(1, 128):
        c = [v & m for v in cols3]
        if not all(c):
            continue
        terms = []
        for b in set(c):
            larger = sum(1 for a in c if a != b and (a & b) == b)
            terms.extend([ifact(1 << c.count(b))] * (1 << larger))
        if sum(cnt for nm, cnt in enumerate(tally) if (nm & m) == m) != iprod(terms):
            f3_ok = False
        fam3 += 1
    ok(f3_ok and fam3 == 109, "109 full-cover families vs all 8! permutations")

    # 32767 support families on 4 cells
    cols4 = incl_cols(4)
    sc_ok = True
    sc_cnt = 0
    for m in range(1, 1 << 15):
        c = [x & m for x in cols4]
        pred = [sum(1 << i for i, u in enumerate(c) if u and (u & v) == u) for v in c]
        used = 0
        z = c.count(0)
        for j, p in enumerate(pred):
            for i in range(4):
                pr = (1 << i) | (1 << j)
                if i != j and (p & (1 << i)) and not (used & pr):
                    used |= pr
        t = used.bit_count() >> 1
        if (m.bit_count() << (2 * t + z)) > 16 * (1, 3, 9)[t]:
            sc_ok = False
        cov = used
        for j in range(4):
            if not c[j] or c.count(c[j]) > 1:
                cov |= 1 << j
        if cov.bit_count() > 4 * t + z:
            sc_ok = False
        if not all((cov & (1 << j)) or (p & ~cov) == (1 << j) for j, p in enumerate(pred)):
            sc_ok = False
        order = sorted(range(4), key=lambda j: c[j].bit_count())
        kraft = 0
        smallest = 4
        for s in range(1, 16):
            if not (m & (1 << (s - 1))):
                continue
            frc = 0
            earlier = 0
            degs = []
            for j in order:
                if pred[j] & earlier:
                    if not (s & (1 << j)):
                        sc_ok = False
                    frc += 1
                if s & (1 << j):
                    earlier |= 1 << j
                    degs.append((pred[j] & s).bit_count())
            kraft += 1 << frc
            smallest = min(smallest, min(degs))
            if (sum(1 for v in degs if v >= 2) > 2 * frc
                    or 2 * sum(1 for v in degs if v >= 3) > 3 * frc
                    or 3 * sum(1 for v in degs if v >= 4) > 4 * frc):
                sc_ok = False
        if kraft > 16 or m.bit_count() > (1 << (4, 4, 2, 1, 1)[smallest]):
            sc_ok = False
        sc_cnt += 1
    ok(sc_ok and sc_cnt == 32767, "32767 support families and Kraft bounds")

    # reverse differentiation and variation mask
    def rev_occ(s, anchor, sq):
        val = [0] * 8 + [1]
        gates = []
        def gt(i, j, is_and):
            gates.append((i, j, is_and))
            val.append((val[i] & val[j]) if is_and else (val[i] ^ val[j]))
            return len(val) - 1
        unm = 8
        for col in (0, 1):
            zs = os = 8
            for j in range(4):
                if (s >> j) & 1:
                    x = 2 * j + col
                    os = gt(os, x, True)
                    zs = gt(zs, gt(8, x, False), True)
            unm = gt(unm, gt(zs, os, False), True)
        root = gt(2 * anchor, gt(8, unm, False), False)
        if sq:
            root = gt(root, root, True)
        grad = [0] * len(val)
        grad[root] = 1
        for k in range(len(gates) - 1, -1, -1):
            i, j, is_and = gates[k]
            g = grad[9 + k]
            grad[i] ^= (g & val[j]) if is_and else g
            grad[j] ^= (g & val[i]) if is_and else g
        return sum(1 << j for j in range(4) if j == anchor or grad[2 * j])

    rec_ok = True
    rec_cnt = 0
    for a in product(range(4), repeat=4):
        s = sum(1 << j for j in set(a))
        if rev_occ(s, a[0], False) != s or rev_occ(s, a[0], True) != (1 << a[0]):
            rec_ok = False
        for x in range(16):
            hv = (x & s) not in (0, s)
            fx = x ^ (15 if hv else 0)
            y0 = sum(((x >> i) & 1) << j for j, i in enumerate(a))
            y1 = sum(((fx >> i) & 1) << j for j, i in enumerate(a))
            if ((fx & s) not in (0, s)) != hv:
                rec_ok = False
            for y in range(16):
                gy = y ^ (15 if y not in (0, 15) else 0)
                if (gy == y1) != (y == y0):
                    rec_ok = False
                rec_cnt += 1
    ok(rec_ok and rec_cnt == 65536, "65536 variation-mask & reverse-diff checks")
    code4 = (0, 109, 182, 219)
    ok(code4[1] ^ code4[2] == code4[3] and min(z.bit_count() for z in code4[1:]) == 5
       and all(((x ^ (code4[x & 3] << 2)) ^ ((x ^ dl) ^ (code4[(x ^ dl) & 3] << 2))).bit_count() >= 6
               for x in range(1024) for dl in (1, 2, 3)),
       "1024-input packet shear involution")

    # transposed moment tree, 3-stage reversible recoding, fixed-key diff maxima
    tbl4 = make_gf2_table(7)
    tbl16 = make_gf2_table(19)
    tbl64 = make_gf2_table(67)

    def mon(x, n, tbl):
        acc = 1
        for _ in range(n):
            acc = tbl[acc][x]
        return acc

    def conv4(a, b, prec):
        out = [0] * prec
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                if i + j < prec:
                    out[i + j] ^= tbl4[x][y]
        return out

    def eval_dir4(coeffs, x):
        out = 0
        for a in reversed(coeffs):
            out = tbl4[out][x] ^ a
        return out

    def eval_tr4(points, coeffs):
        cap = len(coeffs)
        lvls = [[[1, x][:cap] for x in points]]
        while len(lvls[-1]) > 1:
            row = lvls[-1]
            lvls.append([conv4(a, b, cap) for a, b in zip(row[::2], row[1::2])])
        rem = lvls[-1][0][:]
        rem[0] = 0
        inv = [1] + [0] * (cap - 1)
        for _ in range((cap - 1).bit_length()):
            fac = rem[:]
            fac[0] ^= 1
            inv = conv4(inv, fac, cap)
            rem = conv4(rem, rem, cap)
        def pull(dual, other):
            return conv4(dual[::-1], other, cap)[::-1]
        duals = [pull(coeffs, inv)]
        for row in reversed(lvls[:-1]):
            duals = [pull(duals[i >> 1], row[i ^ 1]) for i in range(len(row))]
        return [p[0] for p in duals]

    tr_ok = True
    tr_cnt = 0
    for pts in product(range(4), repeat=4):
        for n in range(1, 5):
            p = [(i + 1) & 3 for i in range(n)]
            p[-1] = 2
            if eval_tr4(pts, p) != [eval_dir4(p, x) for x in pts]:
                tr_ok = False
            tr_cnt += 1
    ok(tr_ok and tr_cnt == 1024, "1024 transposed moment-tree evaluations")

    def syn20(words, width, shift):
        lo = hi = 0
        for i, w in enumerate(words[:width]):
            x = ((w & 3) | ((w >> 6) << 2)) if shift == 0 else ((w >> shift) & 3)
            lo ^= x
            hi ^= tbl64[x][i]
        return lo | (hi << 6)

    def key_tab20(key, lead):
        coeff = [0] + [(key >> (2 * j)) & 3 for j in range(6)]
        return [mon(x, lead, tbl4) ^ eval_dir4(coeff, x) for x in range(4)]

    def recode20(words, width, inverse=False):
        stages = ((0, 15, 2, 4), (2, 183, 4, 0), (4, 15, 2, 0))
        keys = []
        ws = words[:]
        for fixed, lead, i, j in (stages[::-1] if inverse else stages):
            key = syn20(ws, width, fixed)
            keys.append(key)
            vals = key_tab20(key, lead)
            if inverse:
                i, j = j, i
            ws = [v ^ (vals[(v >> j) & 3] << i) for v in ws]
            ws = [v ^ (vals[(v >> i) & 3] << j) for v in ws]
        return ws, tuple(keys[::-1] if inverse else keys)

    bank = [(x * 73) & 255 for x in range(16)]
    ap = [(i * i + 3) & 15 for i in range(16)]
    qs = [(5 * j + (j >> 1)) & 15 for j in range(16)]
    dest = [ap[i] for i in qs]
    wds = bank + [bank[i] for i in dest]
    p20_ok = True
    p20_cnt = 0
    for width in (16, 32):
        coded, keys = recode20(wds, width)
        if not all(coded[i] == coded[j + 16] for j, i in enumerate(dest)):
            p20_ok = False
        if recode20(coded, width, True) != (wds, keys):
            p20_ok = False
        for cnt in (1, 2):
            for pos in combinations(range(width), cnt):
                for bit in (range(8) if cnt == 1 else (0, 3)):
                    ch = wds[:]
                    for i in pos:
                        ch[i] ^= 1 << ((bit + i) & 7)
                    if width == 16:
                        ch[16:] = [ch[i] for i in dest]
                    nw, nkeys = recode20(ch, width)
                    rel1 = tuple(ch[i] == ch[j + 16] for j, i in enumerate(dest))
                    rel2 = tuple(nw[i] == nw[j + 16] for j, i in enumerate(dest))
                    if nkeys == keys or rel1 != rel2 or recode20(nw, width, True) != (ch, nkeys):
                        p20_ok = False
                    p20_cnt += 1
    ok(p20_ok and p20_cnt == 1616, "1616 reversible 3-stage bank perturbations")

    ps16 = [[mon(z, 5, tbl16) ^ tbl16[ky][z] for z in range(16)] for ky in (0, 1)]
    qs16 = [[mon(z, 13, tbl16) ^ tbl16[ky][z] for z in range(16)] for ky in (0, 1)]
    maps16 = {}
    bij16 = True
    for a, b, c in product((0, 1), repeat=3):
        outs = []
        for x, y, z in product(range(16), repeat=3):
            u = y ^ ps16[a][z]
            v = z ^ ps16[a][u] ^ qs16[b][x]
            w = x ^ qs16[b][v]
            ell = u ^ ps16[c][w]
            mv = w ^ ps16[c][ell]
            outs.append((mv << 8) | (ell << 4) | v)
        if len(set(outs)) != 4096:
            bij16 = False
        maps16[(a, b, c)] = outs
    max_d = [0, 0, 0]
    for i, j in combinations(maps16, 2):
        stg = next(k for k in range(3) if i[k] != j[k])
        diffs = Counter(x ^ y for x, y in zip(maps16[i], maps16[j]))
        max_d[stg] = max(max_d[stg], max(diffs.values()))
    ok(bij16 and max_d == [16, 32, 64], "fixed-key difference maxima [16,32,64]")

    # separate TwoHopEq classification, (5,3) swap & 3-cycle spectra, F_8 moments
    def gather2(wd, ctrl):
        return ((wd >> (ctrl & 1)) & 1) + (((wd >> (ctrl >> 1)) & 1) << 1)

    tab21 = {(a, x, q): gather2(gather2(x, a), q) for a, x, q in product(range(4), repeat=3)}
    tabs2 = tuple(product(range(4), repeat=4))
    totab21 = 0
    feas21 = []
    for phi in permutations(range(4)):
        lft = [[u for u in tabs2 if all((tab21[(a, x, 2)] == y) == (tab21[(a, u[x], 2)] == phi[y])
                                        for x, y in product(range(4), repeat=2))] for a in range(4)]
        rgt = [[w for w in tabs2 if all((tab21[(2, x, q)] == y) == (tab21[(2, phi[x], q)] == w[y])
                                        for x, y in product(range(4), repeat=2))] for q in range(4)]
        if all(lft + rgt):
            feas21.append(phi)
            totab21 += iprod(len(z) for z in lft + rgt)
    ok(totab21 == 8192 and feas21 == [(0, 1, 2, 3), (3, 2, 1, 0)],
       "TwoHopEq separate recoding rigidity (8192 tuples, 2 perms)")

    def mod101_rank(rows):
        piv = {}
        for row in rows:
            v = [x % 101 for x in row]
            for i in range(len(v)):
                if not v[i]:
                    continue
                if i in piv:
                    vi = v[i]
                    v = [(a - vi * b) % 101 for a, b in zip(v, piv[i])]
                else:
                    inv = next(a for a in range(1, 101) if (a * v[i]) % 101 == 1)
                    piv[i] = [(a * inv) % 101 for a in v]
                    break
        return len(piv)

    perms5 = list(permutations(range(5)))
    diag5 = []
    sp_ok = True
    for lam in product(range(6), repeat=3):
        if sum(lam) != 5 or lam != tuple(sorted(lam, reverse=True)):
            continue
        wds5 = [w for w in product(range(3), repeat=5) if tuple(w.count(a) for a in range(3)) == lam]
        eig = (sum(x * x for x in lam) - 10
               + sum(lam[a] - lam[b] for a in range(3) for b in range(a + 1, 3)))
        cols_l = tuple(sum(1 for t in lam if t > j) for j in range(lam[0]))
        three = (icomb(5, 2) + 2 * sum(icomb(t, 3) for t in lam + cols_l)
                 - sum((r - 1) * (cols_l[j] - 1) for r in lam for j in range(r)))
        vecs = []
        for w in wds5:
            rw = [[i for i in range(5) if w[i] == a] for a in range(3)]
            cs = [tuple(r[j] for r in rw if j < len(r)) for j in range(lam[0])]
            if any(tuple(sorted(c)) != c for c in cs):
                continue
            cf = Counter()
            for repl in product(*(permutations(c) for c in cs)):
                v = list(w)
                par = 0
                for col, p in zip(cs, repl):
                    for i, j in zip(col, p):
                        v[i] = w[j]
                    par += sum(1 for ii, x in enumerate(p) for y in p[ii + 1:] if x > y)
                cf[tuple(v)] += -1 if (par & 1) else 1
            sw = Counter()
            tc = Counter()
            rs = Counter()
            for z, hv in cf.items():
                for i, j in product(range(5), repeat=2):
                    t = list(z)
                    t[i], t[j] = t[j], t[i]
                    sw[tuple(t)] += hv
                for i, b in enumerate(z):
                    for j, p in product(range(i), repeat=2):
                        t = list(z)
                        t[i], t[j] = t[j], t[i]
                        t[i], t[p] = t[p], t[i]
                        tc[tuple(t)] += hv
                    for a in range(b):
                        rs[(a, b, z[:i] + (a,) + z[i + 1:])] += hv
            if (any(rs.values())
                    or not all(sw[z] == eig * cf[z] for z in wds5)
                    or not all(tc[z] == three * cf[z] for z in wds5)):
                sp_ok = False
            vecs.append(cf)
        if mod101_rank(tuple(v[z] for z in wds5) for v in vecs) != len(vecs):
            sp_ok = False
        diag5.append((eig, three, len(vecs)))
    ok(sp_ok and diag5 == [(1, 6, 5), (5, 10, 6), (9, 6, 5), (15, 15, 4), (25, 30, 1)],
       "swap and 3-cycle spectra at (m,k)=(5,3)")

    # Forward moment error detection (3060 pairs, 5040 triples) and F_8 interpolation
    def bin_poly_mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            b >>= 1
        return out

    tbl8 = make_gf2_table(11)
    ok(all(len(set(row)) == 8 for row in tbl8[1:]), "F_8 table invertible")
    c2 = sum(1 for i, j in permutations(range(4), 2) for a, b in product(range(16), repeat=2)
             if (a or b) and ((a ^ b) or (bin_poly_mul(a, i) ^ bin_poly_mul(b, j))))
    sqs = [bin_poly_mul(i, i) for i in range(4)]
    c3 = sum(1 for i, j, k in permutations(range(4), 3)
             for a, b in product(range(1, 16), repeat=2)
             if (a ^ b) and ((bin_poly_mul(i, a) ^ bin_poly_mul(j, b) ^ bin_poly_mul(k, a ^ b))
                             or (bin_poly_mul(sqs[i], a) ^ bin_poly_mul(sqs[j], b)
                                 ^ bin_poly_mul(sqs[k], a ^ b))))
    ok(c2 == 3060 and c3 == 5040, "forward-moment 2- and 3-error detection")

    # duplicate & anchor cycles, quantile trees, involution, orientation invariance
    def firsts24(blk, anc):
        seen = {}
        for j, x in enumerate(blk):
            if x not in anc and x not in seen:
                seen[x] = j
        return seen

    def cyc_tab24(refs, x, d):
        if x is None:
            return refs
        far = [z for z in refs if 4 * (z ^ x).bit_count() >= d]
        return (x, far[0]) + tuple(z for z in refs if z not in far[:2]) + (far[1],)

    def rewrite24(q, y, mem, refs, d, flags, step):
        anc = {z: h for h, grp in enumerate(refs) for z in grp}
        fst = firsts24(q, anc)
        dst = list(q)
        pl = list(y)
        for j, val in enumerate(q):
            if val not in anc and fst[val] == j:
                continue
            h = anc[val] if val in anc else fst[val]
            x = q[h] if (h < j and fst.get(q[h]) == h) else None
            cyc = cyc_tab24(refs[h], x, d)
            if (flags >> j) & 1:
                to = cyc[(cyc.index(val) + step) % len(cyc)]
                old = y[h] if x == val else mem[val]
                nw = y[h] if x == to else mem[to]
                dst[j] = to
                pl[j] ^= old ^ nw
        return tuple(dst), tuple(pl)

    refs4 = ((0, 3, 15, 12), (1, 2, 14, 13), (4, 7, 11, 8))
    mem4 = tuple((z ^ (z >> 2)) & 3 for z in range(16))
    inv_ok = True
    inv_cnt = 0
    for q in product((0, 1, 3, 5, 6, 9, 10, 14), repeat=3):
        y = tuple(mem4[x] for x in q)
        for fl in (0, 2, 4, 6):
            a1, b1 = rewrite24(tuple(x ^ 15 for x in q) if (q[0] & 1) else q, y,
                               tuple(reversed(mem4)) if (q[0] & 1) else mem4,
                               refs4, 4, fl & ~1, 1 - 2 * (q[0] & 1))
            m1 = mem4 if (q[0] & 1) else tuple(reversed(mem4))
            if not (q[0] & 1):
                a1 = tuple(x ^ 15 for x in a1)
            if not all(m1[x] == bv for x, bv in zip(a1, b1)):
                inv_ok = False
            f2 = a1[0] & 1
            a2, b2 = rewrite24(tuple(x ^ 15 for x in a1) if f2 else a1, b1,
                               tuple(reversed(m1)) if f2 else m1,
                               refs4, 4, fl & ~1, 1 - 2 * f2)
            m2 = m1 if f2 else tuple(reversed(m1))
            if not f2:
                a2 = tuple(x ^ 15 for x in a2)
            if (a2, b2, m2) != (q, y, mem4):
                inv_ok = False
            inv_cnt += 1
    ok(inv_ok and inv_cnt == 2048, "2048 TwoHopEq query-moving involutions")

    run_ok = True
    for n in range(1, 12):
        hist = Counter()
        for x in range(1 << n):
            y = x
            rem = x >> 1
            while rem:
                y ^= rem
                rem >>= 1
            hist[(x.bit_count(), y.bit_count())] += 1
        for j in range(1, n + 1):
            r = (j + 1) >> 1
            for v in range(1, n + 1):
                if hist[(j, v)] != icomb(v - 1, r - 1) * icomb(n - v, j - r):
                    run_ok = False
    ok(run_ok, "prefix-XOR run-count formula (n=1..11)")

    ori_ok = True
    ori_cnt = 0
    b16 = tuple(range(16))
    for fl in range(256):
        q = tuple((x ^ 15) if ((fl >> x) & 1) else x for x in range(8))
        def swp(x, flags):
            lb = min(x, x ^ 15)
            return (x ^ 15) if (lb and ((flags >> (lb >> 1)) & 1)) else x
        def ori(a, z):
            fg = sum(((z[j] >> 3) << i) for i, j in enumerate((1, 2, 4, 6)))
            return tuple(a[swp(x, fg)] for x in range(16))
        can = ori(b16, q)
        for fg in range(16):
            dst = tuple(swp(x, fg) for x in q)
            nw = tuple(b16[swp(x, fg)] for x in range(16))
            if (tuple(nw[x] for x in dst) != tuple(b16[x] for x in q)
                    or ori(nw, dst) != can
                    or sum((x ^ z).bit_count() for x, z in zip(q, dst)) < 4 * fg.bit_count()):
                ori_ok = False
            ori_cnt += 1
    ok(ori_ok and ori_cnt == 4096, "4096 interval-orientation invariance checks")
    mark("[III.1]")


def verify_part_III_2():
    section("[III.2] Shared-record unique decoding and iterated-log min-entropy")

    def t4(g, x, y):
        return (g >> ((x << 1) | y)) & 1

    # fork uniqueness (64) and unary chains (64)
    uniq = 0
    fk_ok = True
    for f, g, h, tgt in product(range(16), range(16), range(4), range(2)):
        good = []
        for x, y, z in product(range(2), repeat=3):
            a, b = t4(f, x, y), (h >> z) & 1
            if t4(g, a, b) == tgt:
                good.append((x, y, z, a, b))
        if len(good) != 1:
            continue
        uniq += 1
        x, y, z, a, b = good[0]
        if (h not in (1, 2)
                or [(i, j) for i, j in product(range(2), repeat=2) if t4(g, i, j) == tgt] != [(a, b)]
                or [(i, j) for i, j in product(range(2), repeat=2) if t4(f, i, j) == a] != [(x, y)]):
            fk_ok = False
    chains = 0
    for gates in product(range(16), repeat=3):
        flips = []
        bad = False
        for side in product(range(2), repeat=3):
            res = []
            for x in (0, 1):
                for gt, sb in zip(gates, side):
                    x = t4(gt, x, sb)
                res.append(x)
            if res[0] == res[1]:
                bad = True
                break
            flips.append(res[0])
        if not bad:
            chains += 1
            if (not all(g in (3, 6, 9, 12) for g in gates)
                    or not all(fl == (sum(t4(g, 0, x) for g, x in zip(gates, side)) & 1)
                               for side, fl in zip(product(range(2), repeat=3), flips))):
                fk_ok = False
    ok(fk_ok and uniq == 64 and chains == 64, "64 unique forks and 64 unary chains")

    # 65536 four-bit entropy inequalities (10 equalities)
    costs = [self_product(t) * self_product(4 - t) for t in range(5)]
    full16 = [self_product(t) * self_product(16 - t) for t in range(17)]
    blks = [sum(1 << x for x in range(16) if ((x >> i) & 1, (x >> j) & 1) == (a, b))
            for i, j in combinations(range(4), 2) for a, b in product(range(2), repeat=2)]
    eq_cnt = 0
    ent_ok = True
    for z in range(1 << 16):
        p = iprod(costs[(z & b).bit_count()] for b in blks)
        q3 = ipow(full16[z.bit_count()], 3)
        if p > q3:
            ent_ok = False
        elif p == q3:
            eq_cnt += 1
    ok(ent_ok and eq_cnt == 10, "65536 four-bit entropy checks (10 equalities)")

    # random independent set bound on all 5789 labeled triangle-free graphs on 6 vertices
    pairs6 = tuple(combinations(range(6), 2))
    tf_cnt = 0
    tf_ok = True
    for msk in range(1 << 15):
        adj = [0] * 6
        tri = False
        for bit, (i, j) in enumerate(pairs6):
            if not ((msk >> bit) & 1):
                continue
            if adj[i] & adj[j]:
                tri = True
                break
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        if tri:
            continue
        tf_cnt += 1
        delta = max(2, max(x.bit_count() for x in adj))
        ell = delta.bit_length() - 1
        icnt = isz = 0
        for sub in range(64):
            if all(not ((sub >> i) & 1) or not (sub & adj[i]) for i in range(6)):
                icnt += 1
                isz += sub.bit_count()
        if 16 * delta * isz < 6 * ell * icnt:
            tf_ok = False
    ok(tf_ok and tf_cnt == 5789, "all 5789 triangle-free graphs on 6 vertices")

    # two-bit-step grafting and exact subcube property on both 4-leaf tree shapes
    def gt16(tb, x, y):
        z = 0
        for i in range(4):
            if (tb >> i) & 1:
                z |= (x if (i & 2) else ~x) & (y if (i & 1) else ~y)
        return z & 65535

    def join16(lft, rgt):
        return {gt16(tb, x, y) for x, y, tb in product(lft, rgt, range(16))}

    a, b, c, d = [{sum(1 << w for w in range(16) if w & (1 << i))} for i in range(4)]
    fs = join16(join16(a, b), join16(c, d)) | join16(join16(join16(a, b), c), d)
    pts16 = [(1 << x) | (1 << y) for x, y in combinations(range(16), 2) if (x ^ y).bit_count() >= 3]
    ints16 = [sum(1 << z for z in range(16) if z not in (x, y) and not ((z ^ x) & (z ^ y)))
              for x, y in combinations(range(16), 2) if (x ^ y).bit_count() >= 3]
    sub_ok = True
    for fv in fs:
        for ep, intr in zip(pts16, ints16):
            if (fv & ep) == ep and not (fv & intr):
                sub_ok = False
            if not (fv & ep) and not ((~fv) & intr):
                sub_ok = False
        for wd in (2, 3):
            for bs in combinations(range(4), wd):
                m = sum(1 << i for i in bs)
                pos = sum(1 << w for w in range(16) if (w & m) == m)
                neg = sum(1 << w for w in range(16) if not (w & m))
                if (fv & ~(pos | neg)) or not ((fv & pos) and (fv & neg)):
                    continue
                if wd != 2 or not all((fv >> (w ^ m)) & 1 for w in range(16) if (fv >> w) & 1):
                    sub_ok = False
    ok(sub_ok, "two-bit-step grafting and subcube property on all 4-leaf trees")

    # D=4 two-hop bad-row and prefix-trigger checks + volume bounds
    alpha4 = (0, 3, 5, 6)
    mass4 = Counter()
    bad_ok = True
    for ap, xp in product(product(range(4), repeat=4), repeat=2):
        fv = tuple(alpha4[xp[ap[i]]] for i in range(4))
        mass4[sum(1 for v in fv if v == 0)] += 1
        bad = set()
        for i, j in combinations(range(4), 2):
            if (i ^ j).bit_count() + (fv[i] ^ fv[j]).bit_count() <= 2:
                bad.add(i)
                bad.add(j)
        if len(bad) != sum(1 for v in fv if fv.count(v) > 1):
            bad_ok = False
    for k in range(5):
        pred = sum(icomb(4, b) * ipow(3, 4 - b) * icomb(4, k) * ipow(b, k) * ipow(4 - b, 4 - k)
                   for b in range(5))
        if pred != mass4[k]:
            bad_ok = False
    ok(bad_ok, "D=4 nested binomial and bad-row multiplicity")
    hits1 = 0
    pref_ok = True
    for q, ap, x, y in product(product(range(2), repeat=2), product(range(2), repeat=2),
                               product(range(4), repeat=2), product(range(4), repeat=2)):
        trig = (q == (0, 0) and ap[0] == 0 and x[0] == 0)
        orig = (y == tuple(x[ap[i]] for i in q))
        rew = (y == (0, 0)) if trig else orig
        if orig != rew:
            pref_ok = False
        if trig and orig:
            hits1 += 1
    ok(pref_ok and hits1 == 8, "d=1 prefix indicator (8 accepting hits)")
    ok(all(sum(icomb(n, j) for j in range((dv >> 6) + 1)) <= (1 << (dv >> 2))
           for dv in (64, 128, 256, 512, 1024, 2048) for n in (dv, 2 * dv)),
       "Hamming-ball volume bound d=64..2048")
    ok(all(ipow(sum(icomb(dv, j) for j in range(3)) * sum(icomb(2 * dv, j) for j in range(3)), 6)
           <= (1 << dv) for dv in (256, 512, 1024, 2048)),
       "light-bad exponential moment bound")
    mark("[III.2]")


def main():
    self_audit()
    verify_part_I_1()
    verify_part_I_2()
    verify_part_I_3()
    verify_part_I_4()
    verify_part_II_1()
    verify_part_II_2()
    verify_part_II_3()
    verify_part_II_4()
    verify_part_III_1()
    verify_part_III_2()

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
