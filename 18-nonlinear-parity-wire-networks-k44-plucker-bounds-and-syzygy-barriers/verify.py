#!/usr/bin/env python3
"""Exact verifier for the monograph

  Nonlinear Parity-Cancelling Wire Networks on K_{4,4}, Coupled Pluecker
  Word-Space Lower Bounds, Ternary Cut-Slack Gaps, and Quadratic Syzygy
  Barriers.

Run:  python3 -B -W error verify.py

Pure Python 3 standard library.  Zero-float policy: the abstract syntax tree
of this file is audited before anything else runs.  The audit rejects float
and complex literals, true division, the names float and complex, every
attribute of the math module outside an integer whitelist, two-argument pow,
negative literal exponents, and non-whitelisted imports.  All arithmetic is
over the integers, the rationals (fractions.Fraction), or finite fields.
"""

import ast
import sys
import tokenize


ALLOWED_IMPORTS = {"ast", "sys", "tokenize", "time", "math", "fractions",
                   "itertools", "collections", "functools"}
MATH_WHITELIST = {"comb", "factorial", "gcd", "isqrt", "prod", "lcm"}
BANNED_NAMES = {"float", "complex"}
TIME_WHITELIST = {"perf_counter_ns"}


def self_audit():
    path = __file__
    with open(path, "rb") as fh:
        raw = fh.read()
    source = raw.decode("utf-8")
    tree = ast.parse(source, filename=path)
    bad = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(("float/complex literal", node.lineno))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(("true division", node.lineno))
        if isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append(("true division (augmented)", node.lineno))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            r = node.right
            if isinstance(r, ast.UnaryOp) and isinstance(r.op, ast.USub):
                bad.append(("negative literal exponent", node.lineno))
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            bad.append(("banned name " + node.id, node.lineno))
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math" and node.attr not in MATH_WHITELIST:
                bad.append(("math." + node.attr, node.lineno))
            if node.value.id == "time" and node.attr not in TIME_WHITELIST:
                bad.append(("time." + node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    bad.append(("import " + alias.name, node.lineno))
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod not in ALLOWED_IMPORTS:
                bad.append(("from-import " + str(node.module), node.lineno))
            if mod == "math":
                for alias in node.names:
                    if alias.name not in MATH_WHITELIST:
                        bad.append(("from math import " + alias.name, node.lineno))
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == "pow" and len(node.args) != 3:
                bad.append(("two-argument pow", node.lineno))
    tokens = 0
    with open(path, "rb") as fh:
        for tok in tokenize.tokenize(fh.readline):
            if tok.type == tokenize.NUMBER:
                tokens += 1
                s = tok.string.lower()
                if s.startswith(("0x", "0o", "0b")):
                    continue
                if any(ch in s for ch in ".ej"):
                    bad.append(("non-integer numeric token " + tok.string, tok.start[0]))
    if bad:
        for what, line in bad:
            print("ZERO-FLOAT AUDIT VIOLATION: %s at line %d" % (what, line))
        sys.exit(2)
    return nodes, tokens


AUDIT_NODES, AUDIT_TOKENS = self_audit()

import time
from fractions import Fraction
from math import comb, factorial, gcd, isqrt, prod
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter


class VerificationError(Exception):
    pass


def check(cond, msg):
    if not cond:
        raise VerificationError(msg)


# ---------------------------------------------------------------------------
# Generic exact helpers
# ---------------------------------------------------------------------------

def gf2_rank(vectors):
    """Rank over GF(2) of integers read as bit vectors."""
    piv = {}
    for v in vectors:
        while v:
            h = v.bit_length()
            p = piv.get(h)
            if p is None:
                piv[h] = v
                break
            v ^= p
    return len(piv)


def sign_q_sqrt(x, y, s):
    """Exact sign of x + y*sqrt(s) for rationals x, y and a non-square s>0."""
    x = Fraction(x)
    y = Fraction(y)
    if x >= 0 and y >= 0:
        return 0 if (x == 0 and y == 0) else 1
    if x <= 0 and y <= 0:
        return -1
    lhs = x * x
    rhs = y * y * s
    if x > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)


def ceil_log2(r):
    """Least w >= 0 with 2**w >= r, for an integer r >= 1."""
    check(r >= 1, "ceil_log2 domain")
    return (r - 1).bit_length()


# ---------------------------------------------------------------------------
# Part I.  Rectangles, exact ranks, and the B = 6 networks
# ---------------------------------------------------------------------------

def accept_group_one(n):
    def acc(t):
        k = t.bit_count()
        return 2 * k > n or (2 * k == n and (t & 1) == 1)
    return acc


def block_rank(smask, acc):
    """Rank of the block with active-plane set S (bitmask smask).

    Basis vectors e_J (J a subset of S); the column for J is the sum of
    e_{J u T} over accepted T contained in S minus J."""
    subs = []
    j = smask
    while True:
        subs.append(j)
        if j == 0:
            break
        j = (j - 1) & smask
    accepted = [t for t in subs if acc(t)]
    cols = []
    for jm in subs:
        out = 0
        for t in accepted:
            if t & jm == 0:
                out ^= 1 << (jm | t)
        cols.append(out)
    return gf2_rank(cols)


def algebra_rank(n, acc):
    """Rank across AC|B'D of the sum of accepted words (block formula)."""
    check(not acc(0), "empty word must be rejected")
    total = 0
    for b in range(1, n + 1):
        for first in (0, 1):
            if b - first > n - 1 or b - first < 0:
                continue
            smask = (((1 << (b - first)) - 1) << 1) | first
            total += block_rank(smask, acc) * (1 << (n - b)) * comb(n - 1, b - first)
    return total


def word_matrix_rows(n, words, flattening):
    """Rows of the sum of the given words.

    flattening 'AC': rows (a,c), columns (b,d).
    flattening 'AD': rows (a,d), columns (b,c).
    A row index is (first + (second << n)); a column index likewise.
    Word T uses P = eps_AC eps_B'D on T and Q = eps_AD eps_B'C off T."""
    rows = []
    full = (1 << n) - 1
    for r1 in range(1 << n):
        for r2 in range(1 << n):
            row = 0
            for t in words:
                # Build the set of columns for this word coordinatewise.
                cols = [(0, 0)]
                ok = True
                for k in range(n):
                    x = (r1 >> k) & 1
                    y = (r2 >> k) & 1
                    in_t = (t >> k) & 1
                    if flattening == "AC":
                        a, c = x, y
                        if in_t:      # P: a != c and b != d
                            if a == c:
                                ok = False
                                break
                            opts = ((0, 1), (1, 0))   # (b,d)
                        else:         # Q: d = a+1, b = c+1
                            opts = ((1 - c, 1 - a),)
                    else:
                        a, d = x, y
                        if in_t:      # P: c = a+1, b = d+1
                            opts = ((1 - d, 1 - a),)  # (b,c)
                        else:         # Q: a != d and b != c
                            if a == d:
                                ok = False
                                break
                            opts = ((0, 1), (1, 0))
                    cols = [(u | (o0 << k), v | (o1 << k)) for (u, v) in cols for (o0, o1) in opts]
                if not ok:
                    continue
                for (u, v) in cols:
                    row ^= 1 << (u | (v << n))
            rows.append(row)
    check(full >= 0, "unreachable")
    return rows


def rect_target_rows(n):
    """The product of eps_AB' eps_CD over n coordinates, across AC|B'D."""
    rows = []
    full = (1 << n) - 1
    for a in range(1 << n):
        for c in range(1 << n):
            b = a ^ full
            d = c ^ full
            rows.append(1 << (b | (d << n)))
    return rows


def gf2_column_factorization(rows, ncols):
    """Return (X, Y) with rows = X * Y over GF(2): Y is a row basis (list of
    ints), X gives each row as a combination (list of int masks over Y)."""
    basis = []          # reduced basis vectors
    combo = []          # for each basis vector, mask over original basis order
    piv = {}
    Y = []
    X = []
    for v in rows:
        w = v
        mask = 0
        while w:
            h = w.bit_length()
            if h in piv:
                idx = piv[h]
                w ^= basis[idx]
                mask ^= combo[idx]
            else:
                break
        if w:
            idx = len(basis)
            basis.append(w)
            Y.append(w)
            combo.append(1 << idx)
            piv[w.bit_length()] = idx
            mask ^= 1 << idx
        X.append(mask)
    # mask is over the reduced basis; reduced basis vectors are exactly Y.
    return X, Y


def toy_networks_index_sharing():
    """Exact check of the index-sharing lemma on a toy instance.

    Three sites u - v - w on a path, bonds of one bit on uv and vw, one open
    bit per site; two branches with unrelated local tensors.  Sharing a
    branch bit along the tree uv, vw reproduces the sum of the branches."""
    seed = 12345

    def rnd():
        nonlocal seed
        seed = (seed * 1103515245 + 12345) % (1 << 31)
        return (seed >> 16) & 1

    trials = 0
    for _ in range(40):
        T = []
        for _b in range(2):
            tu = {(x, i): rnd() for x in (0, 1) for i in (0, 1)}
            tv = {(x, i, j): rnd() for x in (0, 1) for i in (0, 1) for j in (0, 1)}
            tw = {(x, j): rnd() for x in (0, 1) for j in (0, 1)}
            T.append((tu, tv, tw))

        def branch_value(br, xu, xv, xw):
            tu, tv, tw = T[br]
            s = 0
            for i in (0, 1):
                for j in (0, 1):
                    s ^= tu[(xu, i)] & tv[(xv, i, j)] & tw[(xw, j)]
            return s

        for xu, xv, xw in product((0, 1), repeat=3):
            target = branch_value(0, xu, xv, xw) ^ branch_value(1, xu, xv, xw)
            # Shared network: bond uv carries (i, s1), bond vw carries (j, s2);
            # site v enforces s1 = s2; sites use branch s.
            shared = 0
            for i, j, s1, s2 in product((0, 1), repeat=4):
                if s1 != s2:
                    continue
                tu, tv, tw = T[s1]
                shared ^= tu[(xu, i)] & tv[(xv, i, j)] & tw[(xw, j)]
            check(shared == target, "index sharing toy check")
            trials += 1
    return trials


def edge(i, j):
    return (i, j) if i < j else (j, i)


def gadget(a, b, c, d, e, f):
    """Demands and common branch supplies of the B = 6 gadget."""
    demand = Counter({edge(a, b): 11, edge(c, d): 11, edge(a, f): 5,
                      edge(b, e): 8, edge(b, f): 3, edge(e, f): 8})
    branches = []
    for x, y in ((c, d), (d, c)):
        s = Counter({edge(a, x): 11, edge(b, y): 11, edge(a, y): 16})
        for i, j, wbits, k in ((a, f, 5, x), (b, e, 8, x), (b, f, 3, x), (e, f, 8, y)):
            s[edge(i, k)] += wbits
            s[edge(j, k)] += wbits
        branches.append(s)
    tree = [edge(i, c) for i in (a, b, e, f)] + [edge(a, d)]
    return demand, branches, tree


def part1_rectangles():
    out = []
    # Pluecker identity (a+b)(c+d) = (a+c)(b+d) + (a+d)(b+c) over GF(2).
    for a, b, c, d in product((0, 1), repeat=4):
        check(((a ^ b) & (c ^ d)) == (((a ^ c) & (b ^ d)) ^ ((a ^ d) & (b ^ c))), "Pluecker")
    # One coordinate across AC|B'D: P = eps eps^T, Q permutation, N = P Q^{-1}.
    idx = [(0, 0), (0, 1), (1, 0), (1, 1)]
    P = [[((a ^ c) & (b ^ d)) for (b, d) in idx] for (a, c) in idx]
    Q = [[((a ^ d) & (b ^ c)) for (b, d) in idx] for (a, c) in idx]
    eps = [a ^ c for (a, c) in idx]
    check(eps == [0, 1, 1, 0], "eps vector")
    check(all(P[i][j] == eps[i] & eps[j] for i in range(4) for j in range(4)), "P outer square")
    check(sum(eps) % 2 == 0, "eps self-pairing zero")
    check(all(sum(Q[i]) == 1 for i in range(4)) and all(sum(Q[i][j] for i in range(4)) == 1 for j in range(4)), "Q permutation")
    Qinv = [[Q[j][i] for j in range(4)] for i in range(4)]
    N = [[sum(P[i][k] & Qinv[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
    N2 = [[sum(N[i][k] & N[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
    check(gf2_rank([sum(N[i][j] << j for j in range(4)) for i in range(4)]) == 1, "N rank one")
    check(all(N2[i][j] == 0 for i in range(4) for j in range(4)), "N square zero")
    out.append("Pluecker identity; N = PQ^-1 has rank 1 and N^2 = 0")

    # Exact ranks by the block formula.
    expected = {1: 1, 2: 4, 3: 8, 4: 30, 5: 66, 6: 256, 7: 576, 8: 2062, 11: 44528}
    for n, r in expected.items():
        check(algebra_rank(n, accept_group_one(n)) == r, "block formula rank n=%d" % n)
    # Complementation exchanges the groups.
    for n in (1, 2, 3, 4, 5, 6, 7, 8, 11):
        acc = accept_group_one(n)
        full = (1 << n) - 1
        check(all(acc(t) != acc(t ^ full) for t in range(1 << n)), "complement n=%d" % n)
    # Brute force in both flattenings for n <= 6.
    for n in range(1, 7):
        acc = accept_group_one(n)
        g1 = [t for t in range(1 << n) if acc(t)]
        g2 = [t for t in range(1 << n) if not acc(t)]
        r1 = gf2_rank(word_matrix_rows(n, g1, "AC"))
        r2 = gf2_rank(word_matrix_rows(n, g2, "AD"))
        check(r1 == expected[n] and r2 == expected[n], "brute rank n=%d" % n)
    out.append("ranks r(n), n=1..8,11: " + ", ".join(str(expected[n]) for n in sorted(expected))
               + " (brute force in both flattenings for n<=6)")
    # The two groups sum to the rectangle tensor, and each factors through
    # ceil(log2 r) bits (explicit factorization, n <= 4).
    for n in range(1, 5):
        acc = accept_group_one(n)
        g1 = [t for t in range(1 << n) if acc(t)]
        g2 = [t for t in range(1 << n) if not acc(t)]
        rows1 = word_matrix_rows(n, g1, "AC")
        rows2 = word_matrix_rows(n, g2, "AC")
        target = rect_target_rows(n)
        check(all((x ^ y) == z for x, y, z in zip(rows1, rows2, target)), "P+Q expansion n=%d" % n)
        X, Y = gf2_column_factorization(rows1, 1 << (2 * n))
        check(len(Y) == expected[n], "factorization rank")
        for row, mask in zip(rows1, X):
            acc_v = 0
            for k, y in enumerate(Y):
                if (mask >> k) & 1:
                    acc_v ^= y
            check(acc_v == row, "factorization reproduces group one")
    out.append("group one + group two = product of 2n demanded bits; explicit rank factorizations (n<=4)")
    trials = toy_networks_index_sharing()
    out.append("index-sharing lemma: exact toy check on %d boundary evaluations" % trials)

    # B = 6 accounting.
    dem_first, br1, tree1 = gadget(0, 1, 4, 5, 2, 3)
    dem_second, br2, tree2 = gadget(4, 6, 0, 2, 5, 7)
    for dem, br, tree in ((dem_first, br1, tree1), (dem_second, br2, tree2)):
        check(br[0] == br[1], "branches have identical widths")
        check(sum(br[0].values()) == 86 and sum(dem.values()) == 46, "gadget sizes")
        check(sum(br[0].values()) == 2 * sum(dem.values()) - 6, "gadget saving six")
        check(len(set(tree)) == 5 and all(i < 4 <= j for (i, j) in tree), "tree on cross pairs")
        check(all(i < 4 <= j for (i, j) in br[0]), "gadget supplies are cross")
    check(not (set(dem_first) & set(dem_second)), "disjoint gadget demands")
    br1_widths = {k: v for k, v in sorted(br1[0].items())}
    check(br1_widths == {(0, 4): 16, (0, 5): 16, (1, 4): 11, (1, 5): 11,
                         (2, 4): 8, (2, 5): 8, (3, 4): 8, (3, 5): 8}, "gadget widths")
    dem = dem_first + dem_second
    total_supply = Counter()
    total_supply.update(br1[0])
    total_supply.update(br2[0])
    total_supply.update(tree1)
    total_supply.update(tree2)
    served = Counter(dem)
    for i, j in combinations(range(8), 2):
        k = 12 - dem[(i, j)]
        check(k >= 0, "demand at most twelve")
        if i < 4 <= j:
            total_supply[(i, j)] += k
        else:
            via = 4 if j < 4 else 0
            total_supply[edge(i, via)] += k
            total_supply[edge(j, via)] += k
        served[(i, j)] += k
    check(all(served[(i, j)] == 12 for i, j in combinations(range(8), 2)), "every pair served 12 bits")
    check(all(i < 4 <= j for (i, j) in total_supply), "all supplies cross")
    check(sum(total_supply.values()) == 478, "single network total 478")
    loads = [total_supply[(i, j)] for i in range(4) for j in range(4, 8)]
    check(loads == [64, 47, 38, 41, 38, 23, 12, 12, 47, 28, 23, 20, 41, 20, 12, 12], "load matrix")
    two_term = Counter(total_supply)
    for e in tree2:
        two_term[e] -= 1
    check(min(two_term.values()) >= 0 and sum(two_term.values()) == 473, "two-term total 473")
    out.append("B=6: gadget widths equal in both branches (86 = 92-6), every pair served 12 bits, totals 478 and 473")
    return out, loads


def part1_table():
    out = []
    saves = {}
    for B, n, r in ((1, 1, 1), (2, 4, 30), (3, 6, 256), (4, 8, 2062), (6, 11, 44528)):
        check(n <= 2 * B, "rectangle fits the batch")
        check(algebra_rank(n, accept_group_one(n)) == r, "table rank")
        saves[B] = 2 * n - ceil_log2(r)
    check(saves == {1: 2, 2: 3, 3: 4, 4: 4, 6: 6}, "savings per rectangle")
    # Adaptive splitting at B = 4.
    guarantee = {1: 0}
    depth = {1: 0}
    rows = [(8, 0, 10, 816, 3214, 1, 1, 4, (6, 4)), (7, 0, 10, 120, 1822, 1, 2, 7, (7, 3)),
            (8, 1, 13, 122, 12012, 1, 3, 9, (9, 2)), (8, 0, 10, 816, 3214, 3, 4, 13, (6, 4)),
            (8, 0, 16, 1, 32640, 1, 7, 14, (16, 1))]
    for (n, s, k, x, y, i, j, goal, sv) in rows:
        def first(z, s=s, k=k):
            return 2 * z.bit_count() + s * (z & 1) >= k
        full = (1 << n) - 1
        check(algebra_rank(n, first) == x, "adaptive first rank")
        check(algebra_rank(n, lambda z, first=first, full=full: not first(z ^ full)) == y, "adaptive second rank")
        a, b = 2 * n - ceil_log2(x), 2 * n - ceil_log2(y)
        check((a, b) == sv, "adaptive savings")
        guarantee[i + j] = min(a + guarantee[i], b + guarantee[j])
        depth[i + j] = 1 + max(depth[i], depth[j])
        check(guarantee[i + j] == goal and depth[i + j] <= 5, "adaptive guarantee")
    table = {1: (80, 78, 76, 74), 2: (160, 157, 154, 151), 3: (240, 236, 232, 228),
             4: (320, 316, 311, 306), 6: (478, 473, 468, 462)}
    for B, costs in table.items():
        options = [80 * B - i * saves[B] for i in range(4)]
        if B == 4:
            options = [min(v, 320 - guarantee[1 << i]) for i, v in enumerate(options)]
        if B == 6:
            options[:2] = [478, 473]
        check(tuple(options) == costs, "U_h(B) table row %d" % B)
        for c in costs:
            # c > (32 + 24 sqrt 2) B, exactly.
            check(sign_q_sqrt(c - 32 * B, -24 * B, 2) == 1, "above the price window")
            check(c <= 80 * B, "not above path price")
    # Price window at B = 6: 478 > 192 + 144 sqrt2.
    check(sign_q_sqrt(478 - 192, -144, 2) == 1, "478 above window")
    out.append("U_h(B) table (B=1,2,3,4,6; h=1,2,4,8) reproduced; adaptive B=4 ranks 816/3214, 120/1822, 122/12012, 1/32640")
    out.append("every entry exceeds (32+24 sqrt2)B exactly")
    return out


def gf4_mul(a, b):
    # GF(4) = {0,1,w,w+1} encoded as 2-bit integers with w^2 = w + 1.
    r = 0
    for i in range(2):
        if (b >> i) & 1:
            r ^= a << i
    if r & 4:
        r ^= 0b111
    return r


def part1_affine():
    """F_4 placement behind the 80B affine bound, and its corollaries."""
    out = []
    # E = GF(4)^2; E (x) E = GF(4)^4 with coordinates (i,j) -> index 2i+j.
    lines = [(1, 0), (0, 1), (1, 1), (1, 2)]   # four distinct lines in GF(4)^2
    # Distinctness: no two direction vectors proportional.
    for (u, v) in combinations(lines, 2):
        prop = any((gf4_mul(l, u[0]), gf4_mul(l, u[1])) == v for l in (1, 2, 3))
        check(not prop, "lines distinct")

    def to_bits(vec4):
        # vec4: four GF(4) coordinates -> 8-bit integer
        out_bits = 0
        for t, x in enumerate(vec4):
            out_bits |= x << (2 * t)
        return out_bits

    def span_bits(gens):
        return gf2_rank(gens), gens

    def left_space(li):
        # L_i (x) E spanned over GF(4) by li (x) e1, li (x) e2; over GF(2) times {1, w}.
        gens = []
        for ej in ((1, 0), (0, 1)):
            for scal in (1, 2):
                vec = [gf4_mul(scal, gf4_mul(li[i], ej[j])) for i in range(2) for j in range(2)]
                gens.append(to_bits(vec))
        return gens

    def right_space(lj):
        gens = []
        for ei in ((1, 0), (0, 1)):
            for scal in (1, 2):
                vec = [gf4_mul(scal, gf4_mul(ei[i], lj[j])) for i in range(2) for j in range(2)]
                gens.append(to_bits(vec))
        return gens

    left = [left_space(l) for l in lines]
    right = [right_space(l) for l in lines]
    sites = left + right
    for s in sites:
        check(gf2_rank(s) == 4, "site space has binary dimension four")
    for u in range(8):
        for v in range(u + 1, 8):
            dim_sum = gf2_rank(sites[u] + sites[v])
            inter = 8 - dim_sum   # 4 + 4 - dim(sum)
            cross = (u < 4) != (v < 4)
            check(inter == (2 if cross else 0), "intersection dimensions")
            price = 1 if cross else 2
            check(dim_sum == 4 + 2 * price, "sum dimension equals 4 + 2w")
    # Demand price: 16 cross pairs * 2B * 1 + 12 within pairs * 2B * 2 = 80B.
    for B in range(1, 20):
        check(16 * 2 * B * 1 + 12 * 2 * B * 2 == 80 * B, "80B")
    # h-term affine bound 80B - 4(h-1); at B=6, h=2: 476 > 473.
    check(80 * 6 - 4 * (2 - 1) == 476 and 473 < 476, "473 below the two-term affine bound")
    # Degree bounds ceil((80B - S)/2) - 2(h-1).
    for (B, h, S, val) in ((3, 1, 196, 22), (3, 1, 197, 22), (4, 1, 263, 29), (4, 2, 256, 30)):
        check(-((S - 80 * B) // 2) - 2 * (h - 1) == val, "degree bound")
    # For the B=6 networks: single network S=478 needs net degree >= 1, two terms S=473 need >= 2.
    check(-((478 - 480) // 2) - 0 == 1 and -((473 - 480) // 2) - 2 == 2, "degree bounds at B=6")
    out.append("F_4 placement: site dim 4, cross intersections 2, within 0, sum dims 4+2w (all 28 pairs)")
    out.append("affine corollaries: 80B, 80B-4(h-1) (=476 at B=6,h=2), degree bounds 22,22,29,30")
    return out


# ---------------------------------------------------------------------------
# Sequential copying selector
# ---------------------------------------------------------------------------

class Z2:
    """Elements x + y sqrt2 with rational x, y."""
    __slots__ = ("x", "y")

    def __init__(self, x, y=0):
        self.x = Fraction(x)
        self.y = Fraction(y)

    def __add__(self, o):
        o = o if isinstance(o, Z2) else Z2(o)
        return Z2(self.x + o.x, self.y + o.y)

    __radd__ = __add__

    def __sub__(self, o):
        o = o if isinstance(o, Z2) else Z2(o)
        return Z2(self.x - o.x, self.y - o.y)

    def __rsub__(self, o):
        return Z2(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Z2) else Z2(o)
        return Z2(self.x * o.x + 2 * self.y * o.y, self.x * o.y + self.y * o.x)

    __rmul__ = __mul__

    def sign(self):
        return sign_q_sqrt(self.x, self.y, 2)

    def __eq__(self, o):
        o = o if isinstance(o, Z2) else Z2(o)
        return self.x == o.x and self.y == o.y

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __hash__(self):
        return hash((self.x, self.y))


SQRT2 = Z2(0, 1)


def dstar(cu, cv):
    """The table d_*: 1 across the parts, sqrt2 within a part."""
    return Z2(1) if cu != cv else SQRT2


def plan_price(colors):
    """Least selector constant C over reader choices, for a color order."""
    cost = dstar(colors[0], colors[1])
    for i in range(2, 8):
        best = None
        for q in range(i):
            for p in range(q):
                inc = Z2(Fraction(1, 2)) * (dstar(colors[i], colors[p]) + dstar(colors[i], colors[q])
                                             - dstar(colors[p], colors[q]))
                if best is None or inc < best:
                    best = inc
        cost = cost + best
    return cost


def gf_mul(a, b, poly, deg):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> deg:
            a ^= poly
    return r


def gf_pow(a, e, poly, deg):
    order = (1 << deg) - 1
    e %= order
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, poly, deg)
        a = gf_mul(a, a, poly, deg)
        e >>= 1
    return r


def part1_selector():
    out = []
    C = Z2(6, -2)
    # Optimum over all 70 color orders, and count of optimal site orders.
    orders = [w for w in product((0, 1), repeat=8) if sum(w) == 4]
    check(len(orders) == 70, "70 color orders")
    prices = [plan_price(w) for w in orders]
    best = prices[0]
    for p in prices:
        if p < best:
            best = p
    check(best == C, "optimal selector constant 6 - 2 sqrt2")
    n_opt = sum(1 for p in prices if p == C)
    check(n_opt == 36 and n_opt * factorial(4) * factorial(4) == 20736, "20,736 optimal site orders")
    check(plan_price((0, 0, 1, 1, 1, 1, 0, 0)) == C, "explicit plan")
    # Increments: minimum 1 - sqrt2/2 exactly when readers share a color opposite to i.
    inc_min = Z2(1, Fraction(-1, 2))
    check(inc_min.sign() == 1 and (Z2(0, Fraction(1, 2)) - inc_min).sign() == 1, "increment values")
    check(C.sign() == 1 and (Z2(7) - C).sign() == 1, "C < 7")
    out.append("selector: min over 70 color orders is C = 6 - 2 sqrt2 < 7; 36 optimal color orders, 20,736 site orders")

    # Cap table: largest integer w with P_B - w - jC > 0, and the finite test.
    rows = {1: (62, 59, 56), 2: (128, 125, 122), 3: (194, 191, 188), 4: (260, 257, 254),
            6: (392, 389, 386), 8: (524, 521, 518), 17: (1117, 1114, 1111)}
    n = 1 << 20
    m = 1 << 24
    over = Z2(2, 2) * 6      # 6(2 + 2 sqrt2) per group
    for B, row in rows.items():
        PB = Z2(32 * B, 24 * B)
        for j, cap in enumerate(row, 1):
            h = 1 << j
            check((PB - cap - C * j).sign() == 1, "cap is admissible")
            check((PB - (cap + 1) - C * j).sign() <= 0, "cap is the largest integer")
            check(n * j + 2 < (1 << 22), "descent term bound")
            L = 21 * m * (h - 1) + 36 * (35 + 2 * n * j) + 176
            lhs = (PB - cap - C * j) * (n * m)
            rhs = over * m + 7 * L
            check((lhs - rhs).sign() == 1, "finite replication test")
    out.append("cap table B in {1,2,3,4,6,8,17}, h in {2,4,8}: maximal caps and nm(P_B-w-jC) > 6m(2+2sqrt2)+7L")
    # Bounds used for the unequal caps.
    check(sign_q_sqrt(-Fraction(33941, 1000), 24, 2) == 1, "24 sqrt2 > 33.941")
    check((Z2(Fraction(3172, 1000)) - C).sign() == 1, "C < 3.172")
    pairs = [(1, 64, 61, 654470, 339769), (1, 65, 58, 814314, 176391),
             (2, 129, 128, 532828, 428238), (2, 130, 126, 662963, 276618), (2, 131, 123, 824881, 143607),
             (3, 195, 194, 539742, 433794), (3, 196, 192, 671566, 280208), (3, 197, 189, 835585, 145470),
             (4, 261, 260, 546746, 439423), (4, 262, 258, 680280, 283844), (4, 263, 255, 846428, 147358)]
    big = 10 ** (6 * 3172)
    for B, a, b, x, y in pairs:
        check(x + y < 10 ** 6, "surrogate sum below one")
        for v, t in ((a, x), (b, y)):
            num = 65941 * B - 1 - 1000 * v
            check(num > 0, "positive numerator")
            # 2^{-num/3172} <= t/10^6  <=>  t^3172 * 2^num >= 10^{6*3172}
            check((t ** 3172) << num >= big, "power bound")
    m2 = 1 << 50
    L2 = 21 * m2 + (n + 1) * (36 * (61 + 2 * n) + 176)
    lhs2 = (C * 2 + over) * (1000 * m2) + 7000 * L2
    check((Z2(n * m2) - lhs2).sign() == 1, "finite test for unequal caps")
    out.append("unequal caps (64,61),(65,58),(129,128),...,(263,255): surrogate power bounds and finite test (m = 2^50)")

    # Copying gadget over GF(4Q) with k = 1, Q = 4: GF(16), x^4 + x + 1.
    poly, deg = 0b10011, 4
    for (pl, dg) in ((0b10011, 4), (0b1000011, 6), (0b100011101, 8)):
        q = 1 << dg
        for e in range(-3 * q, 3 * q):
            s = 0
            for t in range(1, q):
                s ^= gf_pow(t, e, pl, dg)
            check(s == (1 if e % (q - 1) == 0 else 0), "power sums")
    Qv = 4
    pairs_ab = [(A, Bv) for A in range(4) for Bv in range(4)]
    tmap = {}
    for idx_ab, (A, Bv) in enumerate(pairs_ab[:15]):
        tmap[(A, Bv)] = idx_ab + 1          # nonzero field elements 1..15
    count = 0
    for x, v, w, g in product(range(Qv), repeat=4):
        val = 0
        for A in range(4):
            for Bv in range(4):
                for Z in range(8):
                    w1 = A * A - 2 * A * Z
                    w2 = Bv * Bv + Z * Z - 2 * Bv * Z
                    w3 = 2 * A * Bv
                    check(w1 + w2 + w3 == (A + Bv - Z) ** 2, "first projection split")
                    if w1 + w2 + w3 != 0:
                        continue
                    if (A, Bv) not in tmap:
                        continue
                    t = tmap[(A, Bv)]
                    f = gf_mul(gf_mul(gf_pow(t, v - x, poly, deg), gf_pow(t, -w, poly, deg), poly, deg),
                               gf_pow(t, g, poly, deg), poly, deg)
                    val ^= f
        total3 = (-x * x + 2 * x * v) + (-2 * x * w) + g * g
        if g == x + w - v:
            check(total3 == (g - x) ** 2, "second projection split")
        val = val if total3 == 0 else 0
        check(val == (1 if (g == x and v == w) else 0), "copying step output")
        count += 1
    out.append("copying step over GF(16): output [g=x][v=w] on all %d inputs; power sums in GF(16), GF(64), GF(256)" % count)
    return out


# ---------------------------------------------------------------------------
# Part II.  One-term lower bounds on K_{4,4}
# ---------------------------------------------------------------------------

PAIRS8 = [(u, v) for u in range(8) for v in range(u + 1, 8)]
PAIR_INDEX = {p: k for k, p in enumerate(PAIRS8)}


def cut_list():
    """All 127 nontrivial cuts as (I, J) bitmasks of rows (left) and columns
    (right); one representative per complementary pair."""
    cuts = []
    for g in range(1, 255):
        if g & 1 == 0:          # representative contains vertex 0 (row 0)
            continue
        if g == 255:
            continue
        cuts.append((g & 15, g >> 4))
    return cuts


CUTS127 = cut_list()


def margins(z):
    r = [sum(z[i]) for i in range(4)]
    c = [sum(z[i][j] for i in range(4)) for j in range(4)]
    return r, c


def cut_increment(z, r, c, I, J):
    """r(I) + c(J) - 2 z(I x J): crossing increment sum of the cut I u J."""
    s = 0
    for i in range(4):
        if (I >> i) & 1:
            s += r[i]
            for j in range(4):
                if (J >> j) & 1:
                    s -= 2 * z[i][j]
    for j in range(4):
        if (J >> j) & 1:
            s += c[j]
    return s


def sorted_compositions(total, lo, hi):
    """Non-increasing 4-tuples with entries in [lo, hi] summing to total."""
    out = []
    for a in range(hi, lo - 1, -1):
        for b in range(min(a, hi), lo - 1, -1):
            for c_ in range(min(b, hi), lo - 1, -1):
                d_ = total - a - b - c_
                if lo <= d_ <= c_:
                    out.append((a, b, c_, d_))
    return out


def arrays_with_margins(r, c, min_pair, entry_lo):
    """All integer 4x4 arrays with row sums r, column sums c, pair slack
    r_i + c_j - 2 z_ij >= min_pair and entries >= entry_lo."""
    ub = [[(r[i] + c[j] - min_pair) // 2 for j in range(4)] for i in range(4)]
    results = []

    def rows_for(i):
        u = ub[i]
        out = []
        lo = [max(entry_lo, r[i] - (sum(u) - u[j])) for j in range(4)]
        for a in range(lo[0], u[0] + 1):
            for b in range(lo[1], u[1] + 1):
                for c_ in range(lo[2], u[2] + 1):
                    d_ = r[i] - a - b - c_
                    if lo[3] <= d_ <= u[3]:
                        out.append((a, b, c_, d_))
        return out

    row_opts = [rows_for(i) for i in range(4)]
    # remaining capacity per column for pruning
    def rec(i, colsum, acc):
        if i == 4:
            if colsum == list(c):
                results.append(tuple(acc))
            return
        for row in row_opts[i]:
            ns = [colsum[j] + row[j] for j in range(4)]
            ok = True
            for j in range(4):
                rem_hi = sum(ub[k][j] for k in range(i + 1, 4))
                if ns[j] + rem_hi < c[j]:
                    ok = False
                    break
            if ok:
                acc.append(row)
                rec(i + 1, ns, acc)
                acc.pop()
    rec(0, [0, 0, 0, 0], [])
    return results


SYMS = None


def symmetries():
    global SYMS
    if SYMS is None:
        SYMS = [(p, q, t) for p in permutations(range(4)) for q in permutations(range(4)) for t in (0, 1)]
    return SYMS


def canonical(z):
    best = None
    for p, q, t in symmetries():
        if t == 0:
            img = tuple(tuple(z[p[i]][q[j]] for j in range(4)) for i in range(4))
        else:
            img = tuple(tuple(z[q[j]][p[i]] for j in range(4)) for i in range(4))
        if best is None or img < best:
            best = img
    return best


def part2_uniqueness():
    out = []
    # Cut ratios s(8-s)/(2*beta) for the obstructions, against c_* = (32+24 sqrt2)/64.
    cstar = Z2(Fraction(1, 2), Fraction(3, 8))
    for (s, beta, val) in ((1, 3, Fraction(7, 6)), (2, 4, Fraction(3, 2)), (3, 6, Fraction(5, 4))):
        check(Fraction(s * (8 - s), 2 * beta) == val, "cut ratio value")
        check((Z2(val) - cstar).sign() == 1, "obstruction exceeds c_*")
    # Labelled cubic graphs on 8 vertices; complements are 4-regular.
    cubic = []

    def rec(v, edges, deg):
        # vertices < v are saturated; choose all remaining neighbours of v at once
        if v == 8:
            cubic.append(edges)
            return
        need = 3 - deg[v]
        cands = [w for w in range(v + 1, 8) if deg[w] < 3]
        for chosen in combinations(cands, need):
            for w in chosen:
                deg[w] += 1
            add = 0
            for w in chosen:
                add |= 1 << PAIR_INDEX[(v, w)]
            rec(v + 1, edges | add, deg)
            for w in chosen:
                deg[w] -= 1
    rec(0, 0, [0] * 8)
    check(len(cubic) == 19355, "19,355 labelled cubic graphs on 8 vertices")
    full = (1 << 28) - 1
    tri_free = 0
    kff = 0
    for e in cubic:
        g = full ^ e
        adj = [0] * 8
        for k, (u, v) in enumerate(PAIRS8):
            if (g >> k) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        has_tri = any(adj[u] & adj[v] for (u, v) in PAIRS8 if (adj[u] >> v) & 1)
        if not has_tri:
            tri_free += 1
            # check it is complete bipartite 4+4
            part = adj[0]
            other = 255 ^ part
            ok = part.bit_count() == 4 and all(adj[x] == other for x in range(8) if (part >> x) & 1) \
                and all(adj[x] == part for x in range(8) if (other >> x) & 1)
            if ok:
                kff += 1
    check(tri_free == 35 and kff == 35, "triangle-free 4-regular graphs on 8 labelled vertices are the 35 copies of K44")
    # K_{n,n} cut identity and ratio at most one.
    for n in range(2, 10):
        for a in range(n + 1):
            for b in range(n + 1):
                check(2 * (n * (a + b) - 2 * a * b) - (a + b) * (2 * n - a - b) == (a - b) ** 2, "K_nn identity")
    # Star-product placement attains c_*: X = 16 sqrt2, I = 24.
    X = Z2(0, 16)
    I_ = Z2(24)
    check(cstar * (X * 2) == X + I_, "product of stars attains c_*")
    check(cstar == Z2(1, Fraction(3, 4)) * Z2(Fraction(1, 2)), "c_* = (1+3sqrt2/4)/2")
    check((Z2(0, 3) - Z2(4)).sign() == 1, "coefficient 3 sqrt2 - 4 > 0")
    out.append("obstructions 7/6, 3/2, 5/4 exceed c_*; 19,355 cubic graphs, triangle-free complements = 35 copies of K44")
    out.append("K_nn cut identity (n<=9); product-of-stars placement attains c_* = (1+3sqrt2/4)/2")
    return out


def part2_tight_cut():
    out = []
    for n in range(1, 13):
        for l in range(n + 1):
            for r in range(n + 1):
                if (l, r) in ((0, 0), (n, n)):
                    continue
                delta = abs(l - r)
                val = l * (n - l) + r * (n - r) - n + (n - 1) * delta
                check(val >= n - 2, "tight-cut bound >= n-2")
                # baseline crossing supply minus demand equals delta^2 d (per unit d)
                cross_pairs = l * (n - r) + r * (n - l)
                check(2 * cross_pairs - (l + r) * (2 * n - l - r) == delta * delta, "baseline slack")
                # algebra: (n+delta)(1-delta) + delta^2 = n - (n-1) delta
                check((n + delta) * (1 - delta) + delta * delta == n - (n - 1) * delta, "recombination algebra")
    check(36 * 36 > 2 * 24 * 24, "68B > (32+24 sqrt2)B")
    check(2 * 2 * 2 - 4 == 4, "(2,2) tight cut gives z >= 4d")
    out.append("tight-cut bound z >= [l(n-l)+r(n-r)-n+(n-1)|l-r|]d >= (n-2)d checked for n<=12; 68B > P_B")
    return out


def part2_profiles():
    """Strictly slack supply profiles at B = 3 (d = 6) with total at most 197."""
    out = []
    d = 6
    found = {}
    per_z = {}
    for z in range(0, 6):
        lo = -((z - 1) // 2) if z >= 1 else 1   # from 2 r_i + z >= 4 when pair slack >= 1
        # r_i >= ceil((4 - z)/2)
        lo = -((z - 4) // 2)
        lo = (4 - z + 1) // 2
        hi = z - 3 * lo
        canon = set()
        if hi < lo:
            per_z[z] = 0
            continue
        rs = sorted_compositions(z, lo, hi)
        for r in rs:
            for c in rs:
                for arr in arrays_with_margins(r, c, 1, -2 * d):
                    rr, cc = margins(arr)
                    ok = True
                    for (I, J) in CUTS127:
                        li = I.bit_count()
                        lj = J.bit_count()
                        slack = d * (li - lj) ** 2 + cut_increment(arr, rr, cc, I, J)
                        if slack < 1:
                            ok = False
                            break
                    if ok:
                        canon.add(canonical(arr))
        per_z[z] = len(canon)
        for cz in canon:
            found[cz] = z
    check([per_z[z] for z in range(6)] == [0, 0, 0, 0, 1, 6], "profile counts per total increment")
    profiles = sorted(found, key=lambda a: (found[a], a))
    ones = []
    for a in profiles:
        r, c = margins(a)
        ones.append(sum(1 for i in range(4) for j in range(4) if r[i] + c[j] - 2 * a[i][j] == 1))
    check(ones == [12, 6, 6, 9, 7, 7, 5], "pairs with slack exactly one, in the displayed order")
    check(sum(1 for a in profiles if found[a] == 4) == 1, "one profile with S=196")
    out.append("strictly slack profiles at B=3, S<=197: counts by z=0..5 are 0,0,0,0,1,6 (S=196: 1, S=197: 6)")
    return out, profiles, found


def part2_unequal():
    """Exhaustion for S <= 64B+3 on K44 (all B >= 1): only the star survives."""
    out = []
    balanced = [(I, J) for (I, J) in CUTS127 if I.bit_count() == J.bit_count()]
    # crossing pair sets of cuts (as masks over the 28 pairs) - vertices: rows 0..3, cols 4..7
    def crossing_mask(I, J):
        g = I | (J << 4)
        m = 0
        for k, (u, v) in enumerate(PAIRS8):
            if ((g >> u) & 1) != ((g >> v) & 1):
                m |= 1 << k
        return m
    cmask = {cut: crossing_mask(*cut) for cut in balanced}
    cross_bits = [PAIR_INDEX[(i, 4 + j)] for i in range(4) for j in range(4)]
    stats = Counter()
    survivors = []
    min_entry = 0
    for z in range(0, 4):
        lo = -(z // 2)
        hi = z - 3 * lo
        rs = sorted_compositions(z, lo, hi)
        for r in rs:
            for c in rs:
                for arr in arrays_with_margins(r, c, 0, -100):
                    stats["arrays"] += 1
                    min_entry = min(min_entry, min(min(row) for row in arr))
                    rr, cc = margins(arr)
                    incs = {cut: cut_increment(arr, rr, cc, *cut) for cut in balanced}
                    if min(incs.values()) < 0:
                        stats["cut"] += 1
                        continue
                    tight = [cut for cut in balanced if incs[cut] == 0]
                    rejected = False
                    for i in range(4):
                        for j in range(4):
                            e = PAIR_INDEX[(i, 4 + j)]
                            fam = [cut for cut in tight if (cmask[cut] >> e) & 1]
                            if not fam:
                                continue
                            inter = (1 << 28) - 1
                            for cut in fam:
                                inter &= cmask[cut]
                            a = sum(1 for k in cross_bits if (inter >> k) & 1)
                            b = inter.bit_count()
                            u = sum(arr[k2][j2] for k2 in range(4) for j2 in range(4)
                                    if (inter >> PAIR_INDEX[(k2, 4 + j2)]) & 1)
                            slope = 4 * a - 2 * b
                            if slope >= 0 and slope + u > 0:
                                rejected = True
                                break
                        if rejected:
                            break
                    if rejected:
                        stats["support"] += 1
                        continue
                    check(all(x >= 0 for row in arr for x in row), "survivors of the cut and support tests are nonnegative")
                    part_ok = False
                    for l1, l2 in permutations(range(4), 2):
                        for c1, c2 in permutations(range(4), 2):
                            good = True
                            for i in range(4):
                                for j in range(4):
                                    if arr[i][j] > 0:
                                        same = (i == l1 and j == c1) or (i == l2 and j == c2) or \
                                               (i not in (l1, l2) and j not in (c1, c2))
                                        if not same:
                                            good = False
                            if good:
                                part_ok = True
                    if part_ok:
                        stats["partition"] += 1
                        continue
                    survivors.append(arr)
    check(min_entry >= -3, "all enumerated increments are at least -3, so every supply is positive")
    for arr in survivors:
        ones = [(i, j) for i in range(4) for j in range(4) if arr[i][j] == 1]
        check(all(x in (0, 1) for row in arr for x in row) and len(ones) == 3, "survivor shape")
        check(len(set(i for i, _ in ones)) == 1 or len(set(j for _, j in ones)) == 1, "survivor is a star")
    check(len(survivors) >= 1, "the star occurs")
    out.append("S<=64B+3: %d arrays with sorted margins; rejected by balanced cuts %d, by opened supports %d, by partitions %d; %d survivors, all stars"
               % (stats["arrays"], stats["cut"], stats["support"], stats["partition"], len(survivors)))
    return out


def mat4_mul(A, B):
    # 4x4 binary matrices as lists of row bitmasks (bit j = column j)
    out = []
    for i in range(4):
        row = 0
        a = A[i]
        for k in range(4):
            if (a >> k) & 1:
                row ^= B[k]
        out.append(row)
    return out


def mat4_inv(A):
    M = [A[i] | (1 << (4 + i)) for i in range(4)]
    for col in range(4):
        piv = None
        for r_ in range(col, 4):
            if (M[r_] >> col) & 1:
                piv = r_
                break
        if piv is None:
            return None
        M[col], M[piv] = M[piv], M[col]
        for r_ in range(4):
            if r_ != col and (M[r_] >> col) & 1:
                M[r_] ^= M[col]
    return [M[i] >> 4 for i in range(4)]


def part2_partial_transpose():
    """The matrix lemma on F_2^4: a unital rep rho of M_w on A (x) B' (dim 4)
    with partial transpose on B' again a unital rep forces w <= dim A."""
    out = []
    mats = []
    for code in range(1 << 16):
        A = [(code >> (4 * i)) & 15 for i in range(4)]
        inv = mat4_inv(A)
        if inv is not None:
            mats.append((A, inv))
    check(len(mats) == 20160, "|GL_4(F_2)| = 20160")
    ident = [1, 2, 4, 8]

    def unit_kron(w, h, i, j):
        # E_ij (w x w) tensor I_h, basis index (i, gamma) -> i*h + gamma
        M = [0, 0, 0, 0]
        for g in range(h):
            M[i * h + g] |= 1 << (j * h + g)
        return M

    def ptrans(M, a, b):
        # partial transpose on the second factor of F^a (x) F^b; index p*b+s
        N = [0, 0, 0, 0]
        for p in range(a):
            for s in range(b):
                for q in range(a):
                    for t in range(b):
                        if (M[p * b + s] >> (q * b + t)) & 1:
                            N[p * b + t] |= 1 << (q * b + s)
        return N

    allowed_count = 0
    for (w, h) in ((2, 2), (4, 1)):
        units_base = {(i, j): unit_kron(w, h, i, j) for i in range(w) for j in range(w)}
        for (a, b) in ((1, 4), (2, 2), (4, 1)):
            for (U, V) in mats:
                imgs = {}
                for key, E in units_base.items():
                    imgs[key] = ptrans(mat4_mul(mat4_mul(U, E), V), a, b)
                hom = True
                tot = [0, 0, 0, 0]
                for i in range(w):
                    tot = [x ^ y for x, y in zip(tot, imgs[(i, i)])]
                if tot != ident:
                    hom = False
                if hom:
                    for (i, j) in imgs:
                        for (k, l) in imgs:
                            prod_ = mat4_mul(imgs[(i, j)], imgs[(k, l)])
                            want = imgs[(i, l)] if j == k else [0, 0, 0, 0]
                            if prod_ != want:
                                hom = False
                                break
                        if not hom:
                            break
                if w > a:
                    check(not hom, "matrix lemma: no violation for w > dim A")
                elif w == 2 and a == 2:
                    if hom:
                        allowed_count += 1
    out.append("partial-transpose matrix lemma on F_2^4: all 20,160 bases, no violation for (w,dimA)=(2,1),(4,1),(4,2); %d bases admissible at w=dimA=2" % allowed_count)
    return out, allowed_count


# ---------------------------------------------------------------------------
# Part II.  Two-term bound max(S1, S2) >= 64B
# ---------------------------------------------------------------------------

CROSS16 = [(i, 4 + j) for i in range(4) for j in range(4)]   # cell k = 4i + j


def compositions4(n):
    return [(a, b, c_, n - a - b - c_) for a in range(n + 1) for b in range(n - a + 1)
            for c_ in range(n - a - b + 1)]


def tables(rr, cc):
    """Nonnegative integer 4x4 tables with row sums rr and column sums cc."""
    out = []

    def rec(i, rem, acc):
        if i == 3:
            if sum(rem) == rr[3] and min(rem) >= 0:
                out.append(acc + list(rem))
            return
        for t in compositions4(rr[i]):
            nrem = [rem[j] - t[j] for j in range(4)]
            if min(nrem) >= 0:
                rec(i + 1, nrem, acc + list(t))
    if sum(rr) == sum(cc) and min(rr) >= 0 and min(cc) >= 0:
        rec(0, list(cc), [])
    return out


def budgets(m):
    """All integer increment arrays z (flat, 16 cells) with total Z <= 0 and
    pair slacks r_i + c_j - 2 z_ij >= -m_ij."""
    res = []
    M = sum(m)
    for Z in range(-(M // 6), 1):
        rlow = [-((sum(m[4 * i + j] for j in range(4)) + Z) // 2) for i in range(4)]
        clow = [-((sum(m[4 * i + j] for i in range(4)) + Z) // 2) for j in range(4)]
        if Z - sum(rlow) < 0 or Z - sum(clow) < 0:
            continue
        for er in compositions4(Z - sum(rlow)):
            r = [rlow[i] + er[i] for i in range(4)]
            for ec in compositions4(Z - sum(clow)):
                c = [clow[j] + ec[j] for j in range(4)]
                u = [(r[i] + c[j] + m[4 * i + j]) // 2 for i in range(4) for j in range(4)]
                rr = [sum(u[4 * i:4 * i + 4]) - r[i] for i in range(4)]
                cc = [sum(u[j::4]) - c[j] for j in range(4)]
                if min(rr + cc) < 0:
                    continue
                for dlt in tables(rr, cc):
                    res.append(tuple(u[k] - dlt[k] for k in range(16)))
    return res


def side_crosses(side, pair):
    return (pair[0] in side) != (pair[1] in side)


def singleton_endpoint_test(a, b):
    """Leaves: a left sites 1..a and b right sites 4..; centre 0 (left)."""
    leaves = set(range(1, 1 + a)) | set(range(4, 4 + b))
    centre = 0

    def separates(side):
        return all(side_crosses(side, (centre, l)) for l in leaves)
    m = [int(separates({i, j})) for (i, j) in CROSS16]
    cuts = []
    for mask in range(1, 128):            # sides not containing site 7
        side = {v for v in range(8) if (mask >> v) & 1}
        cr = [k for k, p in enumerate(CROSS16) if side_crosses(side, p)]
        dd = frozenset(p for p in PAIRS8 if side_crosses(side, p))
        if 2 * len(cr) != len(dd):
            continue                      # balanced cuts only
        red = int(separates(side))
        whole = (not (side & leaves)) or leaves <= side
        cuts.append((cr, dd, red, whole))
    check(len(cuts) == 34, "34 balanced cuts")
    counts = [0, 0, 0, 0]
    for z in budgets(m):
        counts[0] += 1
        tight = []
        negative = False
        ok = True
        for cr, dd, red, whole in cuts:
            sl = sum(z[k] for k in cr)
            if sl < -red:
                ok = False
                break
            if sl < 0:
                negative = True
            if whole and sl == -red:
                tight.append((cr, dd))
        if not ok:
            continue
        counts[1] += 1
        if not negative:
            check(all(x == 0 for x in z), "no shortage forces the uniform supply")
            continue
        counts[2] += 1
        survived = True
        for k in range(16):
            fam = [dd for cr, dd in tight if k in cr]
            if not fam:
                continue
            common = frozenset.intersection(*fam)
            red = int(all(tuple(sorted((centre, l))) in common for l in leaves))
            if len(common) <= 2 and 2 + z[k] > len(common) - red:
                survived = False
                break
        if survived:
            counts[3] += 1
    return tuple(counts)


PSETS = [frozenset(p) for p in CROSS16]
SEP16 = [[k2 for k2, f in enumerate(PSETS) if len(e & f) == 1] for e in PSETS]
DIS16 = [[k2 for k2, f in enumerate(PSETS) if not (e & f)] for e in PSETS]


def part2_two_term():
    out = []
    # Singleton endpoint sets.
    expect = {(0, 1): (17, 17, 16, 0), (1, 0): (121, 41, 40, 0), (1, 1): (2, 2, 1, 0)}
    tot = [0, 0, 0, 0]
    nconf = 0
    for a in range(4):
        for b in range(5):
            if a + b == 0:
                continue
            nconf += 1
            res = singleton_endpoint_test(a, b)
            check(res == expect.get((a, b), (1, 1, 0, 0)), "singleton endpoint configuration %d,%d" % (a, b))
            tot = [x + y for x, y in zip(tot, res)]
    check(nconf == 19 and tot == [156, 76, 57, 0], "singleton endpoint totals")
    out.append("no singleton endpoint set: 19 leaf configurations, 156 arrays, 57 with a shortage, 0 survivors")
    # Heavy pairs: arrays with all pair shortages at most one.
    hist = Counter()
    arrays = budgets([1] * 16)
    check(len(arrays) == 18049, "18,049 arrays with pair slack >= -1 and total <= 0")
    for z in arrays:
        if not any(z):
            continue
        neg = {k for k in range(16) if sum(z[j] for j in SEP16[k]) < 0}
        check(len(neg) >= 4, "at least four negative pair cells")
        elig = {k for k in range(16) if sum(1 for j in DIS16[k] if j in neg) <= 1}
        large = {k for k in elig if neg <= set(SEP16[k])}
        large_all = {k for k in range(16) if neg <= set(SEP16[k])}
        check(large == large_all or not large_all - large, "G inside E")
        if large:
            check(len(large) == 1, "unique cell in G")
            h = next(iter(large))
            check(z[h] == -1 and all(x >= 0 for k, x in enumerate(z) if k != h), "pivot shape")
            check(sum(1 for k, x in enumerate(z) if k != h and x != 0) <= 1 and max(z) <= 1, "optional +1")
        hist[(len(elig), len(large))] += 1
    check(dict(hist) == {(0, 0): 17504, (2, 0): 288, (1, 1): 160, (4, 1): 96}, "heavy-pair histogram")
    out.append("heavy pair: 18,049 arrays; nonuniform histogram {(|E|,|G|)}: (0,0) 17504, (2,0) 288, (1,1) 160, (4,1) 96; all >= 4 negative cells")
    # Completion of the second array in the three pivot cases.
    case_counts = {}
    for f in (None, 1, 5):
        z = [0] * 16
        z[0] = -1
        if f is not None:
            z[f] = 1
        neg = {k for k in range(16) if sum(z[j] for j in SEP16[k]) < 0}
        elig = {k for k in range(16) if sum(1 for j in DIS16[k] if j in neg) <= 1}
        check(0 in elig and all(k in neg for k in elig - {0}), "E minus e inside F")
        check(any((elig - {0}) <= set(DIS16[k]) for k in neg), "common disjoint member")
        bounds = []
        for i in range(1, 4):
            for j in range(5, 8):
                s = frozenset((0, 4, i, j))
                t = max(sum(1 for k in neg if PSETS[k] <= s), sum(1 for k in neg if not (PSETS[k] & s)))
                if t:
                    bounds.append(({k for k, x in enumerate(PSETS) if len(x & s) == 1}, 2 if t == 1 else 0))
        check(any(cap == 0 for _, cap in bounds), "a cut with t >= 2")
        hits = [[bi for bi, (u, cap) in enumerate(bounds) if k in u] for k in range(16)]
        check(all(hits[1:]), "every cell but e crosses a capped cut")
        count = 0
        integral = 0
        for extra in [None] + sorted(elig - {0}):
            q = [0] * 16
            if extra is not None:
                q[extra] = -1
            caps = [cap + (1 if (extra is not None and extra in u) else 0) for u, cap in bounds]
            order = [k for k in range(1, 16) if k != extra]

            def rec(idx):
                nonlocal count, integral
                if idx == len(order):
                    q[0] = -sum(q[1:])
                    if q[0] < 0:
                        count += 1
                        rows = [sum(q[4 * i2:4 * i2 + 4]) for i2 in range(4)]
                        cols = [sum(q[j2::4]) for j2 in range(4)]
                        if all((rows[k2 // 4] + cols[k2 % 4] - 2 * q[k2]) % 4 == 0 for k2 in range(16)):
                            integral += 1
                    return
                k = order[idx]
                top = min(caps[bi] for bi in hits[k])
                for val in range(top + 1):
                    q[k] = val
                    for bi in hits[k]:
                        caps[bi] -= val
                    rec(idx + 1)
                    for bi in hits[k]:
                        caps[bi] += val
                q[k] = 0
            rec(0)
        case_counts[f] = (count, integral)
    check(case_counts == {None: (0, 0), 1: (38, 0), 5: (2, 0)}, "pivot completions 0/38/2, none integral")
    out.append("second-array completions in the three pivot cases: 0, 38, 2 arrays; none has integral supply")
    # Total-cost step: intersections of the disjoint sides.
    rows_ = [0, 1, 2, 3]
    cols_ = [4, 5, 6, 7]
    for e in [(r0, c0) for r0 in rows_ for c0 in cols_ if (r0, c0) != (0, 4)]:
        sides = []
        for i in (1, 2, 3):
            for j in (5, 6, 7):
                C = {0, i, 4, j}
                if not side_crosses(C, e):
                    continue
                Cp = {0, i} | (set(cols_) - {4, j})
                other = set(range(8)) - Cp
                check(not side_crosses(Cp, e), "C' keeps e together")
                disjoint_side = other if e[0] in Cp else Cp
                check(not (disjoint_side & set(e)), "disjoint side")
                sides.append(disjoint_side)
        check(sides, "some cut splits e")
        inter = set(range(8))
        for sd in sides:
            inter &= sd
        check(len(inter) <= 1, "intersection of disjoint sides has at most one vertex")
    # S(C) + S(C') = z for every array of the heavy-pair enumeration and all cuts.
    for z in arrays[:2000]:
        ztot = sum(z)
        for i in (1, 2, 3):
            for j in (5, 6, 7):
                C = {0, i, 4, j}
                Cp = {0, i} | (set(cols_) - {4, j})
                sC = sum(z[k] for k in range(16) if side_crosses(C, CROSS16[k]))
                sCp = sum(z[k] for k in range(16) if side_crosses(Cp, CROSS16[k]))
                check(sC + sCp == ztot, "S(C) + S(C') = z")
                A_ = [sum(z[j2] for j2 in SEP16[k]) for k in range(16)]
                check(2 * sC == 4 * ztot - sum(A_[k] for k in range(16) if side_crosses(C, CROSS16[k])), "slack identity")
    # Case Q = {h}: the three cuts around h and g split every other cell.
    h, g = 0, 1                       # cells (0,4) and (0,5)
    split_union = set()
    for i in (1, 2, 3):
        s = {0, i, 4, 5}
        split_union |= {k for k in range(16) if side_crosses(s, CROSS16[k])}
    check(split_union == set(range(16)) - {h, g}, "split cells cover all but h and g")
    out.append("total-cost step: disjoint sides meet in <= 1 vertex; S(C)+S(C')=z and S=2z-(1/2)sum_H A; split cover")
    return out


# ---------------------------------------------------------------------------
# Part II (continued).  Coupled Pluecker word spaces and one-colour filters
# ---------------------------------------------------------------------------

def token_matrices(side):
    """Matrices of the three matchings of a token across a cut.

    The token has legs 0,1,2,3 (target edges 01 and 23); side is the set of
    legs on the row side.  Returns (rows, cols, [M0, M1, M2]) with each matrix
    a list of row bitmasks; M0 = e01 e23 (target), M1 = e02 e13, M2 = e03 e12.
    """
    S = sorted(side)
    Sc = [t for t in range(4) if t not in side]
    nr, nc = 1 << len(S), 1 << len(Sc)
    mats = [[0] * nr for _ in range(3)]
    for x in range(16):
        b = [(x >> t) & 1 for t in range(4)]
        vals = ((b[0] ^ b[1]) & (b[2] ^ b[3]), (b[0] ^ b[2]) & (b[1] ^ b[3]),
                (b[0] ^ b[3]) & (b[1] ^ b[2]))
        r = sum(b[S[t]] << t for t in range(len(S)))
        c = sum(b[Sc[t]] << t for t in range(len(Sc)))
        for m in range(3):
            if vals[m]:
                mats[m][r] |= 1 << c
    return nr, nc, mats


def transpose_rows(rows, nc):
    out = [0] * nc
    for r, v in enumerate(rows):
        for c in range(nc):
            if (v >> c) & 1:
                out[c] |= 1 << r
    return out


def mat_mul2(A, B):
    """Product over GF(2) of square matrices given as row bitmasks."""
    out = []
    for ra in A:
        v = 0
        j = 0
        while ra:
            if ra & 1:
                v ^= B[j]
            ra >>= 1
            j += 1
        out.append(v)
    return out


def kron_rows(A, B, cb):
    out = []
    for ra in A:
        for rb in B:
            v = 0
            j = 0
            x = ra
            while x:
                if x & 1:
                    v |= rb << (j * cb)
                x >>= 1
                j += 1
            out.append(v)
    return out


TOKEN_CLASSES = {"U": (0, 1), "V": (0, 2), "W31": (0, 1, 2), "W13": (3,),
                 "W40": (0, 1, 2, 3), "W04": ()}


def plucker_local_checks():
    # Pluecker identity: the target is the sum of the two alternatives.
    for side in TOKEN_CLASSES.values():
        nr, nc, (M0, M1, M2) = token_matrices(set(side))
        check(all(M0[r] == M1[r] ^ M2[r] for r in range(nr)), "Pluecker identity")
    # Every squarefree quadratic monomial occurs twice among the three matchings.
    mono = Counter()
    for (a, b), (c, e) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        for u in (a, b):
            for v in (c, e):
                mono[(min(u, v), max(u, v))] += 1
    check(len(mono) == 6 and set(mono.values()) == {2}, "monomials twice")
    I4 = [1 << r for r in range(4)]
    E12 = [2, 0, 0, 0]
    # Class U: M1, M2 permutation matrices, N = M0 M1^{-1} = e e^T of rank one, N^2 = 0.
    nr, nc, (M0, M1, M2) = token_matrices({0, 1})
    check(gf2_rank(M0) == 1 and gf2_rank(M1) == 4 and gf2_rank(M2) == 4, "U ranks")
    M1inv = transpose_rows(M1, 4)       # permutation matrix
    check(mat_mul2(M1, M1inv) == I4, "U permutation")
    N = mat_mul2(M0, M1inv)
    check(gf2_rank(N) == 1 and mat_mul2(N, N) == [0, 0, 0, 0], "U: N rank one, N^2=0")
    check(mat_mul2(M2, M1inv) == [I4[r] ^ N[r] for r in range(4)], "U: other choice I+N")
    ecol = [((r & 1) ^ (r >> 1)) for r in range(4)]
    check(N == [(ecol[r] * sum(ecol[c] << c for c in range(4))) for r in range(4)], "U: N = e e^T")
    # Class V: target M0 a permutation matrix, internal M1 rank one, crossing M2.
    nr, nc, (M0, M1, M2) = token_matrices({0, 2})
    check(gf2_rank(M0) == 4 and gf2_rank(M1) == 1 and gf2_rank(M2) == 4, "V ranks")
    M0inv = transpose_rows(M0, 4)
    check(mat_mul2(M0, M0inv) == I4, "V permutation")
    N = mat_mul2(M1, M0inv)
    check(gf2_rank(N) == 1 and mat_mul2(N, N) == [0, 0, 0, 0], "V: N rank one, N^2=0")
    check(mat_mul2(M2, M0inv) == [I4[r] ^ N[r] for r in range(4)], "V: crossing choice I+N")
    # Basis with N = E12 exists for any rank-one square-zero N: check by search.
    found = False
    for cols in permutations(range(1, 16), 4):
        Bm = [sum(((cols[c] >> r) & 1) << c for c in range(4)) for r in range(4)]
        if gf2_rank(Bm) < 4:
            continue
        # columns b_c; need N b_1 = b_0 and N b_0 = N b_2 = N b_3 = 0
        def apply(v):
            return sum((bin(N[r] & v).count("1") & 1) << r for r in range(4))
        if apply(cols[1]) == cols[0] and apply(cols[0]) == 0 and apply(cols[2]) == 0 \
                and apply(cols[3]) == 0:
            found = True
            break
    check(found and E12[0] == 2, "basis with N = E12")
    # Three-to-one: column spaces of the alternatives are planes meeting trivially,
    # distinguished by the singleton rank at the leg paired with the lone leg.
    nr, nc, (M0, M1, M2) = token_matrices({0, 1, 2})
    check(nr == 8 and nc == 2, "3-1 shape")
    check(gf2_rank(M0) == 2 and gf2_rank(M1) == 2 and gf2_rank(M2) == 2, "3-1 ranks")
    c1 = transpose_rows(M1, 2)
    c2 = transpose_rows(M2, 2)
    check(gf2_rank(c1 + c2) == 4, "3-1 column spaces meet trivially")
    # Four-to-zero: the two alternatives are distinct nonzero vectors.
    nr, nc, (M0, M1, M2) = token_matrices({0, 1, 2, 3})
    v1 = transpose_rows(M1, 1)[0]
    v2 = transpose_rows(M2, 1)[0]
    check(v1 and v2 and v1 != v2, "4-0 alternatives independent")


def plucker_cut_lemma_exhaustive():
    """Exhaust the cut lemma over all coefficient functions for up to three tokens."""
    names = sorted(TOKEN_CLASSES)
    data = {}
    for nm in names:
        nr, nc, mats = token_matrices(set(TOKEN_CLASSES[nm]))
        data[nm] = (nr, nc, mats)
    stats = Counter()
    configs = 0
    for k in (1, 2, 3):
        for combo in combinations_with_replacement(names, k):
            configs += 1
            rows_n = prod(data[nm][0] for nm in combo)
            cols_n = prod(data[nm][1] for nm in combo)
            flip = rows_n > cols_n
            mats = []
            for nm in combo:
                nr, nc, ms = data[nm]
                if flip:
                    mats.append((nr, [transpose_rows(m, nc) for m in ms]))
                else:
                    mats.append((nc, ms))
            width = rows_n if flip else cols_n
            height = cols_n if flip else rows_n

            def kron_word(choice):
                cur = [1]
                cw = 1
                for t, (ncols, ms) in enumerate(mats):
                    cur = kron_rows(cur, ms[choice[t]], ncols)
                    cw *= ncols
                return cur
            words = list(product((1, 2), repeat=k))
            wmat = {w: kron_word(w) for w in words}
            target = kron_word((0,) * k)
            # T is the sum of all words; the words are independent.
            acc = [0] * height
            for w in words:
                acc = [a ^ b for a, b in zip(acc, wmat[w])]
            check(acc == target, "T is the sum of all words")
            flat = [sum(row << (r * width) for r, row in enumerate(wmat[w])) for w in words]
            check(gf2_rank(flat) == len(words), "words independent")
            tr = gf2_rank(target)
            adm = [w for w in words
                   if all(combo[t] != "V" or w[t] == 2 for t in range(k))]
            uidx = [t for t in range(k) if combo[t] == "U"]
            nw = len(words)
            # Gray-code walk over all coefficient functions.
            cur = [0] * height
            cvec = 0
            for g in range(1 << nw):
                if g:
                    bit = (g & -g).bit_length() - 1
                    cvec ^= 1 << bit
                    cur = [a ^ b for a, b in zip(cur, wmat[words[bit]])]
                rk = gf2_rank(cur)
                coef = {w: (cvec >> i) & 1 for i, w in enumerate(words)}
                has_adm = any(coef[w] for w in adm)
                if has_adm:
                    stats["a"] += 1
                    check(rk >= tr, "cut lemma (a)")
                    if rk <= tr:
                        stats["b"] += 1
                        for t in uidx:
                            stats["bU"] += 1
                            for w in words:
                                w2 = tuple(3 - w[s] if s == t else w[s] for s in range(k))
                                check(coef[w] == coef[w2], "cut lemma (b)")
                    elif uidx:
                        if any(coef[w] != coef[tuple(3 - w[s] if s == t else w[s]
                                                   for s in range(k))]
                               for t in uidx for w in words):
                            stats["control"] += 1
    return configs, stats


L4 = frozenset(range(4))
R4 = frozenset(range(4, 8))
MIXED16 = [frozenset((i, j)) for i in range(4) for j in range(4, 8)]
BAL36 = [frozenset(a + b) for a in combinations(range(4), 2) for b in combinations(range(4, 8), 2)]


def token_shapes():
    out = []
    for vs in combinations(range(8), 4):
        a, b, c, e = vs
        for m in (((a, b), (c, e)), ((a, c), (b, e)), ((a, e), (b, c))):
            out.append((frozenset(m[0]), frozenset(m[1])))
    return out


def shape_class(shape, S):
    e1, e2 = shape
    n1, n2 = len(e1 & S), len(e2 & S)
    if (n1, n2) in ((2, 0), (0, 2)):
        return "U"
    if (n1, n2) == (1, 1):
        return "V"
    return "W"


def crossing_choice(shape, S):
    """For a V-token at S, the alternative matching with both edges crossing S."""
    e1, e2 = shape
    (u,) = tuple(e1 & S)
    (v,) = tuple(e2 & S)
    (u2,) = tuple(e1 - S)
    (v2,) = tuple(e2 - S)
    return frozenset((frozenset((u, v2)), frozenset((v, u2))))


def supply_cross(side):
    return frozenset(frozenset((i, j)) for i in range(4) for j in range(4, 8)
                     if (i in side) != (j in side))


def demand_cross(side):
    return sum(1 for u in range(8) for v in range(u + 1, 8) if (u in side) != (v in side))


def plucker_k44_checks():
    shapes = token_shapes()
    check(len(shapes) == 210, "210 token shapes")
    # Balanced sides: uniform slack zero; flips partition the cross pairs.
    for G in BAL36:
        H = frozenset(G & L4) | (R4 - G)
        check(H in BAL36, "flip is balanced")
        check(supply_cross(G) | supply_cross(H) == frozenset(frozenset(p) for p in CROSS16)
              and not (supply_cross(G) & supply_cross(H)), "flip partitions supplies")
        check(demand_cross(G) == 16 and demand_cross(H) == 16, "16 demand pairs")
        check(2 * len(supply_cross(G)) == demand_cross(G), "balanced uniform slack 0")
    for X in MIXED16:
        check(2 * len(supply_cross(X)) == demand_cross(X) == 12, "mixed pair slack 0")
    # Every token shape is separated by a balanced side (recipe of the text).
    for shape in shapes:
        e1, e2 = shape
        cands = []
        for e, f in ((e1, e2), (e2, e1)):
            if len(e & L4) == 1:
                cands.append(e)
        if not cands:
            if len(e1 & L4) == 2 and len(e2 & R4) == 2:
                cands.append(e1 | (R4 - e2))
            elif len(e2 & L4) == 2 and len(e1 & R4) == 2:
                cands.append(e2 | (R4 - e1))
            elif len(e1 & L4) == 2 and len(e2 & L4) == 2:
                cands.append(e1 | frozenset((4, 5)))
            else:
                cands.append(e1 | frozenset((0, 1)))
        S = cands[0]
        check(len(S & L4) == len(S & R4), "separating side balanced")
        check(shape_class(shape, S) == "U", "separating side separates")
    # Nested or disjoint sides never conflict (checked on mixed pairs and 2+2 sides).
    sides = MIXED16 + BAL36
    for shape in shapes:
        vs = [S for S in sides if shape_class(shape, S) == "V"]
        for X in vs:
            for Y in vs:
                if X <= Y or Y <= X or not (X & Y):
                    check(crossing_choice(shape, X) == crossing_choice(shape, Y),
                          "laminar sides compatible")
    # Conflicts between mixed pairs and the flip argument.
    conflicts = Counter()
    for X in MIXED16:
        for Y in MIXED16:
            for shape in shapes:
                if shape_class(shape, X) != "V" or shape_class(shape, Y) != "V":
                    continue
                if crossing_choice(shape, X) == crossing_choice(shape, Y):
                    continue
                verts = shape[0] | shape[1]
                conflicts[len(verts & L4)] += 1
                check(len(X & Y) == 1, "conflict pairs share one site")
                l = next(iter(X & Y))
                (v,) = tuple(verts - X - Y)
                check((frozenset((l, v)) in shape), "l paired with v")
                same = (v in L4) == (l in L4)
                good = [G for G in BAL36 if (X | Y) <= G and (v in G or not same)]
                check(good, "a balanced side contains X and Y")
                for G in good:
                    if l in L4:
                        H = frozenset(G & L4) | (R4 - G)
                    else:
                        H = frozenset(G & R4) | (L4 - G)
                    check(shape_class(shape, H) == "U", "flipped side separates the token")
    check(sum(conflicts.values()) == 480 and conflicts == Counter({1: 96, 2: 288, 3: 96}),
          "480 conflicting triples")
    # Deficient mixed pair: the slack map z -> r_i + c_j - 2 z_ij is injective
    # over the rationals and the sixteen slacks sum to six times the total.
    rows = []
    for i in range(4):
        for j in range(4):
            row = [Fraction(0)] * 16
            for jj in range(4):
                row[4 * i + jj] += 1
            for ii in range(4):
                row[4 * ii + j] += 1
            row[4 * i + j] -= 2
            rows.append(row)
    colsum = [sum(rows[r][c] for r in range(16)) for c in range(16)]
    check(colsum == [6] * 16, "sum of pair slacks is 6Z")
    M = [r[:] for r in rows]
    rank = 0
    for c in range(16):
        piv = next((r for r in range(rank, 16) if M[r][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        for r in range(16):
            if r != rank and M[r][c] != 0:
                fct = M[r][c] * Fraction(M[rank][c].denominator, M[rank][c].numerator)
                M[r] = [a - fct * b for a, b in zip(M[r], M[rank])]
        rank += 1
    check(rank == 16, "slack map injective")
    # Single uniform network: reversed split of a 2+2 side.
    for G in BAL36:
        Sg = frozenset(G & L4) | (R4 - G)
        for p in supply_cross(G):
            check((p <= Sg) or not (p & Sg), "no crossing supply crosses reversed split")
        cnt = sum(1 for u in G for v in range(8) if v not in G and ((u in Sg) != (v in Sg)))
        check(cnt == 8, "eight crossing demand pairs in reversed split")
    # Good pair geometry: X, P disjoint mixed pairs.
    for X in MIXED16:
        Ps = [P for P in MIXED16 if not (P & X)]
        check(len(Ps) == 9, "nine disjoint mixed pairs")
        for P in Ps:
            H = frozenset(range(8)) - P
            Y = H - X
            RY = Y & R4
            check(len(Y & L4) == 2 and len(RY) == 2, "Y has two sites of each part")
            (pl,) = tuple(P & L4)
            (pr,) = tuple(P & R4)
            (xr,) = tuple(X & R4)
            S1 = frozenset((pl,)) | RY
            # demand pairs between P and Y crossing S1: four
            cnt = sum(1 for u in P for v in Y if (u in S1) != (v in S1))
            check(cnt == 4, "four P-Y crossings")
            # supplies between P and H crossing S1: exactly the pair pl-xr
            crossing = [p for p in supply_cross(P) if len(p & S1) == 1]
            check(crossing == [frozenset((pl, xr))], "one crossing supply")
            # every token shape with a target edge equal to P lies in U_P
            for shape in shapes:
                if P in shape:
                    check(shape_class(shape, P) == "U", "P-demand tokens in U_P")
    # The final inequality (1 - 1/a) a^12 > a^12/2, a = 2^d, holds iff d >= 2.
    for d in range(1, 65):
        q = 1 << d
        check((2 * (q ** 12 - q ** 11) > q ** 12) == (d >= 2), "d >= 2 threshold")
    # Exponent bookkeeping of the overlap lemma (powers of a = 2^d):
    # dim W_X = dim V * prod dim N_j; inequality (2); the rank sandwich.
    check(12 == 4 + 4 * 2, "dim W_X")
    check(6 - 3 == 1 + 2, "average singleton rank at most a")
    check(4 - 2 + 4 == 6, "lower bound a^6 dim L / dim V")
    check(1 + 2 + 2 == 5 and 5 < 6, "upper bound a^5 < a^6")


K4_EDGES = tuple(combinations(range(4), 2))
K4_STARS = [sum(1 << i for i, e in enumerate(K4_EDGES) if v in e) for v in range(4)]
FILTER_ZERO = frozenset(x for x in range(64) if any((x & s) == 0 for s in K4_STARS))
FILTER_ONE = frozenset(x for x in range(64) if any((x & s) == s for s in K4_STARS))
FILTER_FREE = sorted(set(range(64)) - FILTER_ZERO - FILTER_ONE)
FILTER_REPS = [(150838, 4, (0, 1, 2, 3)), (150870, 24, (0, 2, 1, 3)),
               (150994, 12, (1, 0, 2, 3)), (152918, 4, (0, 1, 2, 3)),
               (153010, 12, (0, 1, 3, 2)), (159184, 8, (0, 3, 2, 1))]
# Rank tables printed in the paper: for each representative and split n
# (internal edges e_n, e_{5-n}) the 16 block ranks for f and for 1+f.
FILTER_TABLES = {
    150838: (("0111011101111221", "1221111011101110"),
             ("0111011101111221", "1221111011101110"),
             ("0111011101111221", "1221111011101110")),
    150870: (("0111011101121121", "1221111011111010"),
             ("0101111101111221", "1211211011101110"),
             ("0111011101111221", "1221111011101110")),
    150994: (("0111011201121111", "1221111111111000"),
             ("0101111101111221", "1211211011101110"),
             ("0101111101111221", "1211211011101110")),
    152918: (("0101111101121121", "1211211011111010"),
             ("0101111101121121", "1211211011111010"),
             ("0111011101111221", "1221111011101110")),
    153010: (("0101111201111211", "1211211111101100"),
             ("0111011101121121", "1221111011111010"),
             ("0101111101111221", "1211211011101110")),
    159184: (("0111011201121111", "1221111111111000"),
             ("0101111201111211", "1211211111101100"),
             ("0001111111111221", "1111211021101110")),
}


def filter_value(k, x):
    if x in FILTER_ZERO:
        return 0
    if x in FILTER_ONE:
        return 1
    return (k >> FILTER_FREE.index(x)) & 1


def permute_graph(x, p):
    return sum(((x >> i) & 1) << K4_EDGES.index(tuple(sorted((p[e[0]], p[e[1]]))))
               for i, e in enumerate(K4_EDGES))


def block_rank2(m00, m01, m10, m11):
    nz = 1 if (m00 | m01 | m10 | m11) else 0
    return nz + ((m00 & m11) ^ (m01 & m10))


def filter_rank_rows(k, n, branch):
    a, b = 1 << n, 1 << (5 - n)
    out = []
    for x in range(64):
        if x & (a | b):
            continue
        m = [filter_value(k, q) ^ branch for q in (x, x | b, x | a, x | a | b)]
        out.append(block_rank2(m[0], m[1], m[2], m[3]))
    return out


def filters_bitsliced():
    """Classify all 2^18 filters at once; bit k of each plane is filter k."""
    nb = len(FILTER_FREE)
    nf = 1 << nb
    full = (1 << nf) - 1
    var = []
    for i in range(nb):
        unit = ((1 << (1 << i)) - 1) << (1 << i)
        var.append(unit * (full // ((1 << (1 << (i + 1))) - 1)))
    def plane(x):
        if x in FILTER_ZERO:
            return 0
        if x in FILTER_ONE:
            return full
        return var[FILTER_FREE.index(x)]
    pass_plane = full
    strict_plane = full
    all15 = full
    for n in range(3):
        a, b = 1 << n, 1 << (5 - n)
        xs = [x for x in range(64) if not x & (a | b)]
        for branch in (0, 1):
            acc = [0] * 6                      # bit planes of the rank sum (< 64)
            for x in xs:
                e = [plane(q) for q in (x, x | b, x | a, x | a | b)]
                if branch:
                    e = [full ^ v for v in e]
                nz = e[0] | e[1] | e[2] | e[3]
                det = (e[0] & e[3]) ^ (e[1] & e[2])
                r0 = nz & (full ^ det)         # rank 1
                r1 = det                       # rank 2
                s0 = acc[0] ^ r0
                c0 = acc[0] & r0
                s1 = acc[1] ^ r1 ^ c0
                carry = (acc[1] & r1) | (acc[1] & c0) | (r1 & c0)
                new = [s0, s1]
                for t in range(2, 6):
                    new.append(acc[t] ^ carry)
                    carry = acc[t] & carry
                check(carry == 0, "no overflow")
                acc = new
            low = acc[0] | acc[1] | acc[2] | acc[3]
            le16 = full ^ (acc[5] | (acc[4] & low))
            lt16 = full ^ (acc[5] | acc[4])
            eq15 = acc[0] & acc[1] & acc[2] & acc[3] & (full ^ (acc[4] | acc[5]))
            pass_plane &= le16
            strict_plane &= lt16
            all15 &= eq15
    strict = []
    x = strict_plane
    while x:
        low = x & -x
        strict.append(low.bit_length() - 1)
        x ^= low
    return pass_plane.bit_count(), strict, (strict_plane & (full ^ all15)) == 0


def filter_checks():
    check(len(FILTER_ZERO) == 23 and len(FILTER_ONE) == 23 and not (FILTER_ZERO & FILTER_ONE),
          "23 forced zeros and ones")
    check(len(FILTER_FREE) == 18, "18 free words")
    # theta_1 = 7/8 for every filter: at each vertex, the zero star pattern only
    # completes into forced zeros and every other pattern completes to a forced
    # one (and dually for 1+f).
    for v, s in enumerate(K4_STARS):
        for pat in range(64):
            if pat & ~s:
                continue
            comps = [x for x in range(64) if x & s == pat]
            if pat == 0:
                check(all(x in FILTER_ZERO for x in comps), "zero star forced")
            else:
                check(any(x in FILTER_ONE for x in comps), "nonzero star completes to one")
            if pat == s:
                check(all(x in FILTER_ONE for x in comps), "full star forced")
            else:
                check(any(x in FILTER_ZERO for x in comps), "non-full star completes to zero")
    npass, strict, all15 = filters_bitsliced()
    check(npass == 1852, "1852 filters pass every cut")
    check(len(strict) == 64 and all15, "64 strict filters, all sums 15")
    # Independent direct recomputation for the strict filters and a sample.
    for k in strict + list(range(0, 1 << 18, 4099)):
        sums = [sum(filter_rank_rows(k, n, br)) for n in range(3) for br in (0, 1)]
        check((k in strict) == (max(sums) < 16), "direct recomputation")
        if k in strict:
            check(sums == [15] * 6, "strict sums 15")
    # The matching rule describes exactly the strict filters.
    match = [x for x in FILTER_FREE if bin(x).count("1") == 2]
    check(match == [12, 18, 33], "perfect matchings")
    paths = []
    for m in match:
        for n in match:
            if m != n:
                paths.append([m | (1 << i) for i in range(6) if (n >> i) & 1])
    check(sorted(x for pr in paths for x in pr) ==
          [x for x in FILTER_FREE if bin(x).count("1") == 3], "paths")
    rule = []
    for k in range(1 << 18):
        if all(filter_value(k, m) == 0 and filter_value(k, 63 ^ m) == 1 for m in match) and \
                all(filter_value(k, p0) != filter_value(k, p1) for p0, p1 in paths):
            rule.append(k)
    check(rule == strict, "matching rule = strict filters")
    # Orbits under S_4 and the complementation identity.
    left = set(strict)
    for k, size, p in FILTER_REPS:
        orbit = set()
        for q in permutations(range(4)):
            orbit.add(sum(filter_value(k, permute_graph(x, q)) << i
                          for i, x in enumerate(FILTER_FREE)))
        check(len(orbit) == size and min(orbit) == k and orbit <= left, "orbit")
        left -= orbit
        for x in range(64):
            check(filter_value(k, permute_graph(63 ^ x, p)) == 1 ^ filter_value(k, x),
                  "f(p zbar) = 1 + f(z)")
        tab = FILTER_TABLES[k]
        for n in range(3):
            for br in (0, 1):
                row = "".join(str(r) for r in filter_rank_rows(k, n, br))
                check(row == tab[n][br], "printed rank table")
                check(sum(int(ch) for ch in row) == 15, "row sums 15")
    check(not left, "six orbits cover the strict filters")
    # The 52 sides: exponents g^2 + 2gh (lower) and 2g^2 + h (upper).
    tested = 0
    for g, sides in ((1, MIXED16), (2, BAL36)):
        h = 4 - g
        for P in sides:
            Hs = frozenset(range(8)) - P
            shore = (P & L4) | (Hs & R4)
            for pr in supply_cross(P):
                check(pr <= shore or not (pr & shore), "supplies stay on one shore")
            kept = [(u, v) for u in range(8) for v in range(u + 1, 8)
                    if not ({u, v} <= Hs and ({u, v} & R4))]
            lower = sum(1 for (u, v) in kept if (u in shore) != (v in shore))
            check(lower == g * g + 2 * g * h, "lower exponent")
            check(lower - (2 * g * g + h) == 2, "gap two")
            tested += 1
    check(tested == 52, "52 sides")
    check(Fraction(7, 8) * 4 > 1 and Fraction(15, 16) * 4 > 1, "theta q^2 > 1")
    return npass


# ---------------------------------------------------------------------------
# Part III.  Ternary labels: M_3(F_3), twenty-six projections, cubic form
# ---------------------------------------------------------------------------

def rank_mod3(rows):
    M = [list(r) for r in rows]
    rk = 0
    nr, nc = len(M), len(M[0])
    for c in range(nc):
        piv = next((r for r in range(rk, nr) if M[r][c] % 3), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = M[rk][c] % 3            # 1 -> 1, 2 -> 2 are their own inverses
        M[rk] = [(x * iv) % 3 for x in M[rk]]
        for r in range(nr):
            if r != rk and M[r][c] % 3:
                f = M[r][c]
                M[r] = [(a - f * b) % 3 for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def inv33_mod3(M):
    """Inverse over F_3 of an invertible 3x3 matrix (adjugate times det)."""
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) % 3
    check(det != 0, "invertible")
    adj = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            r = [x for x in range(3) if x != j]
            c = [y for y in range(3) if y != i]
            minor = M[r[0]][c[0]] * M[r[1]][c[1]] - M[r[0]][c[1]] * M[r[1]][c[0]]
            adj[i][j] = (minor if (i + j) % 2 == 0 else -minor) % 3
    out = [[(adj[i][j] * det) % 3 for j in range(3)] for i in range(3)]
    check(all(sum(M[i][t] * out[t][j] for t in range(3)) % 3 == (1 if i == j else 0)
              for i in range(3) for j in range(3)), "inverse check")
    return out


def rank33(m):
    """Rank over F_3 of a 3x3 matrix given as a 9-tuple (row major)."""
    a, b, c, d, e, f, g, h, i = m
    det = (a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)) % 3
    if det:
        return 3
    minors = (a * e - b * d, a * f - c * d, b * f - c * e, a * h - b * g, a * i - c * g,
              b * i - c * h, d * h - e * g, d * i - f * g, e * i - f * h)
    if any(x % 3 for x in minors):
        return 2
    return 1 if any(m) else 0


PROJ13 = [v for v in product(range(3), repeat=3)
          if any(v) and v[next(t for t in range(3) if v[t])] == 1]


def part3_matrix_space():
    mats = list(product(range(3), repeat=9))
    ranks = [rank33(m) for m in mats]
    shells = Counter(ranks)
    check(shells == {0: 1, 1: 338, 2: 8112, 3: 11232}, "shell sizes")
    n = [1, 338, 8112, 11232]
    # Eigenvalues of the rank-r Cayley graphs at a character of rank h:
    # lambda = (3 N0 - n_r)/2 with N0 = #{rank r : X11+...+Xhh = 0}.
    table = {}
    for h in range(4):
        N0 = Counter()
        for m, r in zip(mats, ranks):
            if (sum(m[4 * t] for t in range(h))) % 3 == 0:
                N0[r] += 1
        for r in (1, 2, 3):
            check((3 * N0[r] - n[r]) % 2 == 0, "integral eigenvalue")
            table[(h, r)] = (3 * N0[r] - n[r]) // 2
    expect = {0: (338, 8112, 11232), 1: (95, 336, -432), 2: (14, -69, 54), 3: (-13, 39, -27)}
    for h in range(4):
        check(tuple(table[(h, r)] for r in (1, 2, 3)) == expect[h], "eigenvalue table")
    # Spot check: the eigenvalue depends only on rank Z (two further Z per rank).
    zs = {1: [(1, 2, 0, 2, 1, 0, 0, 0, 0), (0, 1, 1, 0, 2, 2, 0, 0, 0)],
          2: [(1, 1, 0, 0, 1, 1, 2, 0, 1), (0, 1, 2, 1, 0, 0, 1, 1, 2)],
          3: [(1, 1, 0, 0, 1, 1, 1, 0, 1), (2, 1, 1, 1, 2, 1, 1, 1, 2)]}
    for h, lst in zs.items():
        for Z in lst:
            check(rank33(Z) == h, "spot Z rank")
            cnt = {r: Counter() for r in (1, 2, 3)}
            for m, r in zip(mats, ranks):
                if r:
                    cnt[r][sum(x * y for x, y in zip(Z, m)) % 3] += 1
            for r in (1, 2, 3):
                check(cnt[r][1] == cnt[r][2], "real character sum")
                check(cnt[r][0] - cnt[r][1] == table[(h, r)], "rank invariance spot check")
    # Laplacian comparisons L3 <= 48 L1 and L2 <= 32 L1, equality iff h <= 1.
    for h in range(4):
        l1 = 338 - table[(h, 1)]
        l2 = 8112 - table[(h, 2)]
        l3 = 11232 - table[(h, 3)]
        check(l3 <= 48 * l1 and (l3 == 48 * l1) == (h <= 1), "L3 <= 48 L1")
        check(l2 <= 32 * l1 and (l2 == 32 * l1) == (h <= 1), "L2 <= 32 L1")
    check(48 * 338 * 9 == 13 * 11232, "sharpness 48*338*9 = 13*11232")
    check(18 * 48 * 338 == 26 * 11232 and 18 * 32 * 338 == 24 * 8112, "equality in (1)")
    # Fibre cuts: a difference of rank r is crossed by 2 * #(v outside kernel) cuts.
    for m, r in zip(mats, ranks):
        if r:
            outside = sum(1 for v in PROJ13
                          if any(sum(m[3 * i + j] * v[j] for j in range(3)) % 3 for i in range(3)))
            check(2 * outside == {1: 18, 2: 24, 3: 26}[r], "fibre-cut crossing counts")
    check(len(PROJ13) == 13 and 13 * 27 == 351, "351 fibre cuts")
    # Ratio comparisons: 1 < 3sqrt2/4 < 9sqrt3/13; 12 <= 9 sqrt2; 1 <= 9 sqrt3/13.
    check(16 < 18 and 18 * 169 < 243 * 16, "price ratios increase")
    check(144 <= 162 and 169 <= 243, "coefficient comparisons")
    # Width-48 impossibility, exhausted for three rank-one differences (the proof is general).
    def apply(M, v):
        return tuple(sum(M[3 * i + j] * v[j] for j in range(3)) % 3 for i in range(3))
    reps = [(1, 0, 0, 0, 0, 0, 0, 0, 0), (1, 1, 0, 2, 2, 0, 0, 0, 0), (0, 0, 1, 0, 0, 2, 0, 0, 1)]
    samples = 0
    for Dl in reps:
        check(rank33(Dl) == 1, "rank-one difference")
        outs = [v for v in PROJ13 if any(apply(Dl, v))]
        check(len(outs) == 9, "nine directions outside the kernel")
        for k in (2, 3):
            for vs in combinations(outs, k):
                if rank_mod3([list(v) for v in vs]) < k:
                    continue
                # complete to a basis and solve Gamma on it
                basis = list(vs)
                for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
                    if len(basis) < 3 and rank_mod3([list(b) for b in basis] + [list(e)]) > len(basis):
                        basis.append(e)
                inv = inv33_mod3([[basis[c][r] for c in range(3)] for r in range(3)])
                choices = [[tuple((s * x) % 3 for x in apply(Dl, v)) for s in (1, 2)] for v in vs]
                free = [list(product(range(3), repeat=3))] * (3 - k)
                for imgs in product(*(choices + free)):
                    G = [[sum(imgs[t][i] * inv[t][j] for t in range(3)) % 3 for j in range(3)]
                         for i in range(3)]
                    check(all(apply(sum(G, []), v) in ch for v, ch in zip(vs, choices)),
                          "Gamma solves the constraints")
                    check(rank_mod3(G) <= (2 if k == 2 else 1), "width-48 impossibility")
                    samples += 1
    # Forced slack and the uniform widths that pass and save price.
    check(351 - (13 + 2 * 13) == 312 and 351 - (13 + 2 * 52) == 234, "forced slack counts")
    pairs1 = 19683 * 338 // 2
    pairs2 = 19683 * 8112 // 2
    pairs3 = 19683 * 11232 // 2
    ok3 = [W for W in range(1, 200)
           if 18 * W * pairs1 - 26 * pairs3 >= 312 and (W * pairs1) ** 2 < 3 * pairs3 ** 2]
    ok2 = [W for W in range(1, 200)
           if 18 * W * pairs1 - 24 * pairs2 >= 234 and (W * pairs1) ** 2 < 2 * pairs2 ** 2]
    check(ok3 == list(range(49, 58)) and ok2 == [33], "widths 49..57 and 33")
    return samples


# The twenty-six projections ------------------------------------------------

P26_POINTS = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
P26_NORMALS = [tuple(reversed(p)) for p in P26_POINTS]
P26_REPAIR = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]


def p26_setup():
    B = [[1, 0, 1], [0, 1, 0], [2, 0, 0]]
    Binv = [[0, 0, 2], [0, 1, 0], [1, 0, 1]]
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    check(all(sum(B[i][t] * Binv[t][j] for t in range(3)) % 3 == I3[i][j]
              for i in range(3) for j in range(3)), "B inverse")
    allv = list(product(range(3), repeat=3))
    def mat_point(x):
        xBx = sum(x[i] * B[i][j] * x[j] for i in range(3) for j in range(3)) % 3
        check(xBx != 0, "point denominator")
        xtB = [sum(x[i] * B[i][j] for i in range(3)) % 3 for j in range(3)]
        return [[(x[i] * xtB[j] * xBx) % 3 for j in range(3)] for i in range(3)]
    def mat_plane(a):
        Bia = [sum(Binv[i][j] * a[j] for j in range(3)) % 3 for i in range(3)]
        den = sum(a[i] * Bia[i] for i in range(3)) % 3
        check(den != 0, "plane denominator")
        return [[(I3[i][j] - Bia[i] * a[j] * den) % 3 for j in range(3)] for i in range(3)]
    labels = ([mat_point(x) for x in P26_POINTS] + [mat_plane(a) for a in P26_NORMALS] +
              [[[0] * 3 for _ in range(3)], [r[:] for r in I3]])
    subs = ([frozenset(tuple((c * t) % 3 for t in x) for c in range(3)) for x in P26_POINTS] +
            [frozenset(v for v in allv if sum(p * q for p, q in zip(a, v)) % 3 == 0)
             for a in P26_NORMALS] + [frozenset([(0, 0, 0)]), frozenset(allv)])
    dims = [{1: 0, 3: 1, 9: 2, 27: 3}[len(s)] for s in subs]
    for A, S in zip(labels, subs):
        AA = [[sum(A[i][t] * A[t][j] for t in range(3)) % 3 for j in range(3)] for i in range(3)]
        check(AA == A, "idempotent")
        img = frozenset(tuple(sum(A[i][j] * v[j] for j in range(3)) % 3 for i in range(3))
                        for v in allv)
        check(img == S, "image of the projection")
    check(frozenset(tuple((c * t) % 3 for t in (0, 0, 1)) for c in range(3)) not in subs,
          "point <e3> omitted")
    rk = {}
    for i in range(26):
        for j in range(i + 1, 26):
            D = [[(labels[i][r][c] - labels[j][r][c]) % 3 for c in range(3)] for r in range(3)]
            r = rank_mod3(D)
            check(r == dims[i] + dims[j] - 2 * dims_of(subs[i] & subs[j]), "rank formula")
            rk[(i, j)] = r
    return subs, rk


def dims_of(S):
    return {1: 0, 3: 1, 9: 2, 27: 3}[len(S)]


def p26_weight(i, j, subs):
    if i > j:
        i, j = j, i
    near = lambda s: (s % 12) < 3
    if (i, j) == (24, 25):
        return -6
    if j in (24, 25):
        ispt = i < 12
        if (j == 24) == ispt:
            return 32 if near(i) else 25
        return 13 if near(i) else -4
    if (i < 12) == (j < 12):
        if near(i) and near(j):
            return 36
        if near(i) != near(j):
            return -3
        ti = P26_POINTS[i % 12] if i < 12 else P26_NORMALS[i % 12]
        tj = P26_POINTS[j % 12] if j < 12 else P26_NORMALS[j % 12]
        return 15 if ti[1] == tj[1] else 11
    p, q = (i, j) if i < 12 else (j, i)
    if subs[p] <= subs[q]:
        check(not (near(p) and near(q)), "no near incidence")
        return 62 if near(p) != near(q) else 70
    if near(p) and near(q):
        return -10
    return -29 if near(p) != near(q) else -32


def part3_projections():
    subs, rk = p26_setup()
    check(Counter(rk.values()) == {1: 69, 2: 156, 3: 100}, "rank distribution")
    W = {(i, j): p26_weight(i, j, subs) for i in range(26) for j in range(i + 1, 26)}
    check(sum(v for v in W.values() if v > 0) == 4806 and
          -sum(v for v in W.values() if v < 0) == 3102, "totals 4806 and 3102")
    byr = Counter()
    for e, v in W.items():
        byr[rk[e]] += v
    check(byr == {1: 3648, 2: 924, 3: -2868}, "w . d_{b,c} = 3648 + 924 b - 2868 c")
    # The 108-element group preserves ranks and weights.
    allsub = {s: k for k, s in enumerate(subs)}
    perms = []
    for a, b, c, d, e in product(range(3), (1, 2), range(3), range(3), (1, 2)):
        g = [[1, 0, 0], [a, b, 0], [c, d, e]]
        p = [allsub[frozenset(tuple(sum(g[i][j] * v[j] for j in range(3)) % 3 for i in range(3))
                              for v in S)] for S in subs]
        for (i, j), v in W.items():
            key = (min(p[i], p[j]), max(p[i], p[j]))
            check(W[key] == v and rk[key] == rk[(i, j)], "group preserves weights")
        perms.append(p)
    check(len(perms) == 108 and len({tuple(p) for p in perms}) == 108, "108 symmetries")
    Wm = [[0] * 26 for _ in range(26)]
    for (i, j), v in W.items():
        Wm[i][j] = v
        Wm[j][i] = v
    # Orbit representatives of point masks.
    seen = set()
    reps = []
    for M in range(4096):
        if M in seen:
            continue
        orb = set()
        for p in perms:
            orb.add(sum(1 << p[i] for i in range(12) if (M >> i) & 1))
        seen |= orb
        reps.append((M, len(orb)))
    check(len(reps) == 120 and sum(s for _, s in reps) == 4096, "120 point-mask orbits")
    VQQ = [0] * 4096
    for N in range(4096):
        VQQ[N] = sum(Wm[12 + a][12 + b] for a in range(12) for b in range(a + 1, 12)
                     if ((N >> a) & 1) != ((N >> b) & 1))
    tight_count = 0
    minimum = None
    tight_reps = []
    for M, osz in reps:
        inC = [(M >> i) & 1 for i in range(12)]
        for F in (0, 1):
            const = 0
            for a in range(12):
                for b in range(a + 1, 12):
                    if inC[a] != inC[b]:
                        const += Wm[a][b]
                if inC[a]:
                    const += Wm[a][24] + sum(Wm[a][12 + j] for j in range(12))
                if inC[a] != F:
                    const += Wm[a][25]
            if F:
                const += Wm[24][25] + sum(Wm[12 + j][25] for j in range(12))
            lin = []
            for j in range(12):
                q = 12 + j
                delta = sum(-Wm[a][q] if inC[a] else Wm[a][q] for a in range(12))
                delta += Wm[q][24] + (-Wm[q][25] if F else Wm[q][25])
                lin.append(delta)
            L = [0] * 4096
            for N in range(1, 4096):
                L[N] = L[N & (N - 1)] + lin[(N & -N).bit_length() - 1]
            vals = [const + x + y for x, y in zip(L, VQQ)]
            start = 1 if (M == 0 and F == 0) else 0       # skip the empty cut
            m = min(vals[start:])
            minimum = m if minimum is None else min(minimum, m)
            z = vals[start:].count(0)
            tight_count += z * osz
            for N in range(start, 4096):
                if vals[N] == 0:
                    tight_reps.append(M | (N << 12) | (F << 25))
    check(minimum == 0 and tight_count == 431, "all cuts nonnegative, exactly 431 tight")
    def cutval(C):
        return sum(v for (i, j), v in W.items() if ((C >> i) & 1) != ((C >> j) & 1))
    tight = set()
    for C in tight_reps:
        for p in perms:
            tight.add(sum(1 << p[i] for i in range(26) if (C >> i) & 1))
    check(len(tight) == 431 and all(cutval(C) == 0 for C in tight), "431 tight cuts expanded")
    # Brute-force spot check of the enumeration on a deterministic sample of cuts.
    x = 12345
    for _ in range(300):
        x = (x * 1103515245 + 12345) % (1 << 31)
        C = (x >> 3) & ((1 << 26) - 1) & ~(1 << 24)
        if C:
            check(cutval(C) >= (0 if C in tight else 1), "sample cut")
    # Tight-cut orbits under the group.
    rem = set(tight)
    orbits = []
    while rem:
        C = min(rem)
        orb = {sum(1 << p[i] for i in range(26) if (C >> i) & 1) for p in perms}
        rem -= orb
        orbits.append((C, len(orb)))
    sizes = sorted((s for _, s in orbits), reverse=True)
    check(sizes == [54, 54] + [27] * 9 + [18, 18] + [9] * 4 + [3, 3, 1, 1], "tight orbit sizes")
    for C, s in orbits:
        check(tuple(i for i in range(26) if (C >> i) & 1) in P26_ORBIT_TABLE, "printed orbit table")
        check(P26_ORBIT_TABLE[tuple(i for i in range(26) if (C >> i) & 1)] == s, "printed size")
    # The repair: nine rank-one pairs crossing every tight cut.
    check(all(rk[pr] == 1 for pr in P26_REPAIR), "repair pairs have rank one")
    for C in tight:
        check(any(((C >> i) & 1) != ((C >> j) & 1) for i, j in P26_REPAIR), "repair hits")
    # Gap: 2868 sqrt3 - 924 sqrt2 - 3648 - 9 > 3, by integer enclosures.
    s3 = 1732050           # s3^2 < 3*10^12
    s2 = 1414214           # s2^2 > 2*10^12
    check(s3 * s3 < 3 * 10 ** 12 and s2 * s2 > 2 * 10 ** 12, "enclosures")
    check(2868 * s3 - 924 * s2 - (3648 + 9 + 3) * 10 ** 6 > 0, "gap > 3")
    t3 = 1732051
    t2 = 1414213
    check(t3 * t3 > 3 * 10 ** 12 and t2 * t2 < 2 * 10 ** 12, "upper enclosures")
    check(2868 * t3 - 924 * t2 - (3648 + 9 + 4) * 10 ** 6 < 0, "gap < 4")
    return len(orbits)


P26_ORBIT_TABLE = {
    (0, 3, 10, 11, 12, 13, 15, 16, 17, 18, 21, 25): 54,
    (0, 3, 5, 7, 8, 12, 14, 15, 16, 17, 18, 19, 21, 25): 54,
    (0, 3, 5, 12, 15, 16): 27,
    (0, 2, 3, 5, 8, 9, 15, 16, 18, 19): 27,
    (7, 8, 10, 11, 13, 14, 16, 17, 18, 21): 27,
    (0, 7, 8, 10, 11, 13, 14, 16, 17, 18, 21, 25): 27,
    (0, 3, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 21, 25): 27,
    (0, 2, 3, 7, 9, 10, 13, 15, 17, 18, 19, 21, 25): 27,
    (0, 2, 3, 7, 12, 14, 15, 17, 18, 19, 21, 25): 27,
    (3, 7, 9, 10, 12, 13, 14, 15, 17, 18, 19, 21, 25): 27,
    (0, 3, 5, 7, 10, 12, 15, 16, 17, 18, 19, 21, 22, 25): 27,
    (3, 8, 11, 16, 18, 21): 18,
    (3, 7, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 25): 18,
    (0, 3, 6, 9, 15): 9,
    (3, 12, 15, 18, 21): 9,
    (0, 2, 3, 7, 11, 15, 16, 17, 18, 19, 20, 21, 25): 9,
    (0, 1, 2, 3, 5, 12, 15, 16, 18, 19, 21, 22, 25): 9,
    (3, 4, 5, 12): 3,
    (0, 15, 16, 17): 3,
    (0, 1, 2): 1,
    (12, 13, 14): 1,
}


# The universal cubic form --------------------------------------------------

def poly_mul(P, Q):
    """Formal product over F_2 of polynomials given as sets of monomials
    (sorted tuples of variable names, repetitions allowed)."""
    out = Counter()
    for a in P:
        for b in Q:
            out[tuple(sorted(a + b))] += 1
    return {m for m, c in out.items() if c % 2}


def poly_add(P, Q):
    return set(P) ^ set(Q)


def lin(*names):
    return {(n,) for n in names}


def cubic(L1, L2, L3, L4, L5, L6):
    return poly_add(poly_mul(poly_mul(L1, L2), L3), poly_mul(poly_mul(L4, L5), L6))


def m_of_W(W):
    m = 2
    while comb(m, m // 2) < (1 << W):
        m += 2
    return m


def part3_cubic():
    ONE = {()}
    # Copy and NAND gates (subscripts named by the value each end encodes).
    copy = cubic(lin("x0"), lin("y0"), lin("z0"), lin("x1"), lin("y1"), lin("z1"))
    check(copy == {("x0", "y0", "z0"), ("x1", "y1", "z1")}, "copy gate")
    nand = cubic(lin("x0", "x1"), lin("y0", "y1"), lin("z1"), lin("x1"), lin("y1"), lin("z0", "z1"))
    check(nand == {tuple(sorted(("x%d" % a, "y%d" % b, "z%d" % (1 - (a & b)))))
                   for a in (0, 1) for b in (0, 1)}, "NAND gate")
    # Controlled swap: a,b,c are sinks (used if absent), d,e,f sources (used if present).
    swap = cubic(lin("a"), lin("b", "e"), lin("c", "f"), lin("d"), lin("b", "f"), lin("c", "e"))
    expect = set()
    for ctl in (0, 1):
        for i1 in (0, 1):
            for i2 in (0, 1):
                o1, o2 = (i1, i2) if ctl == 0 else (i2, i1)
                mono = []
                if not ctl:
                    mono.append("a")
                if ctl:
                    mono.append("d")
                if not i1:
                    mono.append("b")
                if not i2:
                    mono.append("c")
                if o1:
                    mono.append("e")
                if o2:
                    mono.append("f")
                expect.add(tuple(sorted(mono)))
    check(swap == expect and len(swap) == 8, "controlled swap")
    # Gamma(111000) = Gamma(111100) = 1: the support meets both parities.
    gam = lambda x: (x[0] & x[1] & x[2]) ^ (x[3] & x[4] & x[5])
    check(gam((1, 1, 1, 0, 0, 0)) == 1 and gam((1, 1, 1, 1, 0, 0)) == 1, "non-Pfaffian values")
    # Parity summation: sum over F_2^n of a degree-n product = coefficient of y1...yn.
    x = 987654321
    for trial in range(60):
        n = 2 + trial % 6
        names = ["y%d" % i for i in range(n)]
        forms = []
        for _ in range(n):
            x = (x * 1103515245 + 12345) % (1 << 31)
            mask = (x >> 7) % ((1 << n) - 1) + 1
            forms.append(mask)
        prodp = ONE
        for mask in forms:
            prodp = poly_mul(prodp, {(names[i],) for i in range(n) if (mask >> i) & 1})
        coef = 1 if tuple(sorted(names)) in prodp else 0
        total = 0
        for y in range(1 << n):
            val = 1
            for mask in forms:
                val &= bin(mask & y).count("1") & 1
            total ^= val
        check(total == coef, "parity summation lemma")
    # Wire calculus: NAND between two pins and a readout; the coefficient of the
    # product of all wire variables is [NAND(alpha, beta) = c].
    for al in (0, 1):
        for be in (0, 1):
            for c in (0, 1):
                g = cubic(lin("X0", "X1"), lin("Y0", "Y1"), lin("Z1"), lin("X0"), lin("Y0"),
                          lin("Z0", "Z1"))      # receiver ends use complemented subscripts
                prodp = poly_mul(poly_mul(poly_mul(g, lin("X%d" % al)), lin("Y%d" % be)),
                                 lin("Z%d" % (1 - c)))
                full = tuple(sorted(("X0", "X1", "Y0", "Y1", "Z0", "Z1")))
                check((full in prodp) == ((1 - (al & be)) == c), "NAND wiring")
    # Controlled swap wired to a pinned control, two lane sources and two lane sinks.
    for s in (0, 1):
        for o1 in (0, 1):
            for o2 in (0, 1):
                for q1 in (0, 1):
                    for q2 in (0, 1):
                        pin = lin("a") if s else lin("C0")          # sender of the control pair
                        recv = lin("C0", "d")                       # unrestricted receiver
                        src1 = lin("b") if o1 else ONE
                        src2 = lin("c") if o2 else ONE
                        snk1 = ONE if q1 else lin("e")
                        snk2 = ONE if q2 else lin("f")
                        prodp = swap
                        for fct in (pin, recv, src1, src2, snk1, snk2):
                            prodp = poly_mul(prodp, fct)
                        full = tuple(sorted(("C0", "a", "b", "c", "d", "e", "f")))
                        want = (q1, q2) == ((o1, o2) if s == 0 else (o2, o1))
                        check((full in prodp) == want, "swap wiring")
    # Packet sizes.
    for W in range(1, 513):
        m = m_of_W(W)
        c = ceil_log2(W + 1)
        nxt = W + 2 * c + 2
        nxt += nxt % 2
        check(m <= 2 * W and m <= nxt, "packet size bounds")
    for m in range(2, 1101, 2):
        check(comb(m, m // 2) * (m + 1) >= (1 << m), "central binomial bound")
    # Fixed-weight packets: equal-size marks are complementary iff labels agree.
    for W in (1, 2, 3):
        m = m_of_W(W)
        subsets = [frozenset(c) for c in combinations(range(m), m // 2)][:1 << W]
        for i, Ci in enumerate(subsets):
            for j, Cj in enumerate(subsets):
                other = frozenset(range(m)) - Cj
                once = all((p in Ci) + (p in other) == 1 for p in range(m))
                check(once == (i == j), "packet consistency")
    return [m_of_W(W) for W in (1, 2, 3, 4, 8, 16, 64)]


# End-to-end test of the cubic normal form ------------------------------------
#
# A builder realises the construction of the universal cubic form literally:
# logical wires (two variables, opposite labels), copy / NAND / controlled-swap
# gates, padded terminals (pins, readouts, free terminals, starts), fixed-weight
# packet lines driven by control chains.  The value of the built network is the
# coefficient of the full monomial (parity summation lemma), computed by a
# pruned expansion of the product of the factors.

class CubicBuilder:
    def __init__(self):
        self.nv = 0
        self.factors = []           # each factor: list of monomials (tuples of variables)
        self.alias = {}
        self.bits = []

    def var(self):
        self.nv += 1
        return self.nv - 1

    def wire(self):
        al, th = self.var(), self.var()
        return (al, th), (th, al)   # producer port, consumer port

    def pad(self, monos):
        u, w = self.var(), self.var()
        self.factors.append([m + (u, w) for m in monos])

    def copy(self, i, o1, o2):
        self.factors.append([(i[a], o1[a], o2[a]) for a in (0, 1)])

    def nand(self, i1, i2, o):
        self.factors.append([(i1[a], i2[b], o[1 - (a & b)]) for a in (0, 1) for b in (0, 1)])

    def swap(self, a, b, c, d, e, f):
        # a(b+e)(c+f) + d(b+f)(c+e)
        self.factors.append([(a, b, c), (a, b, f), (a, e, c), (a, e, f),
                             (d, b, c), (d, b, e), (d, f, c), (d, f, e)])

    # signals -----------------------------------------------------------------
    def src_pin(self, b):
        p, c = self.wire()
        self.pad([(p[b],)])
        return self.new_bit(c)

    def src_guess(self):
        p, c = self.wire()
        self.pad([(p[0],), (p[1],)])
        return self.new_bit(c)

    def new_bit(self, cons):
        bit = [cons]
        self.bits.append(bit)
        return bit

    def use(self, bit):
        p1, c1 = self.wire()
        p2, c2 = self.wire()
        self.copy(bit[0], p1, p2)
        bit[0] = c2
        return c1

    def NAND(self, b1, b2):
        p, c = self.wire()
        self.nand(self.use(b1), self.use(b2), p)
        return self.new_bit(c)

    def NOT(self, b):
        return self.NAND(b, b)

    def AND(self, b1, b2):
        return self.NOT(self.NAND(b1, b2))

    def OR(self, b1, b2):
        return self.NAND(self.NOT(b1), self.NOT(b2))

    def predicate(self, inputs, table):
        """Signal computing table[z] (z read little-endian from inputs)."""
        acc = None
        for z in range(1 << len(inputs)):
            if not table[z]:
                continue
            term = None
            for k, b in enumerate(inputs):
                lit = b if (z >> k) & 1 else self.NOT(b)
                term = lit if term is None else self.AND(term, lit)
            acc = term if acc is None else self.OR(acc, term)
        return acc if acc is not None else self.src_pin(0)

    def check1(self, bit):
        self.pad([(self.use(bit)[1],)])

    def close_bits(self):
        for bit in self.bits:
            self.pad([(bit[0][0],), (bit[0][1],)])
        self.bits = []

    # packets -----------------------------------------------------------------
    def packet_end(self, label_bits, W, marking):
        m = m_of_W(W)
        subsets = [frozenset(c) for c in combinations(range(m), m // 2)][:1 << W]
        P0 = frozenset(range(m // 2))
        cur = [None] * m
        for i in sorted(P0):
            t = self.var()
            self.pad([(t,)])                          # start factor t*u*w
            cur[i] = t
        for beta in range(1 << W):
            target = subsets[beta] if marking else frozenset(range(m)) - subsets[beta]
            outs = sorted(P0 - target)
            ins = sorted(target - P0)
            ind = None
            for k, b in enumerate(label_bits):
                lit = b if (beta >> k) & 1 else self.NOT(b)
                ind = lit if ind is None else self.AND(ind, lit)
            cons = self.use(ind)
            a = cons[0]
            for i, j in zip(outs, ins):
                bvar = cur[i] if cur[i] is not None else self.var()
                cvar = cur[j] if cur[j] is not None else self.var()
                d, e, f = self.var(), self.var(), self.var()
                self.swap(a, bvar, cvar, d, e, f)
                cur[i], cur[j] = e, f
                a = d
            self.pad([(a,), (cons[1],)])              # discard closes the control chain
        return cur


def cubic_network(sites, bonds, x):
    """sites: list of (number of hidden bits, truth table); every site has one
    boundary leg.  bonds: dict (u, v) -> width.  Input order of the table at v:
    leg, then the label bits of incident bonds in sorted order, then hidden."""
    cb = CubicBuilder()
    ends = {}
    for v, (nh, table) in enumerate(sites):
        leg = cb.src_pin(x[v])                        # readout of the boundary leg
        inputs = [leg]
        labels = {}
        for e in sorted(bonds):
            if v in e:
                labels[e] = [cb.src_guess() for _ in range(bonds[e])]
                inputs += labels[e]
        inputs += [cb.src_guess() for _ in range(nh)]
        cb.check1(cb.predicate(inputs, table))
        for e in sorted(labels):
            ends[(e, v)] = cb.packet_end(labels[e], bonds[e], v == e[0])
        cb.close_bits()
    # identify the final out-ports of each packet line
    rep = list(range(cb.nv))
    extra = 0
    for e in bonds:
        for cu, cv in zip(ends[(e, e[0])], ends[(e, e[1])]):
            if cu is not None and cv is not None:
                rep[cv] = cu
            elif cu is None and cv is None:
                extra += 1
    factors = [[tuple(rep[t] for t in mono) for mono in f] for f in cb.factors]
    return factors, len(set(rep)) + extra


def full_coefficient(factors, nvars):
    allv = sorted({t for f in factors for mono in f for t in mono})
    if len(allv) != nvars:
        return 0
    index = {t: k for k, t in enumerate(allv)}
    last = {}
    for k, f in enumerate(factors):
        for mono in f:
            for t in mono:
                last[t] = k
    masks = [[sum(1 << index[t] for t in mono) for mono in f] for f in factors]
    done_at = [0] * len(factors)
    for t, k in last.items():
        done_at[k] |= 1 << index[t]
    states = {0: 1}
    req = 0
    for k, f in enumerate(masks):
        req |= done_at[k]
        new = {}
        for s in states:
            for mo in f:
                if s & mo == 0:
                    n = s | mo
                    if n & req == req:
                        new[n] = new.get(n, 0) ^ 1
        states = {s: 1 for s, c in new.items() if c}
    return states.get((1 << nvars) - 1, 0)


def cubic_end_to_end():
    count = 0
    seed = 2718281
    for trial in range(3):
        bonds = {(0, 1): 1, (1, 2): 2}
        shapes = [(0, 2), (1, 5), (0, 3)]          # (hidden bits, number of table inputs)
        sites = []
        for nh, nin in shapes:
            table = []
            for _ in range(1 << nin):
                seed = (seed * 1103515245 + 12345) % (1 << 31)
                table.append((seed >> 16) & 1)
            sites.append((nh, table))
        values = []
        for xs in range(8):
            x = [(xs >> v) & 1 for v in range(3)]
            # direct evaluation of the original network
            direct = 0
            for y01, y12, h in product(range(2), range(4), range(2)):
                t0 = sites[0][1][x[0] | (y01 << 1)]
                t1 = sites[1][1][x[1] | (y01 << 1) | (y12 << 2) | (h << 4)]
                t2 = sites[2][1][x[2] | (y12 << 1)]
                direct ^= t0 & t1 & t2
            factors, nvars = cubic_network(sites, bonds, x)
            check(nvars == 3 * len(factors), "variables = 3 x factors")
            occ = Counter(t for f in factors for t in set(u for mono in f for u in mono))
            check(max(occ.values()) <= 2, "each variable in at most two factors")
            check(all(len(mono) == 3 and len(set(mono)) == 3 for f in factors for mono in f),
                  "homogeneous squarefree cubic factors")
            check(all(len({u for mono in f for u in mono}) <= 6 for f in factors),
                  "at most six variables per factor")
            check(full_coefficient(factors, nvars) == direct, "cubic normal form reproduces N(x)")
            values.append(direct)
            count += 1
        check(len(set(values)) == 2, "non-constant test network")
    return count


def m_of_W_fast(W):
    """m(W), searching upward from the least even integer exceeding W
    (C(m, m/2) < 2^m forces m > W)."""
    m = W + 1 if W % 2 else W + 2
    while comb(m, m // 2) < (1 << W):
        m += 2
    return m


LOADS_478 = [64, 47, 38, 41, 38, 23, 12, 12, 47, 28, 23, 20, 41, 20, 12, 12]


def cubic_corollary():
    """Copies of the 478-network in cubic normal form beat 80B for n >= 512."""
    for W in range(1, 513):
        check(m_of_W_fast(W) == m_of_W(W), "fast packet size")
    check(sum(LOADS_478) == 478 and min(LOADS_478) > 0 and max(LOADS_478) == 64, "478 loads")
    n = 512
    exact = sum(m_of_W_fast(n * s) for s in LOADS_478)
    check(exact < 480 * n, "exact cubic supply at n = 512 below 480n")
    for s in LOADS_478:
        W = n * s
        nxt = W + 2 * ceil_log2(W + 1) + 2
        nxt += nxt % 2
        check(m_of_W_fast(W) <= nxt, "packet bound at n = 512")
    for n in range(512, 4097):
        bound = sum(n * s + 2 * ceil_log2(n * s + 1) + 3 for s in LOADS_478)
        check(bound < 480 * n, "crude bound below 480n")
        t = n.bit_length() - 1
        check(ceil_log2(64 * n + 1) <= t + 7, "ceil log2(64n+1) <= t+7")
    for t in range(9, 400):
        check(32 * t + 272 < (1 << (t + 1)), "32t + 272 < 2^(t+1)")
    return exact


# ---------------------------------------------------------------------------
# Part IV: cancelling quadratic padding
# ---------------------------------------------------------------------------

def p4_rng(seed):
    """Deterministic linear congruential generator (integers only)."""
    state = [seed & ((1 << 64) - 1)]

    def nxt(bound):
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state[0] >> 17) % bound
    return nxt


def p4_dot(a, x):
    return bin(a & x).count("1") & 1


def p4_cyclic_formal(q):
    """Monomials alpha_i beta_j of sum_i (A_i + B_i) with mod-2 coefficients."""
    coeff = Counter()
    for i in range(q):
        coeff[(i, i)] += 1                  # A_i = alpha_i (beta_i + beta_{i+1})
        coeff[(i, (i + 1) % q)] += 1
        coeff[(i, i)] += 1                  # B_i = beta_i (alpha_i + alpha_{i-1})
        coeff[((i - 1) % q, i)] += 1
    return [m for m, c in coeff.items() if c & 1]


def p4_truth_tables(dim):
    """Truth tables (as 2^dim-bit integers) of all linear forms on F_2^dim."""
    npts = 1 << dim
    coord = []
    for k in range(dim):
        t = 0
        for x in range(npts):
            if (x >> k) & 1:
                t |= 1 << x
        coord.append(t)
    tables = [0] * npts
    for a in range(1, npts):
        low = a & (-a)
        k = low.bit_length() - 1
        tables[a] = tables[a ^ low] ^ coord[k]
    return tables


def p4_products(avals, bvals):
    """Return the designated products as (form factor, sum factor) pairs.

    Index 2i is A_i = a_i (b_i + b_{i+1}), index 2i+1 is B_i = b_i (a_i + a_{i-1})."""
    q = len(avals)
    out = []
    for i in range(q):
        out.append((avals[i], bvals[i] ^ bvals[(i + 1) % q]))
        out.append((bvals[i], avals[i] ^ avals[(i - 1) % q]))
    return out


def p4_cancellation():
    lines = []
    for q in range(3, 161):
        check(p4_cyclic_formal(q) == [], "formal cyclic identity, q=%d" % q)
    tables = p4_truth_tables(10)
    rnd = p4_rng(20261218)
    trials = 0
    for q in (3, 4, 5, 7, 16, 61, 200):
        for rep in range(4):
            pool = [rnd(1024) for _ in range(1 + rnd(6))]   # tiny pools force repeats
            avals = [pool[rnd(len(pool))] if rnd(2) else rnd(1024) for _ in range(q)]
            bvals = [pool[rnd(len(pool))] if rnd(2) else rnd(1024) for _ in range(q)]
            total = 0
            for (f, c) in p4_products(avals, bvals):
                total ^= tables[f] & tables[c]
            check(total == 0, "functional cyclic identity on F_2^10")
            trials += 1
    lines.append("sum_i (A_i + B_i) = 0: formal identity for q = 3..160; "
                 "functional check on all 1024 points of F_2^10 in %d random instances with repeated forms" % trials)
    return lines


def p4_incidence():
    for q in range(3, 61):
        draws = []                     # draws: ('a', i) -> 2i, ('b', i) -> 2i+1
        for i in range(q):
            draws.append(frozenset({2 * i, 2 * i + 1, 2 * ((i + 1) % q) + 1}))         # A_i
            draws.append(frozenset({2 * i + 1, 2 * i, 2 * ((i - 1) % q)}))             # B_i
        check(len(set(draws)) == 2 * q, "distinct products use distinct draw sets")
        check(all(len(d) == 3 for d in draws), "three draws per product")
        occ = Counter()
        for d in draws:
            for x in d:
                occ[x] += 1
        check(len(occ) == 2 * q and set(occ.values()) == {3}, "every draw in exactly three products")
        share_pairs = 0
        for p in range(2 * q):
            nb = [r for r in range(2 * q) if r != p and draws[p] & draws[r]]
            check(len(nb) <= 4, "a product meets at most four others")
            share_pairs += len(nb)
        check(share_pairs // 2 <= 4 * q, "at most 4q sharing pairs")
        check(comb(2 * q, 2) <= 2 * q * q, "at most 2q^2 pairs")
        # products touched by the draws of a pair
        if q <= 40:
            containing = {}
            for s, d in enumerate(draws):
                for x in d:
                    containing.setdefault(x, set()).add(s)
            for p in range(2 * q):
                for r in range(p + 1, 2 * q):
                    touched = set()
                    for x in draws[p] | draws[r]:
                        touched |= containing[x]
                    check(len(touched) <= 18, "a pair touches at most 18 products")
        # the even-index A-products used in (P1) have disjoint draw sets
        evens = [draws[2 * i] for i in range(0, 2 * (q // 2), 2)]
        check(len(evens) == q // 2, "floor(q/2) even indices")
        seen = set()
        for d in evens:
            check(not (seen & d), "disjoint triples for even indices")
            seen |= d
    return ["incidence for q = 3..60: each draw in exactly 3 products, distinct draw sets, "
            "<= 4 neighbours, <= 4q sharing pairs, <= 18 products touched by a pair (q <= 40), "
            "disjoint triples for the floor(q/2) even indices"]


def p4_affine_basis_reduce(basis, v):
    while v:
        h = v.bit_length()
        p = basis.get(h)
        if p is None:
            return v
        v ^= p
    return 0


def p4_add_basis(basis, v):
    v = p4_affine_basis_reduce(basis, v)
    if v:
        basis[v.bit_length()] = v
    return v


def p4_fully_reduce(basis, v):
    """Canonical representative of v modulo the span of the basis."""
    for h in sorted(basis, reverse=True):
        if (v >> (h - 1)) & 1:
            v ^= basis[h]
    return v


def p4_requests_model():
    """Padded circuit, opened function and pooled opening on small instances."""
    rnd = p4_rng(777)
    nbank, nrest = 5, 3
    nin = nbank + nrest
    cnt_inputs = 0
    cnt_counted = 0
    cnt_even = 0
    for trial in range(12):
        ftab = [rnd(2) for _ in range(1 << nin)]
        q = 3 + rnd(5)
        pool = [rnd(1 << nbank) for _ in range(3)]
        avals = [pool[rnd(3)] if rnd(3) == 0 else rnd(1 << nbank) for _ in range(q)]
        bvals = [pool[rnd(3)] if rnd(3) == 0 else rnd(1 << nbank) for _ in range(q)]
        prods = p4_products(avals, bvals)
        # padded circuit and opened function
        for u in range(1 << nin):
            X = u & ((1 << nbank) - 1)
            zeta = [p4_dot(f, X) & p4_dot(c, X) for (f, c) in prods]
            sig = 0
            for z in zeta:
                sig ^= z
            check(sig == 0, "padding sums to zero")
            check(ftab[u ^ sig] == ftab[u], "C+ computes F")
            if ftab[u] != ftab[u ^ 1]:
                for j in range(2 * q):
                    zz = list(zeta)
                    zz[j] ^= 1
                    s2 = 0
                    for z in zz:
                        s2 ^= z
                    check(ftab[u ^ s2] != ftab[u], "single flip of an opened argument changes G")
        # pooled opening on a random support S
        S = sorted(set(rnd(1 << nbank) for _ in range(2 + rnd(9))))
        x0 = S[0]
        vb = {}
        for s in S:
            p4_add_basis(vb, s ^ x0)
        span = [0]
        for v in vb.values():
            span = span + [w ^ v for w in span]
        aff = sorted(x0 ^ v for v in span)
        pos = {x: k for k, x in enumerate(aff)}

        def table_on(points, f, c):
            t = 0
            for k, x in enumerate(points):
                if p4_dot(f, x) & p4_dot(c, x):
                    t |= 1 << k
            return t

        def affine_basis(points):
            basis = {}
            ones = (1 << len(points)) - 1
            p4_add_basis(basis, ones)
            for kk in range(nbank):
                t = 0
                for k, x in enumerate(points):
                    if (x >> kk) & 1:
                        t |= 1 << k
                p4_add_basis(basis, t)
            return basis
        baff = affine_basis(aff)
        bS = affine_basis(S)
        cls = [p4_fully_reduce(baff, table_on(aff, f, c)) for (f, c) in prods]
        mult = Counter(cls)
        counted = []
        for i in range(q):
            nonaff_S = p4_affine_basis_reduce(bS, table_on(S, *prods[2 * i])) != 0
            unique = all(p4_affine_basis_reduce(baff, table_on(aff, *prods[2 * i]) ^ table_on(aff, *prods[r])) != 0
                         for r in range(2 * q) if r != 2 * i)
            if nonaff_S and unique:
                counted.append(i)
                check(cls[2 * i] != 0 and mult[cls[2 * i]] == 1, "counted product: unique nonzero class")
        cnt_counted += len(counted)
        for u in range(1 << nin):
            X = u & ((1 << nbank) - 1)
            if X not in pos:
                continue
            k = pos[X]
            zeta = {kap: (kap >> k) & 1 for kap in mult if kap}
            fed = 0
            for r, (f, c) in enumerate(prods):
                lam = (table_on(aff, f, c) ^ cls[r]) if cls[r] else table_on(aff, f, c)
                check(p4_affine_basis_reduce(baff, lam) == 0, "lambda_P is affine")
                fed ^= (zeta[cls[r]] if cls[r] else 0) ^ ((lam >> k) & 1)
            check(ftab[u ^ fed] == ftab[u], "G_S agrees with C+ on S")
            cnt_inputs += 1
            if ftab[u] != ftab[u ^ 1]:
                for kap in mult:
                    if kap == 0:
                        continue
                    flips = ftab[u ^ fed ^ (mult[kap] & 1)] != ftab[u]
                    check(flips == bool(mult[kap] & 1), "pooled argument flips iff odd multiplicity")
                    if not (mult[kap] & 1):
                        cnt_even += 1
                for i in counted:
                    check(mult[cls[2 * i]] == 1, "counted argument occurs once")
    return ["padded circuits: C+ = F on all 2^8 inputs, every opened argument flips G at sensitive inputs (12 instances)",
            "pooled openings: G_S = C+ on %d inputs with bank in S, lambda_P affine, %d counted products found, "
            "counted arguments flip G_S, %d checks that a pooled argument of even multiplicity does not" % (cnt_inputs, cnt_counted, cnt_even)]


def p4_dependences(dim):
    """All minimal affine dependences in F_2^dim (as tuples of points)."""
    pts = list(range(1 << dim))
    found = {}
    for size in range(2, (1 << dim) + 1, 2):
        if size > dim + 2:
            break
        for R in combinations(pts, size):
            s = 0
            for z in R:
                s ^= z
            if s:
                continue
            aug = [(1 << dim) | z for z in R]
            if gf2_rank(aug) == size - 1:
                found.setdefault(size, []).append(R)
    return found


def p4_mat_rank(R, dim):
    rows = []
    for i in range(dim):
        row = 0
        for z in R:
            if (z >> i) & 1:
                row ^= z
        rows.append(row)
    return gf2_rank(rows)


def p4_success_exact(dim, x, y, R):
    """Exact probability (as an integer numerator over 4^(dim+1)) via the closed form."""
    tot = 0
    for a in range(1 << dim):
        u = (x if p4_dot(a, x) else 0) ^ (y if p4_dot(a, y) else 0)
        w = 0
        for z in R:
            if p4_dot(a, z):
                w ^= z
        if u and w:
            tot += 2 if u == w else 1
    return Fraction(tot, 4 << dim)


def p4_success_brute(dim, x, y, R):
    good = 0
    for a in range(1 << dim):
        for c in range(1 << dim):
            vx = p4_dot(a, x) & p4_dot(c, x)
            vy = p4_dot(a, y) & p4_dot(c, y)
            sr = 0
            for z in R:
                sr ^= p4_dot(a, z) & p4_dot(c, z)
            if vx != vy and sr == 1:
                good += 1
    return Fraction(good, 1 << (2 * dim))


def p4_dependence_checks():
    lines = []
    deps = p4_dependences(4)
    sizes = {k: len(v) for k, v in deps.items()}
    check(sizes == {4: 140, 6: 448}, "minimal affine dependences in F_2^4: %s" % sizes)
    # no larger ones: all even subsets with zero augmented sum of size >= 8 are not minimal
    nonmin = 0
    for size in (8, 10, 12, 14, 16):
        for R in combinations(range(16), size):
            s = 0
            for z in R:
                s ^= z
            if s == 0:
                check(gf2_rank([16 | z for z in R]) < size - 1, "no minimal dependence of size %d" % size)
                nonmin += 1
    allR = deps[4] + deps[6]
    for R in allR:
        check(p4_mat_rank(R, 4) == len(R) - 2, "rank P_R = |R| - 2 in F_2^4")
    lines.append("F_2^4: 140 minimal affine dependences of size 4, 448 of size 6, none larger "
                 "(%d dependent even sets of size >= 8 checked); rank P_R = |R| - 2 for all 588" % nonmin)
    # random minimal dependences in F_2^12 of sizes 4..10
    rnd = p4_rng(4242)
    dim = 12
    tested = Counter()
    while sum(tested.values()) < 400:
        k = 2 * (1 + rnd(4))
        r0 = rnd(1 << dim)
        us = [1 + rnd((1 << dim) - 1) for _ in range(k)]
        if gf2_rank(us) < k:
            continue
        last = 0
        for v in us:
            last ^= v
        R = [r0] + [r0 ^ v for v in us] + [r0 ^ last]
        check(len(set(R)) == k + 2, "distinct points")
        check(gf2_rank([(1 << dim) | z for z in R]) == k + 1, "minimality")
        check(p4_mat_rank(R, dim) == k, "rank P_R = k in F_2^12")
        tested[k + 2] += 1
    lines.append("random minimal dependences in F_2^12: rank P_R = |R| - 2 for %s" % dict(sorted(tested.items())))
    # exact success probabilities over all 70,560 configurations in F_2^4
    dim = 4
    npts = 16
    dots = [[p4_dot(a, z) for z in range(npts)] for a in range(npts)]
    hflat = []
    for u in range(npts):
        for w in range(npts):
            hflat.append(0 if (u == 0 or w == 0) else (2 if u == w else 1))
    W = []
    for a in range(npts):
        da = dots[a]
        row = []
        for R in allR:
            w = 0
            for z in R:
                if da[z]:
                    w ^= z
            row.append(w)
        W.append(row)
    best = None
    nmin = 0
    nconf = 0
    for x in range(npts):
        for y in range(x + 1, npts):
            total = [0] * len(allR)
            for a in range(npts):
                u = (x if dots[a][x] else 0) ^ (y if dots[a][y] else 0)
                hrow = hflat[u * npts:(u + 1) * npts]
                total = [t + hrow[w] for t, w in zip(total, W[a])]
            m = min(total)
            nconf += len(total)
            if best is None or m < best:
                best = m
                nmin = total.count(m)
            elif m == best:
                nmin += total.count(m)
    check(nconf == 120 * 588 == 70560, "70,560 configurations")
    pmin = Fraction(best, 4 * npts)
    check(pmin == Fraction(3, 32), "exact minimum 3/32")
    check(pmin >= Fraction(1, 16), "Lemma bound 1/16")
    # cross-check the closed form by brute force over (a, c) on a sample
    rnd = p4_rng(99)
    for _ in range(60):
        x = rnd(16)
        y = rnd(16)
        if x == y:
            continue
        R = allR[rnd(len(allR))]
        check(p4_success_exact(4, x, y, R) == p4_success_brute(4, x, y, R), "closed form = brute force")
    # dimension 6 spot checks with dependences up to size 8
    for _ in range(25):
        k = 2 * (1 + rnd(3))
        r0 = rnd(64)
        us = [1 + rnd(63) for _ in range(k)]
        if gf2_rank(us) < k:
            continue
        last = 0
        for v in us:
            last ^= v
        R = [r0] + [r0 ^ v for v in us] + [r0 ^ last]
        x = rnd(64)
        y = rnd(64)
        if x == y:
            continue
        p = p4_success_exact(6, x, y, R)
        check(p >= Fraction(1, 16), "success >= 1/16 in F_2^6")
    lines.append("all 70,560 configurations ({x,y}, R) in F_2^4: exact minimum success probability 3/32 "
                 "(attained %d times) >= 1/16; closed form matches brute force over (a, c)" % nmin)
    return lines


def p4_transfer_checks():
    """Exact pattern deviations for explicit lists, and the transfer arithmetic."""
    rnd = p4_rng(31337)
    dim = 6
    ntests = 0
    for trial in range(6):
        L = [rnd(1 << dim) for _ in range(40 + 37 * trial)]
        n = len(L)
        eps = Fraction(max(abs(sum(1 - 2 * p4_dot(a, x) for a in L)) for x in range(1, 1 << dim)), n)
        for s in (1, 2, 3):
            basis = []
            while len(basis) < s:
                v = 1 + rnd((1 << dim) - 1)
                if gf2_rank(basis + [v]) == len(basis) + 1:
                    basis.append(v)
            pa = Counter(tuple(p4_dot(a, z) for z in basis) for a in L)
            pc = Counter()
            for a in L:
                for b in L:
                    pc[tuple(p4_dot(a ^ b, z) for z in basis)] += 1
            dev = Fraction(0)
            for p in product((0, 1), repeat=s):
                da = Fraction(pa[p], n) * (1 << s) - 1
                dc = Fraction(pc[p], n * n) * (1 << s) - 1
                check(abs(da) <= ((1 << s) - 1) * eps, "|delta_p| bound")
                check(abs(dc) <= ((1 << s) - 1) * eps * eps, "|delta'_p| bound")
                for p2 in product((0, 1), repeat=s):
                    joint = Fraction(pa[p], n) * Fraction(pc[p2], n * n)
                    diff = joint - Fraction(1, 1 << (2 * s))
                    if diff > 0:
                        dev += diff
            bound = ((1 << s) - 1) * (eps + eps * eps) + ((1 << s) - 1) ** 2 * eps ** 3
            check(dev <= bound, "total variation bound of the transfer lemma")
            ntests += 1
    eps = Fraction(1, 1 << 30)
    k = (1 << 12) - 1
    check(k * (eps + eps * eps) + k * k * eps ** 3 < (1 << 13) * eps, "transfer constant 2^13 eps")
    check(Fraction(1, 16) - (1 << 13) * eps > Fraction(1, 20), "1/16 - 2^13 eps > 1/20")
    check(1 - Fraction(1, 40) == Fraction(39, 40), "E 2^-J factor")
    # Fourier identity used for heavy mass: fraction of L vanishing on U
    for trial in range(10):
        L = [rnd(1 << dim) for _ in range(50)]
        U = []
        while len(U) < 1 + trial % 4:
            v = 1 + rnd((1 << dim) - 1)
            if gf2_rank(U + [v]) == len(U) + 1:
                U.append(v)
        span = [0]
        for v in U:
            span = span + [w ^ v for w in span]
        lhs = Fraction(sum(1 for a in L if all(p4_dot(a, v) == 0 for v in span)), len(L))
        rhs = Fraction(sum(sum(1 - 2 * p4_dot(a, v) for a in L) for v in span), len(L) * len(span))
        check(lhs == rhs, "Fourier identity for vanishing on U")
    return ["explicit lists in F_2^6 (%d subspace tests): |delta_p| <= (2^s-1)eps, |delta'_p| <= (2^s-1)eps^2, "
            "total variation <= (2^s-1)(eps+eps^2)+(2^s-1)^2 eps^3" % ntests,
            "(2^12-1)(eps+eps^2)+(2^12-1)^2 eps^3 < 2^13 eps and 1/16 - 2^13 eps > 1/20 for eps = 2^-30; "
            "Fourier count of forms vanishing on U"]


def p4_e_bounds():
    """Rational bounds e_lo < e < e_hi from the exponential series."""
    s = Fraction(0)
    for k in range(13):
        s += Fraction(1, factorial(k))
    return s, s + Fraction(2, factorial(13))


def p4_structure_checks():
    lines = []
    # quadratic parts on F_2^4 and translation on F_2^5
    tables = p4_truth_tables(4)
    affine = set()
    for a in range(16):
        affine.add(tables[a])
        affine.add(tables[a] ^ 0xFFFF)
    prod_t = [[tables[a] & tables[c] for c in range(16)] for a in range(16)]
    for a in range(16):
        for c in range(16):
            dep = gf2_rank([a, c]) < 2
            check((prod_t[a][c] in affine) == dep, "ac affine iff dependent")
    planes = 0
    for a in range(16):
        for c in range(16):
            if gf2_rank([a, c]) < 2:
                continue
            P = {a, c, a ^ c}
            for a2 in range(16):
                for c2 in range(16):
                    same = gf2_rank([a2, c2]) == 2 and {a2, c2, a2 ^ c2} == P
                    check(((prod_t[a][c] ^ prod_t[a2][c2]) in affine) == same, "same plane criterion")
            planes += 1
    t5 = p4_truth_tables(5)
    Vpts = [v for v in range(32) if not (v >> 4) & 1]
    for a in range(32):
        for c in range(32):
            for x0 in range(32):
                g = 0
                for k, v in enumerate(Vpts):
                    g |= ((p4_dot(a, x0 ^ v) & p4_dot(c, x0 ^ v)) ^ (p4_dot(a, v) & p4_dot(c, v))) << k
                check(g in affine, "translation changes a product by an affine function")
    lines.append("quadratic parts on F_2^4: ac affine iff a, c dependent; ac + a'c' affine iff equal planes "
                 "(%d independent pairs x 256); translation invariance on F_2^5" % planes)
    # passing sets: exhaustive for m <= 4
    nfun = 0
    for m in range(1, 5):
        npts = 1 << m
        full = (1 << npts) - 1
        masks = []
        for i in range(m):
            mk = 0
            for x in range(npts):
                if not (x >> i) & 1:
                    mk |= 1 << x
            masks.append((mk, 1 << i))
        weight_masks = []
        for k in range(m + 1):
            mk = 0
            for x in range(npts):
                if bin(x).count("1") >= k:
                    mk |= 1 << x
            weight_masks.append(mk)
        for t in range(1, full + 1):
            anf = t
            for mk, sh in masks:
                anf ^= (anf & mk) << sh
            d = 0
            for k in range(m, -1, -1):
                if anf & weight_masks[k]:
                    d = k
                    break
            check(bin(t).count("1") >= 1 << (m - d), "passing set lemma")
            nfun += 1
    lines.append("passing sets: every nonzero g on F_2^m (m <= 4, %d functions) has at least 2^(m-deg g) ones" % nfun)
    # short dependences
    check(152 ** 4 < 2 ** 29 <= 153 ** 4, "152^4 < 2^29 <= 153^4")
    check(152 * 151 * 150 * 149 > 120 * 153 ** 3, "153 prod(1 - j/153) > 120")
    for s in range(153, 5001):
        check(comb(s, 5) > s ** 4, "C(s,5) > s^4")

    def ceil_root4_pow2(m):
        # least integer s with s^4 >= 2^m
        s = isqrt(isqrt(1 << m))
        while s ** 4 < (1 << m):
            s += 1
        return s
    for m in range(29, 401):
        s = ceil_root4_pow2(m)
        check(comb(s, 5) > 1 << m, "pigeonhole for five-sums at m=%d" % m)
    check(comb(ceil_root4_pow2(28), 5) < 1 << 28, "fails at m = 28")
    check(sum(Fraction(1, factorial(j)) for j in range(4, 11)) < 1, "count of R with |R| <= 10")
    lines.append("short dependences: 152^4 < 2^29, C(s,5) > s^4 for 153 <= s <= 5000 and 153 prod(1-j/153) > 120, "
                 "C(ceil(2^(m/4)), 5) > 2^m for m = 29..400 and not for m = 28")
    return lines


def p4_threshold_checks():
    lines = []
    e_lo, e_hi = p4_e_bounds()
    check(Fraction(2718, 1000) < e_lo and e_hi < Fraction(2719, 1000), "2.718 < e < 2.719")
    # bias list: Chernoff exponent, cosh comparison, e^4 > 2^5
    check(Fraction(1 << 63, 2 << 60) == 4, "s^2 n / 2 = 4(D+1)")
    for k in range(0, 101):
        check(factorial(2 * k) >= (1 << k) * factorial(k), "(2k)! >= 2^k k!")
    check(e_lo ** 4 > 32, "e^4 > 2^5")
    # binomial estimate C(n,k) <= (e n / k)^k via k! >= (k/e)^k
    for k in range(1, 201):
        check(factorial(k) * e_lo ** k >= k ** k, "k! >= (k/e)^k")
    # (P1): exact certificates for (40/39)
    check(40 ** 50 > 2 * 39 ** 50, "(40/39)^50 > 2")
    w = 1453
    check(200 * 12 + 2 * w + 1 == 5307 and 100 * w == 145300, "exponents at w = 1453")
    check(2 ** 5307 * 39 ** 145300 <= 40 ** 145300, "bracket^200 <= 1/2 at w = 1453")
    w = 1452
    check(100 * 12 + w == 2652 and 50 * w == 72600, "exponents at w = 1452")
    check(39 ** 72600 * 2 ** 2652 > 40 ** 72600, "bracket > 1 at w = 1452")
    check(Fraction(40, 39) <= 4, "sqrt(40/39) <= 2")
    lines.append("(P1): 2^5307 39^145300 <= 40^145300 (w = 1453 works), 39^72600 2^2652 > 40^72600 (w = 1452 fails), "
                 "40^50 > 2 39^50; 1/16 - 2^13 eps > 1/20")
    # (P2) Bad_1
    check(4 * e_hi * 10 ** 4 < 2 ** 17, "4e 10^4 < 2^17")
    check(Fraction(13 * 2 ** 74, 10 ** 4) - 2 ** 64 >= 2 ** 62, "13 2^74/10^4 - 2^64 >= 2^62")
    check(2 ** 17 * Fraction(1, 2 ** 30) == Fraction(1, 2 ** 13), "2^17 eps = 2^-13")
    # (P2) Bad_2
    check(18 * e_hi * 50001 < 2 ** 22 and 12 * e_hi * 50001 < 2 ** 22, "18e 50001, 12e 50001 < 2^22")
    check((Fraction(1, 600) - Fraction(3, 10 ** 4)) * Fraction(1, 36) > Fraction(1, 50000), "greedy constant")
    for n in range(2, 2001):
        check(3 * (n // 2) >= n, "floor(n/2) >= n/3")
    check(50000 * 50001 < 2 ** 370, "l_0 >= q/50001 once q >= 50000*50001")
    check(8 * 50001 == 400008 and 400008 * 2 ** 55 <= 2 ** 74, "l_0/8 >= Dw/400008 >= 2^55 D")
    check(2 ** 22 <= 2 ** (296 // 8), "2^22 D^-1/4 <= D^-1/8 for D >= 2^296")
    lines.append("(P2): 4e 10^4 < 2^17, 13 2^74/10^4 - 2^64 >= 2^62, 18e 50001 < 2^22, 12e 50001 < 2^22, "
                 "(1/600 - 3/10^4)/36 > 1/50000, floor(n/2) >= n/3, 400008 2^55 <= 2^74")
    # separation and heavy mass
    check(2 ** 256 < 2 * 2 ** 256, "(2^64 D)^4 < 2 D^6 for D >= 2^128")
    check(2 ** 75 * (2 ** 5 - 1) >= 30, "D^(4/5) - D^(3/4) >= 30 for D >= 2^100")
    # main proof bookkeeping
    check(Fraction(39, 40) - Fraction(1, 2) == Fraction(19, 40), "E h >= 19M/40")
    check(Fraction(19, 40) - Fraction(1, 40) - Fraction(1, 4) == Fraction(1, 5), "E[m 1_G] >= M/5")
    check(4 * 40 == 160, "(H1) gives 4D^(4/5) <= M/40")
    check(Fraction(1, 4) - Fraction(1, 20) == Fraction(1, 5), "Pr[X != X'] >= 1/5 once m >= 20")
    check(Fraction(1, 100) - Fraction(1, 200) == Fraction(1, 200), "q/200 counted indices")
    check(Fraction(1, 200) * Fraction(1, 5) * Fraction(1, 2) == Fraction(1, 2000), "q/2000 per good cell")
    check(Fraction(1, 5) * Fraction(1, 2000) == Fraction(1, 10 ** 4), "Mw/10^4")
    check(Fraction(1, 25) * Fraction(1, 2000) == Fraction(1, 5 * 10 ** 4), "Dw/(5 10^4 kappa)")
    lines.append("entropy bookkeeping 39/40 - 1/2 = 19/40, 19/40 - 1/40 - 1/4 = 1/5, 1/4 - 1/20 = 1/5; "
                 "final constants Mw/10^4 and Dw/(5 10^4 kappa)")
    return lines


# ---------------------------------------------------------------------------
# Driver
# ---------------------------------------------------------------------------

SECTIONS = []


def section(name):
    def deco(fn):
        SECTIONS.append((name, fn))
        return fn
    return deco


@section("I.1 rectangles and B=6 networks")
def run_p1a():
    lines, loads = part1_rectangles()
    return lines


@section("I.2 table of U_h(B)")
def run_p1b():
    return part1_table()


@section("I.3 affine price 80B")
def run_p1c():
    return part1_affine()


@section("I.4 sequential copying selector")
def run_p1d():
    return part1_selector()


@section("II.1 uniqueness of K44 and the CAT(0) price")
def run_p2a():
    return part2_uniqueness()


@section("II.2 tight cut forces 68B")
def run_p2b():
    return part2_tight_cut()


@section("II.3 strictly slack profiles at B=3")
def run_p2c():
    lines, profiles, found = part2_profiles()
    for a in profiles:
        lines.append("    z=%d  %s" % (found[a], " | ".join(" ".join("%2d" % x for x in row) for row in a)))
    return lines


@section("II.4 one term needs 64B+4")
def run_p2d():
    lines = part2_unequal()
    more, cnt = part2_partial_transpose()
    return lines + more


@section("II.5 two terms need 64B")
def run_p2e():
    return part2_two_term()


@section("II.6 coupled Pluecker word spaces")
def run_p2f():
    plucker_local_checks()
    configs, stats = plucker_cut_lemma_exhaustive()
    check(configs == 83, "83 token configurations")
    plucker_k44_checks()
    return ["token matrices: U -> {I, I+N}, V -> {I+N, N}, N^2 = 0; 3-1 planes meet trivially",
            "cut lemma exhausted on %d configurations: %d with an admissible unit word, "
            "%d at rank <= target, %d inactive-U checks, %d controls"
            % (configs, stats["a"], stats["b"], stats["bU"], stats["control"]),
            "480 conflicting (X, Y, token) triples {1:96, 2:288, 3:96}; flips separate",
            "every token separated by a balanced side; (1-1/a)a^12 > a^12/2 (a = 2^d) iff d >= 2"]


@section("II.7 one-colour filters and 52 singular side maps")
def run_p2g():
    npass = filter_checks()
    return ["2^18 filters bit-sliced: %d pass every cut, 64 strict (all six sums 15)" % npass,
            "six S_4-orbits 4+24+12+4+12+8; f(p zbar) = 1 + f(z); matching rule",
            "printed rank tables reproduced; 52 sides with exponent gap 2"]


@section("III.1 square-root rank on M_3(F_3)")
def run_p3a():
    samples = part3_matrix_space()
    return ["shells 1, 338, 8112, 11232; eigenvalues (338,8112,11232) (95,336,-432) (14,-69,54) (-13,39,-27)",
            "L3 <= 48 L1, L2 <= 32 L1 (equality iff h <= 1); fibre crossings 18, 24, 26; ratio 9sqrt3/13",
            "width-48 impossibility exhausted on %d constrained matrices; forced slack 312 / 234; widths 49..57 and 33" % samples]


@section("III.2 twenty-six projections: strict cut slack")
def run_p3b():
    norb = part3_projections()
    return ["26 idempotents, ranks dim U + dim V - 2 dim(U cap V); weights 4806 / 3102; w.d = 3648 + 924b - 2868c",
            "108 symmetries; 120 point-mask orbits; all 2^25 cuts >= 0, exactly 431 tight in %d orbits" % norb,
            "nine rank-one repair pairs hit every tight cut; 3 < 2868sqrt3 - 924sqrt2 - 3657 < 4"]


@section("III.3 universal cubic form")
def run_p3c():
    ms = part3_cubic()
    k = cubic_end_to_end()
    exact = cubic_corollary()
    return ["copy, NAND and controlled-swap polynomials; Gamma(111000) = Gamma(111100) = 1",
            "parity summation lemma on 60 random products; wiring tests for NAND and swap",
            "m(W) <= 2W and <= W + 2ceil(log2(W+1)) + 2 (+1) for W <= 512; m(1,2,3,4,8,16,64) = %s" % (ms,),
            "end-to-end: cubic normal forms of 3 random three-site networks reproduce N(x) on all %d inputs;" % k,
            "  variables = 3 x factors, each variable in <= 2 factors, <= 6 variables per factor",
            "512 copies of the 478-network in cubic normal form: supply %d < 480*512 = %d; n >= 512 by the bound" % (exact, 480 * 512)]


@section("IV.1 cyclic cancellation, padded circuits and requests")
def run_p4a():
    return p4_cancellation() + p4_incidence() + p4_requests_model()


@section("IV.2 minimal dependences, distinguishing products and transfer")
def run_p4b():
    return p4_dependence_checks() + p4_transfer_checks()


@section("IV.3 quadratic parts, passing sets and thresholds")
def run_p4c():
    return p4_structure_checks() + p4_threshold_checks()


# == END OF SECTIONS ==


def main():
    t_start = time.perf_counter_ns()
    print("zero-float audit passed: %d AST nodes, %d numeric tokens" % (AUDIT_NODES, AUDIT_TOKENS))
    for name, fn in SECTIONS:
        t0 = time.perf_counter_ns()
        lines = fn()
        ms = (time.perf_counter_ns() - t0) // 1000000
        print("[%s] (%d ms)" % (name, ms))
        for ln in lines:
            print("    " + ln)
    total_ms = (time.perf_counter_ns() - t_start) // 1000000
    print("ALL CHECKS PASSED (%d ms)" % total_ms)


if __name__ == "__main__":
    try:
        main()
    except VerificationError as exc:
        print("VERIFICATION FAILED: %s" % exc)
        sys.exit(1)
