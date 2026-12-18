#!/usr/bin/env python3
"""Exact verifier for the paper

    Exact 3 dim X Lower Bounds, 6-Matching Orbit Classification, and Binary
    Fano Refutation for 3-Bit Gaussian Crossing Readers   (Gajesh Naik, 2026)

Pure Python 3 (>= 3.10) standard library.  Every quantity is an integer, a
fractions.Fraction, or an element of a finite field of characteristic two
(GF(2), GF(16), GF(256)).  The script first parses its own source and
asserts that it contains no floating-point literal, no reference to the
builtin `float` or `complex`, no true-division operator and no import of
`math`, `cmath`, `decimal`, `statistics`, `random` or `numpy`.

Usage:
    python3 -B -W error verify.py            # independent checks in parallel
    python3 -B -W error verify.py --serial   # single process
The exit status is 0 if and only if every check passes.

Conventions used throughout (they match the paper):
  * The eight hidden states are 0..7, identified with F_2^3 by binary digits.
  * W = functions on the states modulo constants; a function is stored as a
    7-bit integer (bit s = value at state s) normalised so that its value at
    state 7 is zero.  The subspace W_even consists of the even-weight masks.
  * A partition of the states is stored as its restricted growth string
    (cell names 0,1,2,... in order of first occurrence).  The 1,701
    four-cell partitions and the 105 perfect matchings are numbered in the
    lexicographic order of these strings (the matching numbering is the one
    used in the paper's tables); in the section on five arbitrary generators
    the four-cell partitions are re-ordered by decreasing weight.
  * GF(16) = F_2[t]/(t^4+t+1) and GF(256) = F_2[u]/(u^8+u^4+u^3+u+1); a
    field element is the integer whose bits are its polynomial coefficients
    (constant term = least significant bit).
"""
import os
import sys
import time
import hashlib
from fractions import Fraction
from itertools import combinations, permutations, product


# ---------------------------------------------------------------------------
# 0.  Self-audit of the source: no floating point anywhere.
# ---------------------------------------------------------------------------
def ast_self_check():
    import ast
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    banned_modules = ("math", "cmath", "decimal", "statistics", "random", "numpy")
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append(("non-integer numeric literal", node.lineno))
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            bad.append(("reference to " + node.id, node.lineno))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append(("true division operator", node.lineno))
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            bad.append(("true division operator", node.lineno))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            e = node.right
            if not (isinstance(e, ast.Constant) and type(e.value).__name__ == "int" and e.value >= 0):
                bad.append(("power with a non-literal or negative exponent", node.lineno))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    bad.append(("import " + alias.name, node.lineno))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in banned_modules:
                bad.append(("import from " + str(node.module), node.lineno))
    assert not bad, bad
    return ["source audit: 0 float/complex literals, 0 float()/complex() references, "
            "0 true divisions, 0 negative powers, 0 math/cmath/decimal/random imports"]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# 1.  Common combinatorics of the eight states.
# ---------------------------------------------------------------------------
STATES = tuple(range(8))
TRIPLES = list(combinations(STATES, 3))
FOURSETS = list(combinations(STATES, 4))
PAIRS = list(combinations(STATES, 2))
PAIR_INDEX = {pr: i for i, pr in enumerate(PAIRS)}


def rgs(word):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def partitions_exact(k):
    """All restricted growth strings of length 8 with exactly k names, in lexicographic order."""
    out = []

    def rec(prefix, m):
        if len(prefix) == 8:
            if m == k:
                out.append(tuple(prefix))
            return
        for c in range(min(m + 1, k)):
            rec(prefix + [c], max(m, c + 1))
    rec([], 0)
    return out


def gen_matchings():
    res = []

    def rec(left, word, cell):
        if not left:
            res.append(tuple(word))
            return
        i = left[0]
        for j in left[1:]:
            rem = tuple(x for x in left if x != i and x != j)
            nxt = list(word)
            nxt[i] = cell
            nxt[j] = cell
            rec(rem, nxt, cell + 1)
    rec(STATES, [0] * 8, 0)
    return sorted(res)


PM = gen_matchings()          # the 105 perfect matchings, RGS order


def cells_of(p):
    return [[s for s in STATES if p[s] == c] for c in range(max(p) + 1)]


def pair_string(p):
    return "|".join("".join(str(s) for s in c) for c in cells_of(p))


def profile(p, S):
    cnt = {}
    for s in S:
        cnt[p[s]] = cnt.get(p[s], 0) + 1
    return tuple(sorted(cnt.values()))


def fmask(states):
    v = 0
    for s in states:
        v |= 1 << s
    if v >> 7 & 1:
        v ^= 0xFF
    return v & 0x7F


def alg_basis_of_partition(p):
    """Basis of the partition algebra F(p) modulo constants."""
    return [fmask(c) for c in cells_of(p) if 7 not in c]


def anchor_basis(p):
    """Basis of the anchor plane E_p (even functions of the four cells)."""
    cs = cells_of(p)
    return [fmask(cs[0] + cs[1]), fmask(cs[0] + cs[2])]


def partition_of_functions(H):
    """Partition of the states by the joint values of the 7-bit masks in H."""
    sig = {}
    lab = []
    for s in STATES:
        key = tuple((h >> s) & 1 if s < 7 else 0 for h in H)
        lab.append(sig.setdefault(key, len(sig)))
    return lab


def parity(x):
    return x.bit_count() & 1


def popcount(x):
    return x.bit_count()


# ---------------------------------------------------------------------------
# 2.  Linear algebra over GF(2) (vectors are Python integers).
# ---------------------------------------------------------------------------
def gf2_basis(vecs):
    """Fully reduced echelon basis (list of ints, distinct leading bits)."""
    basis = []
    for v in vecs:
        for b in basis:
            if v ^ b < v:
                v ^= b
        if v:
            hb = v.bit_length() - 1
            basis = [b ^ v if (b >> hb) & 1 else b for b in basis]
            basis.append(v)
            basis.sort(reverse=True)
    return basis


def gf2_rank(vecs):
    return len(gf2_basis(vecs))


def gf2_span(vecs):
    S = {0}
    for v in vecs:
        if v not in S:
            S |= {s ^ v for s in S}
    return S


def gf2_kernel(rows, n):
    """Basis of {x in GF(2)^n : <row, x> = 0 for all rows}."""
    B = gf2_basis(rows)
    piv = {b.bit_length() - 1: b for b in B}
    out = []
    for f in range(n):
        if f in piv:
            continue
        v = 1 << f
        for pc, b in piv.items():
            if (b >> f) & 1:
                v |= 1 << pc
        out.append(v)
    return out


def gf2_dim_of_set(S):
    return len(S).bit_length() - 1


# ---------------------------------------------------------------------------
# 3.  Finite fields GF(16) and GF(256).
# ---------------------------------------------------------------------------
def _gmul(a, b, poly, deg):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if (a >> deg) & 1:
            a ^= poly
    return r


M16 = [[_gmul(a, b, 0b10011, 4) for b in range(16)] for a in range(16)]
INV16 = [0] + [M16[a].index(1) for a in range(1, 16)]
POLY256 = 0x11B
MUL256 = [bytes(_gmul(c, x, POLY256, 8) for x in range(256)) for c in range(256)]
INV256 = [0] + [MUL256[a].index(1) for a in range(1, 256)]


def field_checks():
    for M, q in ((M16, 16), ([list(r) for r in MUL256], 256)):
        for a in range(q):
            check(M[a][0] == 0 and M[0][a] == 0, "zero row")
            for b in range(q):
                check(M[a][b] == M[b][a], "commutativity")
        for a in range(1, q):
            check(sorted(M[a]) == list(range(q)), "nonzero row is a permutation")
            check(M[a][1] == a, "unit")
    # polynomial multiplication modulo a fixed polynomial is associative and
    # distributive; no zero divisors (rows are permutations) => fields.
    return ["GF(16)=F2[t]/(t^4+t+1) and GF(256)=F2[u]/(u^8+u^4+u^3+u+1): commutative, "
            "every nonzero multiplication row is a permutation (fields of order 16, 256)"]


def rref16(rows, n):
    piv = []
    pc = []
    for r in rows:
        r = list(r)
        for c, pr in zip(pc, piv):
            t = r[c]
            if t:
                mt = M16[t]
                r = [a ^ mt[b] for a, b in zip(r, pr)]
        c = next((i for i in range(n) if r[i]), None)
        if c is None:
            continue
        mi = M16[INV16[r[c]]]
        r = [mi[a] for a in r]
        for idx in range(len(piv)):
            t = piv[idx][c]
            if t:
                mt = M16[t]
                piv[idx] = [a ^ mt[b] for a, b in zip(piv[idx], r)]
        piv.append(r)
        pc.append(c)
    return pc, piv


def rank16(rows, n):
    return len(rref16(rows, n)[0])


def kernel16(rows, n):
    pc, piv = rref16(rows, n)
    out = []
    pcs = set(pc)
    for f in range(n):
        if f in pcs:
            continue
        v = [0] * n
        v[f] = 1
        for c, r in zip(pc, piv):
            v[c] = r[f]
        out.append(v)
    return out


# ---------------------------------------------------------------------------
# 4.  Covers, weights and the closure lemmas on three and four points.
# ---------------------------------------------------------------------------
def cover_mask(p):
    """Bit t (0<=t<56): p separates triple t.  Bit 56+f: p covers four-set f,
    i.e. its profile there is neither (1,1,2) nor (1,3)."""
    m = 0
    for t, T in enumerate(TRIPLES):
        if len({p[s] for s in T}) == 3:
            m |= 1 << t
    for f, S in enumerate(FOURSETS):
        if profile(p, S) not in ((1, 1, 2), (1, 3)):
            m |= 1 << (56 + f)
    return m


def restrict(x, S):
    """Restriction of the 7-bit function x to the point list S, modulo constants
    (normalised so that the value at the last point of S is zero)."""
    v = 0
    for i, s in enumerate(S):
        if s < 7 and (x >> s) & 1:
            v |= 1 << i
    if (v >> (len(S) - 1)) & 1:
        v ^= (1 << len(S)) - 1
    return v


def closed_subspaces_check():
    """Lemma (small closures).  On three points every subspace of functions
    modulo constants is closed.  On four points a subspace is non-closed iff it
    is two-dimensional, takes all four joint values and all its nonzero
    members have weight two.  Restriction commutes with closure."""
    out = []
    for n in (3, 4):
        subs = set()
        for a in range(1 << (n - 1)):
            for b in range(1 << (n - 1)):
                for c in range(1 << (n - 1)):
                    subs.add(frozenset(gf2_span([a, b, c])))
        cnt_nonclosed = 0
        for S in subs:
            lab = []
            sig = {}
            for pt in range(n):
                key = tuple((v >> pt) & 1 if pt < n - 1 else 0 for v in S)
                lab.append(sig.setdefault(key, len(sig)))
            ncells = max(lab) + 1
            closed = (len(S) == 1 << (ncells - 1))
            if not closed:
                cnt_nonclosed += 1
                check(n == 4 and len(S) == 4 and ncells == 4, "non-closed shape")
                # weights are taken with the value at the last point normalised
                # to zero; on four points this does not change their parity
                check(all(popcount(v) % 2 == 0 for v in S), "non-closed rows are even")
        if n == 3:
            check(cnt_nonclosed == 0, "three points: all closed")
        else:
            check(cnt_nonclosed == 1, "four points: exactly the even plane is non-closed")
    # restriction commutes with closure: F(B)|_S = F(B|_S) for all four-cell
    # algebras B = M_p and all S of size 3 or 4 (exhaustive over 1701 x (56+70)).
    P4 = partitions_exact(4)
    for p in P4:
        Mp = gf2_span(alg_basis_of_partition(p))
        for S in TRIPLES + FOURSETS:
            R = {restrict(x, S) for x in Mp}
            # algebra of the restricted partition
            cnt = {}
            for s in S:
                cnt.setdefault(p[s], []).append(s)
            ncl = len(cnt)
            check(len(R) == 1 << (ncl - 1), "restriction of an algebra is the restricted algebra")
    # odd-vector lemma: profiles (1,1,2) and (1,3) give an odd row in E_p|_S,
    # profile (1,1,1,1) and (2,2): E_p|_S has only even rows.
    for p in P4:
        Ep = gf2_span(anchor_basis(p))
        for S in FOURSETS:
            pr = profile(p, S)
            # parity of a weight on four points is unchanged by complementation
            odd = any(popcount(restrict(x, S)) % 2 == 1 for x in Ep)
            if pr in ((1, 1, 2), (1, 3)):
                check(odd, "odd row exists")
            else:
                check(not odd, "no odd row")
    out.append("closure lemma on 3 and 4 points (all 2^2- and 2^3-subspaces); "
               "restriction commutes with closure (1701 x 126); odd-row lemma for profiles "
               "(1,1,2),(1,3) and its failure for (1,1,1,1),(2,2) (1701 x 70)")
    return out


# ---------------------------------------------------------------------------
# 5.  Projection certificates (one copy over GF(2) or GF(16); two copies over
#     GF(16)).  Only successful certificates are used; see Section 3 of the paper.
# ---------------------------------------------------------------------------
def _algebra_or_none(H):
    """Return (is_partition_algebra, partition labels)."""
    lab = partition_of_functions(H)
    b = max(lab) + 1
    return len(H) == 1 << (b - 1), lab


def cert1_binary(parts, normals):
    """One-copy certificate with binary normals (integers 1..7, bit r = coordinate r).
    Returns (dim of matrix space, [dim H_i]) on success, None on failure."""
    if gf2_rank(list(normals)) < 2:
        return None
    Q = [alg_basis_of_partition(p) for p in parts]
    E = [anchor_basis(p) for p in parts]
    for _ in range(16):
        rows = []
        for n, qs in zip(normals, Q):
            for q in qs:
                row = 0
                for r in range(3):
                    if (n >> r) & 1:
                        row |= q << (7 * r)
                rows.append(row)
        Js = gf2_kernel(rows, 21)
        if not Js:
            return None
        grown = False
        hdims = []
        for i, n in enumerate(normals):
            G = []
            for J in Js:
                g = 0
                for r in range(3):
                    if (n >> r) & 1:
                        g ^= (J >> (7 * r)) & 0x7F
                G.append(g)
            G = gf2_basis(G)
            H = [x for x in range(128) if not any(parity(x & g) for g in G)]
            ok, lab = _algebra_or_none(H)
            if not ok:
                if max(lab) + 1 == 8:
                    return None
                Q[i] = alg_basis_of_partition(lab)
                grown = True
                break
            hdims.append(len(H).bit_length() - 1)
        if grown:
            continue
        for ea, eb in E:
            A = [tuple(parity(((J >> (7 * r)) & 0x7F) & ea) for r in range(3)) for J in Js]
            B = [tuple(parity(((J >> (7 * r)) & 0x7F) & eb) for r in range(3)) for J in Js]
            ok = False
            for r1, r2 in ((0, 1), (0, 2), (1, 2)):
                for s in range(len(Js)):
                    if (A[s][r1] & B[s][r2]) ^ (A[s][r2] & B[s][r1]):
                        ok = True
                        break
                    for t in range(s + 1, len(Js)):
                        if ((A[s][r1] & B[t][r2]) ^ (A[t][r1] & B[s][r2]) ^
                                (A[s][r2] & B[t][r1]) ^ (A[t][r2] & B[s][r1])):
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    break
            if not ok:
                return None
        return (len(Js), hdims)
    return None


def _mat16_apply_cols(J, x, rows):
    """J: flat list rows*7 over GF(16); x: 7-bit binary vector; returns J x."""
    out = []
    for r in range(rows):
        a = 0
        base = 7 * r
        for c in range(7):
            if (x >> c) & 1:
                a ^= J[base + c]
        out.append(a)
    return out


def cert1_gf16(parts, normals):
    """One-copy certificate with GF(16) normals (triples).  Same criterion."""
    if rank16([list(n) for n in normals], 3) < 2:
        return None
    Q = [alg_basis_of_partition(p) for p in parts]
    E = [anchor_basis(p) for p in parts]
    for _ in range(16):
        rows = []
        for n, qs in zip(normals, Q):
            for q in qs:
                row = [0] * 21
                for r in range(3):
                    if n[r]:
                        for c in range(7):
                            if (q >> c) & 1:
                                row[7 * r + c] = n[r]
                rows.append(row)
        Js = kernel16(rows, 21)
        if not Js:
            return None
        grown = False
        hdims = []
        for i, n in enumerate(normals):
            masks = []
            for J in Js:
                g = [0] * 7
                for c in range(7):
                    a = 0
                    for r in range(3):
                        if n[r] and J[7 * r + c]:
                            a ^= M16[n[r]][J[7 * r + c]]
                    g[c] = a
                # the GF(16)-functional g vanishes on a binary x iff each of its
                # four binary coordinate functionals does
                for bit in range(4):
                    mk = 0
                    for c in range(7):
                        if (g[c] >> bit) & 1:
                            mk |= 1 << c
                    if mk:
                        masks.append(mk)
            masks = gf2_basis(masks)
            H = [x for x in range(128) if not any(parity(x & mk) for mk in masks)]
            ok, lab = _algebra_or_none(H)
            if not ok:
                if max(lab) + 1 == 8:
                    return None
                Q[i] = alg_basis_of_partition(lab)
                grown = True
                break
            hdims.append(len(H).bit_length() - 1)
        if grown:
            continue
        for ea, eb in E:
            A = [_mat16_apply_cols(J, ea, 3) for J in Js]
            B = [_mat16_apply_cols(J, eb, 3) for J in Js]
            ok = False
            for r1, r2 in ((0, 1), (0, 2), (1, 2)):
                for s in range(len(Js)):
                    if M16[A[s][r1]][B[s][r2]] ^ M16[A[s][r2]][B[s][r1]]:
                        ok = True
                        break
                    for t in range(s + 1, len(Js)):
                        if (M16[A[s][r1]][B[t][r2]] ^ M16[A[t][r1]][B[s][r2]] ^
                                M16[A[s][r2]][B[t][r1]] ^ M16[A[t][r2]][B[s][r1]]):
                            ok = True
                            break
                    if ok:
                        break
                if ok:
                    break
            if not ok:
                return None
        return (len(Js), hdims)
    return None


def _mv16(N, v):
    out = []
    for n in N:
        a = 0
        for x, y in zip(n, v):
            if x and y:
                a ^= M16[x][y]
        out.append(a)
    return out


def cert2_gf16(parts, Ns):
    """Two-copy certificate: Ns[i] is a 2x6 matrix over GF(16).
    Returns (dim of matrix space, [dim H_i], #binary x with rank 1) or None."""
    for N in Ns:
        if rank16([list(r) for r in N], 6) != 2:
            return None
    if not any(rank16([list(r) for r in Ns[i]] + [list(r) for r in Ns[j]], 6) == 4
               for i, j in combinations(range(len(parts)), 2)):
        return None
    Q = [alg_basis_of_partition(p) for p in parts]
    E = [anchor_basis(p) for p in parts]
    for _ in range(16):
        rows = []
        for N, qs in zip(Ns, Q):
            for n in N:
                for q in qs:
                    row = [0] * 42
                    for r in range(6):
                        if n[r]:
                            for c in range(7):
                                if (q >> c) & 1:
                                    row[7 * r + c] = n[r]
                    rows.append(row)
        Js = kernel16(rows, 42)
        if len(Js) < 2:
            return None
        imgs = [[_mat16_apply_cols(J, x, 6) for J in Js] for x in range(128)]
        grown = False
        hdims = []
        rank_one = 0
        for i, N in enumerate(Ns):
            H = []
            for x in range(128):
                rk = rank16([_mv16(N, v) for v in imgs[x]], 2)
                if rk == 1:
                    rank_one += 1
                if rk == 0:
                    H.append(x)
            ok, lab = _algebra_or_none(H)
            if not ok:
                if max(lab) + 1 == 8:
                    return None
                Q[i] = alg_basis_of_partition(lab)
                grown = True
                break
            hdims.append(len(H).bit_length() - 1)
        if grown:
            continue
        if rank_one:
            return None
        cands = list(Js) + [[a ^ b for a, b in zip(Js[s], Js[t])]
                            for s, t in combinations(range(len(Js)), 2)]
        for ea, eb in E:
            good = []
            for v in cands:
                y = [_mat16_apply_cols(v, ea, 6), _mat16_apply_cols(v, eb, 6)]
                if rank16(y, 6) == 2:
                    good.append(y)
            if not any(rank16(u + w, 6) == 4 for u, w in combinations(good, 2)):
                return None
        return (len(Js), hdims, rank_one)
    return None


# ---------------------------------------------------------------------------
# 6.  Symmetry tools: stabilisers of a partition and the induced action on
#     partitions (through the 28-bit "same cell" masks).
# ---------------------------------------------------------------------------
def edge_mask(p):
    m = 0
    for i, (a, b) in enumerate(PAIRS):
        if p[a] == p[b]:
            m |= 1 << i
    return m


def stabiliser(p):
    """All permutations sigma of the states (sigma[s] = image of s) mapping
    every cell of p onto a cell of p."""
    cs = cells_of(p)
    out = []
    for pi in permutations(range(len(cs))):
        if any(len(cs[a]) != len(cs[pi[a]]) for a in range(len(cs))):
            continue
        for choice in product(*[list(permutations(cs[pi[a]])) for a in range(len(cs))]):
            sig = [0] * 8
            for a in range(len(cs)):
                for r, s in enumerate(cs[a]):
                    sig[s] = choice[a][r]
            out.append(tuple(sig))
    return out


def pair_tables(sig):
    """Lookup tables for the action of sig on 28-bit pair masks."""
    pp = [PAIR_INDEX[tuple(sorted((sig[a], sig[b])))] for (a, b) in PAIRS]
    tabs = []
    for ch in range(4):
        tb = [0] * 128
        for v in range(1, 128):
            low = v & -v
            tb[v] = tb[v ^ low] | (1 << pp[7 * ch + low.bit_length() - 1])
        tabs.append(tb)
    return tabs


def act_mask(tabs, m):
    return tabs[0][m & 127] | tabs[1][(m >> 7) & 127] | tabs[2][(m >> 14) & 127] | tabs[3][(m >> 21) & 127]


def iter_bits(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


# ---------------------------------------------------------------------------
# 7.  Five arbitrary generators: exhaustive reduction to residual five-tuples
#     and their certificates.
# ---------------------------------------------------------------------------
FIVE_CERTS = (
    "11112 11112 11112 11112 11224 12114 11224 12224 12334 11112 11112 11112 "
    "11112 11112 11121 11224 11112 11112 11112 11112 11112 11112 11112 11112 "
    "11112 11112 11112 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 12311 "
    "11122 11122 12322 11122 12333 11122 12311 11122 12322 12333 11122 11124 "
    "11124 11124 11124 12322 12311 11122 11122 11122 12333 11224 11234 12224 "
    "11224 11234 12114 11244 11224 11224 11224 11224 11224 11224 11224 11224 "
    "11242 12114 12114 11224 11224 11224 11224 11224 11224 11224 11224 12224 "
    "12224 11242 11224 11234 11246 11246 11246 11246 12344 11242 11243 11242 "
    "11243 11242 11243 11242 11243 11246 11246 11246 11246 11246 11246 11242 "
    "11242 11242 11243 11246 11242 11242 11242 11243 11224 11224 11224 11224 "
    "11224 11224 11224 11224 11224 11224 11224 11224 11224 11224 11224 11112 "
    "11112 11224 11224 11112 11112 11112 11112 11224 12244 12244 12234 12234 "
    "12245 12245 12245 12245 12334 12345 12314 12346 12324 12345 12124 12142 "
    "12134 11112 11112 11242 11242 11224 11224 11234 11234 11112 11112 11112 "
    "11224 11112 11224 12214 f17113301010f100 11112 11112 11112 11112 11112 11112 "
    "11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 11124 "
    "11122 11122 11122 11122 11122 11122 11122 11122 11122 11122 11122 11122 "
    "11124 11124 11124 11124 11124 11124 11211 11121 11122 11121 11122 11112 "
    "11121 11112 f11f1b101010015a 11112 11112 11112 11112 11112 11112 11112 11112 "
    "11112 11112 11112 11224 11224 11243 11234 11242 11112 11112 11112 11224 "
    "11112 11234 11243 11112 11224 11112 11112 11112 11112 11112 11112 11112 "
    "11121 11234 11112 11112 11112 11112 11234 11112 12124 f1fd1001cf010160 "
    "f01010012c18614e 11112 11112 11112 11112 11112 11112 11112 11112 11112 11112 "
    "11112 11112 11112 11224 11224 11222 11222 11224 11112 11112 "
)


def five_generator_job():
    out = []
    t0 = time.perf_counter_ns()
    P4 = partitions_exact(4)
    check(len(P4) == 1701, "S(8,4) = 1701")
    cov0 = {p: cover_mask(p) for p in P4}
    weight = {p: popcount(cov0[p] >> 56) for p in P4}
    # cell-size classes and their weights
    cls = {}
    for p in P4:
        cls.setdefault(tuple(sorted(len(c) for c in cells_of(p))), set()).add(weight[p])
    expect = {(2, 2, 2, 2): 22, (1, 2, 2, 3): 19, (1, 1, 3, 3): 18, (1, 1, 2, 4): 15, (1, 1, 1, 5): 10}
    check({k: v for k, v in cls.items()} == {k: {w} for k, w in expect.items()},
          "weights 22,19,18,15,10 determine the cell-size classes")
    sizes = {k: sum(1 for p in P4 if tuple(sorted(len(c) for c in cells_of(p))) == k) for k in expect}
    check(sizes == {(2, 2, 2, 2): 105, (1, 2, 2, 3): 840, (1, 1, 3, 3): 280,
                    (1, 1, 2, 4): 420, (1, 1, 1, 5): 56}, "class sizes")
    order = sorted(P4, key=lambda p: (-weight[p], p))
    NP = len(order)
    COV = [cov0[p] for p in order]
    W = [weight[p] for p in order]
    EM = [edge_mask(p) for p in order]
    EMI = {m: i for i, m in enumerate(EM)}
    firsts = [min(i for i in range(NP) if W[i] == wv) for wv in (22, 19, 18, 15, 10)]
    check(firsts == [0, 105, 945, 1225, 1645], "class firsts")
    check(5 * 10 < 70 and 3 * 22 < 70, "weight-10 tuples and three-element covers are impossible")
    ALL = (1 << 126) - 1
    C = [0] * 126
    for i in range(NP):
        for t in iter_bits(COV[i]):
            C[t] |= 1 << i
    COV4 = [c >> 56 for c in COV]
    TORD = list(range(56, 126)) + list(range(56))
    results = set()
    stab_orders = []
    for f in firsts[:4]:
        st = stabiliser(order[f])
        stab_orders.append(len(st))
        A = []
        for sig in st:
            tabs = pair_tables(sig)
            A.append([EMI[act_mask(tabs, m)] for m in EM])
        for a in A:
            check(a[f] == f, "stabiliser fixes f")
        om = [min(a[p] for a in A) for p in range(NP)]
        for j in range(f + 1, NP):
            if om[j] != j:
                continue
            allowed = 0
            for p in range(j + 1, NP):
                if om[p] >= j:
                    allowed |= 1 << p
            A2 = [a for a in A if a[j] == j]
            om2 = [min(a[p] for a in A2) for p in range(NP)] if len(A2) > 1 else None
            if om2 is not None:
                # below[k] = set of positions p whose A2-orbit minimum is < k
                bucket = [0] * (NP + 1)
                for p in range(NP):
                    bucket[om2[p]] |= 1 << p
                below = [0] * (NP + 1)
                acc = 0
                for v in range(NP):
                    below[v] = acc
                    acc |= bucket[v]
                below[NP] = acc
            Uij = ALL & ~(COV[f] | COV[j])
            for k in iter_bits(allowed):
                if om2 is not None and om2[k] != k:
                    continue
                U = Uij & ~COV[k]
                check(U != 0, "three partitions never cover all tests")
                U4 = U >> 56
                b = popcount(U4)
                if b > 2 * W[k]:
                    continue
                E = allowed >> (k + 1) << (k + 1)
                if om2 is not None:
                    E &= ~below[k]
                best = None
                bc = None
                Ul = [t for t in TORD if (U >> t) & 1]
                for t in Ul:
                    c = popcount(C[t] & E)
                    if bc is None or c < bc:
                        bc = c
                        best = t
                    if c == 0:
                        break
                if bc == 0:
                    continue
                need = b - W[k]
                for p in iter_bits(C[best] & E):
                    if popcount(COV4[p] & U4) < need:
                        continue
                    rest = U & ~COV[p]
                    Qm = E
                    for t in Ul:
                        if (rest >> t) & 1:
                            Qm &= C[t]
                            if not Qm:
                                break
                    Qm &= ~(1 << p)
                    for q in iter_bits(Qm):
                        results.add((f, j, k, min(p, q), max(p, q)))
    check(stab_orders == [384, 48, 144, 96], "stabiliser orders")
    res = sorted(results)
    for tup in res:
        u = 0
        for i in tup:
            u |= COV[i]
        check(u == ALL, "residual tuples have full cover union")
    by_w = {}
    for tup in res:
        by_w[W[tup[0]]] = by_w.get(W[tup[0]], 0) + 1
    t1 = time.perf_counter_ns()
    toks = "".join(FIVE_CERTS).split()
    check(len(toks) == len(res) == 533, "533 residual five-tuples")
    nb = nf = 0
    for tup, tok in zip(res, toks):
        parts = [order[i] for i in tup]
        if tok[0] == "f":
            hx = [int(ch, 16) for ch in tok[1:]]
            ns = [tuple(hx[3 * i:3 * i + 3]) for i in range(5)]
            check(cert1_gf16(parts, ns) is not None, "GF(16) certificate " + str(tup))
            nf += 1
        else:
            ns = [int(ch) for ch in tok]
            check(cert1_binary(parts, ns) is not None, "binary certificate " + str(tup))
            nb += 1
    t2 = time.perf_counter_ns()
    out.append("five generators: 1701 four-cell partitions, class weights 22/19/18/15/10, "
               "stabiliser orders 384/48/144/96; exhaustive orbit search leaves %d residual "
               "five-tuples (by leading weight %s) [%d ms]" % (len(res), dict(sorted(by_w.items(), reverse=True)),
                                                           (t1 - t0) // 1000000))
    out.append("five generators: all %d residual tuples certified (%d binary, %d over GF(16)) [%d ms]"
               % (len(res), nb, nf, (t2 - t1) // 1000000))
    return out


# ---------------------------------------------------------------------------
# 8.  Six perfect matchings: orbit classification and certificates.
# ---------------------------------------------------------------------------
SIX_CERTS = (
    "111124 111124 111124 111124 111124 111124 111124 111124 111124 111124 111124 "
    "111124 111124 111124 111124 111124 111124 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111234 111234 111234 111234 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111234 111234 111244 111242 111243 111242 111242 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111234 111234 111234 111234 111242 111245 111224 111224 "
    "111244 111244 111243 111224 111224 111234 111234 111234 111242 111243 111242 "
    "111224 111246 111246 111247 111246 - 112456 - 112456 112456 111124 111124 "
    "111124 111124 111124 111124 111124 111124 111124 111124 111124 111124 111124 "
    "111124 111124 111124 111124 111124 111124 111124 111124 111124 111124 111224 "
    "111224 111224 111224 111234 111234 111234 111234 111234 111224 111234 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 111234 111234 111234 111245 "
    "111245 111242 111245 111224 111244 111244 111244 111234 111224 111243 111243 "
    "111242 111224 111224 111224 111224 111224 111224 111224 111234 111234 111242 "
    "111242 111224 111224 111224 111234 111234 111234 111234 111234 111234 111224 "
    "111224 111243 111246 111244 111244 111234 111246 111234 111234 111246 111246 "
    "112456 112456 111243 111244 111243 111224 111224 111224 111224 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 111234 111244 111244 111244 "
    "111224 111224 111224 111224 111224 111224 111246 111244 111245 111244 111245 "
    "111234 111234 111246 111247 111224 111224 111245 111234 111244 111242 111243 "
    "111224 111224 111224 111224 111245 111245 111234 111234 111234 112234 112234 "
    "112234 112224 112224 112224 112224 112224 112224 112224 112224 112234 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112244 112244 "
    "112244 112244 112245 112246 112224 112224 112224 112224 112224 112224 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 "
    "112244 112244 112244 112244 112244 112245 112234 112234 112234 112234 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112435 - 112432 "
    "112432 112435 - - - 112245 112245 112435 112472 112472 - 112247 112247 "
    "112245 112247 112245 112245 112247 112247 112234 112234 112234 112234 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112245 112435 "
    "112472 112435 112247 112247 112245 112245 112334 112346 112346 112346 112346 "
    "112344 112344 112346 112346 112344 112347 112426 112347 112426 112344 112422 "
    "112346 112422 112344 112344 112344 112344 112345 112345 112345 112465 112347 "
    "112345 112347 112334 112334 112334 112344 112344 112346 112465 112345 112426 "
    "112344 112346 112346 112347 112437 112437 112346 112243 112243 112243 112243 "
    "112243 112243 112243 112243 112453 - 112453 112454 112453 112427 112453 "
    "112343 112346 112424 112424 112424 112424 112346 112344 - "
    "f18618619118d14312e - 112324 112324 112324 112234 112234 112245 112247 "
    "112346 112424 112324 - 112345 112345 111124 111124 111124 111124 111124 "
    "111124 111124 111124 111124 111124 111124 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111234 111234 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 111234 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111224 111224 111224 111224 111224 111244 "
    "111244 111244 111244 111244 111244 111245 111245 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 111234 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 111246 111246 111246 111246 "
    "111246 111246 111246 111246 111245 111246 111246 111246 111246 111244 111245 "
    "111246 111245 111247 111245 111245 111245 111224 111224 111224 111224 111224 "
    "111224 111224 111234 111234 111234 111234 111234 111234 111234 111234 111234 "
    "111234 f1091301271ac11b1d8 111246 f0181ea17e1ec1c11e9 111224 111224 111224 "
    "111234 111234 111234 f17a1a516f1581d5161 123456 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 111224 "
    "111234 111234 111234 111234 111234 111234 111234 111234 111246 123467 111246 "
    "111247 111224 111234 111234 111224 111224 111224 111224 111224 111224 111224 "
    "111224 111224 111224 111224 111224 111234 111234 111234 111234 111234 111234 "
    "111234 111234 111234 111234 111234 111234 111234 112234 112234 112234 112234 "
    "112234 112234 112234 112234 112234 112436 f1e91241991e413a1d4 - 112246 "
    "112234 112234 112234 112234 112234 112234 112247 112245 112456 - 112234 "
    "112234 112234 112234 112234 112234 122346 112247 f15d12d1831261e01fa 112447 "
    "f11b19d1a01a416618e 112436 112436 112247 112427 122435 112234 112234 112234 "
    "112234 112433 122436 112435 112425 112245 112234 112234 112446 112436 112247 "
    "112447 112247 f13f1cf1891a31d31d8 112334 112334 112334 112334 "
    "f15318a1601801131f6 112347 112334 - f115183158166183181 112436 112436 112436 "
    "f1fb13c1da134102183 112344 112345 124736 - 112234 - f1421371b011311a191 "
    "f1b01f010e1561a512a 112334 112334 112334 112334 112334 112334 112334 112334 "
    "112445 112346 - f01e1a119f11b1e9190 f1301e101b1b918314d f17f1101ad16a1c6177 "
    "f1191f91f8018160135 f1661351aa1f01c4146 112477 f13f13b1f41041081bf 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 "
    "112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 112234 "
    "112234 112234 112476 112247 121427 112246 f1521fa1d21e711719a 112245 112247 "
    "f1ea1b71001b91e8153 121465 112247 112247 - 121427 112247 121467 112247 "
    "112247 112247 112247 112234 112234 112234 112234 112234 112234 112234 112234 "
    "112234 f18c1a41fa1b61cb019 112476 112427 f17213719b14a17017e 121437 112234 "
    "112234 112234 112234 112234 112234 112234 121436 112472 112246 112432 112247 "
    "112247 112234 112234 112234 f1071b21991791d91fd 112245 112245 112474 112347 "
    "112456 - f1831301091fb11617d 112247 f1a817614a139169147 f1df0111d016a17b136 "
    "f10c11c1de12115214c - - "
)

# Named representatives (matching indices).  The fifteen orbits listed first
# carry no one-copy certificate; the last six are the further two-copy families.
NAMED_SIX = {
    "case0": (0, 1, 18, 28, 58, 66), "case1": (0, 1, 18, 28, 62, 63), "case2": (0, 1, 18, 68, 84, 93),
    "case3": (0, 1, 19, 25, 59, 63), "case4": (0, 1, 19, 25, 59, 65), "case5": (0, 1, 19, 40, 52, 61),
    "case6": (0, 4, 8, 29, 49, 88), "case7": (0, 4, 12, 27, 64, 85), "case8": (0, 4, 12, 27, 64, 91),
    "case10": (0, 4, 16, 39, 78, 83), "case12": (0, 4, 20, 26, 60, 92), "case13": (0, 4, 20, 29, 64, 73),
    "case14": (0, 4, 20, 42, 60, 85), "case15": (0, 4, 22, 25, 60, 92), "case17": (0, 4, 22, 42, 47, 51),
    "D1": (0, 16, 35, 51, 88, 97), "D2": (0, 16, 35, 51, 91, 94),
    "O1": (0, 16, 35, 39, 50, 51), "O2": (0, 16, 35, 41, 51, 97),
    "O3": (0, 16, 35, 81, 91, 94), "O4": (0, 19, 25, 41, 58, 94),
}

# Two-copy normal matrices (rows of 2x6 matrices over GF(16)), in the order of
# the matching indices of the named representative.
TWO_COPY = {
    "case0": [[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [[1, 0, 1, 15, 1, 0], [0, 1, 4, 1, 0, 1]], [[1, 0, 1, 0, 10, 7], [0, 1, 0, 1, 14, 3]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]]],
    "case1": [[[1, 0, 1, 0, 6, 1], [0, 1, 0, 1, 7, 1]], [[1, 0, 1, 0, 6, 1], [0, 1, 0, 1, 7, 1]], [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [[1, 0, 0, 0, 1, 1], [0, 1, 0, 0, 1, 7]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]]],
    "case2": [[[1, 0, 1, 0, 13, 4], [0, 1, 0, 1, 5, 14]], [[1, 0, 1, 0, 13, 4], [0, 1, 0, 1, 5, 14]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [[1, 0, 0, 0, 8, 13], [0, 1, 0, 0, 7, 3]], [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]]],
    "case3": [[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [[1, 0, 5, 3, 1, 0], [0, 1, 7, 1, 0, 1]], [[1, 0, 1, 0, 4, 10], [0, 1, 0, 1, 15, 13]]],
    "case4": [[[1, 0, 1, 0, 6, 7], [0, 1, 0, 1, 6, 0]], [[1, 0, 1, 0, 6, 7], [0, 1, 0, 1, 6, 0]], [[1, 0, 0, 0, 7, 6], [0, 1, 0, 0, 7, 0]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]]],
    "case10": [[[0, 2, 2, 11, 11, 10], [0, 5, 5, 15, 15, 4]], [[0, 14, 12, 14, 12, 12], [0, 3, 7, 3, 11, 7]], [[3, 0, 3, 13, 5, 13], [3, 0, 3, 11, 9, 11]], [[10, 10, 3, 2, 0, 3], [12, 12, 10, 3, 0, 10]], [[13, 8, 8, 15, 13, 15], [6, 3, 3, 12, 6, 12]], [[6, 4, 13, 0, 4, 6], [13, 4, 9, 0, 4, 13]]],
    "case13": [[[0, 4, 4, 0, 0, 5], [0, 0, 0, 10, 10, 10]], [[0, 10, 15, 10, 14, 15], [0, 13, 8, 13, 14, 8]], [[9, 0, 0, 9, 4, 4], [3, 0, 11, 3, 14, 14]], [[4, 0, 8, 6, 6, 8], [5, 0, 14, 4, 4, 14]], [[3, 4, 3, 4, 0, 4], [13, 4, 13, 12, 0, 12]], [[12, 15, 15, 12, 13, 0], [10, 12, 12, 10, 3, 0]]],
    "case15": [[[1, 0, 1, 0, 13, 5], [0, 1, 0, 1, 4, 3]], [[1, 0, 1, 0, 13, 5], [0, 1, 0, 1, 4, 3]], [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[1, 0, 0, 0, 12, 15], [0, 1, 0, 0, 0, 15]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]]],
    "case17": [[[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [[1, 0, 1, 0, 11, 12], [0, 1, 0, 1, 14, 5]], [[1, 0, 11, 15, 1, 0], [0, 1, 3, 9, 0, 1]], [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]]],
    "O1": [[[14, 5, 1, 0, 14, 5], [11, 15, 0, 1, 11, 15]], [[13, 3, 1, 0, 13, 3], [6, 12, 0, 1, 6, 12]], [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]], [[0, 0, 1, 0, 1, 0], [0, 0, 0, 1, 0, 1]], [[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]]],
    "O2": [[[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]], [[11, 5, 0, 0, 1, 0], [1, 6, 0, 0, 0, 1]], [[0, 0, 1, 0, 13, 5], [0, 0, 0, 1, 7, 0]], [[3, 8, 1, 0, 0, 0], [13, 11, 0, 1, 0, 0]], [[1, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 1]], [[3, 8, 1, 0, 0, 0], [13, 11, 0, 1, 0, 0]]],
    "O3": [[[1, 0, 1, 0, 0, 0], [0, 1, 0, 1, 0, 0]], [[10, 10, 15, 14, 2, 1], [2, 14, 11, 12, 4, 1]], [[1, 0, 1, 0, 7, 10], [0, 1, 0, 1, 11, 11]], [[1, 0, 1, 0, 7, 10], [0, 1, 0, 1, 11, 11]], [[4, 3, 1, 3, 0, 0], [5, 13, 8, 3, 0, 0]], [[0, 0, 1, 0, 2, 6], [0, 0, 0, 1, 5, 13]]],
    "O4": [[[11, 2, 12, 11, 1, 0], [14, 3, 15, 0, 0, 1]], [[11, 14, 1, 0, 4, 6], [8, 0, 0, 1, 13, 1]], [[11, 14, 1, 0, 4, 6], [8, 0, 0, 1, 13, 1]], [[1, 0, 1, 0, 1, 0], [0, 1, 0, 1, 0, 1]], [[13, 15, 1, 0, 1, 0], [11, 13, 0, 1, 0, 1]], [[10, 14, 5, 2, 2, 2], [0, 7, 8, 1, 0, 14]]],
}


def _m2x2_mul(A, B):
    return [[M16[A[i][0]][B[0][j]] ^ M16[A[i][1]][B[1][j]] for j in range(2)] for i in range(2)]


def _m2x2_inv(A):
    det = M16[A[0][0]][A[1][1]] ^ M16[A[0][1]][A[1][0]]
    check(det != 0, "invertible block")
    di = INV16[det]
    return [[M16[di][A[1][1]], M16[di][A[0][1]]], [M16[di][A[1][0]], M16[di][A[0][0]]]]


def block_normals():
    """The two edge-disjoint families: normals assembled from 2x2 blocks."""
    t = 2                      # the field element t
    t1 = 3                     # 1 + t
    I = [[1, 0], [0, 1]]
    O = [[0, 0], [0, 0]]
    S = [[0, t], [t1, 0]]
    T = [[0, t1], [t, 0]]
    B = [[0, t], [t, 0]]
    V = [[0, 0], [0, 1]]
    check(_m2x2_mul(S, T) != _m2x2_mul(T, S), "S and T do not commute")
    VB_BV = [[a ^ b for a, b in zip(r1, r2)] for r1, r2 in zip(_m2x2_mul(V, B), _m2x2_mul(B, V))]
    check(VB_BV == B, "VB + BV = B")
    IpB = [[1 ^ B[0][0], B[0][1]], [B[1][0], 1 ^ B[1][1]]]
    Binv = _m2x2_inv(B)
    VpBinv = [[V[i][j] ^ Binv[i][j] for j in range(2)] for i in range(2)]

    def assemble(blocks):
        return [[blocks[0][r][0], blocks[0][r][1], blocks[1][r][0], blocks[1][r][1],
                 blocks[2][r][0], blocks[2][r][1]] for r in range(2)]
    D1 = [assemble(b) for b in ((O, O, I), (I, O, O), (S, I, S), (T, I, T), (O, I, I), (I, I, O))]
    D2 = [assemble(b) for b in ((O, I, O), (O, I, I), (I, O, O), (I, O, _m2x2_inv(IpB)),
                                (I, I, V), (I, I, VpBinv))]
    return {"D1": D1, "D2": D2}


def six_matching_job():
    out = []
    t0 = time.perf_counter_ns()
    NM = len(PM)
    check(NM == 105, "105 perfect matchings")
    COVM = [cover_mask(p) for p in PM]
    check(all(popcount(c >> 56) == 22 for c in COVM), "every matching covers 22 four-sets")
    EMM = [edge_mask(p) for p in PM]
    EMMI = {m: i for i, m in enumerate(EMM)}

    def action(sig):
        tabs = pair_tables(sig)
        return [EMMI[act_mask(tabs, m)] for m in EMM]
    STAB0 = stabiliser(PM[0])
    check(len(STAB0) == 384, "stabiliser of a matching has order 384")
    ACT0 = [action(s) for s in STAB0]
    PIM = []
    for m in range(NM):
        cs = cells_of(PM[m])
        sig = [0] * 8
        for c in range(4):
            sig[cs[c][0]] = 2 * c
            sig[cs[c][1]] = 2 * c + 1
        PIM.append(action(tuple(sig)))
        check(PIM[-1][m] == 0, "carry m to matching 0")
    ALL = (1 << 126) - 1
    C = [0] * 126
    for p in range(NM):
        for t in iter_bits(COVM[p]):
            C[t] |= 1 << p
    om = [min(a[p] for a in ACT0) for p in range(NM)]
    cands = set()
    for j in range(1, NM):
        if om[j] != j:
            continue
        allowed = 0
        for p in range(j + 1, NM):
            if om[p] >= j:
                allowed |= 1 << p
        A2 = [a for a in ACT0 if a[j] == j]
        om2 = [min(a[p] for a in A2) for p in range(NM)]
        Uij = ALL & ~(COVM[0] | COVM[j])
        for k in iter_bits(allowed):
            if om2[k] != k:
                continue
            E = 0
            for p in iter_bits(allowed >> (k + 1) << (k + 1)):
                if om2[p] >= k:
                    E |= 1 << p
            U = Uij & ~COVM[k]
            check(U != 0, "three matchings never cover all tests")
            best = min(iter_bits(U), key=lambda t: (popcount(C[t] & E), t))
            for p in iter_bits(C[best] & E):
                U2 = U & ~COVM[p]
                E2 = E & ~(1 << p)
                if U2 == 0:
                    els = list(iter_bits(E2))
                    for q, r in combinations(els, 2):
                        cands.add(tuple(sorted((0, j, k, p, q, r))))
                    continue
                best2 = min(iter_bits(U2), key=lambda t: (popcount(C[t] & E2), t))
                for q in iter_bits(C[best2] & E2):
                    U3 = U2 & ~COVM[q]
                    Qm = E2 & ~(1 << q)
                    for t in iter_bits(U3):
                        Qm &= C[t]
                        if not Qm:
                            break
                    for r in iter_bits(Qm):
                        cands.add(tuple(sorted((0, j, k, p, q, r))))
    for T in cands:
        u = 0
        for i in T:
            u |= COVM[i]
        check(u == ALL and len(set(T)) == 6, "candidates are full covers")
    t1 = time.perf_counter_ns()
    # orbits: process candidates in increasing order; every unmarked candidate
    # is the least member of its orbit, and its images through matching 0 mark
    # every candidate in the same orbit.
    cmask = {sum(1 << i for i in T): T for T in cands}
    marked = set()
    reps = []
    for T in sorted(cands):
        key = sum(1 << i for i in T)
        if key in marked:
            continue
        reps.append(T)
        imgs = set()
        for m in T:
            base = [PIM[m][x] for x in T]
            for a in ACT0:
                imgs.add((1 << a[base[0]]) | (1 << a[base[1]]) | (1 << a[base[2]]) |
                         (1 << a[base[3]]) | (1 << a[base[4]]) | (1 << a[base[5]]))
        for im in imgs:
            if im in cmask:
                check(im not in marked or im == key, "orbits are disjoint")
                marked.add(im)
    check(len(marked) == len(cands), "every candidate lies in a listed orbit")
    check(len(reps) == 898, "898 orbits of full-cover six-sets of matchings")

    def canon(T):
        best = None
        for m in T:
            base = [PIM[m][x] for x in T]
            for a in ACT0:
                img = tuple(sorted(a[x] for x in base))
                if best is None or img < best:
                    best = img
        return best
    t2 = time.perf_counter_ns()
    toks = "".join(SIX_CERTS).split()
    check(len(toks) == 898, "898 certificate tokens")
    nb = nf = 0
    special = []
    for T, tok in zip(reps, toks):
        parts = [PM[i] for i in T]
        if tok == "-":
            special.append(T)
        elif tok[0] == "f":
            hx = [int(ch, 16) for ch in tok[1:]]
            ns = [tuple(hx[3 * i:3 * i + 3]) for i in range(6)]
            check(cert1_gf16(parts, ns) is not None, "GF(16) certificate " + str(T))
            nf += 1
        else:
            ns = [int(ch) for ch in tok]
            check(cert1_binary(parts, ns) is not None, "binary certificate " + str(T))
            nb += 1
    t3 = time.perf_counter_ns()
    named_canon = {name: canon(T) for name, T in NAMED_SIX.items()}
    check(len(set(named_canon.values())) == 21, "the 21 named families lie in distinct orbits")
    check(sorted(named_canon.values()) == sorted(special), "named families = orbits without one-copy certificate")
    # two-copy certificates
    blocks = block_normals()
    allm2 = dict(TWO_COPY)
    allm2.update(blocks)
    m2info = {}
    for name, Ns in allm2.items():
        T = NAMED_SIX[name]
        res = cert2_gf16([PM[i] for i in T], Ns)
        check(res is not None, "two-copy certificate " + name)
        m2info[name] = res
    check(len(allm2) == 15, "fifteen two-copy certificates")
    open_names = sorted(set(NAMED_SIX) - set(allm2), key=lambda s: int(s[4:]))
    check(open_names == ["case5", "case6", "case7", "case8", "case12", "case14"], "six orbits left open")
    t4 = time.perf_counter_ns()
    # admissible first pairs under the half-mass hypothesis: edge-disjoint and
    # algebras with nonzero intersection (modulo constants)
    first_pairs = {}
    for name in ["case%d" % c for c in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17)]:
        T = NAMED_SIX[name]
        fp = []
        for i, j in combinations(T, 2):
            disjoint = not (EMM[i] & EMM[j])
            inter = 6 - gf2_rank(alg_basis_of_partition(PM[i]) + alg_basis_of_partition(PM[j]))
            # E_j cap M_i and M_i cap M_j coincide for edge-disjoint matchings
            if disjoint:
                Ej = gf2_span(anchor_basis(PM[j]))
                Mi = gf2_span(alg_basis_of_partition(PM[i]))
                Mj = gf2_span(alg_basis_of_partition(PM[j]))
                check(Ej & Mi == Mi & Mj, "E_B cap H_A = H_A cap H_B")
                check(inter <= 1, "d_0 <= 1")
            if disjoint and inter == 1:
                fp.append((i, j))
        if fp:
            first_pairs[name] = fp
    check(first_pairs == {"case2": [(18, 68), (84, 93)], "case6": [(0, 88), (8, 29)],
                          "case10": [(0, 16), (4, 78)], "case12": [(4, 20)],
                          "case13": [(4, 20), (29, 73)], "case14": [(4, 20)]}, "first-pair table")
    t5 = time.perf_counter_ns()
    out.append("six matchings: %d candidate six-sets through matching 0, exactly 898 orbits "
               "(disjoint and exhaustive) [%d ms]" % (len(cands), (t2 - t0) // 1000000))
    out.append("six matchings: %d orbits certified by one copy (%d binary, %d over GF(16)); "
               "the remaining 21 are exactly the named families [%d ms]" % (nb + nf, nb, nf, (t3 - t2) // 1000000))
    out.append("six matchings: 15 two-copy certificates verified, (dim J-space, dims H_i, #rank-one x): "
               + ", ".join("%s:%s" % (k, m2info[k]) for k in sorted(m2info)) + " [%d ms]" % ((t4 - t3) // 1000000))
    out.append("six matchings: 892/898 orbits closed for arbitrary masks; open: case5,case6,case7,case8,case12,case14; "
               "admissible first pairs: %s" % first_pairs)
    return out


# ---------------------------------------------------------------------------
# 9.  The affine-plane block over GF(256): ranks behind 1120/437.
# ---------------------------------------------------------------------------
def _bxor(a, b):
    n = len(a)
    return (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(n, "little")


def _first_nonzero(v):
    x = int.from_bytes(v, "little")
    if not x:
        return None
    return ((x & -x).bit_length() - 1) >> 3


class RREF256:
    """Fully reduced row echelon basis over GF(256) of byte-string vectors."""

    def __init__(self, n):
        self.n = n
        self.rows = {}           # pivot column -> row (1 at pivot, 0 at other pivots)

    def reduce(self, v):
        coeffs = [(p, v[p]) for p in self.rows if v[p]]
        for p, c in coeffs:
            v = _bxor(v, self.rows[p].translate(MUL256[c]))
        return v

    def add(self, v):
        if len(self.rows) == self.n:
            return False
        v = self.reduce(v)
        c = _first_nonzero(v)
        if c is None:
            return False
        v = v.translate(MUL256[INV256[v[c]]])
        for p in list(self.rows):
            r = self.rows[p]
            if r[c]:
                self.rows[p] = _bxor(r, v.translate(MUL256[r[c]]))
        self.rows[c] = v
        return True

    def rank(self):
        return len(self.rows)


def affine_block_job():
    out = []
    t0 = time.perf_counter_ns()
    EDGES = list(combinations(STATES, 2))
    MATCH = [(e, f) for e, f in combinations(EDGES, 2) if not set(e) & set(f)]
    check(len(MATCH) == 210, "210 two-edge matchings")
    NPOS = 630
    PLANES = [S for S in FOURSETS if S[0] ^ S[1] ^ S[2] ^ S[3] == 0]
    check(len(PLANES) == 14, "14 affine planes")
    for T in TRIPLES:
        check(sum(1 for B in PLANES if set(T) <= set(B)) == 1, "every triple lies in a unique plane")

    def positions(pred):
        return [3 * mi + j for mi, M in enumerate(MATCH) if pred(M) for j in range(3)]

    def shake_row(tag, idx, supp):
        h = hashlib.shake_256(tag + idx.to_bytes(2, "big")).digest(NPOS)
        s = set(supp)
        return bytes(h[c] if c in s else 0 for c in range(NPOS))
    rows = []
    for ti, A in enumerate(TRIPLES):
        supp = positions(lambda M: not set(M[0]) & set(A) and not set(M[1]) & set(A))
        for r in range(4):
            rows.append(shake_row(b"T", 4 * ti + r, supp))
    for bi, B in enumerate(PLANES):
        supp = positions(lambda M: set(M[0]) <= set(B) or set(M[1]) <= set(B))
        for r in range(2):
            rows.append(shake_row(b"P", 2 * bi + r, supp))
    for r in range(9):
        rows.append(shake_row(b"U", r, list(range(NPOS))))
    check(len(rows) == 261, "261 rows")
    H = RREF256(NPOS)
    for r in rows:
        check(H.add(r), "H has full row rank")
    check(H.rank() == 261, "rank H = 261")
    pcols = sorted(H.rows)
    pset = set(pcols)
    free = [c for c in range(NPOS) if c not in pset]
    NF = len(free)
    check(NF == 369, "dim T = 369")
    fidx = {c: i for i, c in enumerate(free)}
    # T = F^630 / rowspan(H) is identified with F^free; a pivot coordinate vector
    # e_c equals the free part of its echelon row.
    zfree = {c: bytes(H.rows[c][f] for f in free) for c in pcols}

    def zvec(c):
        if c in fidx:
            v = bytearray(NF)
            v[fidx[c]] = 1
            return bytes(v)
        return zfree[c]
    # annihilators L_S^perp in T* = ker H, written in free coordinates
    LP = {}
    for S in TRIPLES:
        RS = set(positions(lambda M: set(M[0]) & set(S) and set(M[1]) & set(S)))
        check(len(RS) == 225, "225 retained positions")
        fin = [f for f in free if f in RS]
        nf = len(fin)
        E = RREF256(nf)
        for c in pcols:
            if c not in RS:
                E.add(bytes(H.rows[c][f] for f in fin))
        piv = sorted(E.rows)
        fr = [i for i in range(nf) if i not in E.rows]
        check(len(fr) == 30, "dim Z_S = 30 (the restriction of H to the 225 retained columns has rank 195)")
        # support bound: the 4 rows of each of the 16 triples meeting S twice and
        # the 2 rows of the plane disjoint from S vanish on the retained columns
        zero_types = sum(4 for A in TRIPLES if len(set(A) & set(S)) >= 2 and not
                         set(positions(lambda M: not set(M[0]) & set(A) and not set(M[1]) & set(A))) & RS)
        Bd = [B for B in PLANES if not set(B) & set(S)]
        check(len(Bd) == 1, "unique plane disjoint from S")
        zero_types += 2 * sum(1 for B in Bd if not set(positions(
            lambda M: set(M[0]) <= set(B) or set(M[1]) <= set(B))) & RS)
        check(zero_types == 66, "66 rows vanish on the retained columns: rank <= 195")
        basis = []
        for f in fr:
            v = bytearray(NF)
            v[fidx[fin[f]]] = 1
            for c in piv:
                v[fidx[fin[c]]] = E.rows[c][f]
            basis.append(bytes(v))
        LP[S] = basis
    V0 = RREF256(NF)
    for S in TRIPLES:
        if 0 not in S:
            for v in LP[S]:
                V0.add(v)
    check(V0.rank() == 369, "annihilators of the triples avoiding vertex 0 span T*")
    t1 = time.perf_counter_ns()
    # the affine group AGL(3,2)
    G = []
    for b1 in range(1, 8):
        for b2 in range(1, 8):
            if b2 == b1:
                continue
            for b4 in range(1, 8):
                if b4 in (b1, b2, b1 ^ b2):
                    continue
                for c in range(8):
                    perm = []
                    for x in range(8):
                        y = c
                        if x & 1:
                            y ^= b1
                        if x & 2:
                            y ^= b2
                        if x & 4:
                            y ^= b4
                        perm.append(y)
                    G.append(tuple(perm))
    check(len(G) == 1344 and len(set(G)) == 1344, "|AGL(3,2)| = 1344")

    def orbit_reps(parts):
        seen = set()
        reps = []
        for p in sorted(parts):
            if p in seen:
                continue
            orb = set()
            for g in G:
                q = [0] * 8
                for s in STATES:
                    q[g[s]] = p[s]
                orb.add(rgs(q))
            seen |= orb
            reps.append((min(orb), len(orb)))
        return reps
    O2 = orbit_reps(partitions_exact(2))
    O3 = orbit_reps(partitions_exact(3))
    O4 = orbit_reps(partitions_exact(4))
    check((sum(s for _, s in O2), len(O2)) == (127, 5), "two-cell orbits")
    check((sum(s for _, s in O3), len(O3)) == (966, 8), "three-cell orbits")
    check((sum(s for _, s in O4), len(O4)) == (1701, 10), "four-cell orbits")
    sizes4 = {"".join(map(str, r)): s for r, s in O4}
    check(sizes4 == {"00000123": 56, "00001123": 84, "00010123": 336, "00011123": 168,
                     "00011223": 672, "00012223": 112, "00012233": 168, "00112233": 7,
                     "00112323": 42, "00121323": 56}, "four-cell orbit sizes")
    EXPECT = {(1, 7): (630, 0), (2, 6): (1080, 45), (3, 5): (1350, 105), (4, 4): (1440, 129),
              (1, 1, 6): (1260, 0), (1, 2, 5): (1680, 30), (1, 3, 4): (1890, 54),
              (2, 2, 4): (2040, 39), (2, 3, 3): (2160, 45),
              (1, 1, 1, 5): (1860, 0), (1, 1, 2, 4): (2220, 18), (1, 1, 3, 3): (2340, 27),
              (1, 2, 2, 3): (2490, 21), (2, 2, 2, 2): (2640, 18)}
    report = []
    for rep, osz in O2 + O3 + O4:
        k = max(rep) + 1
        shape = tuple(sorted(rep.count(c) for c in range(k)))
        raw = 30 * sum(len({rep[s] for s in S}) - 1 for S in TRIPLES)
        mpi = 3 * sum((shape[i] * (shape[i] - 1) // 2) * (shape[j] * (shape[j] - 1) // 2)
                      for i in range(k) for j in range(i + 1, k))
        cols = [3 * mi + j for mi, (e, f) in enumerate(MATCH)
                if rep[e[0]] == rep[e[1]] and rep[f[0]] == rep[f[1]] and rep[e[0]] != rep[f[0]]
                for j in range(3)]
        check(len(cols) == mpi, "matching column count")
        Z = RREF256(NF)
        check(all(Z.add(zvec(c)) for c in cols), "matching columns independent in T")
        if shape == (3, 5):
            small = [c for c in range(k) if rep.count(c) == 3][0]
            cols35 = [3 * mi + j for mi, (e, f) in enumerate(MATCH)
                      if (rep[e[0]] == rep[e[1]] == small) or (rep[f[0]] == rep[f[1]] == small)
                      for j in range(3)]
            check(len(cols35) == 135, "135 columns for (3,5)")
            Z35 = RREF256(NF)
            check(all(Z35.add(zvec(c)) for c in cols35), "the 135 columns are independent")
        # equations (3) for the quotient map: w = (a, b) in T^2
        Ra = RREF256(NF)
        Rb = RREF256(NF)
        Rc = []
        for S in TRIPLES:
            cs = sorted({rep[s] for s in S})
            if len(cs) == 1:
                for v in LP[S]:
                    Ra.add(v)
                    Rb.add(v)
            elif len(cs) == 2:
                d0 = (cs[0] & 1) ^ (cs[1] & 1)
                d1 = (cs[0] >> 1) ^ (cs[1] >> 1)
                if (d0, d1) == (0, 1):
                    for v in LP[S]:
                        Ra.add(v)
                elif (d0, d1) == (1, 0):
                    for v in LP[S]:
                        Rb.add(v)
                else:
                    Rc.extend(LP[S])
        Rmix = RREF256(2 * NF)
        for v in Rc:
            Rmix.add(Ra.reduce(v) + Rb.reduce(v))
        eqrank = Ra.rank() + Rb.rank() + Rmix.rank()
        loss = 2 * NF - eqrank
        exp_raw, exp_loss = EXPECT[shape]
        check(raw == exp_raw, "raw dimension %s" % (shape,))
        check(loss == exp_loss, "loss %s: %d" % (shape, loss))
        lower = {(3, 5): 135 - 30, (4, 4): 369 - 8 * 30}.get(shape, mpi)
        check(lower == loss, "lower bound meets the computed loss %s" % (shape,))
        report.append("%s:%d" % ("".join(map(str, rep)), raw - loss))
    t2 = time.perf_counter_ns()
    dimY = 56 * 30 - 369
    dimK = 56 * 60
    check((dimY, dimK) == (1311, 3360), "dim Y, dim K")
    q8 = Fraction(dimK, dimY)
    check(q8 == Fraction(1120, 437) and q8 > Fraction(5, 2) and 3 - q8 == Fraction(191, 437), "1120/437")
    out.append("affine block over GF(256): rank H = 261, dim T = 369, all 56 dim Z_S = 30, "
               "vertex condition at 0 (rank 369); AGL(3,2) of order 1344 has 5/8/10 orbits on "
               "127/966/1701 partitions [%d ms]" % ((t1 - t0) // 1000000))
    out.append("affine block: for all 23 orbit representatives the loss equals its lower bound "
               "(m_pi, resp. 105 at (3,5) and 129 at (4,4)); projected ranks " + " ".join(report)
               + " [%d ms]" % ((t2 - t1) // 1000000))
    out.append("affine block: dim Y = 1311, dim K = 3360, full-recovery coefficient 1120/437 > 5/2, "
               "demand saving 191/437")
    return out


# ---------------------------------------------------------------------------
# 10.  The compression recursion from the affine-plane seed (all integers).
# ---------------------------------------------------------------------------
def igcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


SEED_RANKS = {(8,): 0, (1, 7): 630, (2, 6): 1035, (3, 5): 1245, (4, 4): 1311,
              (1, 1, 6): 1260, (1, 2, 5): 1650, (1, 3, 4): 1836, (2, 2, 4): 2001, (2, 3, 3): 2115,
              (1, 1, 1, 5): 1860, (1, 1, 2, 4): 2202, (1, 1, 3, 3): 2313, (1, 2, 2, 3): 2469,
              (2, 2, 2, 2): 2622}


def recursion_job():
    out = []
    t0 = time.perf_counter_ns()
    N = 8
    R2 = [0] * (N + 1)
    for x in range(1, N):
        R2[x] = SEED_RANKS[tuple(sorted((x, N - x)))]
    R3 = {}
    R4 = {}
    for a in range(1, N):
        for b in range(a, N):
            c = N - a - b
            if c < b:
                break
            R3[(a, b)] = SEED_RANKS[(a, b, c)]
    for a in range(1, N):
        for b in range(a, N):
            for c in range(b, N):
                d = N - a - b - c
                if d < c:
                    break
                R4[(a, b, c)] = SEED_RANKS[(a, b, c, d)]
    t = 3360
    k = 1311
    res = {8: Fraction(t, k)}
    # independent sort-and-delete reference for small sizes
    while N < 256:
        M = N + 1
        # raw ranks after placing one block on each of the M subsets omitting a state
        n2 = [0] * (M + 1)
        for x in range(1, M):
            y = M - x
            n2[x] = x * (R2[x - 1] if x > 1 else 0) + y * (R2[x] if y > 1 else 0)
        n3 = {}
        for a in range(1, M):
            for b in range(a, M):
                c = M - a - b
                if c < b:
                    break
                tot = 0
                ma = 1 + (b == a) + (c == a)
                tot += ma * a * (R2[b] if a == 1 else R3[(a - 1, b)])
                if b != a:
                    mb = 1 + (c == b)
                    tot += mb * b * R3[(a, b - 1)]
                if c != b:
                    tot += c * R3[(a, b)]
                n3[(a, b)] = tot
        n4 = {}
        for a in range(1, M):
            for b in range(a, M):
                if a + 3 * b > M:
                    break
                for c in range(b, M):
                    d = M - a - b - c
                    if d < c:
                        break
                    tot = 0
                    ma = 1 + (b == a) + (c == a) + (d == a)
                    tot += ma * a * (R3[(b, c)] if a == 1 else R4[(a - 1, b, c)])
                    if b != a:
                        mb = 1 + (c == b) + (d == b)
                        tot += mb * b * R4[(a, b - 1, c)]
                    if c != b:
                        mc = 1 + (d == c)
                        tot += mc * c * R4[(a, b, c - 1)]
                    if d != c:
                        tot += d * R4[(a, b, c)]
                    n4[(a, b, c)] = tot
        if M <= 12:
            # cross-check the leftmost-tie bookkeeping by direct deletion
            def old_rank(sizes):
                s = tuple(sorted(x for x in sizes if x))
                if len(s) == 1:
                    return 0
                if len(s) == 2:
                    return R2[s[0]]
                if len(s) == 3:
                    return R3[(s[0], s[1])]
                return R4[(s[0], s[1], s[2])]
            for x in range(1, M):
                check(n2[x] == x * old_rank((x - 1, M - x)) + (M - x) * old_rank((x, M - x - 1)), "raw 2")
            for (a, b), v in n3.items():
                c = M - a - b
                s = (a, b, c)
                check(v == sum(s[i] * old_rank(tuple(s[j] - (j == i) for j in range(3))) for i in range(3)), "raw 3")
            for (a, b, c), v in n4.items():
                d = M - a - b - c
                s = (a, b, c, d)
                check(v == sum(s[i] * old_rank(tuple(s[j] - (j == i) for j in range(4))) for i in range(4)), "raw 4")
        R2, R3, R4 = n2, n3, n4
        t *= M
        N = M
        # compression: the least admissible k (doubled to stay integral)
        twoK = 2 * R2[1]
        for (a, b, c), v in R4.items():
            d = N - a - b - c
            if v > twoK:
                twoK = v
            w = 2 * (v - min(R2[a + b], R2[a + c], R2[a + d]))
            if w > twoK:
                twoK = w
        if twoK & 1:
            t *= 2
            R2 = [2 * x for x in R2]
            R3 = {key: 2 * v for key, v in R3.items()}
            R4 = {key: 2 * v for key, v in R4.items()}
            k = twoK
        else:
            k = twoK // 2
        res[N] = Fraction(t, k)
        R3 = {(a, b): min(2 * k, v, k + min(R2[a], R2[b], R2[N - a - b])) for (a, b), v in R3.items()}
        R2 = [min(k, x) for x in R2]
        g = igcd(t, k)
        for x in R2:
            g = igcd(g, x)
        for v in R3.values():
            g = igcd(g, v)
        for v in R4.values():
            g = igcd(g, v)
        if g > 1:
            t //= g
            k //= g
            R2 = [x // g for x in R2]
            R3 = {key: v // g for key, v in R3.items()}
            R4 = {key: v // g for key, v in R4.items()}
    t1 = time.perf_counter_ns()
    check(res[8] == Fraction(1120, 437), "q(8)")
    check(res[16] == Fraction(4804800, 1698173), "q(16)")
    floors = {n: (res[n].numerator * 10000) // res[n].denominator for n in (32, 64, 128, 242, 243, 254, 255, 256)}
    check(floors[32] == 29487 and floors[64] == 29805 and floors[128] == 29941, "decimal floors")
    first3 = min(n for n in res if res[n] > 3)
    first30003 = min(n for n in res if res[n] > Fraction(30003, 10000))
    check(first3 == 243 and first30003 == 255, "thresholds")
    check(all(res[n] <= res[n + 1] for n in range(8, 256)), "monotone")
    out.append("recursion from the affine seed: q(8)=1120/437, q(16)=4804800/1698173, "
               "floor(10^4 q) at 32/64/128 = %d/%d/%d; q(242)<=3<q(243); first q>30003/10000 at %d "
               "(10^4 q(256) floor %d); q nondecreasing on [8,256] [%d ms]"
               % (floors[32], floors[64], floors[128], first30003, floors[256], (t1 - t0) // 1000000))
    return out


# ---------------------------------------------------------------------------
# 11.  Six generators: the weighted combination, the Fano barrier, the shape
#      lemma, the triple potential coverage and the anchor-fiber potential.
# ---------------------------------------------------------------------------
def eleven_quarters_checks():
    out = []
    # linear forms in (N, a, b, k) for d0 = 1, eps = 0, h = 2
    e9 = (2, 1, 1, -1)       # C >= 2N + a + b - k           (triple bound)
    ea = (3, -1, 0, 1)       # C >= 3N - a + k                (projection modulo A)
    eb = (3, 0, -1, 1)       # C >= 3N - b + k                (projection modulo B)
    comb = tuple(Fraction(1, 2) * x + Fraction(1, 4) * y + Fraction(1, 4) * z for x, y, z in zip(e9, ea, eb))
    check(comb == (Fraction(5, 2), Fraction(1, 4), Fraction(1, 4), 0), "1/2,1/4,1/4 combination")
    # general d0, eps: 1/2(2N+a+b-(d0-eps)k) + 1/4(3N-a+(2-d0)k) + 1/4(3N-b+(2-d0)k)
    for d0 in (0, 1):
        for eps in (0, 1):
            kc = Fraction(-(d0 - eps), 2) + Fraction(2 - d0, 2)
            check(kc == 1 - d0 + Fraction(eps, 2) and kc >= 0, "k coefficient nonnegative")
    # under half-mass a, b >= N/2:  5N/2 + (a+b)/4 >= 11N/4 > 8N/3
    check(Fraction(5, 2) + Fraction(1, 4) == Fraction(11, 4) > Fraction(8, 3), "11/4 > 8/3")

    def lp(N, lo):
        best = None
        for a in range(lo, N + 1):
            for b in range(lo, N + 1):
                for k in range(0, min(a, b) + 1):
                    if a + b - k > N:
                        continue
                    v = max(2 * N + a + b - k, 3 * N - a + k, 3 * N - b + k)
                    if best is None or v < best:
                        best = v
        return best
    check(lp(12, 6) == 33 and lp(12, 0) == 32, "integer optimum of the three bounds at N=12")
    # the optimum points
    for N in (4, 12, 24):
        a = b = N // 2
        k = N // 4
        check(2 * N + a + b - k == 3 * N - a + k == 11 * N // 4, "half-mass tight point")
        a = b = N // 3 if N % 3 == 0 else None
        if a is not None:
            check(2 * N + a + b == 3 * N - a == 8 * N // 3, "Fano tight point")
    out.append("eleven quarters: 1/2(9) + 1/4(mod A) + 1/4(mod B) = 5N/2 + (a+b)/4 + (1-d0+eps/2)k; "
               "the three bounds alone have integer optimum 33 = 11N/4 (half-mass) and 32 = 8N/3 (no mass "
               "condition) at N = 12")
    return out


def fano_checks():
    out = []
    nz = [v for v in product((0, 1), repeat=3) if any(v)]

    def cross(u, v):
        return ((u[1] * v[2] + u[2] * v[1]) % 2, (u[2] * v[0] + u[0] * v[2]) % 2, (u[0] * v[1] + u[1] * v[0]) % 2)

    def lin(u, x):
        return (u[0] * x[0] + u[1] * x[1] + u[2] * x[2]) % 2
    pts = list(product((0, 1), repeat=3))
    cnt = 0
    for u, v in permutations(nz, 2):
        n = cross(u, v)
        check(any(n), "independent pair has nonzero normal")
        check(lin(n, u) == 0 and lin(n, v) == 0, "n is orthogonal to u and v")
        uv = tuple(u[i] * v[i] for i in range(3))
        check(lin(n, uv) == n[0] * n[1] * n[2], "n.(u o v) = n1 n2 n3")
        # product formula uv = sum_i n_i q_i + (u o v).x with q = (x2x3, x3x1, x1x2)
        for x in pts:
            q = (x[1] * x[2], x[2] * x[0], x[0] * x[1])
            check((lin(u, x) * lin(v, x)) % 2 == (lin(n, q) + lin(uv, x)) % 2, "product formula")
        cnt += 1
    check(cnt == 42, "42 ordered pairs")
    for i in range(3):
        for j in range(3):
            if i != j:
                check(sum(n[i] * n[j] for n in nz) % 2 == 0, "sum over the seven normals of n_i n_j is even")
    # cross product of a basis of n-perp recovers n
    for n in nz:
        perp = [u for u in nz if lin(n, u) == 0]
        check(len(perp) == 3 and all(cross(u, v) == n for u, v in permutations(perp, 2)), "basis of n-perp")
    out.append("single projection ceiling: n = u x v, n.(u o v) = n1n2n3 and the product formula hold for all "
               "42 ordered independent pairs; sum_{n != 0} n_i n_j = 0 (mod 2) over the 7 normals")

    # explicit Fano and dual Fano histories; tensors f (x) x stored as 7*dimX bits
    def tensor_space(dimX):
        def ten(f, x):
            v = 0
            for s in range(7):
                if (f >> s) & 1:
                    for j in range(dimX):
                        if (x >> j) & 1:
                            v |= 1 << (s * dimX + j)
            return v
        return ten

    def linear_function(u):
        # u . x on states x in F_2^3 (state bit i = coordinate i), as a 7-bit mask
        return fmask([s for s in STATES if lin(u, ((s >> 0) & 1, (s >> 1) & 1, (s >> 2) & 1))])
    Lb = [fmask([s for s in STATES if (s >> i) & 1]) for i in range(3)]
    # Fano: X = F_2^3, masks <u>
    ten = tensor_space(3)
    paid = []
    closed = []
    for u in nz:
        x = u[0] | (u[1] << 1) | (u[2] << 2)
        Lu = [linear_function(w) for w in nz if lin(w, u) == 0]
        paid += [ten(f, x) for f in Lu]
        closed += [ten(f, x) for f in gf2_span(Lu)]
        alg = alg_basis_of_partition(partition_of_functions(Lu))
        closed += [ten(f, x) for f in alg]
    lin_all = [ten(f, 1 << j) for f in Lb for j in range(3)]
    r_paid, r_closed = gf2_rank(paid), gf2_rank(paid + closed)
    check((r_paid, r_closed) == (8, 15), "Fano ranks")
    check(gf2_rank(paid + closed + lin_all) == 15 and gf2_rank(lin_all) == 9, "Fano span contains L (x) X")
    # dual Fano: X = F_2^4, masks <(u,1)>
    ten4 = tensor_space(4)
    paid = []
    closed = []
    for u in nz:
        x = u[0] | (u[1] << 1) | (u[2] << 2) | 8
        Lu = [linear_function(w) for w in nz if lin(w, u) == 0]
        paid += [ten4(f, x) for f in Lu]
        alg = alg_basis_of_partition(partition_of_functions(Lu))
        closed += [ten4(f, x) for f in alg]
    lin_all4 = [ten4(f, 1 << j) for f in Lb for j in range(4)]
    r_paid, r_closed = gf2_rank(paid), gf2_rank(paid + closed)
    check((r_paid, r_closed) == (11, 18), "dual Fano ranks")
    check(gf2_rank(paid + closed + lin_all4) == 18 and gf2_rank(lin_all4) == 12, "dual Fano contains L (x) X")
    out.append("Fano history on X = F_2^3: paid rank 8, closed rank 15 containing all 9 linear tensors "
               "(cost 8 = (8/3) dim X); dual Fano on F_2^4: paid 11, closed 18 containing all 12 "
               "(cost 11 = (11/4) dim X)")
    return out


def shape_and_triple_checks():
    out = []
    P4 = partitions_exact(4)
    reps = {}
    for p in P4:
        reps.setdefault(tuple(sorted(len(c) for c in cells_of(p))), p)
    tri_ok = {}
    for p in P4:
        m = 0
        for t, T in enumerate(TRIPLES):
            if len({p[s] for s in T}) <= 2:
                m |= 1 << t
        tri_ok[p] = m
    tri_eq = {}
    for p in P4:
        m = 0
        for t, T in enumerate(TRIPLES):
            if len({p[s] for s in T}) == 2:
                m |= 1 << t
        tri_eq[p] = m
    shapes = {}
    n_pairs = 0
    for A in reps.values():
        HA = gf2_span(alg_basis_of_partition(A))
        emA = edge_mask(A)
        for B in P4:
            if B == A:
                continue
            EB = gf2_span(anchor_basis(B))
            d0 = (len(EB & HA)).bit_length() - 1
            eps = 1 if emA & edge_mask(B) else 0
            check(d0 <= 1, "distinct partitions have d0 <= 1")
            if d0 != 1 or eps != 0:
                continue
            n_pairs += 1
            # bipartite cell graph: vertices = cells of A and of B, edges = states
            ca = cells_of(A)
            cb = cells_of(B)
            comp = {}
            # components via union-find on 8 vertices (4 A-cells, 4 B-cells)
            parent = list(range(8))

            def find(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x
            for s in STATES:
                ra, rb = find(A[s]), find(4 + B[s])
                parent[ra] = rb
            for v in range(8):
                comp.setdefault(find(v), []).append(v)
            comps = list(comp.values())
            check(len(comps) == 2, "two components")
            desc = []
            for cvs in comps:
                av = [v for v in cvs if v < 4]
                bv = [v - 4 for v in cvs if v >= 4]
                edges = sum(1 for s in STATES if A[s] in av)
                check(edges == len(av) * len(bv), "complete bipartite")
                check(len(bv) == 2, "two B-cells per component")
                desc.append(len(av))
            j = min(desc)
            check(sorted(desc) in ([2, 2], [1, 3]), "K_{j,2} + K_{4-j,2}")
            shape = 1 if j == 2 else 2
            if shape == 1:
                check(all(len(c) == 2 for c in ca) and all(len(c) == 2 for c in cb), "shape 1: two matchings")
            else:
                check(all(len(c) == 2 for c in ca) and sorted(len(c) for c in cb) == [1, 1, 3, 3],
                      "shape 2: A matching, B of type (1,1,3,3)")
            g = tri_ok[A] & tri_ok[B]
            unc = [P for P in P4 if not (tri_ok[P] & g)]
            if shape == 1:
                F0 = [s for s in STATES if find(A[s]) == find(A[0])]
                F1 = [s for s in STATES if s not in F0]
                bij = [P for P in PM if all(len(set(c) & set(F0)) == 1 for c in cells_of(P))]
                check(len(bij) == 24 and sorted(unc) == sorted(bij), "shape 1: uncovered = 24 bijections")
                ge = tri_eq[A] & tri_eq[B]
                unc_eq = [P for P in P4 if not (tri_eq[P] & ge)]
                check(len(unc_eq) == 32, "shape 1 with exactly two cells: 32 uncovered")
                check(popcount(g) == 8, "eight good triples")
            else:
                check(unc == [] and popcount(g) == 12, "shape 2: everything covered by 12 triples")
            shapes[shape] = shapes.get(shape, 0) + 1
    check(set(shapes) == {1, 2}, "both shapes occur")
    check(n_pairs == 28 and shapes == {1: 12, 2: 16}, "28 extremal pairs: 12 of shape 1 and 16 of shape 2")
    out.append("shape lemma: for every first partition (5 class representatives) and every second partition "
               "with d0 = 1, eps = 0 (%d pairs) the cell graph is K_{2,2}+K_{2,2} (%d) or K_{1,2}+K_{3,2} (%d)"
               % (n_pairs, shapes[1], shapes[2]))
    out.append("triple potential: shape 1 -> 8 common triples cover 1677/1701 third partitions, the 24 uncovered "
               "are exactly the bijections F0<->F1 (32 uncovered if 'exactly two cells' were required); "
               "shape 2 -> 12 triples cover 1701/1701")
    return out


def anchor_fiber_checks():
    out = []
    M4 = gf2_span(alg_basis_of_partition(PM[4]))
    M20 = gf2_span(alg_basis_of_partition(PM[20]))
    inter = sorted(M4 & M20)
    check(len(inter) == 2, "M4 cap M20 is a line")
    b0 = inter[1]
    # b0 = indicator of a four-state fiber (modulo constants); take the fiber of state 7
    F0 = [s for s in STATES if not (s < 7 and (b0 >> s) & 1)]
    check(F0 == [3, 5, 6, 7], "F0 = {3,5,6,7}")
    for name in ("case12", "case14"):
        T = NAMED_SIX[name]
        prof = [profile(PM[m], F0) for m in T]
        check(all(pr == ((2, 2) if m in (4, 20) else (1, 1, 2)) for m, pr in zip(T, prof)), "profiles on F0")
    rF = lambda x: restrict(x, F0)
    da = gf2_rank([rF(x) for x in alg_basis_of_partition(PM[4])])
    db = gf2_rank([rF(x) for x in alg_basis_of_partition(PM[20])])
    dab = gf2_rank([rF(x) for x in alg_basis_of_partition(PM[4]) + alg_basis_of_partition(PM[20])])
    check((da, db, dab) == (1, 1, 2), "(d_a, d_b, d_ab) = (1,1,2)")
    # linear bits restricted to F0 span all functions there (but the argument does not use it)
    Lb = [fmask([s for s in STATES if (s >> i) & 1]) for i in range(3)]
    check(gf2_rank([rF(x) for x in Lb]) == 3, "L restricted to F0")
    # boundary example in the unanchored model, N = 4
    NX = 4

    def ten(f, x):
        v = 0
        for s in range(7):
            if (f >> s) & 1:
                for j in range(NX):
                    if (x >> j) & 1:
                        v |= 1 << (s * NX + j)
        return v

    def restricted(P):
        res = []
        for v in P:
            r = 0
            for s in range(7):
                for j in range(NX):
                    if (v >> (s * NX + j)) & 1:
                        r ^= restrict(1 << s, F0) << (3 * j)
            res.append(r)
        return res

    def psi(P, AB):
        R = restricted(P)
        r0 = gf2_rank(R)
        J = [x for x in range(1 << NX)
             if all(gf2_rank(R + [sum(((w >> i) & 1) << (3 * j) for j in range(NX) if (x >> j) & 1
                                       for i in range(3))]) == r0 for w in (1, 2, 4))]
        Jab = [x for x in J if x in AB]
        return r0 - (len(Jab).bit_length() - 1)
    A_ = [1, 2]                  # A = <e0, e1>
    B_ = [2, 4]                  # B = <e1, e2>
    AB = gf2_span(A_ + B_)
    S0 = [ten(w, x) for w in alg_basis_of_partition(PM[4]) for x in A_] + \
         [ten(w, x) for w in alg_basis_of_partition(PM[20]) for x in B_]
    check(gf2_rank(S0) == 3 * 2 + 3 * 2 - 1, "S_2 has dimension 3a + 3b - k")
    check(psi(S0, AB) == 4, "Psi(S_2) = a + b")
    E4 = sorted(gf2_span(anchor_basis(PM[4])))
    E20 = sorted(gf2_span(anchor_basis(PM[20])))
    g, h = 75, 101               # g = 1_{0,1,3,6} in E4, h = 1_{0,2,5,6} in E20 (modulo constants)
    check(g in E4 and h in E20 and g == fmask([0, 1, 3, 6]) and h == fmask([0, 2, 5, 6]), "premise rows")
    check(rF(g) and rF(h) and rF(g) != rF(h), "both rows split F0 two against two, differently")
    Bp = [g, h]
    check(partition_of_functions(Bp) and len(set(zip([(g >> s) & 1 if s < 7 else 0 for s in STATES],
                                                    [(h >> s) & 1 if s < 7 else 0 for s in STATES]))) == 4,
          "premise has four joint values")
    FB = alg_basis_of_partition(partition_of_functions(Bp))
    results = {}
    for U in ([1], [8], [1, 8]):
        P1 = S0 + [ten(w, x) for w in Bp for x in U]
        P2 = P1 + [ten(w, x) for w in FB for x in U]
        results[tuple(U)] = (psi(P2, AB) - psi(P1, AB), gf2_rank(P1) - gf2_rank(S0))
    check(results[(1,)][0] <= 0, "closure inside A+B does not raise Psi")
    check(results[(8,)][0] == 1 and results[(1, 8)][0] == 1, "unanchored closure outside A+B raises Psi by one")
    out.append("anchor fiber: M4 cap M20 = <1_F0>, F0 = {3,5,6,7}; in cases 12 and 14 the first pair (4,20) has "
               "profile (2,2) and the other four matchings (1,1,2) on F0; (d_a,d_b,d_ab) = (1,1,2)")
    out.append("anchor fiber boundary example (N=4, A=<e0,e1>, B=<e1,e2>, premise <g,h>, g in E4, h in E20): "
               "closure at <e0> changes Psi by %+d, at <e3> (outside A+B) by %+d" % (results[(1,)][0], results[(8,)][0]))
    return out


# ---------------------------------------------------------------------------
# 12.  Anatomy of the surviving orbit (Case 6) and slopes of all 21 named families.
# ---------------------------------------------------------------------------
J0 = ((12, 5, 12, 13, 6, 6, 13), (7, 13, 15, 2, 6, 15, 11), (13, 4, 14, 5, 4, 13, 5))
J0_NORMALS = ((6, 1, 1), (1, 0, 1), (7, 1, 0), (1, 0, 0), (0, 7, 1), (0, 0, 1))
PAIR_TABLE = {
    "case0": "01|23|45|67 01|23|46|57 02|14|35|67 02|16|37|45 04|13|26|57 07|13|25|46",
    "case1": "01|23|45|67 01|23|46|57 02|14|35|67 02|16|37|45 07|13|24|56 05|13|26|47",
    "case2": "01|23|45|67 01|23|46|57 02|14|35|67 07|13|26|45 04|17|25|36 05|16|24|37",
    "case3": "01|23|45|67 01|23|46|57 02|14|36|57 02|15|37|46 04|13|27|56 05|13|26|47",
    "case4": "01|23|45|67 01|23|46|57 02|14|36|57 02|15|37|46 04|13|27|56 06|13|25|47",
    "case5": "01|23|45|67 01|23|46|57 02|14|36|57 05|12|37|46 03|15|27|46 06|13|24|57",
    "case6": "01|23|45|67 01|24|36|57 01|27|34|56 02|17|36|45 03|16|24|57 05|14|27|36",
    "case7": "01|23|45|67 01|24|36|57 01|27|35|46 02|17|35|46 05|13|27|46 04|16|27|35",
    "case8": "01|23|45|67 01|24|36|57 01|27|35|46 02|17|35|46 05|13|27|46 06|14|27|35",
    "case10": "01|23|45|67 01|24|36|57 02|13|46|57 05|12|36|47 07|15|23|46 04|16|25|37",
    "case12": "01|23|45|67 01|24|36|57 02|14|37|56 02|16|35|47 05|13|24|67 07|14|26|35",
    "case13": "01|23|45|67 01|24|36|57 02|14|37|56 02|17|36|45 05|13|27|46 06|14|23|57",
    "case14": "01|23|45|67 01|24|36|57 02|14|37|56 07|12|35|46 05|13|24|67 04|16|27|35",
    "case15": "01|23|45|67 01|24|36|57 02|16|34|57 02|15|37|46 05|13|24|67 07|14|26|35",
    "case17": "01|23|45|67 01|24|36|57 02|16|34|57 07|12|35|46 03|14|27|56 03|15|26|47",
    "D1": "01|23|45|67 02|13|46|57 04|12|37|56 03|15|26|47 05|14|27|36 06|17|24|35",
    "D2": "01|23|45|67 02|13|46|57 04|12|37|56 03|15|26|47 06|14|27|35 05|17|24|36",
    "O1": "01|23|45|67 02|13|46|57 04|12|37|56 05|12|36|47 03|17|24|56 03|15|26|47",
    "O2": "01|23|45|67 02|13|46|57 04|12|37|56 06|12|35|47 03|15|26|47 06|17|24|35",
    "O3": "01|23|45|67 02|13|46|57 04|12|37|56 04|15|26|37 06|14|27|35 05|17|24|36",
    "O4": "01|23|45|67 02|14|36|57 02|15|37|46 06|12|35|47 04|13|26|57 05|17|24|36",
}


def w_even_subspaces():
    """All subspaces of the six-dimensional space of even functions modulo
    constants, as 128-bit membership masks (bit x set iff x in the subspace)."""
    WE = [x for x in range(128) if popcount(x) % 2 == 0]
    basis = gf2_basis([x for x in WE if x])
    check(len(basis) == 6, "dim W_even = 6")
    subs = []
    for kdim in range(7):
        for piv in combinations(range(6), kdim):
            free_slots = [(r, j) for r in range(kdim) for j in range(6) if j > piv[r] and j not in piv]
            for bits in range(1 << len(free_slots)):
                rows = []
                for r in range(kdim):
                    coeff = 1 << piv[r]
                    for idx, (rr, j) in enumerate(free_slots):
                        if rr == r and (bits >> idx) & 1:
                            coeff |= 1 << j
                    v = 0
                    for j in range(6):
                        if (coeff >> j) & 1:
                            v ^= basis[j]
                    rows.append(v)
                mask = 0
                for x in gf2_span(rows):
                    mask |= 1 << x
                subs.append(mask)
    check(len(subs) == 2825 and len(set(subs)) == 2825, "2825 subspaces of W_even")
    return subs


def endomorphism_algebra(T):
    """End(W_even; M_i) as a list of maps, each map = tuple of images of basis."""
    WE = [x for x in range(128) if popcount(x) % 2 == 0]
    basis = gf2_basis([x for x in WE if x])
    coord = {}
    for c in range(64):
        v = 0
        for i in range(6):
            if (c >> i) & 1:
                v ^= basis[i]
        coord[v] = c
    eqs = []
    for m in T:
        Mc = [coord[x] for x in gf2_span(alg_basis_of_partition(PM[m]))]
        ann = gf2_basis([a for a in range(64) if all(parity(a & c) == 0 for c in Mc)])
        mb = gf2_basis(Mc)
        for mm in mb:
            for a in ann:
                e = 0
                for i in range(6):
                    if (mm >> i) & 1:
                        for j in range(6):
                            if (a >> j) & 1:
                                e ^= 1 << (6 * i + j)
                eqs.append(e)
    sols = gf2_kernel(eqs, 36)

    def to_map(u):
        imgs = []
        for i in range(6):
            v = 0
            for j in range(6):
                if (u >> (6 * i + j)) & 1:
                    v ^= basis[j]
            imgs.append(v)
        return tuple(imgs)

    def apply_map(Tm, x):
        c = coord[x]
        v = 0
        for i in range(6):
            if (c >> i) & 1:
                v ^= Tm[i]
        return v
    return [to_map(u) for u in sols], basis, apply_map


def case6_checks():
    out = []
    pairs = {name: " ".join(pair_string(PM[i]) for i in NAMED_SIX[name]) for name in NAMED_SIX}
    for name, s in PAIR_TABLE.items():
        check(pairs[name] == s, "pair partitions of " + name)
    # every matching algebra lies in W_even; the six of Case 6 span it
    for name, T in NAMED_SIX.items():
        for m in T:
            check(all(popcount(x) % 2 == 0 for x in alg_basis_of_partition(PM[m])), "M_i in W_even")
    check(gf2_rank([x for m in NAMED_SIX["case6"] for x in alg_basis_of_partition(PM[m])]) == 6, "case6 spans W_even")
    # endomorphism dimensions of the fifteen residual families
    edims = {}
    for name in ["case%d" % c for c in (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17)]:
        maps, _, _ = endomorphism_algebra(NAMED_SIX[name])
        edims[name] = len(maps)
    check(edims == {"case0": 2, "case1": 2, "case2": 2, "case3": 2, "case4": 2, "case5": 3, "case6": 3, "case7": 3, "case8": 3,
                    "case10": 1, "case12": 2, "case13": 1, "case14": 2, "case15": 1, "case17": 1}, "End dimensions")
    # structure for Case 6
    maps, basis, apply_map = endomorphism_algebra(NAMED_SIX["case6"])
    elems = []
    for c in range(8):
        Tm = (0,) * 6
        for i in range(3):
            if (c >> i) & 1:
                Tm = tuple(a ^ b for a, b in zip(Tm, maps[i]))
        elems.append(Tm)
    ident = tuple(basis)
    check(ident in elems, "identity in End")

    def compose(S, Tm):
        return tuple(apply_map(S, apply_map(Tm, b)) for b in basis)
    zero = (0,) * 6
    rad = [Tm for Tm in elems if compose(Tm, Tm) == zero]
    check(len(rad) == 4, "radical has four elements")
    check(all(compose(S, Tm) == zero for S in rad for Tm in rad), "R^2 = 0")
    check(all(tuple(a ^ b for a, b in zip(S, Tm)) in rad for S in rad for Tm in rad), "radical is a subspace")
    check(sorted(elems) == sorted(rad + [tuple(a ^ b for a, b in zip(ident, r)) for r in rad]), "End = F2 I + R")
    WE = [x for x in range(128) if popcount(x) % 2 == 0]
    T3 = gf2_span([3, 48, 72])
    kers = []
    imgs = set()
    for r in rad:
        if r == zero:
            continue
        img = gf2_span(list(r))
        check(len(img) == 4, "rank two")
        ker = {x for x in WE if apply_map(r, x) == 0}
        check(len(ker) == 16, "four-dimensional kernel")
        kers.append(ker)
        check(img <= T3, "images inside T3")
        imgs |= img
    V3 = kers[0] & kers[1] & kers[2]
    check(V3 == T3 and gf2_span(list(imgs)) == T3, "common kernel = span of images = T3")
    t3_part = [0, 0, 1, 2, 3, 3, 2, 1]                         # 01|27|36|45
    check(gf2_span(alg_basis_of_partition(t3_part)) == T3 and pair_string(t3_part) == "01|27|36|45", "T3 is a matching algebra")
    t3_index = PM.index(tuple(t3_part))
    check(t3_index == 14 and t3_index not in NAMED_SIX["case6"], "T3 is matching 14, not one of the six matchings of case6")
    # King slopes
    subs = w_even_subspaces()
    proper = [S for S in subs if 1 < S.bit_count() < 64]
    check(len(proper) == 2823, "2823 proper nonzero subspaces")
    t3mask = 0
    for x in T3:
        t3mask |= 1 << x
    slopes = {}
    maximisers = {}
    argmax6 = None
    for name, T in NAMED_SIX.items():
        Mm = []
        for m in T:
            mk = 0
            for x in gf2_span(alg_basis_of_partition(PM[m])):
                mk |= 1 << x
            Mm.append(mk)
        best = None
        arg = []
        for S in proper:
            num = sum((S & mk).bit_count().bit_length() - 1 for mk in Mm)
            sl = Fraction(num, S.bit_count().bit_length() - 1)
            if best is None or sl > best:
                best = sl
                arg = [S]
            elif sl == best:
                arg.append(S)
        slopes[name] = best
        maximisers[name] = arg
        if name == "case6":
            argmax6 = arg
            inter = [(t3mask & mk).bit_count().bit_length() - 1 for mk in Mm]
            check(inter == [2, 2, 2, 2, 1, 2], "dim(T3 cap M_i)")
    check(argmax6 == [t3mask], "T3 is the unique maximiser for case6")

    def as_mask(vecs):
        mk = 0
        for x in gf2_span(vecs):
            mk |= 1 << x
        return mk
    check(maximisers["case5"] == [as_mask([15, 80])], "case5: unique maximiser <15,80>")
    check(gf2_span([15, 80]) == gf2_span(alg_basis_of_partition((0, 0, 0, 0, 1, 2, 1, 2))),
          "<15,80> is the algebra of 0123|46|57")
    m12 = gf2_span(alg_basis_of_partition(PM[12]))
    check(pair_string(PM[12]) == "01|27|35|46" and gf2_span([3, 40, 80]) == m12, "matching 12")
    for name in ("case7", "case8"):
        check(maximisers[name] == [as_mask([3, 40, 80])] and 12 in NAMED_SIX[name],
              name + ": unique maximiser is the algebra of its own matching 01|27|35|46")
    Lin = [fmask([s for s in STATES if not (s >> i) & 1]) for i in range(3)]
    check(sorted(Lin) == [15, 51, 85] and maximisers["D1"] == [as_mask(Lin)], "D1: maximiser = linear functions")
    expect = {"case0": 3, "case1": 3, "case2": 3, "case3": 3, "case4": 3, "case10": 3, "case13": 3,
              "case15": Fraction(14, 5), "case17": Fraction(14, 5), "case5": Fraction(7, 2),
              "case6": Fraction(11, 3), "case7": Fraction(11, 3), "case8": Fraction(11, 3), "case12": 3, "case14": 3,
              "O1": Fraction(10, 3), "O2": 3, "O3": 3, "O4": Fraction(14, 5),
              "D1": Fraction(10, 3), "D2": 3}
    check(slopes == {k: Fraction(v) for k, v in expect.items()}, "slope table")
    solved = ["case0", "case1", "case2", "case3", "case4", "case10", "case13", "case15", "case17", "O1", "O2", "O3", "O4", "D1", "D2"]
    check(max(slopes[n] for n in solved) == Fraction(10, 3), "two-copy orbits have slope <= 10/3")
    check(min(slopes[n] for n in ("case5", "case6", "case7", "case8")) == Fraction(7, 2), "End-3 orbits have slope >= 7/2")
    # the single GF(16) map J0
    T6 = NAMED_SIX["case6"]
    J0flat = [J0[r][c] for r in range(3) for c in range(7)]
    check(rank16([list(r) for r in J0], 7) == 3, "J0 has rank 3")
    check(all(any(_mat16_apply_cols(J0flat, x, 3)) for x in range(1, 128)), "J0 is injective on binary rows")
    Hs = []
    for n, m in zip(J0_NORMALS, T6):
        for q in alg_basis_of_partition(PM[m]):
            check(_mv16([n], _mat16_apply_cols(J0flat, q, 3)) == [0], "n_i J0 M_i = 0")
        ea, eb = anchor_basis(PM[m])
        check(rank16([_mat16_apply_cols(J0flat, ea, 3), _mat16_apply_cols(J0flat, eb, 3)], 3) == 2, "rank J0(E_i) = 2")
        Hs.append({x for x in range(128) if _mv16([n], _mat16_apply_cols(J0flat, x, 3)) == [0]})
    for pos, m in enumerate(T6):
        Mset = gf2_span(alg_basis_of_partition(PM[m]))
        if m != 4:
            check(Hs[pos] == Mset, "H_i = M_i for the five matchings other than 4")
    M4 = gf2_span(alg_basis_of_partition(PM[4]))
    coset = {45 ^ x for x in M4}
    H4 = Hs[T6.index(4)]
    check(H4 == M4 | coset and len(H4) == 16, "H_4 = M_4 + <45>")
    lab = partition_of_functions(sorted(H4))
    check(max(lab) + 1 == 8, "H_4 separates all eight states, so it is not a partition algebra")
    check([len({0, 2, 3, 5} & set(c)) for c in cells_of(PM[4])] == [1, 1, 1, 1] and fmask([0, 2, 3, 5]) == 45,
          "45 is a transversal of 01|24|36|57")
    E4 = anchor_basis(PM[4])
    jumps = []
    for x in range(128):
        Bx = gf2_basis(E4 + [x])
        FB = alg_basis_of_partition(partition_of_functions(Bx))
        r1 = rank16([_mat16_apply_cols(J0flat, y, 3) for y in Bx], 3)
        r2 = rank16([_mat16_apply_cols(J0flat, y, 3) for y in FB], 3)
        if r2 > r1:
            jumps.append(x)
    check(sorted(jumps) == sorted(coset), "closure jumps exactly on the coset 45 + M_4")
    out.append("case6 = " + pairs["case6"] + "; End(W_even; M_i) = F2 I + R with R^2 = 0, dim R = 2, common kernel = "
               "span of images = T3 = <3,48,72> = algebra of 01|27|36|45 (matching %d, not in case6)" % t3_index)
    out.append("End dimensions " + str(edims))
    out.append("King slopes over 2823 subspaces: " + ", ".join("%s:%s" % (k, slopes[k]) for k in NAMED_SIX)
               + "; T3 is the unique maximiser for case6 with intersections [2,2,2,2,1,2]; for cases 7 and 8 "
               "the unique maximiser is the algebra of their own matching 01|27|35|46, for case5 the algebra "
               "of 0123|46|57, for D1 the span of the three linear bits")
    out.append("J0: rank 3, injective on binary rows, rank 2 on every anchor, H_i = M_i for five matchings, "
               "H_4 = M_4 + <45>; E_4 + <x> jumps under closure exactly for the 8 vectors x in 45 + M_4")
    return out


def telescoping_example():
    """N = 2: a free closure at the sum mask u1+u2 raises the rank on a four-set
    where two of the earlier matchings have profile (1,1,2)."""
    out = []
    T6 = NAMED_SIX["case6"]
    S = (0, 2, 3, 7)

    def ten(w, u):
        return sum(w << (7 * i) for i in range(2) if (u >> i) & 1)

    def pay(m, u):
        return [ten(e, u) for e in anchor_basis(PM[m])]

    def close_all(P):
        events = []
        changed = True
        while changed:
            changed = False
            for m in T6:
                for u in (1, 2, 3):
                    r = gf2_rank(P)
                    if gf2_rank(P + pay(m, u)) == r:
                        newP = P + [ten(h, u) for h in alg_basis_of_partition(PM[m])]
                        if gf2_rank(newP) > r:
                            P = newP
                            events.append((m, u))
                            changed = True
        return P, events

    def dimS(P):
        return gf2_rank([sum(restrict((x >> (7 * i)) & 127, S) << (3 * i) for i in range(2)) for x in P])
    P1, ev1 = close_all(pay(8, 1))
    P2, ev2 = close_all(P1 + pay(49, 2))
    P3 = P2 + pay(4, 3)
    before = dimS(P3)
    P4, ev3 = close_all(P3)
    after = dimS(P4)
    check([profile(PM[m], S) for m in (4, 8, 49)] == [(1, 1, 1, 1), (1, 1, 2), (1, 1, 2)], "profiles on S")
    check(ev1 == [(8, 1)] and ev2 == [(49, 2)] and ev3 == [(4, 3)], "closure events")
    check((before, after) == (5, 6), "rank on S jumps from 5 to 6 = 3N")
    check([pair_string(PM[m]) for m in (8, 49, 4)] == ["01|27|34|56", "03|16|24|57", "01|24|36|57"], "pair strings")
    out.append("telescoping obstruction (N=2, S={0,2,3,7}): after closing %s at u1 and %s at u2 "
               "(both (1,1,2) on S), the free closure of %s at u1+u2 raises dim P|_S from %d to %d"
               % (pair_string(PM[8]), pair_string(PM[49]), pair_string(PM[4]), before, after))
    return out


# ---------------------------------------------------------------------------
# 13.  Driver.
# ---------------------------------------------------------------------------
def basic_job():
    out = []
    for f in (field_checks, closed_subspaces_check, eleven_quarters_checks, fano_checks,
              shape_and_triple_checks, anchor_fiber_checks, case6_checks, telescoping_example):
        out += f()
    return out


JOBS = (
    ("closures, Fano barrier, six-generator lemmas, anatomy", basic_job),
    ("five arbitrary generators", five_generator_job),
    ("six perfect matchings", six_matching_job),
    ("affine-plane block over GF(256)", affine_block_job),
    ("compression recursion", recursion_job),
)


def run_job(index):
    t = time.perf_counter_ns()
    lines = JOBS[index][1]()
    return lines, (time.perf_counter_ns() - t) // 1000000


def main():
    t0 = time.perf_counter_ns()
    header = ast_self_check()
    for line in header:
        print("[PASS] " + line)
    results = {}
    if "--serial" not in sys.argv:
        try:
            import multiprocessing
            from concurrent.futures import ProcessPoolExecutor
            ctx = multiprocessing.get_context("spawn")
            workers = max(1, min(len(JOBS), os.cpu_count() or 1))
            with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as ex:
                futs = [ex.submit(run_job, i) for i in range(len(JOBS))]
                for i, fu in enumerate(futs):
                    results[i] = fu.result()
        except AssertionError:
            raise
        except Exception as exc:          # no process pool in this environment
            print("[note] parallel execution unavailable (%s); running serially" % type(exc).__name__)
            results = {}
    for i in range(len(JOBS)):
        if i not in results:
            results[i] = run_job(i)
    count = len(header)
    for i, (name, _) in enumerate(JOBS):
        lines, ms = results[i]
        print("== %s (%d ms)" % (name, ms))
        for line in lines:
            print("[PASS] " + line)
            count += 1
    total = (time.perf_counter_ns() - t0) // 1000000
    print("ALL %d CHECK GROUPS PASSED in %d ms (exact integer, rational and finite-field arithmetic only)"
          % (count, total))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as err:
        print("[FAIL] " + str(err))
        sys.exit(1)
