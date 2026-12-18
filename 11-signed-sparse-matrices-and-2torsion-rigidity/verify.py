#!/usr/bin/env python3
"""
verify.py -- exact, zero-floating-point verification of the finite statements, worked
examples and elementary inequalities in the paper

  "Signed Sparse Matrix Rank Asymmetry, Pure 2-Torsion Rigidity, Amenable Collapse,
   and Local-Ring 2-Group Covers".

Run with:   python3 -B -W error verify.py

Only the Python standard library is used (ast, sys, fractions, itertools).  Every
computation is carried out over Z, over Q with fractions.Fraction, over prime fields
F_p, or over group algebras F_2[G]; pseudo-randomness comes from an integer splitmix64
generator with fixed seeds, so every run is deterministic.  Before anything else the
script parses its own source and refuses to run if it contains a floating-point or
complex literal, any use of the names float/complex, the true-division operator '/',
a negative power, or an import outside the allowed list.
"""
import ast
import sys
from fractions import Fraction
from itertools import combinations, permutations, product

ALLOWED_IMPORTS = ("ast", "sys", "fractions", "itertools")


# ---------------------------------------------------------------------------
# 0. Self-audit of the source (zero-float policy)
# ---------------------------------------------------------------------------
def self_audit():
    with open(__file__, "r", encoding="utf-8") as handle:
        tree = ast.parse(handle.read())
    problems = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            problems.append("non-integer numeric literal at line %d" % line)
        elif isinstance(node, ast.Name) and node.id in ("float", "complex"):
            problems.append("forbidden name %s at line %d" % (node.id, line))
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            problems.append("true division at line %d" % line)
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            problems.append("true division at line %d" % line)
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            right = node.right
            if isinstance(right, ast.UnaryOp) and isinstance(right.op, ast.USub):
                problems.append("negative power at line %d" % line)
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                    problems.append("import %s at line %d" % (alias.name, line))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                problems.append("import from %s at line %d" % (node.module, line))
    return problems


RESULTS = []


def check(name, cond, detail=""):
    ok = bool(cond)
    RESULTS.append((name, ok))
    text = ("[PASS] " if ok else "[FAIL] ") + name
    if detail != "":
        text += "  -- " + str(detail)
    print(text)
    return ok


# ---------------------------------------------------------------------------
# 1. Integer pseudo-random generator (splitmix64)
# ---------------------------------------------------------------------------
MASK64 = (1 << 64) - 1


class Rng:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, n):
        limit = (1 << 64) - ((1 << 64) % n)
        while True:
            x = self.next64()
            if x < limit:
                return x % n

    def randint(self, lo, hi):
        return lo + self.below(hi - lo + 1)

    def choice(self, seq):
        return seq[self.below(len(seq))]

    def coin(self, num, den):
        return self.below(den) < num

    def sample(self, seq, k):
        pool = list(seq)
        out = []
        for _ in range(k):
            out.append(pool.pop(self.below(len(pool))))
        return out

    def perm(self, n):
        return self.sample(range(n), n)


# ---------------------------------------------------------------------------
# 2. Exact linear algebra
# ---------------------------------------------------------------------------
INF = 1 << 60


def gcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def binom(n, k):
    if k < 0 or k > n:
        return 0
    out = 1
    for i in range(k):
        out = out * (n - i) // (i + 1)
    return out


def isqrt(n):
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def zeros(m, n):
    return [[0] * n for _ in range(m)]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mat_add(A, B, s=1):
    return [[a + s * b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_neg(A):
    return [[-a for a in r] for r in A]


def mat_mul(A, B):
    cols = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in cols] for row in A]


def transpose(A):
    return [list(r) for r in zip(*A)]


def block(A, B, C, D):
    return [ra + rb for ra, rb in zip(A, B)] + [rc + rd for rc, rd in zip(C, D)]


def doubled(A0, A1):
    """The doubled (signed double cover) matrix L_B = [[A0, A1], [A1, A0]]."""
    return [r0 + r1 for r0, r1 in zip(A0, A1)] + [r1 + r0 for r0, r1 in zip(A0, A1)]


def kron(X, Y):
    return [[x * y for x in rx for y in ry] for rx in X for ry in Y]


def rank_mod(M, p):
    if not M or not M[0]:
        return 0
    rows = [[x % p for x in r] for r in M]
    nrows, ncols = len(rows), len(rows[0])
    rank = 0
    for c in range(ncols):
        if rank == nrows:
            break
        piv = -1
        for i in range(rank, nrows):
            if rows[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        inv = pow(prow[c], p - 2, p)
        if inv != 1:
            prow = [(x * inv) % p for x in prow]
            rows[rank] = prow
        for i in range(rank + 1, nrows):
            f = rows[i][c]
            if f:
                rows[i] = [(a - f * b) % p for a, b in zip(rows[i], prow)]
        rank += 1
    return rank


def rank_Q(M):
    if not M or not M[0]:
        return 0
    rows = [[Fraction(x) for x in r] for r in M]
    nrows, ncols = len(rows), len(rows[0])
    rank = 0
    for c in range(ncols):
        if rank == nrows:
            break
        piv = -1
        for i in range(rank, nrows):
            if rows[i][c] != 0:
                piv = i
                break
        if piv < 0:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        prow = rows[rank]
        inv = Fraction(prow[c].denominator, prow[c].numerator)
        prow = [x * inv for x in prow]
        rows[rank] = prow
        for i in range(rank + 1, nrows):
            f = rows[i][c]
            if f != 0:
                rows[i] = [a - f * b for a, b in zip(rows[i], prow)]
        rank += 1
    return rank


def rank_field(M, p):
    return rank_Q(M) if p == 0 else rank_mod(M, p)


def det_Z(M):
    n = len(M)
    if n == 0:
        return 1
    A = [list(r) for r in M]
    sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = -1
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw < 0:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def smith_invariants(M):
    """Invariant factors via determinantal divisors (small matrices only)."""
    m, n = len(M), len(M[0])
    out, dprev = [], 1
    for k in range(1, min(m, n) + 1):
        g = 0
        for I in combinations(range(m), k):
            for J in combinations(range(n), k):
                g = gcd(g, det_Z([[M[a][b] for b in J] for a in I]))
        if g == 0:
            break
        out.append(g // dprev)
        dprev = g
    return out


def kernel_mod(M, p, ncols):
    A = [[x % p for x in r] for r in M]
    pivots = []
    r = 0
    for c in range(ncols):
        pr = -1
        for i in range(r, len(A)):
            if A[i][c]:
                pr = i
                break
        if pr < 0:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        pivots.append(c)
        r += 1
    pivset = set(pivots)
    basis = []
    for fcol in range(ncols):
        if fcol in pivset:
            continue
        v = [0] * ncols
        v[fcol] = 1
        for i, c in enumerate(pivots):
            v[c] = (-A[i][fcol]) % p
        basis.append(v)
    return basis


def inverse_mod(M, p):
    n = len(M)
    aug = [[x % p for x in r] + [int(i == j) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(r for r in range(c, n) if aug[r][c])
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = pow(aug[c][c], p - 2, p)
        aug[c] = [(x * inv) % p for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c]:
                f = aug[r][c]
                aug[r] = [(x - f * y) % p for x, y in zip(aug[r], aug[c])]
    return [r[n:] for r in aug]


def random_invertible(rng, n, p):
    while True:
        M = [[rng.below(p) for _ in range(n)] for _ in range(n)]
        if rank_mod(M, p) == n:
            return M


def pivot_columns_mod(rows, p):
    """Pivot columns of the row-echelon form (columns scanned left to right)."""
    A = [[x % p for x in r] for r in rows]
    if not A:
        return []
    ncols = len(A[0])
    piv, r = [], 0
    for c in range(ncols):
        pr = -1
        for i in range(r, len(A)):
            if A[i][c]:
                pr = i
                break
        if pr < 0:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(r + 1, len(A)):
            if A[i][c]:
                f = A[i][c]
                A[i] = [(x - f * y) % p for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    return piv


def all_vectors(basis, p, n):
    out = []
    for co in product(range(p), repeat=len(basis)):
        v = [0] * n
        for c, b in zip(co, basis):
            if c:
                v = [(x + c * y) % p for x, y in zip(v, b)]
        if any(v):
            out.append(v)
    return out


# ----- F_2 linear algebra on integer bitmasks (row i: bit j <-> entry (i, j)) -----
def to_bits(M):
    return [sum(1 << j for j, x in enumerate(r) if x % 2) for r in M]


def rank2(rows):
    basis = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            b = basis.get(h)
            if b is None:
                basis[h] = v
                break
            v ^= b
    return len(basis)


def kernel2(rows, ncols):
    piv = {}
    for v in rows:
        for c, b in piv.items():
            if (v >> c) & 1:
                v ^= b
        if v:
            c = v.bit_length() - 1
            for c2 in piv:
                if (piv[c2] >> c) & 1:
                    piv[c2] ^= v
            piv[c] = v
    out = []
    for f in range(ncols):
        if f in piv:
            continue
        x = 1 << f
        for c, b in piv.items():
            if (b >> f) & 1:
                x |= 1 << c
        out.append(x)
    return out


def transpose2(rows, ncols):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(ncols)]


def matvec2(rows, v):
    out = 0
    for i, r in enumerate(rows):
        if (r & v).bit_count() & 1:
            out |= 1 << i
    return out


def span2(basis):
    out = []
    for mask in range(1, 1 << len(basis)):
        v = 0
        for i, b in enumerate(basis):
            if (mask >> i) & 1:
                v ^= b
        out.append(v)
    return out


def delta2(a0, a1, ncols):
    a = [x ^ y for x, y in zip(a0, a1)]
    lb = [x | (y << ncols) for x, y in zip(a0, a1)] + [y | (x << ncols) for x, y in zip(a0, a1)]
    return rank2(lb) - 2 * rank2(a)


def delta(A0, A1, p):
    """Definition: Delta_K = rk_K(L_B) - 2 rk_K(A0 + A1); p = 0 means K = Q."""
    if p == 2:
        return delta2(to_bits(A0), to_bits(A1), len(A0[0]))
    return rank_field(doubled(A0, A1), p) - 2 * rank_field(mat_add(A0, A1), p)


def delta_fast(A0, A1, p):
    """Same quantity; for char != 2 via rk(A0 - A1) - rk(A0 + A1) (Lemma 2.2)."""
    if p == 2:
        return delta2(to_bits(A0), to_bits(A1), len(A0[0]))
    return rank_field(mat_add(A0, A1, -1), p) - rank_field(mat_add(A0, A1), p)


def tau(M, p):
    return rank_Q(M) - rank_mod(M, p)


# ---------------------------------------------------------------------------
# 3. Signed incidence graphs
# ---------------------------------------------------------------------------
def signed_edges(A0, A1):
    E = []
    for i, (r0, r1) in enumerate(zip(A0, A1)):
        for j, (x, y) in enumerate(zip(r0, r1)):
            if x and y:
                raise ValueError("supports overlap")
            if x:
                E.append((i, j, 0))
            elif y:
                E.append((i, j, 1))
    return E


def odd_sign_girth(m, n, E):
    adj = [[] for _ in range(m + n)]
    for i, j, s in E:
        adj[i].append((m + j, s))
        adj[m + j].append((i, s))
    best = INF
    for v in range(m):
        dist = {(v, 0): 0}
        queue = [(v, 0)]
        head = 0
        while head < len(queue):
            u, par = queue[head]
            head += 1
            d = dist[(u, par)]
            if d + 1 >= best:
                break
            for w, s in adj[u]:
                key = (w, par ^ s)
                if key not in dist:
                    dist[key] = d + 1
                    queue.append(key)
        t = dist.get((v, 1))
        if t is not None and t < best:
            best = t
    return best


def plain_girth(m, n, E):
    adj = [[] for _ in range(m + n)]
    for i, j, _ in E:
        adj[i].append(m + j)
        adj[m + j].append(i)
    best = INF
    for v in range(m + n):
        dist, parent = {v: 0}, {v: -1}
        queue, head = [v], 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for w in adj[u]:
                if w not in dist:
                    dist[w] = dist[u] + 1
                    parent[w] = u
                    queue.append(w)
                elif parent[u] != w:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


def balancing_gauge(m, n, E):
    adj = [[] for _ in range(m + n)]
    for i, j, s in E:
        adj[i].append((m + j, s))
        adj[m + j].append((i, s))
    color = [-1] * (m + n)
    for v0 in range(m + n):
        if color[v0] >= 0:
            continue
        color[v0] = 0
        queue, head = [v0], 0
        while head < len(queue):
            u = queue[head]
            head += 1
            for w, s in adj[u]:
                want = color[u] ^ s
                if color[w] < 0:
                    color[w] = want
                    queue.append(w)
                elif color[w] != want:
                    return None
    return color


def apply_gauge(A0, A1, sigma, tau_):
    """Sheet swap at rows with sigma=1 and columns with tau=1 (swap form, any supports)."""
    m, n = len(A0), len(A0[0])
    B0, B1 = zeros(m, n), zeros(m, n)
    for i in range(m):
        for j in range(n):
            if sigma[i] ^ tau_[j]:
                B0[i][j], B1[i][j] = A1[i][j], A0[i][j]
            else:
                B0[i][j], B1[i][j] = A0[i][j], A1[i][j]
    return B0, B1


def min_vertex_cover(m, n, edges):
    for k in range(m + n + 1):
        for C in combinations(range(m + n), k):
            cs = set(C)
            if all(i in cs or (m + j) in cs for i, j in edges):
                return k
    return m + n


def min_odd_cycle_transversal(m, n, E):
    for k in range(m + n + 1):
        for X in combinations(range(m + n), k):
            xs = set(X)
            rest = [(i, j, s) for i, j, s in E if i not in xs and (m + j) not in xs]
            if balancing_gauge(m, n, rest) is not None:
                return k
    return m + n


def heawood_pair():
    """Fano incidence A+ = I + P + P^3 on Z_7, signed so that A1 = E00 + E11 + E22."""
    A0, A1 = zeros(7, 7), zeros(7, 7)
    for i in range(7):
        for d in (0, 1, 3):
            j = (i + d) % 7
            if d == 0 and i in (0, 1, 2):
                A1[i][j] = 1
            else:
                A0[i][j] = 1
    return A0, A1


def cyclic_lift(A0, A1, M, shift=1):
    N0 = len(A0)
    N = N0 * M
    B0, B1 = zeros(N, N), zeros(N, N)
    for i in range(N0):
        for j in range(N0):
            for e in range(M):
                if A0[i][j]:
                    B0[i * M + e][j * M + e] = A0[i][j]
                if A1[i][j]:
                    B1[i * M + e][j * M + (e + shift) % M] = A1[i][j]
    return B0, B1


def trace_moments(A, kmax):
    G = mat_mul(transpose(A), A)
    P = G
    out = [sum(G[i][i] for i in range(len(G)))]
    for _ in range(2, kmax + 1):
        P = mat_mul(P, G)
        out.append(sum(P[i][i] for i in range(len(P))))
    return out


# ---------------------------------------------------------------------------
# Part 1. Definitions, gauge invariance, torsion identities, frustration chain
# ---------------------------------------------------------------------------
def part1(rng):
    print("== Part 1: the doubled-cover rank gap, gauges, torsion, frustration-rank chain ==")
    ok_def = ok_uni = ok_tor = ok_gauge = ok_rk = True
    for _ in range(40):
        m, n = rng.randint(2, 5), rng.randint(2, 5)
        A0 = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(m)]
        A1 = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(m)]
        Ap, Am = mat_add(A0, A1), mat_add(A0, A1, -1)
        L = doubled(A0, A1)
        for p in (0, 3, 5, 7):
            d = delta(A0, A1, p)
            ok_def &= d == rank_field(Am, p) - rank_field(Ap, p)
            ok_def &= d == 2 * (n - rank_field(Ap, p)) - (2 * n - rank_field(L, p))
            ok_rk &= abs(d) <= rank_field(A1, p)
        ok_rk &= delta(A0, A1, 2) <= rank_mod(A1, 2)
        P = block(identity(m), zeros(m, m), mat_neg(identity(m)), identity(m))
        Q = block(identity(n), zeros(n, n), identity(n), identity(n))
        ok_uni &= mat_mul(mat_mul(P, L), Q) == block(Ap, A1, zeros(m, n), Am)
        dQ = delta(A0, A1, 0)
        ok_tor &= delta(A0, A1, 2) == dQ + 2 * tau(Ap, 2) - tau(L, 2)
        for p in (3, 5):
            ok_tor &= delta(A0, A1, p) == dQ + tau(Ap, p) - tau(Am, p)
            ok_tor &= tau(L, p) == tau(Ap, p) + tau(Am, p)
        sig = [rng.randint(0, 1) for _ in range(m)]
        ta = [rng.randint(0, 1) for _ in range(n)]
        B0, B1 = apply_gauge(A0, A1, sig, ta)
        for p in (0, 2, 3, 5):
            ok_gauge &= delta(B0, B1, p) == delta(A0, A1, p)
    check("Delta_K = rk L_B - 2 rk A+ = rk A- - rk A+ = 2 dim ker A+ - dim ker L_B (char K != 2; 40 random pairs; K = Q, F3, F5, F7)", ok_def)
    check("unimodular identity [[I,0],[-I,I]] L_B [[I,0],[I,I]] = [[A+,A1],[0,A-]] over Z (40 random pairs)", ok_uni)
    check("torsion identities Delta_F2 = Delta_Q + 2 tau2(A+) - tau2(L_B), Delta_Fp = Delta_Q + taup(A+) - taup(A-), taup(L_B) = taup(A+) + taup(A-) (p = 3, 5)", ok_tor)
    check("gauge (sheet-swap) invariance of Delta over Q, F2, F3, F5 (40 random pairs)", ok_gauge)
    check("|Delta_K| <= rk_K(A1) for K = Q, F2, F3, F5, F7 (40 random pairs)", ok_rk)

    ok2 = True
    for _ in range(80):
        m, n = rng.randint(1, 5), rng.randint(1, 5)
        a0 = [rng.below(1 << n) for _ in range(m)]
        a1 = [rng.below(1 << n) & ~a0[i] for i in range(m)]
        A = [x ^ y for x, y in zip(a0, a1)]
        d = delta2(a0, a1, n)
        V, W = kernel2(A, n), kernel2(transpose2(A, n), m)
        pairing = [sum(((w & matvec2(a1, v)).bit_count() & 1) << b for b, v in enumerate(V)) for w in W]
        lb = [x | (y << n) for x, y in zip(a0, a1)] + [y | (x << n) for x, y in zip(a0, a1)]
        KL = kernel2(lb, 2 * n)
        proj = [(z & ((1 << n) - 1)) ^ (z >> n) for z in KL]
        ok2 &= d == rank2(pairing) == len(V) - rank2(proj) == 2 * len(V) - len(KL)
        ok2 &= 0 <= d <= min(len(V), len(W))
        ok2 &= (d == len(V)) == (rank2(proj) == 0)
    check("char 2: Delta = rank of the pairing (w, v) -> w^T A1 v on ker A^T x ker A = dim ker A - dim pi(ker L_B); 0 <= Delta <= min(dim ker A, dim coker A); Delta = k iff rigid (80 random)", ok2)

    ok_fr = True
    for p in (2, 3, 5):
        for _ in range(8):
            m, n = 3, 4
            A0, A1 = zeros(m, n), zeros(m, n)
            for i in range(m):
                for j in range(n):
                    if rng.coin(3, 5):
                        val = rng.randint(1, p - 1)
                        if rng.coin(1, 2):
                            A1[i][j] = val
                        else:
                            A0[i][j] = val
            E = signed_edges(A0, A1)
            d = delta(A0, A1, p)
            min_rk = min_vc = min_edge = INF
            for g in range(1 << (m + n)):
                sig = [(g >> i) & 1 for i in range(m)]
                ta = [(g >> (m + j)) & 1 for j in range(n)]
                B0, B1 = apply_gauge(A0, A1, sig, ta)
                ok_fr &= delta(B0, B1, p) == d
                odd = [(i, j) for i, j, s in E if s ^ sig[i] ^ ta[j]]
                min_rk = min(min_rk, rank_mod(B1, p))
                min_vc = min(min_vc, min_vertex_cover(m, n, odd))
                min_edge = min(min_edge, len(odd))
            moct = min_odd_cycle_transversal(m, n, E)
            ok_fr &= (p > 2 or d >= 0) and abs(d) <= min_rk <= min_vc <= min(moct, min_edge)
    check("frustration-rank chain |Delta| <= min_gauge rk(A1) <= mu_vc <= min(mu_oct, mu_edge), all 128 gauges (24 random 3x4 pairs over F2, F3, F5)", ok_fr)

    ok_bs = ok_gh = True
    for p in (2, 3, 5):
        for _ in range(12):
            m, n = rng.randint(2, 5), rng.randint(2, 5)
            A0 = [[rng.below(p) for _ in range(n)] for _ in range(m)]
            A1 = [[rng.below(p) for _ in range(n)] for _ in range(m)]
            Pd, Pc = random_invertible(rng, n, p), random_invertible(rng, m, p)
            Pci = inverse_mod(Pc, p)
            B0 = [[x % p for x in r] for r in mat_mul(mat_mul(Pci, A0), Pd)]
            B1 = [[x % p for x in r] for r in mat_mul(mat_mul(Pci, A1), Pd)]
            kd, kc = rng.randint(0, n), rng.randint(0, m)
            S0, S1 = zeros(m, n), zeros(m, n)
            for i in range(m):
                for j in range(n):
                    same = (i < kc) == (j < kd)
                    S0[i][j] = B0[i][j] if same else B1[i][j]
                    S1[i][j] = B1[i][j] if same else B0[i][j]
            ok_bs &= delta(S0, S1, p) == delta(A0, A1, p) and mat_add(S0, S1) == mat_add(B0, B1)
            G, H = random_invertible(rng, m, p), random_invertible(rng, n, p)
            ok_gh &= delta(mat_mul(mat_mul(G, A0), H), mat_mul(mat_mul(G, A1), H), p) == delta(A0, A1, p)
    check("block-swap lemma: swapping the two sheets on complementary subspaces Y (domain) and Y' (codomain) preserves A+ and Delta (36 random pairs and random decompositions, F2, F3, F5)", ok_bs)
    check("Delta(G A0 H, G A1 H) = Delta(A0, A1) for invertible G, H (36 random pairs, F2, F3, F5)", ok_gh)


# ---------------------------------------------------------------------------
# Part 2. Characteristic zero (Theorem A)
# ---------------------------------------------------------------------------
def part2(rng):
    print("== Part 2: characteristic zero collapse ==")
    ok_cb = True
    count = 0
    for _ in range(30):
        r = rng.randint(1, 3)
        X = [[rng.randint(-3, 3) for _ in range(r)] for _ in range(4)]
        Y = [[rng.randint(-3, 3) for _ in range(5)] for _ in range(r)]
        M = mat_mul(X, Y)
        rk = rank_Q(M)
        if rk == 0:
            continue
        count += 1
        G = mat_mul(transpose(M), M)
        er = sum(det_Z([[G[a][b] for b in S] for a in S]) for S in combinations(range(5), rk))
        er1 = sum(det_Z([[G[a][b] for b in S] for a in S]) for S in combinations(range(5), rk + 1))
        cb = sum(det_Z([[M[a][b] for b in J] for a in I]) ** 2
                 for I in combinations(range(4), rk) for J in combinations(range(5), rk))
        ok_cb &= er == cb and cb >= 1 and er1 == 0
    check("integrality: e_r(M^T M) = sum of squared r x r minors >= 1 and e_(r+1)(M^T M) = 0 (%d random integer matrices)" % count, ok_cb)

    ok_cyc = True
    for n in (5, 6, 7, 8):
        A0 = [[int(j == i or (j == i + 1 and i < n - 1)) for j in range(n)] for i in range(n)]
        A1 = [[int(i == n - 1 and j == 0) for j in range(n)] for i in range(n)]
        g = odd_sign_girth(n, n, signed_edges(A0, A1))
        tp = trace_moments(mat_add(A0, A1), n)
        tm = trace_moments(mat_add(A0, A1, -1), n)
        dQ = delta(A0, A1, 0)
        ok_cyc &= g == 2 * n and tp[:n - 1] == tm[:n - 1] and tp[n - 1] != tm[n - 1] and abs(dQ) == 1
    check("2n-cycle with one odd edge: g_sign = 2n, tr((A+^T A+)^k) = tr((A-^T A-)^k) for k < n, differ at k = n, |Delta_Q| = 1 (n = 5..8)", ok_cyc)

    H0, H1 = heawood_pair()
    jumps, ok_lift = [], True
    for M, gexp in ((3, 8), (5, 14)):
        B0, B1 = cyclic_lift(H0, H1, M)
        g = odd_sign_girth(7 * M, 7 * M, signed_edges(B0, B1))
        kmax = g // 2
        tp = trace_moments(mat_add(B0, B1), kmax)
        tm = trace_moments(mat_add(B0, B1, -1), kmax)
        ok_lift &= g == gexp and tp[:kmax - 1] == tm[:kmax - 1] and tp[kmax - 1] != tm[kmax - 1]
        jumps.append((M, 7 * M, g, tp[kmax - 1] - tm[kmax - 1]))
    check("cyclic Z_M-lifts of the signed Heawood pair: g_sign = 8, 14 (M = 3, 5); moments agree for 2k < g_sign and differ at 2k = g_sign", ok_lift,
          "(M, N, g_sign, jump) = %s" % jumps)

    ok_bern = all((1 - x) ** m * (1 + m * x) <= 1
                  for x in [Fraction(1, 2 ** i) for i in range(12)] + [Fraction(1, 9 ** s) for s in range(1, 4)]
                  for m in range(60))
    check("Bernoulli: (1 - x)^m <= 1/(1 + m x) on an exact grid of x in (0, 1], m < 60", ok_bern)

    ok_thr = True
    for D in range(1, 6):
        K = (D + 1) ** 2
        for t in range(1, 4):
            for m in (K ** (2 * t), K ** (2 * t) + 1, 3 * K ** (2 * t)):
                bound = Fraction(1, t) + Fraction(1, 1) * Fraction(K ** t, K ** t + m)
                ok_thr &= bound <= Fraction(2, t)
    check("threshold step: if (D+1)^(4t) <= m then 1/t + 1/(1 + m (D+1)^(-2t)) <= 2/t (D <= 5, t <= 3)", ok_thr)

    ok_int = all((g - 2) ** 2 >= 4 * g and 2 * ((g - 1) // 2) >= g - 2 for g in range(8, 10000))
    ok_int &= 2 ** 32 > 7
    ok_int &= all(Fraction(u, w) < 2 * (u // w) for w in range(1, 40) for u in range(w, 40 * w))
    check("facts behind the explicit constants: (g-2)^2 >= 4g and floor((g-1)/2) >= (g-2)/2 for 8 <= g < 10^4; 2^32 > 7; x < 2 floor(x) for rational x >= 1 on a grid", ok_int)

    # explicit bound |Delta_Q| <= 32 N ln(D+1) / ln g in exponential (integer) form on the examples above
    ok_exp = True
    for n in (5, 6, 7, 8):
        ok_exp &= (2 * n) ** 1 <= 3 ** (32 * n)
    check("explicit bound g_sign^|Delta_Q| <= (D+1)^(32 N) holds on the cycle examples (D = 2)", ok_exp)


# ---------------------------------------------------------------------------
# Part 3. Heawood pure 2-torsion rigidity
# ---------------------------------------------------------------------------
def kernel_vectors_mod(M, p, ncols):
    return all_vectors(kernel_mod(M, p, ncols), p, ncols)


def local_rank(E, m, n, vectors, side, p):
    good = []
    for v in vectors:
        supp = set(idx for idx, x in enumerate(v) if x % p)
        if side == "R":
            sub = [(i, j, s) for i, j, s in E if j in supp]
        else:
            sub = [(i, j, s) for i, j, s in E if i in supp]
        if balancing_gauge(m, n, sub) is not None:
            good.append(v)
    return (rank_mod(good, p) if good else 0), good


def part3():
    print("== Part 3: Heawood (Fano plane PG(2,2)) pure 2-torsion rigidity ==")
    H0, H1 = heawood_pair()
    Ap, Am = mat_add(H0, H1), mat_add(H0, H1, -1)
    L = doubled(H0, H1)
    dp, dm = det_Z(Ap), det_Z(Am)
    rqp, rqm, rqL = rank_Q(Ap), rank_Q(Am), rank_Q(L)
    r2A, r2L = rank_mod(Ap, 2), rank_mod(L, 2)
    t2A, t2L = rqp - r2A, rqL - r2L
    d2 = r2L - 2 * r2A
    k = 7 - r2A
    E = signed_edges(H0, H1)
    gs, gp = odd_sign_girth(7, 7, E), plain_girth(7, 7, E)
    sp, sm = smith_invariants(Ap), smith_invariants(Am)
    check("det A+ = 24, |det A-| = 8, rk_Q A+ = rk_Q A- = 7 (Delta_Q = 0)", abs(dp) == 24 and abs(dm) == 8 and rqp == rqm == 7,
          "det A+ = %d, det A- = %d" % (dp, dm))
    check("rk_F2(A) = 4, rk_F2(L_B) = 11, rk_Q(L_B) = 14: tau2(A) = 3, tau2(L_B) = 3, Delta_F2 = 2*3 - 3 + 0 = 3 = k (rigid)",
          r2A == 4 and r2L == 11 and rqL == 14 and t2A == 3 and t2L == 3 and d2 == 3 == k and d2 == 0 + 2 * t2A - t2L)
    check("Smith normal forms: A+ ~ diag(1,1,1,1,2,2,6), A- ~ diag(1,1,1,1,2,2,2)", sp == [1, 1, 1, 1, 2, 2, 6] and sm == [1, 1, 1, 1, 2, 2, 2],
          "%s / %s" % (sp, sm))
    check("plain girth 6 and odd-sign girth 6 for this signing", gp == 6 and gs == 6, "g = %d, g_sign = %d" % (gp, gs))
    a2 = to_bits(Ap)
    V = span2(kernel2(a2, 7))
    W = span2(kernel2(transpose2(a2, 7), 7))
    vecs_R = [[(v >> j) & 1 for j in range(7)] for v in V]
    vecs_L = [[(w >> j) & 1 for j in range(7)] for w in W]
    klR, _ = local_rank(E, 7, 7, vecs_R, "R", 2)
    klL, _ = local_rank(E, 7, 7, vecs_L, "L", 2)
    weights = sorted(set(bin(x).count("1") for x in V + W))
    check("rigid Heawood: K_loc^R = K_loc^L = 0 and every nonzero primal/dual kernel weight lies in [ceil(g_sign/2), floor(2m/3)] = [3, 4]",
          klR == 0 and klL == 0 and all(3 <= w <= 4 for w in weights), "weights = %s" % weights)
    odd = [delta(H0, H1, p) for p in (3, 5, 7)]
    tor = [(tau(Ap, p), tau(Am, p)) for p in (3, 5, 7)]
    check("odd characteristic: Delta_F3 = 1 (= tau3(A+) - tau3(A-) = 1 - 0) and Delta_F5 = Delta_F7 = 0",
          odd == [1, 0, 0] and tor == [(1, 0), (0, 0), (0, 0)], "Delta_Fp = %s" % odd)
    dist, dim_img = signing_distribution(a2, 7)
    tot = sum(dist)
    EH = sum(Fraction(c * 2 ** (3 - r), tot) for r, c in enumerate(dist))
    check("uniformly random signing of the Fano incidence matrix: M(S) is uniform on an 8-dimensional space of 3x3 matrices and P(Delta_F2 = 0, 1, 2, 3) = (1, 21, 154, 80)/256; in particular P(rigid) = 5/16 and E[2^(3 - Delta)] = 15/8",
          dim_img == 8 and dist == [1, 21, 154, 80] and Fraction(dist[3], tot) == Fraction(5, 16) and EH == Fraction(15, 8))
    return gs


def signing_distribution(rows, n):
    """Distribution of Delta_F2 = rk M(S) over all signings S of the binary matrix `rows` (n columns)."""
    V = kernel2(rows, n)
    W = kernel2(transpose2(rows, n), len(rows))
    k, kT = len(V), len(W)
    cols = []
    for i, r in enumerate(rows):
        for j in range(n):
            if (r >> j) & 1:
                m = 0
                for a, w in enumerate(W):
                    for b, v in enumerate(V):
                        if (w >> i) & 1 and (v >> j) & 1:
                            m |= 1 << (k * a + b)
                cols.append(m)
    basis = []
    for c in cols:
        x = c
        for b_ in basis:
            x = min(x, x ^ b_)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    dist = [0] * (min(k, kT) + 1)
    mask = (1 << k) - 1
    for sel in range(1 << len(basis)):
        m = 0
        for i, b_ in enumerate(basis):
            if (sel >> i) & 1:
                m ^= b_
        dist[rank2([(m >> (k * a)) & mask for a in range(kT)])] += 1
    return dist, len(basis)


# ---------------------------------------------------------------------------
# Part 4. Hyperfinite all-characteristic collapse (hexagonal tori)
# ---------------------------------------------------------------------------
def hex_torus(L, odd_y=False):
    N = L * L
    A0, A1 = zeros(N, N), zeros(N, N)
    for x in range(L):
        for y in range(L):
            r = x * L + y
            for cx, cy, s in ((x, y, 0), ((x + 1) % L, y, int(x == L - 1)), (x, (y + 1) % L, int(odd_y and y == L - 1))):
                c = cx * L + cy
                if s:
                    A1[r][c] = 1
                else:
                    A0[r][c] = 1
    return A0, A1


def part4(rng):
    print("== Part 4: hyperfinite (amenable) all-characteristic collapse ==")
    rows = []
    ok = True
    for L in (6, 9, 12):
        N = L * L
        A0, A1 = hex_torus(L)
        E = signed_edges(A0, A1)
        g = odd_sign_girth(N, N, E)
        b = 3
        kept = [(i, j, s) for i, j, s in E if (i // L // b, (i % L) // b) == (j // L // b, (j % L) // b)]
        cut = len(E) - len(kept)
        col = balancing_gauge(N, N, kept)
        if col is None:
            ok = False
            continue
        odd_after = sum(1 for i, j, s in E if s ^ col[i] ^ col[N + j])
        d2 = delta(A0, A1, 2)
        d3 = delta_fast(A0, A1, 3) if L <= 9 else None
        ok &= g == 2 * L and odd_after <= cut and abs(d2) <= odd_after and (d3 is None or abs(d3) <= odd_after)
        ok &= sum(s for _, _, s in E) == L and abs(d2) <= L and (d3 is None or abs(d3) <= L)
        rows.append((L, N, g, cut, odd_after, d2, d3))
    ok &= [r[5] for r in rows] == [4, 2, 8] and [r[6] for r in rows] == [3, 9, None]
    check("hexagonal tori with one odd meridian of L odd edges: g_sign = 2L; 3x3 tile cut leaves balanced pieces; |Delta_F2|, |Delta_F3| <= #odd edges after gauge <= #cut edges and <= L; Delta_F2 = 4, 2, 8 (L = 6, 9, 12), Delta_F3 = 3, 9 (L = 6, 9), so |Delta_F3| = L at L = 9",
          ok, "(L, N, g_sign, cut, odd after gauge, Delta_F2, Delta_F3) = %s" % rows)
    ok = True
    for N in range(1, 9):
        I_N = identity(N)
        ok &= delta(I_N, I_N, 2) == N and delta(I_N, I_N, 3) == -N and delta(I_N, I_N, 0) == -N
    check("disjoint supports are essential for the hyperfinite collapse: A0 = A1 = I_N (a perfect matching if overlaps are not counted as odd 2-cycles) has Delta_F2 = N and Delta_F3 = Delta_Q = -N (N = 1..8)", ok)
    L = 8
    N = L * L
    A0, A1 = hex_torus(L, odd_y=True)
    sig = [rng.randint(0, 1) for _ in range(N)]
    ta = [rng.randint(0, 1) for _ in range(N)]
    B0, B1 = apply_gauge(A0, A1, sig, ta)
    d = delta(B0, B1, 2)
    check("gauge-twisted (non-equivariant) 8x8 hexagonal torus with both seams odd: a uniformly random coordinate gauge leaves Delta_F2 unchanged, and |Delta_F2| <= 2L = 16", abs(d) <= 2 * L and d == delta(A0, A1, 2), "Delta_F2 = %d" % d)

    # Folner carving on Cayley graphs with edges {x, s x}
    def carving_data(G, mul, inv, S, F):
        Fset = set(F)
        Finv = [inv(f) for f in F]
        eps = max(Fraction(sum(1 for f in F if mul(s, f) not in Fset), len(F)) for s in S)
        probs = []
        for s in S:
            Aset = set(Finv)
            Bset = set(mul(fi, s) for fi in Finv)
            probs.append(Fraction(len(Aset ^ Bset), len(Aset | Bset)))
        return eps, probs

    rows = []
    ok = True
    Z = [(a, b) for a in range(12) for b in range(12)]
    zmul = lambda g, h: ((g[0] + h[0]) % 12, (g[1] + h[1]) % 12)
    zinv = lambda g: ((-g[0]) % 12, (-g[1]) % 12)
    SZ = [(1, 0), (0, 1)]
    FZ = [(a, b) for a in range(4) for b in range(4)]
    eps, probs = carving_data(Z, zmul, zinv, SZ, FZ)
    ok &= all(pr <= 2 * eps for pr in probs) and len(Z) * sum(probs) <= 2 * eps * len(SZ) * len(Z)
    rows.append(("Z12^2", len(Z), len(FZ), eps, len(Z) * sum(probs)))
    order = rng.perm(len(Z))
    rank_of = {Z[i]: order[i] for i in range(len(Z))}
    center = {}
    for x in Z:
        cands = [zmul(zinv(f), x) for f in FZ]
        center[x] = min(cands, key=lambda g: rank_of[g])
    ok &= all(zmul(zinv(center[x]), x) in set(FZ) for x in Z)
    q = 17
    Hq = [(a, b, c) for a in range(q) for b in range(q) for c in range(q)]
    hmul = lambda g, h: ((g[0] + h[0]) % q, (g[1] + h[1]) % q, (g[2] + h[2] + g[0] * h[1]) % q)
    hinv = lambda g: ((-g[0]) % q, (-g[1]) % q, (-g[2] + g[0] * g[1]) % q)
    SH = [(1, 0, 0), (0, 1, 0)]
    FH = [(a, b, c) for a in range(4) for b in range(4) for c in range(16)]
    ok &= all(hmul(g, hinv(g)) == (0, 0, 0) for g in FH)
    eps, probs = carving_data(Hq, hmul, hinv, SH, FH)
    ok &= all(pr <= 2 * eps for pr in probs)
    rows.append(("H3(Z17)", len(Hq), len(FH), eps, len(Hq) * sum(probs)))
    check("Folner carving: for edges {x, s x} and right translates F g, an edge is cut with probability |F^-1 x (+) F^-1 s x| / |union| <= 2 |sF minus F|/|F| <= 2 eps; pieces lie in translates of F (Z12^2 with a 4x4 box; Heisenberg group mod 17 with a 4x4x16 box)",
          ok, "(group, |G|, |F|, eps, expected cut) = %s" % [(a, b, c, str(e), str(x)) for a, b, c, e, x in rows])


# ---------------------------------------------------------------------------
# Part 5. Odd abelian reflection hosts, location-dependent systems (Theorem C)
# ---------------------------------------------------------------------------
def best_character(n, S):
    def nd(u):
        u %= n
        return min(u, n - u)
    tbest = min(range(1, n), key=lambda t: max(nd(t * s) for s in S))
    return tbest, max(nd(tbest * s) for s in S)


def part5(rng):
    print("== Part 5: location-dependent systems on odd abelian reflection hosts ==")
    ok_geom, info = True, []
    for n, L in ((45, 2), (63, 3), (75, 2), (81, 3), (99, 2), (121, 3)):
        S = [0, 1, rng.randint(2, n - 1)]
        t, dint = best_character(n, S)
        Mp = isqrt(n - 1)
        q = n // gcd(t, n)
        ok_geom &= dint * Mp < n and dint * q >= n

        def nd(u, n=n):
            u %= n
            return min(u, n - u)

        def half(y, n=n, t=t):
            return 0 if 2 * ((t * y) % n) < n else 1

        good = [x for x in range(n) if nd(2 * t * x) > 2 * L * dint]
        bad = n - len(good)
        ok_geom &= bad <= (4 * L + 1) * dint
        for x in good:
            for ell in range(1, L + 1):
                for word in product(range(3), repeat=ell):
                    y = x
                    for j in word:
                        y = (S[j] - y) % n
                    ok_geom &= half(y) == half(x) ^ (ell & 1)
        info.append((n, L, dint, bad))
    check("connected cyclic reflection hosts (d = 3): delta < 1/M with M^2 < n, delta >= 1/ord(chi), band <= (4L+1) delta n, and every walk of length <= L from a survivor keeps its half-circle iff even",
          ok_geom, "(n, L, n*delta, band) = %s" % info)

    ok_sys = True
    for n, L in ((45, 2), (63, 2)):
        S = [0, 1, rng.randint(2, n - 1)]
        t, dint = best_character(n, S)
        bad = sum(1 for x in range(n) if min((2 * t * x) % n, (-2 * t * x) % n) <= 2 * L * dint)
        for _ in range(3):
            m0, b = rng.randint(1, 2), rng.randint(1, 2)
            A0, A1 = zeros(m0 * n, b * n), zeros(m0 * n, b * n)
            for x in range(n):
                for i in range(m0):
                    for _ in range(3):
                        ell = rng.randint(0, L)
                        y = x
                        for _ in range(ell):
                            y = (S[rng.below(3)] - y) % n
                        rr, cc = x * m0 + i, y * b + rng.below(b)
                        tgt, other = (A1, A0) if ell & 1 else (A0, A1)
                        if other[rr][cc] == 0:
                            tgt[rr][cc] = rng.randint(1, 4)
            for p in (2, 3):
                d = delta_fast(A0, A1, p)
                ok_sys &= abs(d) <= min(m0, b) * bad
    check("random location-dependent load-(m0,b) systems with walks of length <= 2: |Delta_Fp| <= min(m0, b) * band (p = 2, 3)", ok_sys)

    G3 = list(product(range(3), repeat=3))
    c = (0, 1, 0)

    def chi(x):
        return sum(a * b for a, b in zip(c, x)) % 3

    band = [x for x in G3 if (2 * chi(x)) % 3 == 0]
    check("necessity of shift-difference generation for the band count: G = Z_3^3, S = {0, e1}: a character with chi(e1) = 0 has delta = 0 but band of size 9 = n/3",
          chi((1, 0, 0)) == 0 and len(band) == 9)

    # disconnected host: only the coset h0 + H (here H itself) is non-bipartite
    S = [(0, 0, 0), (1, 0, 0)]
    idx = {g: i for i, g in enumerate(G3)}

    def refl(s, x):
        return tuple((a - b) % 3 for a, b in zip(s, x))

    E_host = [(idx[x], idx[refl(s, x)], 1) for x in G3 for s in S]
    comp, ncomp = [-1] * 27, 0
    for v in range(27):
        if comp[v] >= 0:
            continue
        stack = [v]
        comp[v] = ncomp
        while stack:
            u = stack.pop()
            for a_, b_, _ in E_host:
                for x_, y_ in ((a_, b_), (b_, a_)):
                    if x_ == u and comp[y_] < 0:
                        comp[y_] = ncomp
                        stack.append(y_)
        ncomp += 1
    nonbip = []
    for cidx in range(ncomp):
        verts = [v for v in range(27) if comp[v] == cidx]
        color = {verts[0]: 0}
        stack, okb = [verts[0]], True
        while stack:
            u = stack.pop()
            for a_, b_, _ in E_host:
                for x_, y_ in ((a_, b_), (b_, a_)):
                    if x_ == u:
                        if y_ not in color:
                            color[y_] = color[u] ^ 1
                            stack.append(y_)
                        elif color[y_] == color[u]:
                            okb = False
        if not okb:
            nonbip.append(sorted(G3[v] for v in verts))
    ok_dis = nonbip == [[(0, 0, 0), (1, 0, 0), (2, 0, 0)]]
    for _ in range(4):
        m0, b = rng.randint(1, 2), rng.randint(1, 2)
        A0, A1 = zeros(m0 * 27, b * 27), zeros(m0 * 27, b * 27)
        for x in G3:
            for i in range(m0):
                for _ in range(3):
                    ell = rng.randint(0, 2)
                    y = x
                    for _ in range(ell):
                        y = refl(S[rng.below(2)], y)
                    rr, cc = idx[x] * m0 + i, idx[y] * b + rng.below(b)
                    tgt, other = (A1, A0) if ell & 1 else (A0, A1)
                    if other[rr][cc] == 0:
                        tgt[rr][cc] = rng.randint(1, 2)
        for p in (2, 3):
            d = delta_fast(A0, A1, p)
            ok_dis &= abs(d) <= min(m0, b) * 3
    check("disconnected host Z_3^3, S = {0, e1}: exactly one non-bipartite component (the subgroup <e1>), and |Delta| <= min(m0,b)|<e1>| for random systems", ok_dis)


# ---------------------------------------------------------------------------
# Part 6/7. Equivariant systems on odd abelian groups (semisimple and modular)
# ---------------------------------------------------------------------------
def abelian_system(ms, C, D, m0, b):
    G = list(product(*[range(m) for m in ms]))
    n = len(G)
    idx = {g: i for i, g in enumerate(G)}
    A0, A1 = zeros(m0 * n, b * n), zeros(m0 * n, b * n)
    for y in G:
        jy = idx[y]
        for g, Mg in C.items():
            ix = idx[tuple((a + c) % m for a, c, m in zip(g, y, ms))]
            for i in range(m0):
                for j in range(b):
                    if Mg[i][j]:
                        A0[ix * m0 + i][jy * b + j] += Mg[i][j]
        for s, Ms in D.items():
            ix = idx[tuple((a - c) % m for a, c, m in zip(s, y, ms))]
            for i in range(m0):
                for j in range(b):
                    if Ms[i][j]:
                        A1[ix * m0 + i][jy * b + j] += Ms[i][j]
    return A0, A1


def rand_mat(rng, m0, b, p):
    return [[rng.below(p) for _ in range(b)] for _ in range(m0)]


def rand_walks(rng, ms, k, m0, b, p):
    G = list(product(*[range(m) for m in ms]))
    out = {}
    for _ in range(k):
        out[rng.choice(G)] = rand_mat(rng, m0, b, p)
    return out


def rank_sizes(qs):
    c = [1]
    for q in qs:
        new = [0] * (len(c) + q - 1)
        for i, x in enumerate(c):
            for kk in range(q):
                new[i + kk] += x
        c = new
    return c


def ga_mul(f, g, ms, p):
    h = {}
    for a, x in f.items():
        for c, y in g.items():
            key = tuple((u + w) % m for u, w, m in zip(a, c, ms))
            h[key] = (h.get(key, 0) + x * y) % p
    return {kk: v for kk, v in h.items() if v}


def ga_vec(f, G):
    return [f.get(g, 0) for g in G]


def scd_product(qs):
    chains = [[(kk,) for kk in range(qs[0])]]
    for q in qs[1:]:
        new = []
        for ch in chains:
            a, bb = len(ch) - 1, q - 1
            for j in range(min(a, bb) + 1):
                hook = [(x, j) for x in range(0, a - j + 1)] + [(a - j, y) for y in range(j + 1, bb + 1)]
                new.append([ch[x] + (y,) for x, y in hook])
        chains = new
    return chains


def part6(rng):
    print("== Part 6: equivariant systems on odd abelian groups, non-modular characteristic ==")
    ok = True
    for (ms, p), trial in product([((3, 3), 2), ((5,), 2), ((3, 5), 2), ((7,), 2), ((5, 5), 2), ((3, 3), 5), ((5,), 3), ((7,), 3)], range(5)):
        m0, b = rng.randint(1, 3), rng.randint(1, 3)
        M = rand_mat(rng, m0, b, p)
        zero = tuple(0 for _ in ms)
        if trial == 0:
            C, D = {zero: M}, {zero: M}
        else:
            C, D = rand_walks(rng, ms, 3, m0, b, p), rand_walks(rng, ms, 3, m0, b, p)
        A0, A1 = abelian_system(ms, C, D, m0, b)
        d = delta_fast(A0, A1, p)
        ok &= abs(d) <= min(m0, b) and (p > 2 or d >= 0) and (trial > 0 or abs(d) == rank_mod(M, p))
    check("odd abelian G, char K not dividing |G| (incl. F2): |Delta| <= min(m0,b), Delta >= 0 in char 2, and M (x) (I, J) attains |Delta| = rk M (40 systems)", ok)


def part7(rng):
    print("== Part 7: equivariant systems on odd abelian groups, modular characteristic ==")
    ok = True
    for p, N in ((3, 3), (3, 9), (5, 5), (7, 7), (3, 27), (5, 25)):
        pw = [[int(kk == 0) for kk in range(N)]]
        for _ in range(N):
            prev = pw[-1]
            pw.append([(prev[(kk - 1) % N] - prev[(kk + 1) % N]) % p for kk in range(N)])
        ok &= rank_mod(pw[:N], p) == N and not any(pw[N])
    check("F_p[Z_(p^a)] = F_p[v]/(v^(p^a)) for v = T_1 - T_(-1): 1, v, ..., v^(N-1) independent and v^N = 0", ok)

    ok = True
    for ms, p in (((3, 3), 3), ((9, 3), 3), ((5, 5), 5)):
        G = list(product(*[range(m) for m in ms]))
        vs = []
        for i in range(len(ms)):
            e = tuple(int(kk == i) for kk in range(len(ms)))
            me = tuple((-x) % m for x, m in zip(e, ms))
            vs.append({e: 1, me: p - 1})
        monos, vecs = [], []
        for a in product(*[range(m) for m in ms]):
            f = {tuple(0 for _ in ms): 1}
            for i, ai in enumerate(a):
                for _ in range(ai):
                    f = ga_mul(f, vs[i], ms, p)
            monos.append(a)
            vecs.append(ga_vec(f, G))
            fJ = {tuple((-x) % m for x, m in zip(g, ms)): c for g, c in f.items()}
            sgn = 1 if sum(a) % 2 == 0 else p - 1
            ok &= ga_vec(fJ, G) == [(sgn * x) % p for x in ga_vec(f, G)]
        ok &= rank_mod(vecs, p) == len(G)
        for i, m in enumerate(ms):
            f = {tuple(0 for _ in ms): 1}
            for _ in range(m):
                f = ga_mul(f, vs[i], ms, p)
            ok &= not f
    check("monomials v^a (v_i = T_(e_i) - T_(-e_i)) form a basis of F_p[P], v_i^(q_i) = 0, and J v^a = (-1)^|a| v^a (P = Z3^2, Z9 x Z3, Z5^2)", ok)

    # Psi-embedding / leading monomial live check in the monomial model R = F_3[v]/(v_i^3)
    def model(m):
        E = list(product(range(3), repeat=m))
        ix = {a: i for i, a in enumerate(E)}
        n = len(E)

        def mono(f, a):
            out = [0] * n
            for x in E:
                c = tuple(u - w for u, w in zip(x, a))
                if min(c) >= 0:
                    out[ix[x]] = f[ix[c]]
            return out
        return E, ix, n, mono

    summary = []
    ok = True
    for m in (2, 3):
        E, ix, n, mono = model(m)
        h = max(rank_sizes([3] * m))

        def el():
            return [rng.below(3) if rng.below(100) < 10 + 12 * sum(a) else 0 for a in E]
        systems = []
        for m0, b in product((1, 2), (1, 2)):
            for _ in range(2):
                systems.append(([[el() for _ in range(b)] for _ in range(m0)], [[el() for _ in range(b)] for _ in range(m0)]))
        N1 = [[[2 * int(c == a) for c in E]] for a in E if sum(a) == m]
        systems.append((N1, N1))
        sq = [int(max(c) == 2 and sum(c) == 2) for c in E]
        systems.append(([[sq]], [[[(-x) % 3 for x in sq]]]))
        for M0, M1 in systems:
            m0, b = len(M0), len(M0[0])
            cols0 = [sum((mono(M0[i][j], a) for i in range(m0)), []) for j in range(b) for a in E]
            cols1 = [sum(([((-1) ** sum(a)) * x for x in mono(M1[i][j], a)] for i in range(m0)), []) for j in range(b) for a in E]
            A0, A1 = transpose(cols0), transpose(cols1)
            d = delta_fast(A0, A1, 3)
            Kp = kernel_mod(mat_add(A0, A1), 3, b * n)
            Km = kernel_mod(mat_add(A0, A1, -1), 3, b * n)
            par = [sum(a) % 2 for _ in range(b) for a in E]

            def psi(x, y):
                first = [x[c] if par[c] == 0 else y[c] for c in range(b * n)]
                second = [y[c] if par[c] == 0 else x[c] for c in range(b * n)]
                return first + second
            gens = [psi(kv, [0] * (b * n)) for kv in Kp] + [psi([0] * (b * n), kv) for kv in Km]
            rM = rank_mod(gens, 3) if gens else 0
            closed = True
            for g in gens:
                for i in range(m):
                    ei = tuple(int(kk == i) for kk in range(m))
                    vg = sum((mono(g[B * n:(B + 1) * n], ei) for B in range(2 * b)), [])
                    closed &= rank_mod(gens + [vg], 3) == rM
            keys = [(B, sum(a), a) for B in range(2 * b) for a in E]
            order = sorted(range(2 * b * n), key=lambda c: keys[c], reverse=True)
            piv = pivot_columns_mod([[g[c] for c in order] for g in gens], 3) if gens else []
            LM = set(keys[order[c]] for c in piv)
            upper = all((B, s + 1, tuple(u + int(kk == i) for kk, u in enumerate(a))) in LM
                        for B, s, a in LM for i in range(m) if a[i] < 2)
            parity = sum(1 if ((B < b) == (s % 2 == 0)) else -1 for B, s, a in LM)
            ok &= rM == len(Kp) + len(Km) == len(LM) and closed and upper
            ok &= d == len(Kp) - len(Km) == parity and abs(d) <= 2 * min(m0, b) * h
            summary.append(d)
    check("Psi(K+ (+) K-) is an R-submodule of R^(2b) of dimension dim K+ + dim K-, leading-monomial blocks are upper sets, #even - #odd leading monomials = Delta, |Delta| <= 2 min(m0,b) h (R = F3[v]/(v_i^3), m = 2, 3)",
          ok, "Delta values %s" % summary)

    ok = True
    shapes = ([3, 3], [3, 3, 3], [9, 3], [5, 5, 3], [3, 3, 3, 3], [27, 3, 3], [7, 4, 2])
    for qs in shapes:
        chains = scd_product(qs)
        elems = [x for ch in chains for x in ch]
        total = 1
        for q in qs:
            total *= q
        R = sum(q - 1 for q in qs)
        sat = all(sum(y) - sum(x) == 1 and sum(1 for u, w in zip(x, y) if u != w) == 1 for ch in chains for x, y in zip(ch, ch[1:]))
        sym = all(sum(ch[0]) + sum(ch[-1]) == R for ch in chains)
        ok &= len(elems) == len(set(elems)) == total and sat and sym and len(chains) == max(rank_sizes(qs))
    check("explicit symmetric chain decompositions (hook construction) of products of chains, number of chains = largest rank size h", ok)

    U = [frozenset((kk,) for kk in range(s, 3)) for s in range(4)]
    res = []
    for m in (2, 3):
        U = [frozenset(x + (kk,) for kk, Sx in enumerate(T) for x in Sx) for T in product(U, repeat=3) if T[0] <= T[1] <= T[2]]
        mx = max(abs(sum((-1) ** sum(x) for x in Sx)) for Sx in U)
        res.append((m, len(U), mx, max(rank_sizes([3] * m))))
    check("every upper set of [3]^m has |#even - #odd| <= h (exhaustive; m = 2: 20 upper sets, m = 3: 980)",
          all(c <= h for _, _, c, h in res) and [r[1] for r in res] == [20, 980], "(m, #upper sets, max, h) = %s" % res)

    # breakout example sum v_i^2 on F_3[Z_3^3] (group basis), (A0, A1) = (M, -MJ)
    ms = (3, 3, 3)
    Mc = {(0, 0, 0): 3 % 3}
    for i in range(3):
        for s in (1, -1):
            g = tuple((s * int(kk == i)) % 3 for kk in range(3))
            Mc[g] = Mc.get(g, 0) + 1
    Mc[(0, 0, 0)] = (Mc.get((0, 0, 0), 0) + 3) % 3
    C = {g: [[c % 3]] for g, c in Mc.items()}
    D = {g: [[(-c) % 3]] for g, c in Mc.items()}
    A0, A1 = abelian_system(ms, C, D, 1, 1)
    check("breakout example: M = sum_i v_i^2 on F3[Z3^3] with (A0, A1) = (M, -MJ) has Delta_F3 = 2 > 1", delta_fast(A0, A1, 3) == 2)

    # ideal example: N(x) = (v^a x)_(|a| = m); Delta = (-1 - (-1)^m T_m)/2
    ok = True
    vals = []
    for m in (2, 3):
        ms = (3,) * m
        vs = []
        for i in range(m):
            e = tuple(int(kk == i) for kk in range(m))
            me = tuple((-x) % 3 for x in e)
            vs.append({e: 1, me: 2})
        Ns = []
        for a in product(range(3), repeat=m):
            if sum(a) != m:
                continue
            f = {tuple(0 for _ in range(m)): 1}
            for i, ai in enumerate(a):
                for _ in range(ai):
                    f = ga_mul(f, vs[i], ms, 3)
            Ns.append(f)
        G = list(product(range(3), repeat=m))
        C = {g: [[(2 * f.get(g, 0)) % 3] for f in Ns] for g in G}
        A0, A1 = abelian_system(ms, C, C, len(Ns), 1)
        d = delta_fast(A0, A1, 3)
        T = rank_sizes([3] * m)
        ok &= d == (-1 - (-1) ** m * T[m]) // 2 and len(Ns) == T[m]
        vals.append((m, d))
    for m in range(1, 13):
        T = rank_sizes([3] * m)
        tail = sum((-1) ** j * T[j] for j in range(m + 1, 2 * m + 1))
        alt = sum((-1) ** j * x for j, x in enumerate(T))
        cnt_even = sum(1 for c in product(range(3), repeat=m) if sum(c) <= m and sum(c) % 2 == 0) if m <= 6 else None
        d_formula = tail - alt
        ok &= alt == 1 and 2 * tail == 1 - (-1) ** m * T[m] and d_formula == (-1 - (-1) ** m * T[m]) // 2
        if cnt_even is not None:
            cnt_odd = sum(1 for c in product(range(3), repeat=m) if sum(c) <= m and sum(c) % 2 == 1)
            ok &= cnt_odd - cnt_even == d_formula
    check("ideal example N = (v^a)_(|a| = m): Delta_F3 = (-1 - (-1)^m T_m)/2 (direct group-basis ranks for m = 2, 3; monomial count and closed form for m <= 12); |Delta| = (1 + T_m)/2 = 2, 10, 71 for m = 2, 4, 6",
          ok and [(1 + rank_sizes([3] * m)[m]) // 2 for m in (2, 4, 6)] == [2, 10, 71], "group-basis values %s" % vals)

    ok = True
    for p, m in product((3, 5, 7), range(1, 13)):
        q = Fraction(p - 1, p)
        x = Fraction(max(rank_sizes([p] * m)), p ** m)
        pk = [binom(m, kk) * q ** kk * (1 - q) ** (m - kk) for kk in range(m + 1)]
        bk = [Fraction(binom(kk, kk // 2), 2 ** kk) for kk in range(m + 1)]
        E1 = sum(a * bk[kk] for kk, a in enumerate(pk))
        E2 = sum(a * bk[kk] ** 2 for kk, a in enumerate(pk))
        E3 = sum(a * Fraction(1, kk + 1) for kk, a in enumerate(pk))
        closed = (1 - Fraction(1, p ** (m + 1))) * Fraction(p, (m + 1) * (p - 1))
        ok &= x <= E1 and x * x <= E2 <= E3 == closed <= Fraction(p, (p - 1) * (m + 1)) <= Fraction(3, 2 * (m + 1))
    ok &= all(Fraction(binom(kk, kk // 2), 2 ** kk) ** 2 * (kk + 1) <= 1 for kk in range(300))
    check("width bound chain (h/p^m)^2 <= E[(2^-k C(k, k/2))^2] <= E[1/(k+1)] = closed form <= p/((p-1)(m+1)) <= 3/(2(m+1)), p = 3, 5, 7, m <= 12; Wallis bound k <= 300", ok)

    ok = True
    for ks, p in (((9,), 3), ((9, 3), 3), ((27, 3, 3), 3), ((25, 5), 5), ((9, 9, 3), 3), ((27, 9, 3, 3), 3)):
        tot = 1
        for kk in ks:
            tot *= kk
        lhs = Fraction(max(rank_sizes(list(ks))), tot)
        ok &= lhs <= Fraction(1, max(ks)) and lhs * lhs <= Fraction(3, 2 * (len(ks) + 1))
        probs = [Fraction(q - 1, q) for q in ks]
        dist = [Fraction(1)]
        for pr in probs:
            new_d = [Fraction(0)] * (len(dist) + 1)
            for kk, x in enumerate(dist):
                new_d[kk] += x * (1 - pr)
                new_d[kk + 1] += x * pr
            dist = new_d
        ok &= lhs <= sum(x * Fraction(binom(kk, kk // 2), 2 ** kk) for kk, x in enumerate(dist))
    check("mixed exponents P = prod Z_(q_i): h(P)/|P| <= E[2^-k C(k, k/2)] (k = number of paired coordinates), h(P)/|P| <= 1/max q_i and (h(P)/|P|)^2 <= 3/(2(m+1))", ok)

    ok = True
    for ms, p, hP in (((3, 3), 3, 3), ((9,), 3, 1), ((3, 5), 3, 1), ((5, 5), 5, 5), ((25,), 5, 1), ((3, 3, 3), 3, 7)):
        for _ in range(3):
            m0, b = rng.randint(1, 2), rng.randint(1, 2)
            C, D = rand_walks(rng, ms, 3, m0, b, p), rand_walks(rng, ms, 3, m0, b, p)
            A0, A1 = abelian_system(ms, C, D, m0, b)
            ok &= abs(delta_fast(A0, A1, p)) <= 2 * min(m0, b) * hP
    check("modular ceiling |Delta_Fp| <= 2 min(m0,b) h(P) on random equivariant systems (Z3^2, Z9, Z3xZ5 over F3; Z5^2, Z25 over F5; Z3^3 over F3)", ok)


# ---------------------------------------------------------------------------
# Part 8. Involution hosts in non-modular characteristic (Theorem C(iii))
# ---------------------------------------------------------------------------
def compose(p, q):
    return tuple(p[i] for i in q)


def sign_perm(p):
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def std_rep(p):
    k = len(p)
    cols = []
    for i in range(k - 1):
        cols.append([int(p[i] == l) - int(p[k - 1] == l) for l in range(k - 1)])
    return transpose(cols)


PAIRINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]


def s4_to_s3(p):
    out = []
    for pr in PAIRINGS:
        img = frozenset(frozenset((p[a], p[b])) for a, b in pr)
        for k_, pr2 in enumerate(PAIRINGS):
            if frozenset(frozenset(x) for x in pr2) == img:
                out.append(k_)
    return tuple(out)


def group_system(G, mul, t, C, D, m0, b):
    n = len(G)
    idx = {g: i for i, g in enumerate(G)}
    A0, A1 = zeros(m0 * n, b * n), zeros(m0 * n, b * n)
    for y in G:
        jy = idx[y]
        for g, Mg in C.items():
            ix = idx[mul(g, y)]
            for i in range(m0):
                for j in range(b):
                    if Mg[i][j]:
                        A0[ix * m0 + i][jy * b + j] += Mg[i][j]
        for h, Mh in D.items():
            ix = idx[mul(mul(h, y), t)]
            for i in range(m0):
                for j in range(b):
                    if Mh[i][j]:
                        A1[ix * m0 + i][jy * b + j] += Mh[i][j]
    return A0, A1


def prod_mul(g, h):
    return tuple(compose(a, c) for a, c in zip(g, h))


def part8(rng):
    print("== Part 8: involution hosts, characteristic not dividing |G| ==")
    S3 = list(permutations(range(3)))
    S4 = list(permutations(range(4)))
    irr_S3 = [lambda g: [[1]], lambda g: [[sign_perm(g)]], std_rep]
    irr_S4 = [lambda g: [[1]], lambda g: [[sign_perm(g)]], std_rep,
              lambda g: [[sign_perm(g) * x for x in r] for r in std_rep(g)],
              lambda g: std_rep(s4_to_s3(g))]
    ok_irr = True
    for G, irr in ((S3, irr_S3), (S4, irr_S4)):
        ok_irr &= sum(len(rho(G[0])) ** 2 for rho in irr) == len(G)
        for rho in irr:
            ok_irr &= all(rho(compose(g, h)) == mat_mul(rho(g), rho(h)) for g in G for h in G)
        chars = [[sum(rho(g)[i][i] for i in range(len(rho(g)))) for g in G] for rho in irr]
        for a in range(len(irr)):
            for c in range(len(irr)):
                ok_irr &= sum(x * y for x, y in zip(chars[a], chars[c])) == (len(G) if a == c else 0)
    check("integral irreducible representations of S3 and S4: homomorphisms, orthonormal characters, sum d^2 = |G|", ok_irr)

    S3sq = [(a, c) for a in S3 for c in S3]
    irr_S3sq = [(lambda g, r1=r1, r2=r2: kron(r1(g[0]), r2(g[1]))) for r1 in irr_S3 for r2 in irr_S3]
    hosts = [("S3", S3, compose, (1, 0, 2), irr_S3),
             ("S4", S4, compose, (1, 0, 2, 3), irr_S4),
             ("S4", S4, compose, (1, 0, 3, 2), irr_S4),
             ("S3^2", S3sq, prod_mul, ((1, 0, 2), (1, 0, 2)), irr_S3sq)]
    ok_formula = ok_bound = ok_sharp = ok_dc = True
    for name, G, mul, t, irr in hosts:
        n = len(G)
        ident = G[0] if not isinstance(G[0][0], tuple) else G[0]
        cent = [g for g in G if mul(g, t) == mul(t, g)]
        c = len(cent)
        cl = n // c
        for p in (5, 7):
            inv2 = pow(2, p - 2, p)
            for eps in (1, -1):
                for dl in (1, -1):
                    idx = {g: i for i, g in enumerate(G)}
                    vecs = []
                    for g in G:
                        v = [0] * n
                        for coef, x in ((1, g), (eps, mul(t, g)), (dl, mul(g, t)), (eps * dl, mul(mul(t, g), t))):
                            v[idx[x]] = (v[idx[x]] + coef * inv2 * inv2) % p
                        vecs.append(v)
                    want = (n - c) // 4 + (c // 2 if eps == dl else 0)
                    ok_dc &= rank_mod(vecs, p) == want
            for trial in range(4):
                if trial == 0:
                    m0 = b = 1
                    C, D = {ident: [[1]]}, {t: [[1]]}
                else:
                    m0, b = rng.randint(1, 2), rng.randint(1, 2)
                    C = {rng.choice(G): rand_mat(rng, m0, b, p) for _ in range(3)}
                    D = {rng.choice(G): rand_mat(rng, m0, b, p) for _ in range(3)}
                A0, A1 = group_system(G, mul, t, C, D, m0, b)
                d = delta_fast(A0, A1, p)
                rhs = 0
                for rho in irr:
                    tr_t = sum(rho(t)[i][i] for i in range(len(rho(t))))
                    rk = {}
                    for s in (1, -1):
                        Mx = None
                        for g in set(C) | set(D):
                            Eg = mat_add(C.get(g, zeros(m0, b)), D.get(g, zeros(m0, b)), s)
                            term = kron(Eg, rho(g))
                            Mx = term if Mx is None else mat_add(Mx, term)
                        rk[s] = rank_mod(Mx, p)
                    rhs += tr_t * (rk[-1] - rk[1])
                ok_formula &= d == rhs
                ok_bound &= d * d * cl <= (min(m0, b) * n) ** 2
                if trial == 0:
                    ok_sharp &= d == -c
    check("dim e_eps F_p[G] e_delta = (n - c)/4 + [eps = delta] c/2 with c = |C_G(t)| (S3, S4 two classes, S3^2; p = 5, 7)", ok_dc)
    check("Delta = sum_rho tr rho(t) (r_-(rho) - r_+(rho)) exactly (S3, S4, S3^2 over F5, F7)", ok_formula)
    check("Parseval bound |Delta|^2 |cl(t)| <= min(m0,b)^2 n^2 and (I, L_t R_t) gives Delta = -|C_G(t)|", ok_bound and ok_sharp)


# ---------------------------------------------------------------------------
# Part 9. Characteristic 2: S_3^r (Theorem C(iv))
# ---------------------------------------------------------------------------
def bit_perm_rows(G, f):
    """Bitmask rows of the permutation matrix e_y -> e_(f(y))."""
    idx = {g: i for i, g in enumerate(G)}
    rows = [0] * len(G)
    for y in G:
        rows[idx[f(y)]] |= 1 << idx[y]
    return rows


def system_bits(G, mul, t, C, D, m0, b):
    A0, A1 = group_system(G, mul, t, C, D, m0, b)
    return to_bits(A0), to_bits(A1), b * len(G)


def part9(rng):
    print("== Part 9: characteristic 2, S_3^r ==")
    S3 = list(permutations(range(3)))
    tau3 = (1, 0, 2)
    Lrows = [bit_perm_rows(S3, lambda y, g=g: compose(g, y)) for g in S3]
    LRrows = [bit_perm_rows(S3, lambda y, g=g: compose(compose(g, y), tau3)) for g in S3]
    ok, hist = True, {}
    for cm in range(64):
        a0 = [0] * 6
        for gi in range(6):
            if (cm >> gi) & 1:
                a0 = [x ^ y for x, y in zip(a0, Lrows[gi])]
        for dm in range(64):
            a1 = [0] * 6
            for gi in range(6):
                if (dm >> gi) & 1:
                    a1 = [x ^ y for x, y in zip(a1, LRrows[gi])]
            d = delta2(a0, a1, 6)
            hist[d] = hist.get(d, 0) + 1
            ok &= 0 <= d <= 2
    check("S3 over F2, all 4096 systems with m0 = b = 1: 0 <= Delta <= 2", ok and sum(hist.values()) == 4096, "histogram %s" % sorted(hist.items()))

    c3 = (1, 2, 0)
    c3sq = compose(c3, c3)
    E0 = {(0, 1, 2), c3, c3sq}
    F0 = {c3, c3sq}
    ok_r, sharp = True, []
    for r in (1, 2, 3):
        G = list(product(S3, repeat=r))
        n = len(G)
        t = tuple(tau3 for _ in range(r))
        e = tuple((0, 1, 2) for _ in range(r))
        idx = {g: i for i, g in enumerate(G)}
        a0, a1, nc = system_bits(G, prod_mul, t, {e: [[1]]}, {t: [[1]]}, 1, 1)
        d = delta2(a0, a1, nc)
        sharp.append(d)
        ok_r &= d == 2 ** r
        if r == 3:
            continue
        for trial in range(6):
            m0, b = rng.randint(1, 2), rng.randint(1, 2)
            if trial % 2 == 0:
                M = rand_mat(rng, m0, b, 2)
                C, D = {e: M}, {t: M}
            else:
                cent = [g for g in G if prod_mul(g, t) == prod_mul(t, g)]
                pool = G if trial % 3 else cent
                C = {rng.choice(pool): rand_mat(rng, m0, b, 2) for _ in range(3)}
                D = {rng.choice(pool): rand_mat(rng, m0, b, 2) for _ in range(3)}
                M = None
            a0, a1, nc = system_bits(G, prod_mul, t, C, D, m0, b)
            d = delta2(a0, a1, nc)
            ok_r &= 0 <= d <= min(m0, b) * 2 ** r and (M is None or d == rank_mod(M, 2) * 2 ** r)
            A = [x ^ y for x, y in zip(a0, a1)]
            lb = [x | (y << nc) for x, y in zip(a0, a1)] + [y | (x << nc) for x, y in zip(a0, a1)]
            parts = []
            for Sb in product((E0, F0), repeat=r):
                supp = [g for g in G if all(q in s for q, s in zip(g, Sb))]
                Y = []
                for g in G:
                    v = 0
                    for hh in supp:
                        v ^= 1 << idx[prod_mul(g, hh)]
                    Y.append(v)
                Yb = [y << (n * j) for j in range(b) for y in Y]
                Yb = [sum(((y >> k_) & 1) << (k_ % n * b + k_ // n) for k_ in range(n * b)) for y in Yb]
                imA = [matvec2(A, y) for y in Yb]
                imL = [matvec2(lb, y) for y in Yb] + [matvec2(lb, y << nc) for y in Yb]
                parts.append((all(s is E0 for s in Sb), rank2(imL) - 2 * rank2(imA)))
            ok_r &= sum(x for _, x in parts) == d and all(x == 0 for f, x in parts if not f)
    check("S3^r over F2: 0 <= Delta <= min(m0,b) 2^r; (I, L_t R_t) attains 2^r = |C_G(t)|; M (x) (I, L_t R_t) gives rk(M) 2^r; every two-sided block other than (F2[S3]e0)^(x r) contributes 0",
          ok_r, "sharp values for r = 1, 2, 3: %s" % sharp)

    idx = {g: i for i, g in enumerate(S3)}

    def left_ideal(x):
        vecs = []
        for g in S3:
            v = 0
            for hi in range(6):
                if (x >> hi) & 1:
                    v ^= 1 << idx[compose(g, S3[hi])]
            vecs.append(v)
        return vecs

    def right_t(v):
        out = 0
        for hi in range(6):
            if (v >> hi) & 1:
                out ^= 1 << idx[compose(S3[hi], tau3)]
        return out
    f0 = (1 << idx[c3]) | (1 << idx[c3sq])
    f0_ideal = left_ideal(f0)
    found = []
    for x in range(1, 64):
        W = left_ideal(x)
        if rank2(W) != 2 or rank2(f0_ideal + W) != rank2(f0_ideal):
            continue
        Wt = [right_t(v) for v in W]
        if rank2(W + Wt) == 4:
            found.append(x)
    check("F2[S3] f0 (f0 = c + c^2) splits as W (+) W t for a 2-dimensional left ideal W", len(found) > 0 and rank2(f0_ideal) == 4,
          "generators found: %d" % len(found))


# ---------------------------------------------------------------------------
# Part 10. Modular dihedral separation (Theorem C(v))
# ---------------------------------------------------------------------------
def dih_mul_factory(m):
    def mul(g, h):
        a, u = g
        c, w = h
        cc = c if u == 0 else tuple((-x) % 3 for x in c)
        return (tuple((x + y) % 3 for x, y in zip(a, cc)), u ^ w)
    return mul


def part10(rng):
    print("== Part 10: modular dihedral hosts Dih(Z_3^m) over F_3 ==")
    ok = True
    m = 2
    A = list(product(range(3), repeat=m))
    Dh = [(a, u) for a in A for u in (0, 1)]
    mul = dih_mul_factory(m)
    t = (tuple(0 for _ in range(m)), 1)
    for m0, b in ((1, 1), (1, 2), (2, 1), (2, 2)):
        C = {rng.choice(Dh): rand_mat(rng, m0, b, 3) for _ in range(4)}
        D = {rng.choice(Dh): rand_mat(rng, m0, b, 3) for _ in range(4)}
        A0, A1 = group_system(Dh, mul, t, C, D, m0, b)
        dD = delta_fast(A0, A1, 3)
        ab = []
        for s in (1, -1):
            P, Q = {}, {}
            for (a, u), Mx in list(C.items()) + [(k_, [[s * x for x in r] for r in v]) for k_, v in D.items()]:
                tgt = P if u == 0 else Q
                tgt[a] = mat_add(tgt.get(a, zeros(m0, b)), Mx)
            B0, B1 = abelian_system((3,) * m, P, Q, m0, b)
            ab.append(delta_fast(B0, B1, 3))
        ok &= dD == ab[0] - ab[1] and abs(dD) <= 4 * min(m0, b) * max(rank_sizes([3] * m))
    check("Dih(Z3^2) over F3, t a reflection: Delta_Dih = Delta_ab(P+, Q+) - Delta_ab(P-, Q-) and |Delta_Dih| <= 4 min(m0,b) h (random systems)", ok)

    vals = []
    ok = True
    for m in (2, 3):
        A = list(product(range(3), repeat=m))
        Dh = [(a, u) for a in A for u in (0, 1)]
        mul = dih_mul_factory(m)
        t = (tuple(0 for _ in range(m)), 1)
        ms = (3,) * m
        vs = []
        for i in range(m):
            e = tuple(int(kk == i) for kk in range(m))
            me = tuple((-x) % 3 for x in e)
            vs.append({e: 1, me: 2})
        Ns = []
        for a in product(range(3), repeat=m):
            if sum(a) != m:
                continue
            f = {tuple(0 for _ in range(m)): 1}
            for i, ai in enumerate(a):
                for _ in range(ai):
                    f = ga_mul(f, vs[i], ms, 3)
            Ns.append(f)
        C = {(g, 0): [[(2 * f.get(g, 0)) % 3] for f in Ns] for g in A}
        D = {(g, 1): [[(2 * f.get(g, 0)) % 3] for f in Ns] for g in A}
        A0, A1 = group_system(Dh, mul, t, C, D, len(Ns), 1)
        d = delta_fast(A0, A1, 3)
        T = rank_sizes([3] * m)[m]
        ok &= d == -1 - (-1) ** m * T
        vals.append((m, len(Dh), d))
    check("explicit system on Dih(Z3^m) (b = 1): Delta = -1 - (-1)^m T_m, i.e. -(1 + T_m) for even m", ok, "(m, n, Delta) = %s" % vals)

    ok = True
    for m in range(4, 61, 2):
        T = rank_sizes([3] * m)[m]
        ok &= (1 + T) ** 2 > 4 * 3 ** m
    ok &= all(rank_sizes([3] * m)[m] * (2 * m + 1) >= 3 ** m for m in range(1, 61))
    ok &= all(3 ** (m // 2) > 2 * (2 * m + 1) for m in range(8, 401, 2))
    T4, T6 = rank_sizes([3] * 4)[4], rank_sizes([3] * 6)[6]
    check("for every even m >= 4: |Delta| = 1 + T_m > n/sqrt|cl(t)| = 2*3^(m/2) (direct for m <= 60; for m >= 8 via T_m >= 3^m/(2m+1), checked m <= 60, and 3^(m/2) > 2(2m+1), checked m <= 400)",
          ok and T4 == 19 and T6 == 141, "m = 4: 1 + T_4 = %d > 18; m = 6: 1 + T_6 = %d > 54" % (1 + T4, 1 + T6))


# ---------------------------------------------------------------------------
# Part 11. Binary local kernels (Theorem D) and consequences
# ---------------------------------------------------------------------------
def kernel_vectors_bits(rows, ncols):
    return span2(kernel2(rows, ncols))


def part11(rng):
    print("== Part 11: binary local-kernel ceiling, char-2 vs char-3 dichotomy, consequences ==")
    ok = True
    for _ in range(250):
        m, n = rng.randint(1, 5), rng.randint(1, 5)
        A0, A1 = zeros(m, n), zeros(m, n)
        for i in range(m):
            for j in range(n):
                if rng.below(100) < 45:
                    if rng.coin(1, 2):
                        A1[i][j] = 1
                    else:
                        A0[i][j] = 1
        E = signed_edges(A0, A1)
        a0, a1 = to_bits(A0), to_bits(A1)
        A = [x ^ y for x, y in zip(a0, a1)]
        d = delta2(a0, a1, n)
        kA = len(kernel2(A, n))
        lb = [x | (y << n) for x, y in zip(a0, a1)] + [y | (x << n) for x, y in zip(a0, a1)]
        KL = kernel2(lb, 2 * n)
        proj = [(z & ((1 << n) - 1)) ^ (z >> n) for z in KL]
        Vr = [[(v >> j) & 1 for j in range(n)] for v in kernel_vectors_bits(A, n)]
        Vl = [[(w >> i) & 1 for i in range(m)] for w in kernel_vectors_bits(transpose2(A, n), m)]
        klR, good = local_rank(E, m, n, Vr, "R", 2)
        klL, _ = local_rank(E, m, n, Vl, "L", 2)
        goodbits = [sum(x << j for j, x in enumerate(v)) for v in good]
        kAT = len(kernel2(transpose2(A, n), m))
        ok &= d == 2 * kA - len(KL) == kA - rank2(proj)
        ok &= rank2(proj + goodbits) == rank2(proj)
        ok &= d <= min(kA - klR, kAT - klL)
    check("binary local-kernel ceiling: Delta_F2 = dim ker A - dim pi(ker L_B), K_loc^R <= pi(ker L_B), Delta <= min(dim ker A/K_loc^R, dim ker A^T/K_loc^L) (250 random disjoint-support pairs)", ok)
    check("the disjoint-support hypothesis is needed: A0 = A1 = [1] has Delta_F2 = 1 although A = 0 has a cycle-free support graph",
          delta2([1], [1], 1) == 1)

    A0 = [[1, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 1, 0, 0, 1], [0, 0, 0, 1, 1, 1]]
    A1 = [[0, -1, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0] * 6]
    V = [[1, 1, 0, 0, -1, 1], [0, 1, 1, 1, 0, -1], [1, 0, 1, -1, 1, 0]]
    E = signed_edges(A0, A1)
    Ap, Am = mat_add(A0, A1), mat_add(A0, A1, -1)
    subgraphs = [[(i, j, s) for i, j, s in E if v[j]] for v in V]
    in_ker = all(sum(a * b for a, b in zip(r, v)) == 0 for r in Ap for v in V)
    balanced = all(balancing_gauge(4, 6, sg) is not None for sg in subgraphs)
    shape = all(len(sg) == 8 and len(set(i for i, _, _ in sg)) + len(set(j for _, j, _ in sg)) == 8 for sg in subgraphs)
    k3 = kernel_vectors_mod(Ap, 3, 6)
    kl3, _ = local_rank(E, 4, 6, k3, "R", 3)
    k2 = kernel_vectors_mod(Ap, 2, 6)
    kl2, _ = local_rank(E, 4, 6, k2, "R", 2)
    g6 = odd_sign_girth(4, 6, E)
    gp6 = plain_girth(4, 6, E)
    lk2 = kernel2(transpose2(to_bits(Ap), 6), 4)
    check("4x6 example: plain girth = odd-sign girth = 6; three independent integer kernel vectors of A+ with balanced (odd-cycle-free) supports, each support graph a single even-sign 8-cycle; rk_Q A+ = 3, rk_Q A- = 4; over F2, ker A^T = span(1,1,1,1)",
          in_ker and balanced and shape and rank_Q(V) == 3 and rank_Q(Ap) == 3 and rank_Q(Am) == 4
          and g6 == 6 and gp6 == 6 and lk2 == [15] and rank_mod(Ap, 2) == 3 and rank_mod(Am, 2) == 3)
    check("char-3 vs char-2 dichotomy: over F3 dim ker A+ = dim K_loc = 3 yet Delta_F3 = 1 (= Delta_Q); over F2 dim ker A = 3, dim K_loc = 2, Delta_F2 = 1 = 3 - 2",
          len(kernel_mod(Ap, 3, 6)) == 3 and kl3 == 3 and len(kernel_mod(Am, 3, 6)) == 2 and delta(A0, A1, 3) == 1 == delta(A0, A1, 0)
          and len(kernel_mod(Ap, 2, 6)) == 3 and kl2 == 2 and delta(A0, A1, 2) == 1, "g_sign = %d" % g6)

    ok, nontriv, tested = True, 0, 0
    for trial in range(400):
        m, n = 6, 6
        A = [[rng.randint(0, 1) for _ in range(n)] for _ in range(m)]
        if trial % 2 == 0:
            for i in range(m):
                A[i][5] = A[i][4]
        A1 = [[a * rng.randint(0, 1) for a in r] for r in A]
        A0 = mat_add(A, A1, -1)
        E = signed_edges(A0, A1)
        g = odd_sign_girth(m, n, E)
        a2 = to_bits(A)
        kb = kernel2(a2, n)
        if not kb:
            continue
        tested += 1
        vecs = [[(v >> j) & 1 for j in range(n)] for v in span2(kb)]
        low = [v for v in vecs if 2 * sum(v) < g]
        _, good = local_rank(E, m, n, low, "R", 2)
        ok &= len(good) == len(low)
        if low and rank_mod(low, 2) == len(kb):
            nontriv += 1
            ok &= delta(A0, A1, 2) == 0
    check("low-weight kernel vectors are local: every v in ker A with 2|supp v| < g_sign has a balanced support graph, and if such vectors span ker A then Delta_F2 = 0 (%d random binary pairs, %d with a low-weight spanning set)" % (tested, nontriv),
          ok and nontriv > 0)

    ok = True
    for bs in ([(1, 1), (1, 1), (2, 1), (3, 1), (2, 0)], [(1, 1), (2, 1), (2, 1), (1, 0), (1, 0)], [(3, 1), (1, 1)],
               [(2, 1), (2, 1), (3, 0)], [(1, 1), (1, 1), (1, 1), (1, 0)], [(4, 1)], [(1, 1), (1, 0), (2, 0)]):
        bid = [k_ for k_, (sz, _) in enumerate(bs) for _ in range(sz)]
        n = len(bid)
        J = [[bs[bid[i]][1] if i == j else int(j == i + 1 and bid[i] == bid[j]) for j in range(n)] for i in range(n)]

        def inv_mat():
            while True:
                Mx = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
                if rank_mod(Mx, 2) == n:
                    return Mx
        Gm, Hm = inv_mat(), inv_mat()
        A0 = [[x % 2 for x in r] for r in mat_mul(Gm, Hm)]
        A1 = [[x % 2 for x in r] for r in mat_mul(mat_mul(Gm, J), Hm)]
        ok &= delta(A0, A1, 2) == sum(1 for sz, lam in bs if sz == 1 and lam == 1)
    check("invertible A0: Delta_F2 = number of size-1 Jordan blocks of A0^-1 A1 at eigenvalue 1 (7 planted Jordan types)", ok)

    # Determinant criterion over F_2: with k = dim ker A, the coefficients of z^j in
    # det(A + z A1) vanish for j < k, and the coefficient of z^k is det M, so it is 1
    # exactly when the pair is rigid.  Polynomials over F_2 are bitmasks (bit d <-> z^d).
    def clmul(a, b):
        r = 0
        while b:
            if b & 1:
                r ^= a
            a <<= 1
            b >>= 1
        return r

    def det_poly2(P):
        tot = 0
        for sg in permutations(range(len(P))):
            term = 1
            for i, j in enumerate(sg):
                term = clmul(term, P[i][j])
                if not term:
                    break
            tot ^= term
        return tot

    ok = True
    rigid_seen = nonrigid_seen = 0
    for _ in range(60):
        n = rng.randint(2, 6)
        A = [[rng.randint(0, 1) for _ in range(n)] for _ in range(n)]
        if rng.coin(1, 2):
            r_ = rng.randint(0, n - 1)
            if r_ == 0:
                A = zeros(n, n)
            else:
                Lm = [[rng.randint(0, 1) for _ in range(r_)] for _ in range(n)]
                Rm = [[rng.randint(0, 1) for _ in range(n)] for _ in range(r_)]
                A = [[x % 2 for x in row] for row in mat_mul(Lm, Rm)]
        A1 = [[A[i][j] * rng.randint(0, 1) for j in range(n)] for i in range(n)]
        A0 = [[A[i][j] - A1[i][j] for j in range(n)] for i in range(n)]
        k = n - rank_mod(A, 2)
        dp = det_poly2([[A[i][j] | (A1[i][j] << 1) for j in range(n)] for i in range(n)])
        d = delta(A0, A1, 2)
        ok &= (dp & ((1 << k) - 1)) == 0
        ok &= ((dp >> k) & 1) == (1 if d == k else 0)
        if d == k:
            rigid_seen += 1
        else:
            nonrigid_seen += 1
    check("determinant criterion over F2: [z^j] det(A + z A1) = 0 for j < k = dim ker A, and [z^k] det(A + z A1) = 1 iff the pair is rigid (60 random pairs: %d rigid, %d not)" % (rigid_seen, nonrigid_seen),
          ok and rigid_seen > 0 and nonrigid_seen > 0)


# ---------------------------------------------------------------------------
# Part 12. Homology-cohomology pairing and random signings (Theorem E)
# ---------------------------------------------------------------------------
def tutte_coxeter():
    def symp(x, y):
        return ((x & 1) * ((y >> 1) & 1)) ^ (((x >> 1) & 1) * (y & 1)) ^ (((x >> 2) & 1) * ((y >> 3) & 1)) ^ (((x >> 3) & 1) * ((y >> 2) & 1))
    lines = set()
    for a in range(1, 16):
        for b in range(a + 1, 16):
            if symp(a, b) == 0:
                c = a ^ b
                lines.add(tuple(sorted((a, b, c))))
    lines = sorted(lines)
    return [(1 << (a - 1)) | (1 << (b - 1)) | (1 << (c - 1)) for a, b, c in lines]


def t_values(rows, n):
    V = span2(kernel2(rows, n))
    W = kernel2(transpose2(rows, n), n)
    k = len(kernel2(rows, n))
    kT = len(W)
    out = []
    for v in V:
        imgs = []
        for w in W:
            e = 0
            for i in range(n):
                if (w >> i) & 1:
                    e |= (rows[i] & v) << (n * i)
            imgs.append(e)
        out.append(kT - rank2(imgs))
    return k, kT, V, out


def pairing_matrix(rows, a1, n):
    V = kernel2(rows, n)
    W = kernel2(transpose2(rows, n), n)
    return [sum(((w & matvec2(a1, v)).bit_count() & 1) << b for b, v in enumerate(V)) for w in W]


def part12(rng):
    print("== Part 12: homology-cohomology pairing and random signings ==")
    ok, pairs = True, 0
    for _ in range(150):
        n = 8
        a0, a1 = [0] * n, [0] * n
        for i in range(n):
            for j in rng.sample(range(n), 3):
                if rng.coin(1, 2):
                    a1[i] |= 1 << j
                else:
                    a0[i] |= 1 << j
        A = [x ^ y for x, y in zip(a0, a1)]
        for v in kernel2(A, n):
            for w in kernel2(transpose2(A, n), n):
                pairs += 1
                rdeg, cdeg, hom = [0] * n, [0] * n, 0
                for i in range(n):
                    if not (w >> i) & 1:
                        continue
                    for j in range(n):
                        if (A[i] >> j) & 1 and (v >> j) & 1:
                            rdeg[i] ^= 1
                            cdeg[j] ^= 1
                            if (a1[i] >> j) & 1:
                                hom ^= 1
                la = 0
                for i in range(n):
                    if (w >> i) & 1:
                        la ^= (a1[i] & v).bit_count() & 1
                ok &= not any(rdeg) and not any(cdeg) and hom == la
    check("E(w, v)_(ij) = w_i v_j is a Z_2-cycle and w^T A1 v = <S, E(w, v)> (150 random sparse matrices, %d kernel pairs)" % pairs, ok)

    H0, H1 = heawood_pair()
    H = to_bits(mat_add(H0, H1))
    ok = True
    for _ in range(200):
        S = [h & rng.below(1 << 7) for h in H]
        x1, x2 = rng.below(1 << 7), rng.below(1 << 7)
        Sg = [s ^ (h & ((127 & ~x2) if (x1 >> i) & 1 else x2)) for i, (s, h) in enumerate(zip(S, H))]
        M1, M2 = pairing_matrix(H, S, 7), pairing_matrix(H, Sg, 7)
        a0 = [h ^ s for h, s in zip(H, S)]
        ok &= M1 == M2 and rank2(M1) == delta2(a0, S, 7)
    check("Heawood: the pairing depends only on the cohomology class of S, and rk M(S) = Delta_F2 (200 random signings)", ok)

    ok, tested = True, 0
    for _ in range(4000):
        if tested >= 8:
            break
        A = [rng.below(16) for _ in range(4)]
        edges = [(i, j) for i in range(4) for j in range(4) if (A[i] >> j) & 1]
        if not kernel2(A, 4) or len(edges) > 11:
            continue
        tested += 1
        k, kT, V, ts = t_values(A, 4)
        total = Fraction(0)
        for mask in range(1 << len(edges)):
            S = [0] * 4
            for e_i, (i, j) in enumerate(edges):
                if (mask >> e_i) & 1:
                    S[i] |= 1 << j
            total += 2 ** (k - rank2(pairing_matrix(A, S, 4))) - 1
        lhs = total * Fraction(1, 2 ** len(edges))
        rhs = sum(Fraction(1, 2 ** (kT - tv)) for tv in ts)
        ok &= lhs == rhs
    check("random-signing lemma E_S[|ker M(S)| - 1] = sum_(v != 0) 2^-(k - t(v)) exactly (all signings of %d small graphs)" % tested, ok and tested == 8)

    k, kT, V, ts = t_values(H, 7)
    EH = sum(Fraction(1, 2 ** (kT - tv)) for tv in ts)
    check("Heawood: k = 3, t(v) = 0 for all 7 nonzero v, Z = 7/8 < 1 (so a rigid signing exists)", k == 3 and ts == [0] * 7 and EH == Fraction(7, 8))
    JA = [127 ^ h for h in H]
    kerA, kerAT = set(span2(kernel2(H, 7))), set(span2(kernel2(transpose2(H, 7), 7)))
    rows_ok = all(r in kerA for r in JA)
    cols_ok = all(c in kerAT for c in transpose2(JA, 7))
    vanish = all((h & r) == 0 for h, r in zip(H, JA))
    Vb, Wb = kernel2(H, 7), kernel2(transpose2(H, 7), 7)
    cyc = []
    for w in Wb:
        for v in Vb:
            e = 0
            for i in range(7):
                if (w >> i) & 1:
                    e |= (H[i] & v) << (7 * i)
            cyc.append(e)
    check("Heawood: J - A has rows in ker A, columns in ker A^T and vanishes on the edges, and the nine cycles E(w_a, v_b) span a space of dimension exactly 8",
          rows_ok and cols_ok and vanish and rank2(cyc) == 8)

    TC = tutte_coxeter()
    gTC = plain_girth(15, 15, [(i, j, 0) for i in range(15) for j in range(15) if (TC[i] >> j) & 1])
    k, kT, V, ts = t_values(TC, 15)
    ETC = sum(Fraction(1, 2 ** (kT - tv)) for tv in ts)
    dist = sorted((tv, sum(1 for x in ts if x == tv)) for tv in set(ts))
    w1 = sorted(set(bin(v).count("1") for v, tv in zip(V, ts) if tv == 1))
    found = None
    for _ in range(600):
        S = [r & rng.below(1 << 15) for r in TC]
        if delta2([r ^ s for r, s in zip(TC, S)], S, 15) == k:
            found = S
            break
    gsTC = None
    if found is not None:
        A0 = [[((r ^ s) >> j) & 1 for j in range(15)] for r, s in zip(TC, found)]
        A1 = [[(s >> j) & 1 for j in range(15)] for s in found]
        gsTC = odd_sign_girth(15, 15, signed_edges(A0, A1))
    check("Tutte-Coxeter graph (15 x 15, cubic, girth 8): k = 5; 21 vectors with t = 0 and 10 (weight 6) with t = 1; Z = 41/32; a random signing with Delta_F2 = 5 and g_sign >= 8 exists",
          len(TC) == 15 and gTC == 8 and k == 5 and dist == [(0, 21), (1, 10)] and w1 == [6] and ETC == Fraction(41, 32) and found is not None and gsTC >= 8,
          "t-distribution %s, rigid signing odd-sign girth %s" % (dist, gsTC))

    if found is not None:
        a2 = TC
        Vw = sorted(set(bin(x).count("1") for x in span2(kernel2(a2, 15)) + span2(kernel2(transpose2(a2, 15), 15))))
        check("rigid Tutte-Coxeter signing: every nonzero kernel vector of A or A^T has weight in [ceil(g_sign/2), floor(2m/3)] = [4, 10]",
              all(4 <= w <= 10 for w in Vw) and Vw[-1] == 10, "kernel weights %s (the upper bound 10 is attained)" % Vw)
    dist, dim_img = signing_distribution(TC, 15)
    tot = sum(dist)
    ETC2 = sum(Fraction(c * 2 ** (5 - r), tot) for r, c in enumerate(dist))
    check("uniformly random signing of the Tutte-Coxeter incidence matrix: M(S) uniform on a 16-dimensional space, P(Delta_F2 = 5) = 459/2048 and E[2^(5 - Delta)] = 73/32 = 1 + 41/32",
          dim_img == 16 and Fraction(dist[5], tot) == Fraction(459, 2048) and ETC2 == Fraction(73, 32), "distribution of Delta = 0..5: %s / 2^16" % dist)


# ---------------------------------------------------------------------------
# Part 13. Local-ring 2-group covers (Theorem F)
# ---------------------------------------------------------------------------
class GroupAlgebra2:
    def __init__(self, elems, mul):
        self.elems = elems
        self.n = len(elems)
        self.idx = {g: i for i, g in enumerate(elems)}
        self.mt = [[self.idx[mul(g, h)] for h in elems] for g in elems]
        self.e = next(i for i in range(self.n) if all(self.mt[i][j] == j for j in range(self.n)))
        self.inv = [next(j for j in range(self.n) if self.mt[i][j] == self.e) for i in range(self.n)]

    def mul(self, x, y):
        res = 0
        ylist = []
        t = y
        while t:
            low = t & -t
            ylist.append(low.bit_length() - 1)
            t ^= low
        mt = self.mt
        while x:
            low = x & -x
            row = mt[low.bit_length() - 1]
            x ^= low
            for j in ylist:
                res ^= 1 << row[j]
        return res

    def unit_inverse(self, x):
        if x.bit_count() == 1:
            return 1 << self.inv[x.bit_length() - 1]
        one = 1 << self.e
        nil = x ^ one
        res, cur, steps = one, nil, 0
        while cur:
            res ^= cur
            cur = self.mul(cur, nil)
            steps += 1
            if steps > self.n + 2:
                raise ValueError("augmentation ideal not nilpotent")
        return res

    def rho(self, X):
        """Left regular representation of a matrix over F_2[G] as bitmask rows."""
        n = self.n
        rows = [0] * (len(X) * n)
        for i, r in enumerate(X):
            for j, x in enumerate(r):
                t = x
                while t:
                    low = t & -t
                    a = low.bit_length() - 1
                    t ^= low
                    rowa = self.mt[a]
                    for h in range(n):
                        rows[i * n + rowa[h]] ^= 1 << (j * n + h)
        return rows

    def mat_mul(self, X, Y):
        out = [[0] * len(Y[0]) for _ in range(len(X))]
        for i in range(len(X)):
            for k_ in range(len(Y)):
                if X[i][k_]:
                    for j in range(len(Y[0])):
                        if Y[k_][j]:
                            out[i][j] ^= self.mul(X[i][k_], Y[k_][j])
        return out

    def mat_inverse(self, X):
        k = len(X)
        one = 1 << self.e
        aug = [list(X[i]) + [one if i == j else 0 for j in range(k)] for i in range(k)]
        for col in range(k):
            piv = next(r for r in range(col, k) if aug[r][col].bit_count() & 1)
            aug[col], aug[piv] = aug[piv], aug[col]
            u = self.unit_inverse(aug[col][col])
            aug[col] = [self.mul(u, x) if x else 0 for x in aug[col]]
            for r in range(k):
                if r != col and aug[r][col]:
                    f = aug[r][col]
                    aug[r] = [x ^ self.mul(f, y) if y else x for x, y in zip(aug[r], aug[col])]
        return [row[k:] for row in aug]


def local_ring_reduce(alg, W, B):
    """Unit-pivot elimination applied simultaneously to W = A and B = A1 (same P, Q)."""
    N0 = len(W)
    W = [list(r) for r in W]
    B = [list(r) for r in B]
    step = 0
    while step < N0:
        cand = [(W[r][c].bit_count(), r, c) for r in range(step, N0) for c in range(step, N0) if W[r][c].bit_count() & 1]
        if not cand:
            break
        _, pr, pc = min(cand)
        W[step], W[pr] = W[pr], W[step]
        B[step], B[pr] = B[pr], B[step]
        for M in (W, B):
            for r in range(N0):
                M[r][step], M[r][pc] = M[r][pc], M[r][step]
        u = alg.unit_inverse(W[step][step])
        W[step] = [alg.mul(u, x) if x else 0 for x in W[step]]
        B[step] = [alg.mul(u, x) if x else 0 for x in B[step]]
        for r in range(N0):
            if r != step and W[r][step]:
                f = W[r][step]
                W[r] = [x ^ alg.mul(f, y) if y else x for x, y in zip(W[r], W[step])]
                B[r] = [x ^ alg.mul(f, y) if y else x for x, y in zip(B[r], B[step])]
        for c in range(N0):
            if c != step and W[step][c]:
                g = W[step][c]
                for M in (W, B):
                    for r in range(N0):
                        if M[r][step]:
                            M[r][c] ^= alg.mul(M[r][step], g)
        step += 1
    return step, W, B


def part13(rng):
    print("== Part 13: local-ring F_2[G] master identity for 2-group covers ==")
    H0, H1 = heawood_pair()
    k = 3
    groups = []
    for M in (4, 8, 16):
        groups.append(("Z_%d" % M, list(range(M)), lambda x, y, M=M: (x + y) % M, 3))
    groups.append(("Z_2^3", list(range(8)), lambda x, y: x ^ y, 3))
    groups.append(("Z_2^4", list(range(16)), lambda x, y: x ^ y, 3))
    groups.append(("D_8", [(r, s) for r in range(4) for s in range(2)],
                   lambda x, y: ((x[0] + (y[0] if x[1] == 0 else -y[0])) % 4, x[1] ^ y[1]), 3))
    K8 = [(a, b, c, d) for a in range(1, 8, 2) for b in range(0, 8, 2) for c in range(0, 8, 2) for d in range(1, 8, 2)
          if (a * d - b * c) % 8 == 1]

    def mul8(X, Y):
        return ((X[0] * Y[0] + X[1] * Y[2]) % 8, (X[0] * Y[1] + X[1] * Y[3]) % 8,
                (X[2] * Y[0] + X[3] * Y[2]) % 8, (X[2] * Y[1] + X[3] * Y[3]) % 8)
    groups.append(("Gamma(2)/Gamma(8)", K8, mul8, 2))
    gen8 = [(1, 2, 0, 1), (1, 0, 2, 1), (7, 0, 0, 7)]
    closure, frontier = {(1, 0, 0, 1)}, [(1, 0, 0, 1)]
    while frontier:
        nxt = []
        for x in frontier:
            for gg in gen8:
                y = mul8(x, gg)
                if y not in closure:
                    closure.add(y)
                    nxt.append(y)
        frontier = nxt
    check("K_8 = ker(SL_2(Z/8) -> SL_2(Z/2)) has order 64 and is generated by the images of [[1,2],[0,1]], [[1,0],[2,1]] and -I (so K_8 = image of Gamma(2) = Gamma(2)/Gamma(8))",
          len(K8) == 64 and closure == set(K8))
    summary = []
    ok_all = True
    for name, elems, mul, trials in groups:
        alg = GroupAlgebra2(elems, mul)
        n = alg.n
        ok_grp = (n & (n - 1)) == 0 and all(alg.mt[alg.mt[i][j]][l] == alg.mt[i][alg.mt[j][l]] for i in range(n) for j in range(n) for l in range(0, n, max(1, n // 8)))
        nonab = any(alg.mt[i][j] != alg.mt[j][i] for i in range(n) for j in range(n))
        deltas = []
        for _ in range(trials):
            T0, T1 = zeros(7, 7), zeros(7, 7)
            for i in range(7):
                for j in range(7):
                    if H0[i][j] or H1[i][j]:
                        gbit = 1 << rng.below(n)
                        if H1[i][j]:
                            T1[i][j] = gbit
                        else:
                            T0[i][j] = gbit
            TA = [[x ^ y for x, y in zip(r0, r1)] for r0, r1 in zip(T0, T1)]
            r0b, r1b = alg.rho(T0), alg.rho(T1)
            d_direct = delta2(r0b, r1b, 7 * n)
            kdir = 7 * n - rank2(alg.rho(TA))
            steps, W, B = local_ring_reduce(alg, TA, T1)
            E = [W[r][4:] for r in range(4, 7)]
            B22 = [B[r][4:] for r in range(4, 7)]
            K = k * n
            rE = alg.rho(E)
            rB = alg.rho(B22)
            rkE = rank2(rE)
            inI = all(x.bit_count() % 2 == 0 for r in E for x in r)
            B22inv_ok = rank2(rB) == K
            schur = [b | (e << K) for b, e in zip(rB, rE)] + rE
            rkEBE = rank2(schur) - K
            f1 = K - 2 * rkE + rkEBE
            kerE = kernel2(rE, K)
            imE = transpose2(rE, K)
            BK = [matvec2(rB, v) for v in kerE]
            f2 = len(kerE) - (rank2(imE) + rank2(BK) - rank2(imE + BK))
            ok = steps == 4 and inI and B22inv_ok and d_direct == f1 == f2 and kdir == K - rkE
            if n <= 16:
                X = alg.mat_mul(alg.mat_mul(E, alg.mat_inverse(B22)), E)
                ok &= rank2(alg.rho(X)) == rkEBE
            ok_all &= ok and ok_grp
            deltas.append(d_direct)
        summary.append((name, n, 7 * n, "nonabelian" if nonab else "abelian", deltas))
    check("master identity Delta = k|G| - 2 rk(E) + rk(E B22^-1 E) = dim ker E - dim(im E cap B22 ker E), E in M_3(I_G), B22 in GL_3(F2[G]), dim ker = k|G| - rk E, on random G-lifts of the rigid Heawood pair",
          ok_all, "(group, |G|, N, type, Delta values) = %s" % summary)

    ok = True
    for M in (4, 8, 16):
        alg = GroupAlgebra2(list(range(M)), lambda x, y, M=M: (x + y) % M)
        one, g = 1 << 0, 1 << 1
        u = one ^ g
        powers = [one]
        for _ in range(M + 1):
            powers.append(alg.mul(powers[-1], u))
        for d_ in range(M + 1):
            ok &= rank2(alg.rho([[powers[d_]]])) == M - d_
        for ds in product(range(1, M + 1), repeat=3):
            E = [[powers[ds[0]], 0, 0], [0, powers[ds[1]], 0], [0, 0, powers[ds[2]]]]
            rkE = rank2(alg.rho(E))
            rkEE = rank2(alg.rho(alg.mat_mul(E, E)))
            ok &= 3 * M - 2 * rkE + rkEE == sum(max(0, 2 * x - M) for x in ds)
    check("cyclic 2-groups: rk_F2(u^d) = M - d in F2[Z_M] = F2[u]/(u^M), and for diagonal E = diag(u^d_i), B22 = I the identity gives Delta = sum max(0, 2 d_i - M)", ok)


# ---------------------------------------------------------------------------
# Part 14. Involution obstructions (Theorem G)
# ---------------------------------------------------------------------------
def odd_cycles(perm):
    seen = [False] * len(perm)
    out = []
    for i in range(len(perm)):
        if not seen[i]:
            cur, ln = i, 0
            while not seen[cur]:
                seen[cur] = True
                cur = perm[cur]
                ln += 1
            out.append(ln)
    return sum(1 for x in out if x % 2), min([x for x in out if x % 2], default=INF)


def inverse_F2(rows, n):
    aug = [rows[i] | (1 << (n + i)) for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if (aug[r] >> col) & 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(n):
            if r != col and (aug[r] >> col) & 1:
                aug[r] ^= aug[col]
    return [x >> n for x in aug]


def a0_distance(H0, col, row):
    """Length of a shortest path in the A0-graph from column `col` to row `row`."""
    adj = {}
    for i in range(7):
        for j in range(7):
            if H0[i][j]:
                adj.setdefault(("r", i), []).append(("c", j))
                adj.setdefault(("c", j), []).append(("r", i))
    dist = {("c", col): 0}
    queue, head = [("c", col)], 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for w in adj.get(u, []):
            if w not in dist:
                dist[w] = dist[u] + 1
                queue.append(w)
    return dist.get(("r", row), INF)


def perm_lift(H0, H1, perms, M):
    N = 7 * M
    a0, a1 = [0] * N, [0] * N
    for i in range(7):
        for j in range(7):
            if H0[i][j]:
                for e in range(M):
                    a0[i * M + e] |= 1 << (j * M + e)
            if H1[i][j]:
                p = perms[i]
                for e in range(M):
                    a1[i * M + e] |= 1 << (j * M + p[e])
    return a0, a1


def part14(rng):
    print("== Part 14: involution obstructions (cycle parity, Smith-Gysin) ==")
    ok = True
    for _ in range(30):
        pi = rng.perm(11)
        P = [1 << pi[i] for i in range(11)]
        A = [(1 << i) ^ P[i] for i in range(11)]
        while True:
            G = [rng.below(1 << 11) for _ in range(11)]
            if rank2(G) == 11:
                break

        def left(Gm, X):
            out = []
            for g in Gm:
                v = 0
                for j in range(11):
                    if (g >> j) & 1:
                        v ^= X[j]
                out.append(v)
            return out
        nodd, _ = odd_cycles(pi)
        I0 = [1 << i for i in range(11)]
        ok &= delta2(I0, P, 11) == nodd and delta2(left(G, I0), left(G, P), 11) == nodd
    check("Delta_F2(I, P_pi) = number of odd cycles of pi, and Delta(G A0, G A1) = Delta(A0, A1) for invertible G (30 random permutations of 11 points)", ok)

    H0, H1 = heawood_pair()
    h0b = to_bits(H0)
    inv = inverse_F2(h0b, 7)
    Cblock = [[(inv[i] >> j) & 1 for j in range(3)] for i in range(3)]
    hdist = [a0_distance(H0, b, b) for b in range(3)]
    A0inv_paper = [[1, 0, 0, 1, 1, 1, 0], [0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 1, 1, 0, 1], [1, 1, 0, 0, 1, 1, 1],
                   [0, 1, 1, 1, 1, 0, 1], [1, 1, 1, 0, 1, 1, 1], [1, 0, 1, 0, 0, 1, 0]]
    prod_ok = all(sum(H0[i][l] * A0inv_paper[l][j] for l in range(7)) % 2 == int(i == j) for i in range(7) for j in range(7))
    paths = [[("c", 0), ("r", 6), ("c", 6), ("r", 3), ("c", 3), ("r", 0)], [("c", 1), ("r", 5), ("c", 6), ("r", 6), ("c", 2), ("r", 1)],
             [("c", 2), ("r", 1), ("c", 4), ("r", 3), ("c", 3), ("r", 2)]]

    def is_even_edge(a, b):
        (ta, xa), (tb, xb) = a, b
        if ta == tb:
            return False
        i, j = (xa, xb) if ta == "r" else (xb, xa)
        return H0[i][j] == 1
    paths_ok = all(all(is_even_edge(pth[t], pth[t + 1]) for t in range(5)) for pth in paths)
    check("Heawood signing: A0 is invertible over F2 with the displayed inverse, the 3 x 3 block of A0^-1 on the A1-positions is I_3, the A0-distance from column b to row b is 5 (b = 0, 1, 2), and the three displayed even paths are valid",
          rank2(h0b) == 7 and Cblock == identity(3) and hdist == [5, 5, 5] and prod_ok and paths_ok
          and [[(r >> j) & 1 for j in range(7)] for r in inv] == A0inv_paper, "distances %s" % hdist)

    ok, tested_cp, nontrivial_cp = True, 0, 0
    for trial in range(40):
        n_, q_ = 6, rng.randint(1, 4)
        while True:
            Ab = [rng.below(1 << n_) for _ in range(n_)]
            if rank2(Ab) == n_:
                break
        ell = rng.randint(1, 3)
        cols = rng.sample(range(n_), ell)
        rws = [rng.below(n_) for _ in range(ell)]
        a0 = list(Ab)
        a1 = [0] * n_
        for i_b, j_b in zip(rws, cols):
            a0[i_b] &= ~(1 << j_b)
            a1[i_b] |= 1 << j_b
        if rank2(a0) != n_:
            continue
        pis = [rng.perm(q_) for _ in range(ell)]
        L0, L1 = [0] * (n_ * q_), [0] * (n_ * q_)
        for i in range(n_):
            for j in range(n_):
                if (a0[i] >> j) & 1:
                    for e in range(q_):
                        L0[i * q_ + e] |= 1 << (j * q_ + e)
        for bidx, (i_b, j_b) in enumerate(zip(rws, cols)):
            for y in range(q_):
                L1[i_b * q_ + pis[bidx][y]] |= 1 << (j_b * q_ + y)
        a0inv = inverse_F2(a0, n_)
        Cm = [[(a0inv[cols[a]] >> rws[b]) & 1 for b in range(ell)] for a in range(ell)]
        Dm = [0] * (ell * q_)
        for a in range(ell):
            for b in range(ell):
                if Cm[a][b]:
                    for y in range(q_):
                        Dm[a * q_ + pis[b][y]] ^= 1 << (b * q_ + y)
        Id = [1 << i for i in range(ell * q_)]
        ok &= delta2(L0, L1, n_ * q_) == delta2(Id, Dm, ell * q_)
        tested_cp += 1
        nontrivial_cp += Cm != identity(ell)
    check("cycle parity (a): for random invertible binary A0 (6 x 6), up to three odd positions in distinct columns and random permutations, Delta_F2(lift) = Delta_F2(I, D) with D_ab = C[a,b] P_(pi_b)",
          ok and tested_cp >= 20 and nontrivial_cp >= 10, "%d lifts, %d with C != I" % (tested_cp, nontrivial_cp))

    S4 = list(permutations(range(4)))
    idx4 = {g: i for i, g in enumerate(S4)}
    ok, zero_cnt, girth_rows = True, 0, []
    for t in ((1, 0, 3, 2), (1, 0, 2, 3)):
        for trial in range(12):
            ss = [rng.choice(S4) for _ in range(3)]
            perms = [[idx4[compose(compose(s, e), t)] for e in S4] for s in ss] + [list(range(24))] * 4
            pred = sum(odd_cycles(perms[b])[0] for b in range(3))
            a0, a1 = perm_lift(H0, H1, perms, 24)
            d = delta2(a0, a1, 168)
            ok &= d == pred
            zero_cnt += pred == 0
            if trial < 2:
                A0 = [[(r >> j) & 1 for j in range(168)] for r in a0]
                A1 = [[(r >> j) & 1 for j in range(168)] for r in a1]
                g = odd_sign_girth(168, 168, signed_edges(A0, A1))
                lmins = [odd_cycles(perms[b])[1] for b in range(3)]
                ok &= all(lm == INF or lm * (hdist[b] + 1) >= g for b, lm in enumerate(lmins))
                ok &= g == INF or d * g <= 24 * sum(x + 1 for x in hdist)
                girth_rows.append((d, g))
    check("S4 two-sided translation lifts x -> s_b x t (t a double transposition or a transposition; N = 168): Delta_F2 = sum_b #odd cycles(P_b); l_min,odd (h_b + 1) >= g_sign and Delta g_sign <= M sum_b (h_b + 1)",
          ok and zero_cnt >= 4, "%d of 24 lifts have Delta = 0; (Delta, g_sign) samples %s" % (zero_cnt, [(d_, "inf" if g_ == INF else g_) for d_, g_ in girth_rows]))

    A5 = [p for p in permutations(range(5)) if sign_perm(p) == 1]
    idx5 = {g: i for i, g in enumerate(A5)}
    t5 = (1, 0, 3, 2, 4)
    ok, res = True, []
    for _ in range(3):
        ss = [rng.choice(A5) for _ in range(3)]
        perms = [[idx5[compose(compose(s, e), t5)] for e in A5] for s in ss] + [list(range(60))] * 4
        pred = sum(odd_cycles(perms[b])[0] for b in range(3))
        a0, a1 = perm_lift(H0, H1, perms, 60)
        d = delta2(a0, a1, 420)
        kk = 420 - rank2([x ^ y for x, y in zip(a0, a1)])
        ok &= d == pred
        res.append((d, kk))
    check("A5 involution lifts (|G| = 60, |cl(t)| = 15, N = 420): Delta_F2 = sum_b #odd cycles(P_b)", ok and len(A5) == 60, "(Delta, k) = %s" % res)

    ok, vals = True, []
    for M in range(2, 10):
        B0, B1 = cyclic_lift(H0, H1, M)
        d = delta2(to_bits(B0), to_bits(B1), 7 * M)
        ok &= d == (3 if M % 2 else 0)
        vals.append(d)
    check("cyclic Z_M-lifts of the signed Heawood pair: Delta_F2 = 3 for odd M and 0 for even M (M = 2..9)", ok, "values %s" % vals)

    def free_involution_data(nv, edges, phiV):
        ne = len(edges)
        eidx = {e: i for i, e in enumerate(edges)}
        phiE = []
        for u, w in edges:
            pu, pw = phiV[u], phiV[w]
            pe = (pu, pw) if (pu, pw) in eidx else (pw, pu)
            phiE.append(eidx[pe])
        bd = [0] * ne
        for i, (u, w) in enumerate(edges):
            bd[i] = (1 << u) | (1 << w)
        connected = rank2(bd) == nv - 1
        no_fixed = all(phiE[i] != i for i in range(ne)) and all(phiV[v] != v for v in range(nv))
        bdT = transpose2(bd, nv)
        H1b = kernel2(bdT, ne)

        def phi_e(x):
            out = 0
            for i in range(ne):
                if (x >> i) & 1:
                    out |= 1 << phiE[i]
            return out

        def phi_v(x):
            out = 0
            for v in range(nv):
                if (x >> v) & 1:
                    out |= 1 << phiV[v]
            return out
        rkH = rank2([h ^ phi_e(h) for h in H1b])
        aH = len(H1b) - 2 * rkH
        rkB = rank2([b ^ phi_v(b) for b in bd])
        aB = rank2(bd) - 2 * rkB
        piv = {}
        basis = list(H1b)
        pivcols = []
        rref = list(basis)
        for r in range(len(rref)):
            x = rref[r]
            c = x.bit_length() - 1
            pivcols.append(c)
            for r2 in range(len(rref)):
                if r2 != r and (rref[r2] >> c) & 1:
                    rref[r2] ^= x
        dim = len(rref)
        Trows = [0] * dim
        for j in range(dim):
            img = phi_e(rref[j])
            for i, pc in enumerate(pivcols):
                if (img >> pc) & 1:
                    Trows[i] |= 1 << j
        I0 = [1 << i for i in range(dim)]
        dl = delta2(I0, Trows, dim)
        return connected and no_fixed, dim, dim - rkH, aB, aH, dl

    ok, covers = True, 0
    K4 = list(combinations(range(4), 2))
    for sg in product((0, 1), repeat=6):
        edges = []
        for (u, w), s in zip(K4, sg):
            edges.append((u, w + 4 * s))
            edges.append((u + 4, w + 4 * (1 - s)))
        phiV = [(v + 4) % 8 for v in range(8)]
        good, dim, kerdim, aB, aH, dl = free_involution_data(8, edges, phiV)
        bdmask = [(1 << u) | (1 << w) for u, w in edges]
        if rank2(bdmask) != 7:
            continue
        covers += 1
        ok &= good and dim == 5 and aB == 1 and aH == 1 and dl == 1 and kerdim == 3
    check("Smith-Gysin collapse on all connected double covers of K4 (free involution): a(B_0) = a(H_1) = 1, Delta_F2(I, phi_*) = 1, dim H_1 = 5", ok and covers == 56,
          "%d connected covers" % covers)

    ok, rows = True, []
    for m in (4, 6, 8, 14, 20):
        nv = 2 * m
        es = set()
        for i in range(nv):
            u, w = i, (i + 1) % nv
            es.add((min(u, w), max(u, w)))
        for kk in range(m // 2):
            u1, v1 = 2 * kk, (2 * kk + 3) % nv
            u2, v2 = (u1 + m) % nv, (v1 + m) % nv
            es.add((min(u1, v1), max(u1, v1)))
            es.add((min(u2, v2), max(u2, v2)))
        edges = sorted(es)
        phiV = [(v + m) % nv for v in range(nv)]
        good, dim, kerdim, aB, aH, dl = free_involution_data(nv, edges, phiV)
        ok &= good and len(edges) == 3 * m and dim == m + 1 and kerdim == m // 2 + 1 and aH == 1 and dl == 1 and aB == 1
        rows.append((nv, dim, kerdim, dl))
    check("cubic graphs on 2m vertices with a free involution: dim ker(phi_* + I) = (dim H_1 + 1)/2 grows linearly while Delta_F2(I, phi_*) = 1",
          ok, "(|V|, dim H_1, dim ker(phi_*+I), Delta) = %s" % rows)

    K4e = list(combinations(range(4), 2))
    two = [(u, w) for u, w in K4e] + [(u + 4, w + 4) for u, w in K4e]
    good2, dim2, _, _, _, dl2 = free_involution_data(8, two, [(v + 4) % 8 for v in range(8)])
    ladder = [(0, 3), (1, 4), (2, 5), (0, 1), (1, 2), (3, 4), (4, 5)]
    goodL, dimL, _, _, _, dlL = free_involution_data(6, ladder, [3, 4, 5, 0, 1, 2])
    check("hypotheses of the Smith-Gysin collapse are needed: K4 + K4 with the swap (disconnected) has dim H_1 = 6 and Delta = 0; the 3-rung ladder with x_i <-> y_i (inverted rungs) has dim H_1 = 2 and Delta = 2",
          not good2 and dim2 == 6 and dl2 == 0 and not goodL and dimL == 2 and dlL == 2)


# ---------------------------------------------------------------------------
def main():
    problems = self_audit()
    if not check("self-audit: no float/complex literals or names, no true division, no negative powers, imports restricted to %s" % (ALLOWED_IMPORTS,),
                 not problems, "; ".join(problems[:5])):
        print("aborting")
        sys.exit(1)
    rng = Rng(20261217)
    part1(rng)
    part2(rng)
    part3()
    part4(rng)
    part5(rng)
    part6(rng)
    part7(rng)
    part8(rng)
    part9(rng)
    part10(rng)
    part11(rng)
    part12(rng)
    part13(rng)
    part14(rng)
    failed = [name for name, ok in RESULTS if not ok]
    if failed:
        print("FAILED %d of %d checks" % (len(failed), len(RESULTS)))
        for name in failed:
            print("   - " + name)
        sys.exit(1)
    print("ALL %d CHECKS PASSED (exact arithmetic only, zero floating point)" % len(RESULTS))
    sys.exit(0)


if __name__ == "__main__":
    main()
