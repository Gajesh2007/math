"""Exact verification script for the paper

    Exact Regrading Linear Programs and Fano Laws on M_3(F_3), Nonlinear
    Pluecker Packing on 26 Ternary Projections, and Non-Convolution Indirect
    Addressing.

Pure Python standard library.  All arithmetic is exact: int, bool,
fractions.Fraction, and elements a + b*sqrt(2) with rational a, b (all prices
lie in Z[sqrt 2]) stored as pairs, whose signs are decided exactly by
comparing squares.  Before doing anything else the script audits its own
source text and syntax tree: it rejects
floating-point and complex literals, the true-division, floor-division and power
operators, the names float, complex, round, pow, eval, exec, compile and
__import__, every import outside a small whitelist, and, as plain text, the
slash character and the double-star character pair.

Run:   python3 -B -W error verify.py      (exit status 0 iff every check passes)

Section tags refer to Appendix A ("The verification script") of the paper.
"""

import ast
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt
from collections import Counter

Fr = Fraction
PASSED = [0]


def ok(cond, msg):
    if not cond:
        print("CHECK FAILED: " + msg)
        sys.stdout.flush()
        sys.exit(1)
    PASSED[0] += 1


check = ok


def say(msg):
    print(msg)
    sys.stdout.flush()


def section(title):
    say("")
    say("== " + title)


# ---------------------------------------------------------------------------
# [0] self-audit of this file
# ---------------------------------------------------------------------------

ALLOWED_FROM = {
    "fractions": {"Fraction"},
    "itertools": {"combinations", "product"},
    "math": {"comb", "gcd", "isqrt"},
    "collections": {"Counter"},
}
ALLOWED_PLAIN = {"ast", "sys"}
FORBIDDEN_NAMES = {"float", "complex", "round", "pow", "eval", "exec", "compile", "__import__"}


def self_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    ok(chr(47) not in src, "the slash character does not occur anywhere in the source")
    ok(chr(42) + chr(42) not in src, "the double-star pair does not occur anywhere in the source")
    tree = ast.parse(src)
    banned_ops = (ast.Div, ast.FloorDiv, ast.Pow)
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant):
            ok(type(node.value).__name__ not in ("float", "complex"),
               "floating or complex literal at line %d" % getattr(node, "lineno", -1))
        if isinstance(node, (ast.BinOp, ast.AugAssign)):
            ok(not isinstance(node.op, banned_ops), "banned arithmetic operator at line %d" % node.lineno)
        if isinstance(node, ast.Name):
            ok(node.id not in FORBIDDEN_NAMES, "forbidden name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute):
            ok(node.attr not in FORBIDDEN_NAMES, "forbidden attribute %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in ALLOWED_PLAIN, "forbidden import %s" % alias.name)
        if isinstance(node, ast.ImportFrom):
            ok(node.module in ALLOWED_FROM, "forbidden import from %s" % node.module)
            for alias in node.names:
                ok(alias.name in ALLOWED_FROM[node.module], "forbidden name %s from %s" % (alias.name, node.module))
    say("[0] self-audit passed: %d syntax nodes; no floats, no slash, no double star, "
        "no division or power operators, restricted imports" % nodes)


# ---------------------------------------------------------------------------
# exact helpers
# ---------------------------------------------------------------------------

def inv(b):
    b = Fr(b)
    ok(b != 0, "inverse of zero")
    return Fr(b.denominator, b.numerator)


def q(a, b):
    """exact quotient of two rationals, written without the division operator"""
    return Fr(a) * inv(b)


def idiv(a, b):
    """floor quotient of integers"""
    return divmod(a, b)[0]


def ipow(base, e):
    ok(e >= 0, "ipow exponent")
    r = 1
    for _ in range(e):
        r *= base
    return r


def ceil_log2(n):
    """least c >= 0 with 2^c >= n (n >= 1)"""
    ok(n >= 1, "ceil_log2 domain")
    c = 0
    while (1 << c) < n:
        c += 1
    return c


def floor_log2(n):
    ok(n >= 1, "floor_log2 domain")
    return n.bit_length() - 1


def popcount(x):
    return bin(x).count("1")


def dec(fr, digits):
    """truncated decimal string of a nonnegative rational (integer arithmetic only)"""
    fr = Fr(fr)
    ok(fr >= 0, "dec domain")
    scale = ipow(10, digits)
    qq = idiv(fr.numerator * scale, fr.denominator)
    ip, fp = divmod(qq, scale)
    return "%d.%0*d" % (ip, digits, fp)


# elements a + b sqrt2 of Q(sqrt2) as pairs of Fractions
def r2(a, b=0):
    return (Fr(a), Fr(b))


def r2add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def r2sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def r2scale(k, x):
    return (k * x[0], k * x[1])


def r2sign(x):
    a, b = x
    if a >= 0 and b >= 0:
        return 0 if (a == 0 and b == 0) else 1
    if a <= 0 and b <= 0:
        return -1
    if a > 0:      # b < 0: compare a^2 with 2 b^2
        return 1 if a * a > 2 * b * b else (-1 if a * a < 2 * b * b else 0)
    return 1 if 2 * b * b > a * a else (-1 if 2 * b * b < a * a else 0)


def r2lt(x, y):
    return r2sign(r2sub(y, x)) > 0


def sign3(a, b, c):
    """exact sign of a + b sqrt2 + c sqrt3 for rationals a, b, c"""
    u = r2(a, b)
    su = r2sign(u)
    c = Fr(c)
    sv = 1 if c > 0 else (-1 if c < 0 else 0)
    if su == 0:
        return sv
    if sv == 0 or su == sv:
        return su
    usq = (u[0] * u[0] + 2 * u[1] * u[1], 2 * u[0] * u[1])
    dd = r2sign(r2sub(usq, r2(3 * c * c)))
    if dd > 0:
        return su
    if dd < 0:
        return sv
    return 0


def dec_surd(a, b, c, digits):
    """truncated decimal of a + b sqrt2 + c sqrt3 (integers a, b, c, result >= 0), via isqrt"""
    scale = ipow(10, digits)

    def floor_mul(k, n):          # floor(k * sqrt(n) * scale) for integers k, n >= 0
        if k >= 0:
            return isqrt(n * k * k * scale * scale)
        t = isqrt(n * k * k * scale * scale)
        return -t if t * t == n * k * k * scale * scale else -t - 1
    lo = a * scale + floor_mul(b, 2) + floor_mul(c, 3)    # within 2 units of the truth
    ip, fp = divmod(lo, scale)
    return "%d.%0*d" % (ip, digits, fp)


# ===========================================================================
# PART I.  Placements on M_3(F_3): shells, characters, shell linear programs,
#          the Fano law, exterior powers, coset metrics, monoid modules
# ===========================================================================

def rank_mod3(rows):
    M = [list(r) for r in rows]
    nr = len(M)
    nc = len(M[0]) if nr else 0
    r = 0
    for c in range(nc):
        piv = None
        for i in range(r, nr):
            if M[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        iv = 1 if M[r][c] % 3 == 1 else 2
        M[r] = [(x * iv) % 3 for x in M[r]]
        for i in range(nr):
            if i != r and M[i][c] % 3:
                f = M[i][c]
                M[i] = [(a - f * b) % 3 for a, b in zip(M[i], M[r])]
        r += 1
    return r


ALL9 = list(product(range(3), repeat=9))          # 3x3 matrices over F_3, row major
RK = {z: rank_mod3([z[0:3], z[3:6], z[6:9]]) for z in ALL9}
V = [0, 0, 0, 0]
for _z in ALL9:
    V[RK[_z]] += 1


def sub9(x, y):
    return tuple((a - b) % 3 for a, b in zip(x, y))


def add9(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def part1_shells():
    section("[I.1] rank shells and characters of the rank graphs on M_3(F_3)")
    ok(len(ALL9) == 19683 and V == [1, 338, 8112, 11232], "shell sizes 1, 338, 8112, 11232")
    # eigenvalue of the rank-r Cayley graph on the character of a matrix Y of rank h:
    # lambda_r(h) = sum over rank-r z of omega^{<Y,z>};  representatives Y = diag(1..1,0..0)
    lam = {}
    for r in (1, 2, 3):
        cnt = {1: [0, 0, 0], 2: [0, 0, 0], 3: [0, 0, 0]}
        for z in ALL9:
            if RK[z] == r:
                t1 = z[0] % 3
                t2 = (z[0] + z[4]) % 3
                t3 = (z[0] + z[4] + z[8]) % 3
                cnt[1][t1] += 1
                cnt[2][t2] += 1
                cnt[3][t3] += 1
        for h in (1, 2, 3):
            ok(cnt[h][1] == cnt[h][2], "character sums are real")
            lam[(r, h)] = cnt[h][0] - cnt[h][1]
        lam[(r, 0)] = V[r]
    ok([lam[(1, h)] for h in range(4)] == [338, 95, 14, -13], "lambda_1 row")
    ok([lam[(2, h)] for h in range(4)] == [8112, 336, -69, 39], "lambda_2 row")
    ok([lam[(3, h)] for h in range(4)] == [11232, -432, 54, -27], "lambda_3 row")
    # orthogonality sanity check: sum over all z of the character equals |G| [Y = 0]
    for h in (1, 2, 3):
        ok(1 + sum(lam[(r, h)] for r in (1, 2, 3)) == 0, "character orthogonality h=%d" % h)
    rat = [q(Fr(V[3] - lam[(3, h)], V[3]), Fr(V[1] - lam[(1, h)], V[1])) for h in (1, 2, 3)]
    ok(rat == [Fr(13, 9), Fr(299, 288), Fr(139, 144)], "one-dimensional kernel ratios 13 over 9, 299 over 288, 139 over 144")
    ok(max(rat) == Fr(13, 9), "every one-dimensional squared kernel has M3 at most 13 over 9 times M1")
    for h in (1, 2, 3):
        ok(lam[(1, h)] < V[1], "lambda_1(h) < v_1 for h >= 1 (rank-one graph connected)")
    say("  shells %s; lambda_r(h) rows %s, %s, %s; kernel ratios %s"
        % (V, [lam[(1, h)] for h in range(4)], [lam[(2, h)] for h in range(4)],
           [lam[(3, h)] for h in range(4)], ", ".join(str(x) for x in rat)))
    return lam


# ---------------------------------------------------------------------------
# shell histograms of two-ray families and the regrading constraints
# ---------------------------------------------------------------------------

def chain_hist(m, u, e):
    """shell r: total mass u[r] on the extreme pair {0,m}, total mass e[r] on each link {t-1,t};
    diagonal masses fill every row up to a common score marginal p."""
    hist = {r: Counter() for r in (1, 2, 3)}
    for r in (1, 2, 3):
        hist[r][(0, m)] += u[r] * Fr(1, 2)
        hist[r][(m, 0)] += u[r] * Fr(1, 2)
        for t in range(1, m + 1):
            hist[r][(t - 1, t)] += e[r] * Fr(1, 2)
            hist[r][(t, t - 1)] += e[r] * Fr(1, 2)
    p_end = max(abs(u[r]) + abs(e[r]) for r in (1, 2, 3))
    p_mid = max(abs(e[r]) for r in (1, 2, 3))
    p = {t: (p_end if t in (0, m) else p_mid) for t in range(m + 1)}
    for r in (1, 2, 3):
        rows = Counter()
        for (a, b), v in hist[r].items():
            if a != b:
                rows[a] += v
        for t in range(m + 1):
            hist[r][(t, t)] += p[t] - rows[t]
    return hist, p


def check_histogram(m, hist, p):
    for r in (1, 2, 3):
        rows = Counter()
        for (a, b), v in hist[r].items():
            ok(0 <= a <= m and 0 <= b <= m, "histogram support")
            ok(v >= 0, "nonnegative histogram mass")
            ok(hist[r].get((b, a), 0) == v, "symmetric histogram")
            rows[a] += v
        for t in range(m + 1):
            ok(rows[t] == p[t], "marginal of shell %d at score %d" % (r, t))


def moments(hist, phi):
    M, H = {}, {}
    for r in (1, 2, 3):
        mm = Fr(0)
        hh = Fr(0)
        for (a, b), v in hist[r].items():
            dd = phi[a] - phi[b]
            mm += v * dd * dd
            if dd != 0:
                hh += v
        M[r] = mm
        H[r] = hh
    return M, H


def all_regradings(m, K):
    for c in product(range(K + 1), repeat=m):
        if any(c):
            phi = [0] * (m + 1)
            for s in range(1, m + 1):
                phi[s] = phi[s - 1] + c[s - 1]
            yield c, phi


def lp_ok(M, H, kb, kf):
    b = M[1] + M[2] - M[3]
    f = 2 * M[1] - M[2]
    return b >= 0 and f >= 0 and H[2] <= kb * b + kf * f


def form_value(form, M, H):
    alpha, beta = form
    return sum(alpha[r] * M[r] + beta[r] * H[r] for r in (1, 2, 3))


ZERO3 = {1: 0, 2: 0, 3: 0}
FORM_B = ({1: 1, 2: 1, 3: -1}, ZERO3)                  # b = M1 + M2 - M3 >= 0
FORM_F = ({1: 2, 2: -1, 3: 0}, ZERO3)                  # f = 2 M1 - M2 >= 0


def form_g(kb, kf):                                    # kb b + kf f - H2 >= 0
    return ({1: kb + 2 * kf, 2: kb - kf, 3: -kb}, {1: 0, 2: -1, 3: 0})


def form_h3(k3):                                       # k3 (3 M1 - M3) - H3 >= 0
    return ({1: 3 * k3, 2: 0, 3: -k3}, {1: 0, 2: 0, 3: -1})


def two_ray_ok(m, u, e, form):
    """Lemma (two-ray certificate): for a regrading with support size s one has M_r = u_r C^2 + e_r Q and
    H_r = u_r + e_r s, where (C^2, Q) lies in the region P_s = conv{(s,s),(s^2,s)} + cone{(1,1),(s,1)}.
    A linear constraint holds on every regrading if it holds at both vertices and on both rays."""
    alpha, beta = form
    A = sum(alpha[r] * u[r] for r in (1, 2, 3))
    B = sum(alpha[r] * e[r] for r in (1, 2, 3))
    for s in range(1, m + 1):
        cst = sum(beta[r] * (u[r] + e[r] * s) for r in (1, 2, 3))
        if not (A * s + B * s + cst >= 0 and A * s * s + B * s + cst >= 0 and A + B >= 0 and A * s + B >= 0):
            return False
    return True


def region_contains(c):
    """the point (C^2, Q) of an integer regrading lies in P_s"""
    s = sum(1 for t in c if t)
    C = sum(c)
    Q = sum(t * t for t in c)
    return s >= 1 and Q >= s and C * C >= Q and C * C <= s * Q


def fam_F(m, kb, kf):
    kb, kf = Fr(kb), Fr(kf)
    K = kb + 2 * kf
    eps = q(2 * (m + 1), m * K)
    u = {1: 1 - q(eps, m), 2: Fr(2), 3: 3 - q(2, kb * m * m)}
    e = {1: eps, 2: Fr(0), 3: Fr(0)}
    return u, e


def fam_B(m, kf):
    kf = Fr(kf)
    eps = q(m + 1, m * kf)
    u1 = 1 - q(1, m * kf)
    return {1: u1, 2: Fr(2), 3: u1 + 2}, {1: eps, 2: Fr(0), 3: eps}


def fam_H3(m, k3):
    k3 = Fr(k3)
    h3 = q(3 * m * k3, m + 1)
    h1 = q(m * k3 - 1, m + 1)
    h2 = 2 * h1 + q(2, m)
    return {1: h1, 2: h2, 3: h3}, {1: Fr(1), 2: Fr(0), 3: Fr(0)}


def family_ratio(m, u, e):
    return q(u[3] * m * m + e[3] * m, u[1] * m * m + e[1] * m)


def validate_family(m, u, e, forms, K_direct):
    """histogram validity, two-ray certificate for all regradings, and direct check on a box"""
    hist, p = chain_hist(m, u, e)
    check_histogram(m, hist, p)
    for fm in forms:
        ok(two_ray_ok(m, u, e, fm), "two-ray certificate m=%d" % m)
    n = 0
    if K_direct:
        for c, phi in all_regradings(m, K_direct):
            ok(region_contains(c), "regrading lies in its region P_s")
            M, H = moments(hist, phi)
            for fm in forms:
                ok(form_value(fm, M, H) >= 0, "constraint on regrading c=%s" % (c,))
            n += 1
    M, H = moments(hist, list(range(m + 1)))
    ok(q(M[3], M[1]) == family_ratio(m, u, e), "closed-form ratio")
    return hist, M, H, n


def value_formula(m, kb, kf):
    t = max(Fr(kb), Fr(kf) + Fr(1, m * m))
    return 3 - q(2, m * m * t), t


def part1_lp():
    section("[I.2] shell linear programs: exact values (Theorem 1 and its general form)")
    # pointwise inequality behind the dual certificate: (i-j)^2 <= m^2 [i != j] on {0..m}
    for m in range(1, 65):
        for i in range(m + 1):
            for j in range(m + 1):
                ok((i - j) * (i - j) <= m * m * (1 if i != j else 0), "pointwise square bound")
    # Theorem 1: kappa = (268, 100)
    for m in range(1, 65):
        u, e = fam_F(m, 268, 100)
        hist, M, H, n = validate_family(m, u, e, [FORM_B, FORM_F, form_g(268, 100)], 3 if m <= 4 else 0)
        b = M[1] + M[2] - M[3]
        f = 2 * M[1] - M[2]
        ok(q(M[3], M[1]) == 3 - Fr(1, 134 * m * m), "Theorem 1 primal value m=%d" % m)
        ok(f == 0 and M[2] == m * m * H[2] and H[2] == 268 * b, "dual chain tight m=%d" % m)
        ok(268 * m * m >= 100 * m * m + 1, "multiplier 168 m^2 - 1 on f is nonnegative")
        if m <= 4:
            say("  m=%d: value 3 - 1 over (134 m^2) = %s ; %d regradings in the box {0..3}^m checked directly"
                % (m, 3 - Fr(1, 134 * m * m), n))
    ok([3 - Fr(1, 134 * m * m) for m in (1, 2, 3, 4)] == [Fr(401, 134), Fr(1607, 536), Fr(3617, 1206), Fr(6431, 2144)],
       "Theorem 1 table")
    say("  Theorem 1 certified for every m <= 64 (histograms, two-ray certificates, tight dual chain)")
    # general exact value for min(kb, kf) >= 1
    grid = [Fr(1), Fr(3, 2), Fr(2), Fr(11, 5), Fr(5, 2), Fr(3), Fr(7), Fr(100), Fr(268)]
    cnt = 0
    for m in range(1, 9):
        for kb in grid:
            for kf in grid:
                val, t = value_formula(m, kb, kf)
                if t == kb:
                    u, e = fam_F(m, kb, kf)
                else:
                    u, e = fam_B(m, kf)
                validate_family(m, u, e, [FORM_B, FORM_F, form_g(kb, kf)], 2 if m <= 3 else 0)
                ok(family_ratio(m, u, e) == val, "exact value formula m=%d" % m)
                cnt += 1
    say("  exact value 3 - 2 over (m^2 max(kb, kf + 1 over m^2)) attained on %d grid points with min(kb,kf) >= 1" % cnt)


def part1_nogo():
    section("[I.3] the H2-shaped no-go theorem, its sign condition, and H3-shaped inputs")
    # the range-one data point: d^2(x,y) = rank of the first two rows of x - y
    E = {1: 0, 2: 0, 3: 0}
    for z in ALL9:
        r = RK[z]
        if r:
            E[r] += rank_mod3([z[0:3], z[3:6]])
    Mp = {r: Fr(E[r], V[r]) for r in (1, 2, 3)}
    ok((Mp[1], Mp[2], Mp[3]) == (Fr(12, 13), Fr(22, 13), Fr(2)), "range-one data point: shell means 12 over 13, 22 over 13, 2")
    bp = Mp[1] + Mp[2] - Mp[3]
    fp = 2 * Mp[1] - Mp[2]
    ok(bp == Fr(8, 13) and fp == Fr(2, 13) and q(Mp[3], Mp[1]) == Fr(13, 6), "data point b, f and ratio 13 over 6")
    ok(q(Mp[3], bp + fp) == Fr(13, 5), "data point: H3 over Delta = 13 over 5")
    # admissibility: H2 <= kb b + kf f at the data point iff 8 kb + 2 kf >= 22
    for kb in [Fr(x, 4) for x in range(-8, 30)]:
        for kf in [Fr(x, 2) for x in range(-10, 40)]:
            ok((Mp[2] <= kb * bp + kf * fp) == (8 * kb + 2 * kf >= 22), "admissibility equivalence")
    floors = {}
    for m in range(1, 33):
        sig = Fr(11, 5) + Fr(1, 5 * m * m)
        tau = Fr(11, 5) - Fr(4, 5 * m * m)
        floor = 3 - Fr(10, 11 * m * m + 1)
        floors[m] = floor
        ok(8 * sig + 2 * tau == 22 and sig == tau + Fr(1, m * m), "extremal constants on the boundary")
        ok(3 - q(2, m * m * sig) == floor and 3 - q(2, m * m * tau + 1) == floor, "floor identities")
        ok(value_formula(m, sig, tau)[0] == floor, "exact value at the extremal constants")
        for u, e in (fam_F(m, sig, tau), fam_B(m, tau)):
            validate_family(m, u, e, [FORM_B, FORM_F, form_g(sig, tau)], 3 if m <= 3 else 0)
            ok(family_ratio(m, u, e) == floor, "extremal primal value m=%d" % m)
    ok([floors[m] for m in (1, 2, 3, 4)] == [Fr(13, 6), Fr(25, 9), Fr(29, 10), Fr(521, 177)], "floor table")
    say("  floors 3 - 10 over (11 m^2 + 1): %s (m = 1..4), attained at kappa* = (11 over 5 + 1 over 5m^2, 11 over 5 - 4 over 5m^2)"
        % ", ".join(str(floors[m]) for m in (1, 2, 3, 4)))
    # coverage of the admissible half-plane
    tested = 0
    kfs = [Fr(-5, 7), Fr(-1, 2), Fr(0), Fr(1, 3), Fr(1), Fr(7, 5), Fr(2), Fr(11, 5), Fr(3), Fr(7), Fr(20)]
    for m in range(1, 11):
        tau = Fr(11, 5) - Fr(4, 5 * m * m)
        floor = floors[m]
        for kf in kfs + [Fr(-1), Fr(-13), Fr(50)]:
            kbmin = q(22 - 2 * kf, 8)
            for kb in (kbmin, kbmin + Fr(1, 3), kbmin + 5):
                K = kb + 2 * kf
                if m >= 2 and kf >= Fr(-5, 7):
                    ok(K >= q(2 * (m + 1), m * m), "kf >= -5 over 7 forces K >= 2(m+1) over m^2 on the admissible set")
                if not (m == 1 or kf >= tau or K >= q(2 * (m + 1), m * m)):
                    continue
                if kf >= tau:
                    u, e = fam_B(m, kf)
                else:
                    ok(kb > 0 and kb > Fr(11, 5) + Fr(1, 5 * m * m), "kb above sigma_m when kf < tau_m")
                    u, e = fam_F(m, kb, kf)
                validate_family(m, u, e, [FORM_B, FORM_F, form_g(kb, kf)], 0)
                ok(family_ratio(m, u, e) >= floor, "no-go floor at kappa=(%s,%s) m=%d" % (kb, kf, m))
                tested += 1
    say("  no-go floor certified on %d admissible (kb, kf) with m <= 10 (both signs of kf; m = 1 unrestricted)" % tested)
    # the sign condition cannot be dropped: kappa = (13 over 4, -2) at m = 2
    kb, kf = Fr(13, 4), Fr(-2)
    ok(8 * kb + 2 * kf == 22 and kb + 2 * kf < Fr(3, 2), "counterexample constants are admissible, K < 3 over 2")
    u = {1: Fr(403), 2: Fr(806), 3: Fr(1333)}
    e = {1: Fr(156), 2: Fr(312), 3: Fr(0)}
    hist, M, H, n = validate_family(2, u, e, [FORM_B, FORM_F, form_g(kb, kf)], 6)
    ok(q(M[3], M[1]) == Fr(1333, 481) and Fr(1333, 481) < Fr(25, 9), "counterexample value 1333 over 481 < 25 over 9")
    # dual certificate: 1333 M1 - 481 M3 = 713 f + 124 G + 18 (f' + f'') + 48 (G' + G'') + 78 (x3 + y3)
    # variables (r, cls): cls 0 = pair {0,1}, 1 = pair {1,2}, 2 = pair {0,2}, total symmetric masses
    pairs = {0: (0, 1), 1: (1, 2), 2: (0, 2)}

    def lin_moments(phi):
        Mf, Hf = {}, {}
        for r in (1, 2, 3):
            Mf[r] = Counter()
            Hf[r] = Counter()
            for cls, (i, j) in pairs.items():
                dd = phi[j] - phi[i]
                Mf[r][(r, cls)] += dd * dd
                if dd:
                    Hf[r][(r, cls)] += 1
        return Mf, Hf

    def comb_forms(terms):
        out = Counter()
        for coef, form in terms:
            for key_, v in form.items():
                out[key_] += coef * v
        return out

    def f_form(phi):
        Mf, Hf = lin_moments(phi)
        return comb_forms([(2, Mf[1]), (-1, Mf[2])])

    def g_form(phi):
        Mf, Hf = lin_moments(phi)
        return comb_forms([(kb + 2 * kf, Mf[1]), (kb - kf, Mf[2]), (-kb, Mf[3]), (-1, Hf[2])])
    ID, P10, P01 = (0, 1, 2), (0, 1, 1), (0, 0, 1)
    Mid, Hid = lin_moments(ID)
    lhs = comb_forms([(1333, Mid[1]), (-481, Mid[3])])
    rhs = comb_forms([(713, f_form(ID)), (124, g_form(ID)), (18, f_form(P10)), (18, f_form(P01)),
                      (48, g_form(P10)), (48, g_form(P01))])
    resid = comb_forms([(1, lhs), (-1, rhs)])
    resid = {k_: v for k_, v in resid.items() if v != 0}
    ok(resid == {(3, 0): 78, (3, 1): 78}, "dual certificate residual is 78 (h3 on the two links)")
    say("  sign condition is necessary: kappa = (%s, -2) is admissible, yet LP_2 has exact value %s < %s" % (Fr(13, 4), Fr(1333, 481), Fr(25, 9)))
    # H3-shaped inputs (Proposition): exact value 3 - 3 over (m^2 k3 + 1)
    for k3 in (Fr(1), Fr(2), Fr(13, 5), Fr(3), Fr(10), Fr(74), Fr(234)):
        for m in range(1, 65):
            u, e = fam_H3(m, k3)
            forms = [FORM_B, FORM_F, form_g(268, 100), form_h3(k3)]
            hist, M, H, n = validate_family(m, u, e, forms, 3 if (m <= 3 and k3 == Fr(13, 5)) else 0)
            val = 3 - q(3, m * m * k3 + 1)
            ok(q(M[3], M[1]) == val, "H3 value m=%d" % m)
            ok(M[3] == m * m * H[3] and H[3] == k3 * (3 * M[1] - M[3]), "H3 dual chain tight")
    for m in range(1, 65):
        for k3 in (Fr(234) + Fr(167, m * m), Fr(402) - Fr(1, m * m)):
            u, e = fam_H3(m, k3)
            A_ = 268 * (u[1] + u[2] - u[3]) + 100 * (2 * u[1] - u[2])
            B_ = 268 + 200
            ok(A_ < 0 and A_ * m + B_ > 0, "H3 family: the (268,100) form has negative C^2 coefficient")
        lim1 = Fr(234) + Fr(167, m * m)
        lim2 = Fr(402) - Fr(1, m * m)
        ok(min(lim1, lim2) >= 234, "H3 family valid for k3 <= 234 at m=%d" % m)
    k3 = Fr(13, 5)
    tab = [3 - q(3, m * m * k3 + 1) for m in (1, 2, 3, 4)]
    ok(tab == [Fr(13, 6), Fr(52, 19), Fr(351, 122), Fr(208, 71)], "H3 table at k3 = 13 over 5")
    ok(q(3 * k3, k3 + 1) == Fr(13, 6), "range-one consequence 3 k3 over (k3 + 1) = 13 over 6 at k3 = 13 over 5")
    say("  H3 window: values %s at k3 = %s (m = 1..4); certified for k3 in {1, 2, %s, 3, 10, 74, 234}, m <= 64"
        % (", ".join(str(x) for x in tab), Fr(13, 5), Fr(13, 5)))


def part1_fano():
    section("[I.4] the Fano law in characteristic two and its failure over F_3")

    def span_mask(vecs):
        S = {0}
        for v in vecs:
            S |= {s ^ v for s in S}
        mk = 0
        for s in S:
            mk |= 1 << s
        return mk
    subs = sorted({span_mask(c) for k in range(4) for c in combinations(range(1, 8), k)})
    ok(len(subs) == 16, "16 subspaces of F_2^3")
    idx = {mk: i for i, mk in enumerate(subs)}
    mem = [[v for v in range(8) if (mk >> v) & 1] for mk in subs]
    PLUS = [[idx[span_mask(mem[i] + mem[j])] for j in range(16)] for i in range(16)]
    cnt = 0
    for a1, a2, a3, a4 in product(range(16), repeat=4):
        d3 = subs[PLUS[a1][a4]] & subs[PLUS[a2][a3]]
        d1 = subs[PLUS[a1][a2]] & subs[PLUS[a3][a4]]
        d2 = subs[PLUS[a1][a3]] & subs[PLUS[a2][a4]]
        ok(d3 & ~subs[PLUS[idx[d1]][idx[d2]]] == 0, "Fano law in F_2^3")
        cnt += 1
    # pseudo-random quadruples in F_2^5 (deterministic integer generator)
    state = [20261219]

    def rnd(k):
        state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (state[0] >> 33) % k

    def span_set(vecs):
        S = {0}
        for v in vecs:
            S |= {s ^ v for s in S}
        return frozenset(S)

    def plus(X, Y):
        return frozenset(x ^ y for x in X for y in Y)
    for _ in range(3000):
        A1, A2, A3, A4 = (span_set([1 + rnd(31) for _ in range(rnd(4))]) for _ in range(4))
        D3 = plus(A1, A4) & plus(A2, A3)
        D1 = plus(A1, A2) & plus(A3, A4)
        D2 = plus(A1, A3) & plus(A2, A4)
        ok(D3 <= plus(D1, D2), "Fano law in F_2^5")
        cnt += 1

    def sp3(vs):
        S = {(0, 0, 0)}
        for v in vs:
            S = S | {tuple((a + t * b) % 3 for a, b in zip(s_, v)) for s_ in S for t in (1, 2)}
        return frozenset(S)

    def plus3(X, Y):
        return frozenset(tuple((a + b) % 3 for a, b in zip(x, y)) for x in X for y in Y)
    A1, A2, A3, A4 = sp3([(1, 0, 0)]), sp3([(0, 1, 0)]), sp3([(0, 0, 1)]), sp3([(1, 1, 1)])
    D3 = plus3(A1, A4) & plus3(A2, A3)
    D1 = plus3(A1, A2) & plus3(A3, A4)
    D2 = plus3(A1, A3) & plus3(A2, A4)
    ok(len(D1) == len(D2) == len(D3) == 3, "the three diagonal points of a frame of PG(2,3)")
    ok(D3 == sp3([(0, 1, 1)]) and plus3(D1, D2) == sp3([(1, 1, 0), (1, 0, 1)]), "explicit diagonal points")
    ok(not D3 <= plus3(D1, D2), "Fano law fails over F_3")
    say("  Fano law holds on all %d listed quadruples over F_2 (all 65536 in F_2^3); fails on a frame of PG(2,3)" % cnt)


def part1_exterior(lam):
    section("[I.5] exterior powers of flags")
    n = 0
    for N in range(2, 6):
        for w in product(range(-2, 3), repeat=N):
            sq = sum(x * x for x in w)
            sw = sum(w)
            for j in range(1, N + 1):
                lhs = 0
                for S in combinations(range(N), j):
                    t = 0
                    for i in S:
                        t += w[i]
                    lhs += t * t
                extra = comb(N - 2, j - 2) * sw * sw if j >= 2 else 0
                ok(lhs == comb(N - 2, j - 1) * sq + extra, "exterior flag identity N=%d j=%d" % (N, j))
                n += 1
    state = [7]
    for N in (6, 7, 8, 9):
        for _ in range(60):
            w = []
            for i in range(N):
                state[0] = (state[0] * 6364136223846793005 + 1442695040888963407) % (1 << 64)
                w.append((state[0] >> 40) % 9 - 4)
            sq = sum(x * x for x in w)
            sw = sum(w)
            for j in range(2, N + 1):
                lhs = 0
                for S in combinations(range(N), j):
                    t = 0
                    for i in S:
                        t += w[i]
                    lhs += t * t
                ok(lhs == comb(N - 2, j - 1) * sq + comb(N - 2, j - 2) * sw * sw, "exterior identity (sampled)")
                n += 1
    # pure exterior powers of a two-level family: ratio (13 over 12) C(N,j) over (C(N,j) - C(N over 2, j))
    for j in (2, 3, 4):
        for N in range(2 * j, 202, 2):
            rat = Fr(13, 12) * q(comb(N, j), comb(N, j) - comb(idiv(N, 2), j))
            ok(comb(N, j) >= (1 << j) * comb(idiv(N, 2), j), "C(N,j) >= 2^j C(N 2, j)")
            ok(rat <= q(Fr(13, 12), 1 - Fr(1, 1 << j)), "pure exterior bound")
            ok(rat < Fr(13, 6), "pure exterior power below 13 over 6")
    ok(q(Fr(13, 12), 1 - Fr(1, 4)) == Fr(13, 9) and q(Fr(13, 12), 1 - Fr(1, 8)) == Fr(26, 21), "limits 13 over 9 and 26 over 21")
    ok(Fr(13, 12) * q(comb(2, 1), comb(2, 1) - comb(1, 1)) == Fr(13, 6), "j = 1 recovers 13 over 6")
    # range-one shell data of the family x -> U_{pi(x)}, pi = first two rows: 1 13 of rank-one pairs
    # have pi(x) = pi(y), the other 12 13 have rank one; every rank-three pair has rank two
    c1 = Counter()
    c3 = Counter()
    for z in ALL9:
        if RK[z] == 1:
            c1[rank_mod3([z[0:3], z[3:6]])] += 1
        if RK[z] == 3:
            c3[rank_mod3([z[0:3], z[3:6]])] += 1
    ok(c1 == Counter({0: 26, 1: 312}) and c3 == Counter({2: 11232}), "shell data of the first-two-rows map")
    say("  identity C(N-2,j-1) sum w^2 + C(N-2,j-2) (sum w)^2 checked in %d cases; pure exterior powers <= %s over (1 - 2^-j)" % (n, Fr(13, 12)))


def part1_cosets():
    section("[I.6] two-valued coset metrics: exact Dinkelbach optima for 18 subspaces")
    fams = [
        ("image in a line", lambda z: z[3:] == (0,) * 6),
        ("kernel contains e1,e2", lambda z: z[0] == z[3] == z[6] == z[1] == z[4] == z[7] == 0),
        ("z e1, z e2 in <e1>", lambda z: z[3] == z[4] == z[6] == z[7] == 0),
        ("alternating", lambda z: z[0] == z[4] == z[8] == 0 and (z[1] + z[3]) % 3 == 0
         and (z[2] + z[6]) % 3 == 0 and (z[5] + z[7]) % 3 == 0),
        ("diagonal", lambda z: z[1] == z[2] == z[3] == z[5] == z[6] == z[7] == 0),
        ("image in a plane", lambda z: z[6:] == (0, 0, 0)),
        ("kernel contains e1", lambda z: z[0] == z[3] == z[6] == 0),
        ("z e1 in <e1>", lambda z: z[3] == z[6] == 0),
        ("z e1 in <e1,e2>", lambda z: z[6] == 0),
        ("z e1, z e2 in <e1,e2>", lambda z: z[6] == z[7] == 0),
        ("upper triangular", lambda z: z[3] == z[6] == z[7] == 0),
        ("image in plane, kernel contains e1", lambda z: z[6:] == (0, 0, 0) and z[0] == z[3] == 0),
        ("first row and column zero", lambda z: z[0:3] == (0, 0, 0) and z[3] == z[6] == 0),
        ("z13 = z31 = 0", lambda z: z[2] == z[6] == 0),
        ("2x2 block", lambda z: z[6:] == (0, 0, 0) and z[2] == z[5] == 0),
        ("z13 = z23 = 0", lambda z: z[2] == z[5] == 0),
        ("symmetric", lambda z: z[1] == z[3] and z[2] == z[6] and z[5] == z[7]),
        ("trace zero", lambda z: (z[0] + z[4] + z[8]) % 3 == 0),
    ]
    res = []
    for name, pred in fams:
        Z = [z for z in ALL9 if pred(z)]
        Zset = set(Z)
        ok((0,) * 9 in Zset, "subspace contains 0")
        # reduced echelon basis of Z, pivots, and the complement spanned by non-pivot unit vectors
        piv = {}
        for z in Z:
            v = list(z)
            for c in range(9):
                if v[c] and c in piv:
                    f = v[c]
                    v = [(a - f * b) % 3 for a, b in zip(v, piv[c])]
            lead = None
            for c in range(9):
                if v[c]:
                    lead = c
                    break
            if lead is not None:
                iv = 1 if v[lead] == 1 else 2
                v = [(a * iv) % 3 for a in v]
                for c in list(piv):
                    if piv[c][lead]:
                        f = piv[c][lead]
                        piv[c] = [(a - f * b) % 3 for a, b in zip(piv[c], v)]
                piv[lead] = v
        dimZ = len(piv)
        ok(ipow(3, dimZ) == len(Z), "Z is a subspace of dimension %d" % dimZ)
        free = [c for c in range(9) if c not in piv]
        W = []
        for coeffs in product(range(3), repeat=len(free)):
            w = [0] * 9
            for c, t in zip(free, coeffs):
                w[c] = t
            W.append(tuple(w))
        n1 = Counter()
        n3 = Counter()
        for wi, w in enumerate(W):
            for z in Z:
                r = RK[add9(w, z)]
                if r == 1:
                    n1[wi] += 1
                elif r == 3:
                    n3[wi] += 1
        ok(sum(n1.values()) == 338 and sum(n3.values()) == 11232, "cosets cover G")
        zero = 0
        ok(W[0] == (0,) * 9, "zero coset first")
        lamd = Fr(1)
        g = {}
        for _ in range(200):
            g = {c: (2 if Fr(n3[c], V[3]) - lamd * Fr(n1[c], V[1]) > 0 else 1) for c in range(len(W)) if c != zero}
            num = sum(n3[c] * g[c] for c in g) * V[1]
            den = sum(n1[c] * g[c] for c in g) * V[3]
            new = q(num, den)
            if new == lamd:
                break
            lamd = new
        # certificate: g is the termwise maximiser at lamd and attains ratio lamd, so no choice exceeds lamd
        for c in g:
            val = Fr(n3[c], V[3]) - lamd * Fr(n1[c], V[1])
            ok((val > 0 and g[c] == 2) or (val <= 0 and g[c] == 1), "Dinkelbach optimality")
        ok(q(sum(n3[c] * g[c] for c in g) * V[1], sum(n1[c] * g[c] for c in g) * V[3]) == lamd, "attained")
        res.append((name, dimZ, lamd))
    best = max(t[2] for t in res)
    ok(best == Fr(13, 6), "coset maximum 13 over 6")
    ok(res[0][2] == Fr(13, 6) and res[1][2] == Fr(13, 6), "attained by the first-two-rows type")
    expect = [Fr(13, 6), Fr(13, 6), Fr(143, 72), Fr(43, 24), Fr(32045, 17928)] + [Fr(13, 9)] * 11 + \
        [Fr(299, 288), Fr(139, 144)]
    ok([t[2] for t in res] == expect, "coset table")
    for name, dimZ, lamd in res:
        say("  %-36s dim %d   max M3 over M1 = %s" % (name, dimZ, lamd))
    return res


def part1_monoid():
    section("[I.7] monoid permutation-module placements U_x = graph of T_x over F_2")
    VEC = list(product(range(3), repeat=3))
    vidx = {v: i for i, v in enumerate(VEC)}
    DOT = [[(r[0] * v[0] + r[1] * v[1] + r[2] * v[2]) % 3 for v in VEC] for r in VEC]
    # image of every vector under every matrix (indices into VEC)
    MV = {}
    for z in ALL9:
        d1 = DOT[vidx[z[0:3]]]
        d2 = DOT[vidx[z[3:6]]]
        d3 = DOT[vidx[z[6:9]]]
        MV[z] = tuple(9 * d1[i] + 3 * d2[i] + d3[i] for i in range(27))

    def normp(v):
        for t in v:
            if t:
                iv = 1 if t == 1 else 2
                return tuple((s_ * iv) % 3 for s_ in v)
        return v
    PROJ = sorted({normp(v) for v in VEC})
    ok(len(PROJ) == 14, "13 projective points and the zero vector")
    pidx = {v: i for i, v in enumerate(PROJ)}
    NORM = [pidx[normp(v)] for v in VEC]
    prep = [vidx[v] for v in PROJ]

    def sp3(vs):
        S = {(0, 0, 0)}
        for v in vs:
            S = S | {tuple((a + t * b) % 3 for a, b in zip(s_, v)) for s_ in S for t in (1, 2)}
        return frozenset(S)
    SUBS = sorted({sp3(vs) for k in range(4) for vs in combinations(VEC, k)}, key=lambda s_: (len(s_), sorted(s_)))
    ok(len(SUBS) == 28, "28 subspaces of F_3^3")
    sidx = {S: i for i, S in enumerate(SUBS)}
    SBASIS = []
    for S in SUBS:
        basis = []
        cur = frozenset([(0, 0, 0)])
        for v in sorted(S):
            if v not in cur:
                basis.append(vidx[v])
                cur = sp3([VEC[b] for b in basis])
        ok(cur == S, "basis spans the subspace")
        SBASIS.append(basis)
    span_memo = {}

    def span_idx(ids):
        key_ = tuple(sorted(set(ids)))
        if key_ not in span_memo:
            span_memo[key_] = sidx[sp3([VEC[i] for i in key_])]
        return span_memo[key_]
    images = {"F_3^3 (27 points)": {}, "PG(2,3) and zero (14 points)": {}, "subspace lattice (28 points)": {}}
    for z in ALL9:
        mv = MV[z]
        images["F_3^3 (27 points)"][z] = mv
        images["PG(2,3) and zero (14 points)"][z] = tuple(NORM[mv[i]] for i in prep)
        images["subspace lattice (28 points)"][z] = tuple(span_idx([mv[b] for b in basis]) for basis in SBASIS)
    reps = {0: (0,) * 9, 1: (1, 0, 0, 0, 0, 0, 0, 0, 0), 2: (1, 0, 0, 0, 1, 0, 0, 0, 0), 3: (1, 0, 0, 0, 1, 0, 0, 0, 1)}
    expected = {"F_3^3 (27 points)": Fr(435321, 242357), "PG(2,3) and zero (14 points)": Fr(102753, 59545),
                "subspace lattice (28 points)": Fr(205533, 130249)}

    def rank_pair(A, B):
        par = list(range(len(A)))
        rank = 0
        for a, b in zip(A, B):
            if a != b:
                while par[a] != a:
                    par[a] = par[par[a]]
                    a = par[a]
                while par[b] != b:
                    par[b] = par[par[b]]
                    b = par[b]
                if a != b:
                    par[a] = b
                    rank += 1
        return rank
    out = []
    for name in ("F_3^3 (27 points)", "PG(2,3) and zero (14 points)", "subspace lattice (28 points)"):
        img = images[name]
        n_om = len(img[ALL9[0]])
        # the action is a monoid action: T_{xy} = T_x T_y (checked on a sample of pairs)
        for x, y in ((reps[1], reps[2]), (ALL9[5000], ALL9[17000]), (ALL9[123], ALL9[9999])):
            xy = tuple(sum(x[3 * i + k] * y[3 * k + j] for k in range(3)) % 3 for i in range(3) for j in range(3))
            Ix, Iy, Ixy = img[x], img[y], img[xy]
            ok(all(Ixy[o] == Ix[Iy[o]] for o in range(n_om)), "monoid action")
        tot = Counter()
        cnt = Counter()
        for r0, x0 in reps.items():
            A = img[x0]
            if r0 == 0:
                # x0 = 0 is fixed by every (g, h); y -> g y h has the rank classes as orbits
                for r in (1, 2, 3):
                    tot[r] += V[0] * V[r] * rank_pair(A, img[reps[r]])
                    cnt[r] += V[0] * V[r]
                continue
            for y in ALL9:
                rr = RK[sub9(x0, y)]
                if rr == 0:
                    continue
                tot[rr] += V[r0] * rank_pair(A, img[y])
                cnt[rr] += V[r0]
        ok(all(cnt[r] == 19683 * V[r] for r in (1, 2, 3)), "pair counts")
        Mr = {r: q(tot[r], cnt[r]) for r in (1, 2, 3)}
        ratio = q(Mr[3], Mr[1])
        ok(ratio == expected[name] and ratio < Fr(13, 6), "monoid module ratio %s" % name)
        out.append((name, ratio))
        say("  %-30s M3 over M1 = %s" % (name, ratio))
    return out


# ===========================================================================
# PART II.  The 26-projection instance, cut feasibility, shortest paths,
#           certificate ceilings, rectangles, rank formula, the explicit network
# ===========================================================================

def p26_instance():
    K = ((1, 0, 1), (0, 1, 0), (2, 0, 0))
    Kinv = ((0, 0, 2), (0, 1, 0), (1, 0, 1))
    ok(all(sum(K[i][k] * Kinv[k][j] for k in range(3)) % 3 == (1 if i == j else 0)
           for i in range(3) for j in range(3)), "K Kinv = I")
    pts = [(0, 1, z) for z in range(3)] + [(1, y, z) for y in range(3) for z in range(3)]
    normals = [tuple(reversed(p_)) for p_ in pts]

    def inv3(a):
        return 1 if a % 3 == 1 else 2
    labels = []
    for x in pts:
        xKx = sum(x[i] * K[i][j] * x[j] for i in range(3) for j in range(3)) % 3
        ok(xKx != 0, "anisotropic point")
        xK = [sum(x[i] * K[i][j] for i in range(3)) % 3 for j in range(3)]
        A = tuple(tuple((x[i] * xK[j] * inv3(xKx)) % 3 for j in range(3)) for i in range(3))
        labels.append(("pt", x, A))
    for a in normals:
        aKa = sum(a[i] * Kinv[i][j] * a[j] for i in range(3) for j in range(3)) % 3
        ok(aKa != 0, "anisotropic plane")
        Kia = [sum(Kinv[i][j] * a[j] for j in range(3)) % 3 for i in range(3)]
        A = tuple(tuple(((1 if i == j else 0) - Kia[i] * a[j] * inv3(aKa)) % 3 for j in range(3)) for i in range(3))
        labels.append(("pl", a, A))
    labels.append(("zero", None, ((0, 0, 0),) * 3))
    labels.append(("whole", None, ((1, 0, 0), (0, 1, 0), (0, 0, 1))))
    for t, v, A in labels:
        A2 = tuple(tuple(sum(A[i][k] * A[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))
        ok(A2 == A, "every label is a projection")
    ok(len(set(lab[2] for lab in labels)) == 26, "26 distinct projections")

    def subspace(i):
        t, v, A = labels[i]
        img = set()
        for x in product(range(3), repeat=3):
            img.add(tuple(sum(A[r][k] * x[k] for k in range(3)) % 3 for r in range(3)))
        return frozenset(img)
    SUB = [subspace(i) for i in range(26)]

    def dim_of(S):
        return {1: 0, 3: 1, 9: 2, 27: 3}[len(S)]
    rk = {}
    for i, j in combinations(range(26), 2):
        Dm = [[(labels[i][2][a][b] - labels[j][2][a][b]) % 3 for b in range(3)] for a in range(3)]
        rk[(i, j)] = rank_mod3(Dm)
        # rank formula rk(A_U - A_V) = dim U + dim V - 2 dim(U cap V)
        ok(rk[(i, j)] == dim_of(SUB[i]) + dim_of(SUB[j]) - 2 * dim_of(SUB[i] & SUB[j]), "projection rank formula")

    def near(i):
        return i in (0, 1, 2, 12, 13, 14)

    def inc(p_, h):
        return sum(a * b for a, b in zip(p_, h)) % 3 == 0

    def wval(i, j):
        ti, tj = labels[i][0], labels[j][0]
        if ti == tj and ti in ("pt", "pl"):
            if near(i) and near(j):
                return 36
            if near(i) != near(j):
                return -3
            return 15 if labels[i][1][1] == labels[j][1][1] else 11
        if {ti, tj} == {"pt", "pl"}:
            p_ = labels[i][1] if ti == "pt" else labels[j][1]
            h = labels[j][1] if ti == "pt" else labels[i][1]
            nn = near(i) + near(j)
            if inc(p_, h):
                ok(nn < 2, "a near point and a near plane are never incident")
                return 62 if nn == 1 else 70
            return {2: -10, 1: -29, 0: -32}[nn]
        st = {ti, tj}
        if st == {"zero", "whole"}:
            return -6
        k = i if ti in ("pt", "pl") else j
        if st == {"zero", "pt"} or st == {"whole", "pl"}:
            return 32 if near(k) else 25
        return 13 if near(k) else -4
    w = {e: wval(*e) for e in rk}
    return labels, rk, w


def key(i, j):
    return (i, j) if i < j else (j, i)


def by_rank(arr, rk):
    return tuple(sum(v for e, v in arr.items() if rk[e] == r) for r in (1, 2, 3))


def part2_instance():
    section("[II.1] the 26-projection instance")
    labels, rk, w = p26_instance()
    ok(Counter(rk.values()) == Counter({1: 69, 2: 156, 3: 100}), "rank counts 69, 156, 100")
    ok(by_rank(w, rk) == (3648, 924, -2868), "rank sums of w")
    ok(sum(v for v in w.values() if v > 0) == 4806 and sum(v for v in w.values() if v < 0) == -3102, "signed parts of w")
    ok(all(v != 0 for v in w.values()), "w has no zero entries")
    extra = [(3, 24), (15, 25), (3, 15), (4, 24), (7, 24), (13, 25), (5, 24), (1, 24), (3, 18)]
    wp = dict(w)
    for a, b in extra:
        ok(rk[key(a, b)] == 1 and w[key(a, b)] > 0, "the nine added pairs are rank-one supply pairs")
        wp[key(a, b)] += 1
    Sp = {e: v for e, v in wp.items() if v > 0}
    Dp = {e: -v for e, v in wp.items() if v < 0}
    ok(sum(Sp.values()) == 4815 and sum(Dp.values()) == 3102, "|S'| = 4815, |D'| = 3102")
    ok(by_rank(Sp, rk) == (3657, 1158, 0) and by_rank(Dp, rk) == (0, 234, 2868), "S' and D' by rank")
    ok(len(Sp) == 153 and len(Dp) == 172 and len(Sp) + len(Dp) == 325, "153 admissible pairs, 172 demand pairs")
    ok(Counter(rk[e] for e in Sp) == Counter({1: 69, 2: 84}), "ranks of admissible pairs")
    ok(Counter(rk[e] for e in Dp) == Counter({3: 100, 2: 72}), "ranks of demand pairs")
    # pr(D') - pr(S') = 2868 sqrt3 - 924 sqrt2 - 3657 lies in (3, 4)
    ok(sign3(-3657 - 3, -924, 2868) > 0 and sign3(-3657 - 4, -924, 2868) < 0, "price gap in (3,4)")
    say("  S': 4815 bits on 153 pairs, price 3657 + 1158 sqrt2 ; D': 3102 bits on 172 pairs, price 2868 sqrt3 + 234 sqrt2")
    return labels, rk, w, wp, Sp, Dp


def p26_group(labels, rk, w, Sp, Dp):
    pts = {labels[i][1]: i for i in range(12)}
    pls = {labels[i][1]: i for i in range(12, 24)}

    def norm_first(v):
        for t in v:
            if t:
                iv = 1 if t == 1 else 2
                return tuple((x * iv) % 3 for x in v)

    def norm_last(v):
        for t in reversed(v):
            if t:
                iv = 1 if t == 1 else 2
                return tuple((x * iv) % 3 for x in v)

    def mul(g, h):
        return tuple(tuple(sum(g[i][k] * h[k][j] for k in range(3)) % 3 for j in range(3)) for i in range(3))
    mats = [((1, 0, 0), (a, b, 0), (c, d, e)) for a, b, c, d, e in product(range(3), (1, 2), range(3), range(3), (1, 2))]
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    G = []
    GP = {}
    for g in mats:
        gi = [h for h in mats if mul(g, h) == I3]
        ok(len(gi) == 1, "inverse inside the group")
        giT = tuple(tuple(gi[0][j][i] for j in range(3)) for i in range(3))
        perm = [None] * 26
        for p_, i in pts.items():
            perm[i] = pts[norm_first([sum(g[r][k] * p_[k] for k in range(3)) % 3 for r in range(3)])]
        for nv, i in pls.items():
            perm[i] = pls[norm_last([sum(giT[r][k] * nv[k] for k in range(3)) % 3 for r in range(3)])]
        perm[24], perm[25] = 24, 25
        G.append(tuple(perm))
        GP[(g[1][0], g[1][1], g[2][0], g[2][1], g[2][2])] = tuple(perm)
    ok(len(set(G)) == 108, "a group of order 108 acting on the 26 sites")
    for g in G:
        for e in rk:
            f = key(g[e[0]], g[e[1]])
            ok(rk[f] == rk[e] and w[f] == w[e] and (f in Sp) == (e in Sp) and Dp.get(f, 0) == Dp.get(e, 0),
               "the group preserves ranks, theta, the admissible pairs and D'")
    return G, GP


def part2_cuts(w, wp, G):
    section("[II.2] cut feasibility of S' for D' (all 2^25 - 1 cuts, by orbits)")
    # a cut is given by its side C avoiding slot 24: point set P (slots 0..11), plane set Q (slots 12..23),
    # and t = [25 in C].  value(C) = sum_{u in C} deg(u) - 2 sum_{u < v in C} w(u, v)
    def table(wt):
        def ww(i, j):
            return wt[key(i, j)] if i != j else 0
        deg = [sum(ww(u, v) for v in range(26) if v != u) for u in range(26)]
        planes = list(range(12, 24))
        # quadratic plane part, tabulated once
        QQ = [0] * 4096
        WS = [[0] * 4096 for _ in range(12)]
        for jj in range(12):
            for mk in range(1, 4096):
                low = (mk & -mk).bit_length() - 1
                WS[jj][mk] = WS[jj][mk ^ (1 << low)] + ww(planes[jj], planes[low])
        for mk in range(1, 4096):
            top = mk.bit_length() - 1
            QQ[mk] = QQ[mk ^ (1 << top)] - 2 * WS[top][mk ^ (1 << top)]
        return ww, deg, planes, QQ

    def scan(wt, reps):
        ww, deg, planes, QQ = table(wt)
        best = None
        zeros = 0
        for P, osize in reps:
            for t in (0, 1):
                A = [i for i in range(12) if (P >> i) & 1] + ([25] if t else [])
                fA = sum(deg[u] for u in A) - 2 * sum(ww(A[i], A[j]) for i in range(len(A)) for j in range(i + 1, len(A)))
                lin = [deg[pj] - 2 * sum(ww(pj, u) for u in A) for pj in planes]
                LIN = [0] * 4096
                for mk in range(1, 4096):
                    low = (mk & -mk).bit_length() - 1
                    LIN[mk] = LIN[mk ^ (1 << low)] + lin[low]
                vals = [fA + a_ + b_ for a_, b_ in zip(LIN, QQ)]
                if not A:
                    vals = vals[1:]
                low_v = min(vals)
                if best is None or low_v < best:
                    best = low_v
                zeros += osize * vals.count(0)
        return best, zeros
    # orbits of point sets under G, using byte tables for the induced permutations of 12-bit masks
    lo_tab = []
    hi_tab = []
    for g in G:
        lo_tab.append([sum(1 << g[i] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
        hi_tab.append([sum(1 << g[i + 6] for i in range(6) if (m6 >> i) & 1) for m6 in range(64)])
    seen = [False] * 4096
    reps = []
    for mk in range(4096):
        if seen[mk]:
            continue
        orb = set()
        for gi in range(len(G)):
            orb.add(lo_tab[gi][mk & 63] | hi_tab[gi][mk >> 6])
        for x in orb:
            seen[x] = True
        reps.append((mk, len(orb)))
    ok(len(reps) == 120 and sum(s for _, s in reps) == 4096, "120 orbits of point sets")
    best_w, zeros_w = scan(w, reps)
    ok(best_w == 0 and zeros_w == 431, "w passes every cut test; exactly 431 nontrivial cuts are tight")
    best_wp, zeros_wp = scan(wp, reps)
    ok(best_wp >= 1 and zeros_wp == 0, "S' - D' crosses every nontrivial cut with slack >= 1")
    say("  min over nontrivial cuts: w.delta_C = %d (431 tight cuts), (S' - D').delta_C = %d" % (best_w, best_wp))


def part2_paths(rk, Sp, Dp):
    section("[II.3] exact shortest paths, the price ladder, and certificate ceilings")
    price = {e: (r2(1) if rk[e] == 1 else r2(0, 1)) for e in Sp}
    nbr = {v: [] for v in range(26)}
    for i, j in Sp:
        nbr[i].append(j)
        nbr[j].append(i)

    def dijkstra(s_):
        dist = {s_: r2(0)}
        done = set()
        while True:
            cand = [v for v in dist if v not in done]
            if not cand:
                return dist
            u = cand[0]
            for v in cand[1:]:
                if r2lt(dist[v], dist[u]):
                    u = v
            done.add(u)
            for v in nbr[u]:
                nd = r2add(dist[u], price[key(u, v)])
                if v not in dist or r2lt(nd, dist[v]):
                    dist[v] = nd
    SP = {}
    for s_ in range(26):
        dd = dijkstra(s_)
        ok(len(dd) == 26, "admissible graph connected")
        for t in range(s_ + 1, 26):
            SP[(s_, t)] = dd[t]
    for e in Sp:
        ok(SP[e] == price[e], "every admissible pair is its own shortest path")
    for e in Dp:
        ok(SP[e] == (r2(1, 1) if rk[e] == 3 else r2(2)), "distance 1 + sqrt2 (rank 3) and 2 (rank 2)")
    SPD = (sum(Dp[e] * SP[e][0] for e in Dp), sum(Dp[e] * SP[e][1] for e in Dp))
    ok(SPD == (3336, 2868), "SP(D') = 3336 + 2868 sqrt2")
    ok(3336 + 2868 == 6204 and 2 * sum(Dp.values()) == 6204, "shortest-path routing uses 6204 bits; 2 |D'| = 6204")
    # ladder pr(S') < pr(D') < 6204 < SP(D')
    ok(sign3(3657 - 0, 1158 - 234, -2868) < 0, "pr(S') < pr(D')")
    ok(sign3(-6204, 234, 2868) < 0, "pr(D') < 6204")
    ok(r2lt(r2(6204), r2(3336, 2868)), "6204 < SP(D')")
    # two-level certificates T <= pi <= 2T with pi <= pr on Gamma: T <= 1 and pi.D' <= 6204 T; attained by 1 + 1_{Gamma^c}
    ok(min(rk[e] for e in Sp) == 1, "Gamma contains rank-one pairs, so T <= 1")
    pi2 = {e: (1 if e in Sp else 2) for e in rk}
    ok(all(pi2[e] <= 1 for e in Sp) and sum(pi2[e] * Dp[e] for e in Dp) == 6204, "certificate 1 + 1_{Gamma^c} gives 6204")
    # two-level plus cut certificates: pi.D' <= 6204 T + pr(S') - 4815 T <= pr(S') + 1389
    ok(6204 - 4815 == 1389 and (3657 + 1389, 1158) == (5046, 1158), "ceiling pr(S') + 1389 = 5046 + 1158 sqrt2")
    ok(r2lt(r2(6204), r2(5046, 1158)) and r2lt(r2(5046, 1158), r2(3586, 2668)), "6204 < 5046 + 1158 sqrt2 < 3586 + 2668 sqrt2")
    say("  SP(D') = 3336 + 2868 sqrt2 ~ %s ; pr(D') ~ %s ; pr(S') ~ %s ; two-level+cut ceiling ~ %s"
        % (dec_surd(3336, 2868, 0, 4), dec_surd(0, 234, 2868, 4), dec_surd(3657, 1158, 0, 4), dec_surd(5046, 1158, 0, 4)))
    return SP


def part2_rectangles(rk, Sp, Dp, G):
    section("[II.4] Pluecker rectangles")
    dem = sorted(Dp)
    rects = []
    for e1, e2 in combinations(dem, 2):
        if set(e1) & set(e2):
            continue
        a, b = e1
        c, d = e2
        if all(key(x, y) in Sp for x in (a, b) for y in (c, d)):
            rects.append((e1, e2))
    ok(len(rects) == 306, "306 rectangles")
    ok(Counter((rk[e1], rk[e2]) for e1, e2 in rects) == Counter({(3, 3): 252, (2, 2): 54}), "rectangle types")
    for e1, e2 in rects:
        a, b = e1
        c, d = e2
        m1 = sorted([rk[key(a, c)], rk[key(b, d)]])
        m2 = sorted([rk[key(a, d)], rk[key(b, c)]])
        if rk[e1] == 3:
            ok(sorted([m1, m2]) == [[1, 1], [2, 2]], "rank-3 rectangle: one rank-1 and one rank-2 matching")
        else:
            ok(m1 == m2 == [1, 1], "rank-2 rectangle: all cross pairs rank 1")
        # isolated rectangle: price >= 2n (min price on ad,bc + min price on ac,bd) = shortest-path price
        per = r2add(r2(1) if min(m1) == 1 else r2(0, 1), r2(1) if min(m2) == 1 else r2(0, 1))
        ok(per == (r2(1, 1) if rk[e1] == 3 else r2(2)), "isolated rectangles cannot beat shortest paths")
    orbits = set()
    for e1, e2 in rects:
        orbits.add(min(tuple(sorted([key(g[e1[0]], g[e1[1]]), key(g[e2[0]], g[e2[1]])])) for g in G))
    ok(len(orbits) == 9, "9 orbits of rectangles")
    say("  306 rectangles (252 of rank 3, 54 of rank 2) in 9 orbits; isolated rectangles save nothing")
    return rects


def part2_unmerged(rk, Dp, rects):
    section("[II.5] the unmerged expansion with 1464 one-bit rectangles")
    rs = set(rects)
    used = Counter()
    tot = 0
    for (e1, e2), k in N1PACK:
        ok((e1, e2) in rs and k > 0, "packing uses rectangles")
        used[e1] += k
        used[e2] += k
        tot += k
    ok(all(used[e] <= Dp[e] for e in used), "packing fits inside D'")
    ok(tot == 1464 and len(N1PACK) == 82, "1464 rectangles of 82 types")

    def pz(e):
        return r2(1) if rk[e] == 1 else r2(0, 1)
    worst = r2(3336, 2868)
    for (e1, e2), k in N1PACK:
        a, b = e1
        c, d = e2
        sp = r2scale(2, r2(1, 1) if rk[e1] == 3 else r2(2))
        b1 = r2add(pz(key(a, c)), pz(key(b, d)))
        b2 = r2add(pz(key(a, d)), pz(key(b, c)))
        top = b2 if r2lt(b1, b2) else b1
        ok(r2sub(sp, top) == r2(2), "the costlier branch of a one-bit rectangle saves exactly 2")
        worst = r2sub(worst, r2scale(k, r2sub(sp, top)))
    ok(worst == r2(408, 2868), "every term costs at most 408 + 2868 sqrt2")
    ok(sign3(408 - 3657, 2868 - 1158, 0) < 0, "408 + 2868 sqrt2 < pr(S')")
    say("  every term of the 2^1464-term identity costs at most 408 + 2868 sqrt2 ~ %s < pr(S')" % dec_surd(408, 2868, 0, 2))


# ---- the rank formula: r(n) = sum_S 2^(n-|S|) dim(g_S A_S) ----
def f2rank(rows):
    basis = {}
    r = 0
    for v in rows:
        while v:
            h = v.bit_length() - 1
            bv = basis.get(h)
            if bv is None:
                basis[h] = v
                r += 1
                break
            v ^= bv
    return r


def dimblock(s_, has1, member):
    """dim of g_S A_S for |S| = s_; position 0 of S is the element 1 when has1.
    Row J = sum of e_K over K containing J with member(|K| - |J|, [1 in K minus J])."""
    n_ = 1 << s_
    SUP = [0] * n_
    for J in range(n_ - 1, -1, -1):
        v = 1 << J
        for i in range(s_):
            if not (J >> i) & 1:
                v |= SUP[J | (1 << i)]
        SUP[J] = v
    LEV = [0] * (s_ + 1)
    ONE = 0
    for K in range(n_):
        LEV[popcount(K)] |= 1 << K
        if K & 1:
            ONE |= 1 << K
    full = (1 << n_) - 1
    rows = []
    for J in range(n_):
        j = popcount(J)
        sel0 = 0
        sel1 = 0
        for k in range(j, s_ + 1):
            if member(k - j, 0):
                sel0 |= LEV[k]
            if member(k - j, 1):
                sel1 |= LEV[k]
        if has1 and not (J & 1):
            sel = (sel1 & ONE) | (sel0 & (full ^ ONE))
        else:
            sel = sel0
        rows.append(SUP[J] & sel)
    return f2rank(rows)


def rank_family(n, member):
    tot = 0
    for s_ in range(1, n + 1):
        if comb(n - 1, s_ - 1):
            tot += comb(n - 1, s_ - 1) * (1 << (n - s_)) * dimblock(s_, True, member)
        if comb(n - 1, s_):
            tot += comb(n - 1, s_) * (1 << (n - s_)) * dimblock(s_, False, member)
    return tot


def G_sym(n):
    return lambda t, one: (2 * t > n) or (2 * t == n and one == 1)


def brute_sigma_rank(n, cut):
    """rank of Sigma_1 across ac|bd (cut 'ac') or of Sigma_2 across ad|bc (cut 'ad') by direct
    flattening over F_2; also checks the Pluecker expansion R_n = sum_T W_T pointwise"""
    G = G_sym(n)
    groupT = [T for T in range(1 << n) if G(popcount(T), T & 1)]
    rows = {}
    for a, b, c, d in product(range(1 << n), repeat=4):
        P = [((a >> k) ^ (c >> k)) & ((b >> k) ^ (d >> k)) & 1 for k in range(n)]
        Q = [((a >> k) ^ (d >> k)) & ((b >> k) ^ (c >> k)) & 1 for k in range(n)]

        def W(T):
            v = 1
            for k in range(n):
                v &= P[k] if (T >> k) & 1 else Q[k]
            return v
        s1 = 0
        for T in groupT:
            s1 ^= W(T)
        allw = 0
        for T in range(1 << n):
            allw ^= W(T)
        Rn = 1
        for k in range(n):
            Rn &= (((a >> k) ^ (b >> k)) & ((c >> k) ^ (d >> k)) & 1)
        ok(allw == Rn, "Pluecker expansion")
        val = s1 if cut == "ac" else (allw ^ s1)
        if cut == "ac":
            r_, c_ = (a, c), (b, d)
        else:
            r_, c_ = (a, d), (b, c)
        ridx = r_[0] * (1 << n) + r_[1]
        cidx = c_[0] * (1 << n) + c_[1]
        if val:
            rows[ridx] = rows.get(ridx, 0) | (1 << cidx)
    return f2rank(list(rows.values()))


def part2_rankformula():
    section("[II.6] the rank formula")
    for a, b, c, d in product(range(2), repeat=4):
        ok(((a ^ b) & (c ^ d)) == (((a ^ c) & (b ^ d)) ^ ((a ^ d) & (b ^ c))), "binary Pluecker relation")
    for n in (1, 2, 3):
        rn = rank_family(n, G_sym(n))
        ok(brute_sigma_rank(n, "ac") == rn and brute_sigma_rank(n, "ad") == rn, "direct flattening n=%d" % n)
    vals = [rank_family(n, G_sym(n)) for n in range(1, 9)]
    ok(vals == [1, 4, 8, 30, 66, 256, 576, 2062], "r(1..8)")
    r11 = rank_family(11, G_sym(11))
    ok(r11 == 44528, "r(11)")
    r13 = rank_family(13, G_sym(13))
    ok(r13 == 377496, "r(13)")
    r15 = rank_family(15, G_sym(15))
    ok(r15 == 3572224 and (1 << 21) < r15 <= (1 << 22), "r(15) = 3572224 and w = 22")
    say("  r(1..8) = %s, r(11) = %d, r(13) = %d, r(15) = %d (label width 22)" % (vals, r11, r13, r15))
    return r15


def part2_network(rk, Sp, Dp, SP, r15, GP):
    section("[II.7] the explicit single network on the 26 projections (50 gadgets with n = 15)")
    n, wlab = 15, 22
    ok(r15 <= (1 << wlab), "label width")
    ok(r15 == 512 * 6977 and 6977 % 2 == 1, "r(15) = 2^9 6977 is not a power of two")

    def pz(e):
        return r2(1) if rk[e] == 1 else r2(0, 1)

    def check_gadget(g, perm):
        ok(sorted(perm) == list(range(26)) and perm[24] == 24 and perm[25] == 25, "placement is a site permutation")

        def f(v):
            return perm[v]

        def fe(e):
            return key(perm[e[0]], perm[e[1]])
        aa, bb = f(g["ab"][0]), f(g["ab"][1])
        cc, dd = f(g["cd"][0]), f(g["cd"][1])
        labA, labB = fe(g["labA"]), fe(g["labB"])
        H = [f(v) for v in g["H"]]
        Wset = {aa, bb, cc, dd} | set(H)
        ok(len(Wset) == 4 + len(H), "distinct gadget sites")
        ok(key(aa, bb) in Dp and key(cc, dd) in Dp, "rectangle demand pairs")
        for e in (key(aa, cc), key(bb, dd), key(aa, dd), key(bb, cc)):
            ok(e in Sp, "rectangle cross pairs admissible")
        ok(labA in (key(aa, dd), key(bb, cc)) and labB in (key(aa, cc), key(bb, dd)), "label pairs on the right matchings")
        useA = Counter({key(aa, cc): n, key(bb, dd): n})
        useA[labA] += wlab
        useB = Counter({key(aa, dd): n, key(bb, cc): n})
        useB[labB] += wlab
        demA, demB = Counter(), Counter()
        for routes, use, dm in ((g["A"], useA, demA), (g["B"], useB, demB)):
            for path, k in routes:
                pth = [f(v) for v in path]
                ok(set(pth) <= Wset and len(set(pth)) == len(pth), "route inside the gadget and simple")
                for u, v in zip(pth, pth[1:]):
                    ok(key(u, v) in Sp, "route uses admissible pairs")
                    use[key(u, v)] += k
                ok(key(pth[0], pth[-1]) in Dp, "route serves a demand pair")
                dm[key(pth[0], pth[-1])] += k
        ok(demA == demB, "both branches serve the same extra demand")
        s_arr = Counter({fe(e): v for e, v in g["s"]})
        ok(+useA == +s_arr and +useB == +s_arr, "both branches use exactly the common supply array")
        tree = [fe(e) for e in g["tree"]]
        ok(len(tree) == len(Wset) - 1 and all(e in Sp and set(e) <= Wset for e in tree), "tree edges")
        comp = {aa}
        changed = True
        while changed:
            changed = False
            for u, v in tree:
                if (u in comp) != (v in comp):
                    comp |= {u, v}
                    changed = True
        ok(comp == Wset, "tree spans the gadget sites")
        gdem = Counter(demA)
        gdem[key(aa, bb)] += n
        gdem[key(cc, dd)] += n
        ok(sum(gdem.values()) == 49 and all(rk[e] in (2, 3) for e in gdem), "each gadget serves 49 demand bits")
        price = r2(0)
        for e, v in s_arr.items():
            price = r2add(price, r2scale(v, pz(e)))
        for e in tree:
            price = r2add(price, pz(e))
        bits = sum(s_arr.values()) + len(tree) - 2 * sum(gdem.values())
        spv = r2(0)
        for e, v in gdem.items():
            spv = r2add(spv, r2scale(v, SP[e]))
        sav = r2sub(spv, price)
        ok(sav == r2(-5, 4), "gadget saving 4 sqrt2 - 5")
        return gdem, price, sav, bits, s_arr

    # the illustrative gadget on the rectangle (3,16 | 5,18) with helpers 10 and 22
    ident = tuple(range(26))
    gdem, price, sav, bits, s_arr = check_gadget(EXAMPLE_GADGET, ident)
    ok(dict(gdem) == {(3, 16): 26, (5, 18): 15, (3, 22): 4, (10, 16): 4} and price == r2(54, 45),
       "illustrative gadget: demand and price 54 + 45 sqrt2")
    ok(dict(s_arr) == {(3, 5): 26, (3, 18): 26, (5, 10): 4, (5, 16): 15, (10, 18): 4, (10, 22): 4, (16, 18): 15},
       "illustrative gadget: common supply array")
    total_dem = Counter()
    total_saving = r2(0)
    count = 0
    bits_total = 0
    kinds = Counter()
    for bi, params in GADGET_PLACEMENTS:
        ok(params in GP, "placement is an element of the group")
        gdem, price, sav, bits, s_arr = check_gadget(GADGET_BASES[bi], GP[params])
        rank2 = sum(v for e, v in gdem.items() if rk[e] == 2)
        kinds[rank2] += 1
        ok(rank2 in (0, 3) and price == (r2(54, 45) if rank2 == 0 else r2(57, 42)),
           "gadget price 54 + 45 sqrt2 or 57 + 42 sqrt2")
        bits_total += bits
        for e, v in gdem.items():
            total_dem[e] += v
        total_saving = r2add(total_saving, sav)
        count += 1
    ok(count == 50 and len(GADGET_BASES) == 25 and len(set(GADGET_PLACEMENTS)) == 50, "50 distinct gadgets from 25 base gadgets")
    ok(all(total_dem[e] <= Dp[e] for e in total_dem), "gadget demand fits inside D'")
    ok(sum(total_dem.values()) == 2450 and 3102 - 2450 == 652, "2450 bits by gadgets, 652 routed")
    ok(kinds == Counter({0: 20, 3: 30}), "20 gadgets serve 49 rank-3 bits, 30 serve 46 rank-3 and 3 rank-2 bits")
    ok(by_rank(total_dem, rk) == (0, 90, 2360), "gadget demand by rank")
    # price bookkeeping: gadgets 20 (54 + 45 sqrt2) + 30 (57 + 42 sqrt2), the rest by shortest paths
    rest = r2add(r2scale(2868 - 2360, r2(1, 1)), r2scale(234 - 90, r2(2)))
    ok(r2add(r2add(r2scale(20, r2(54, 45)), r2scale(30, r2(57, 42))), rest) == r2(3586, 2668), "price bookkeeping")
    ok(r2sign(r2(-5, 4)) > 0, "4 sqrt2 > 5")
    net = r2sub(r2(3336, 2868), total_saving)
    ok(net == r2(3586, 2668), "network price 3586 + 2668 sqrt2")
    ok(r2sub(r2(3336, 2868), net) == r2(-250, 200) and r2lt(r2(Fr(3284, 100)), r2(-250, 200)) and r2lt(r2(-250, 200), r2(Fr(3285, 100))), "saving 200 sqrt2 - 250 lies in (32.84, 32.85)")
    ok(sign3(3586, 2668 - 234, -2868) > 0, "price above pr(D')")
    ok(r2lt(r2(Fr(735912, 100)), net) and r2lt(net, r2(Fr(735913, 100))), "7359.12 < price < 7359.13")
    ok(6204 + bits_total == 6254, "the network carries 6254 bits")
    say("  50 gadgets, each saving 4 sqrt2 - 5: one admissible network of price 3586 + 2668 sqrt2 ~ %s"
        % dec_surd(3586, 2668, 0, 4))


# ---- explicit data: the one-bit rectangle packing and the 25 base gadgets with their 50 placements ----
N1PACK = [(((0, 6), (15, 24)), 1), (((0, 7), (17, 24)), 1), (((0, 8), (16, 24)), 1), (((0, 9), (15, 24)), 3), (((0, 10), (17, 24)), 3), (((0, 11), (16, 24)), 3), (((0, 18), (2, 15)), 29), (((0, 19), (2, 16)), 29), (((0, 20), (2, 17)), 29), (((0, 21), (1, 16)), 29), (((0, 22), (1, 15)), 29), (((0, 23), (1, 17)), 29), (((1, 6), (22, 24)), 1), (((1, 7), (21, 24)), 1), (((1, 8), (23, 24)), 1), (((1, 9), (23, 24)), 3), (((1, 10), (22, 24)), 3), (((1, 11), (21, 24)), 3), (((1, 18), (2, 22)), 29), (((1, 19), (2, 23)), 29), (((1, 20), (2, 21)), 29), (((2, 6), (20, 24)), 1), (((2, 7), (19, 24)), 1), (((2, 8), (18, 24)), 1), (((2, 9), (19, 24)), 3), (((2, 10), (18, 24)), 3), (((2, 11), (20, 24)), 3), (((2, 14), (24, 25)), 6), (((3, 13), (11, 12)), 29), (((3, 14), (6, 12)), 29), (((3, 16), (11, 18)), 32), (((3, 17), (4, 18)), 32), (((3, 19), (5, 15)), 32), (((3, 20), (4, 15)), 32), (((3, 22), (10, 21)), 32), (((3, 23), (9, 21)), 32), (((3, 25), (12, 18)), 1), (((3, 25), (12, 21)), 3), (((4, 13), (9, 12)), 29), (((4, 14), (7, 12)), 29), (((4, 16), (5, 23)), 32), (((4, 19), (5, 20)), 32), (((4, 21), (7, 23)), 32), (((4, 22), (10, 23)), 32), (((4, 25), (12, 20)), 1), (((4, 25), (12, 23)), 3), (((5, 13), (10, 12)), 29), (((5, 14), (8, 12)), 29), (((5, 17), (7, 22)), 32), (((5, 18), (10, 16)), 32), (((5, 21), (11, 22)), 32), (((5, 25), (12, 19)), 1), (((5, 25), (12, 22)), 3), (((6, 13), (10, 14)), 29), (((6, 16), (8, 22)), 32), (((6, 17), (10, 20)), 32), (((6, 18), (8, 15)), 32), (((6, 19), (7, 15)), 32), (((6, 21), (11, 15)), 32), (((6, 23), (8, 20)), 32), (((6, 25), (14, 20)), 1), (((6, 25), (14, 22)), 3), (((7, 13), (11, 14)), 29), (((7, 16), (8, 21)), 32), (((7, 18), (8, 17)), 32), (((7, 20), (11, 17)), 32), (((7, 25), (14, 19)), 1), (((7, 25), (14, 21)), 3), (((8, 13), (9, 14)), 29), (((8, 19), (9, 18)), 32), (((8, 25), (14, 18)), 1), (((8, 25), (14, 23)), 3), (((9, 16), (11, 19)), 32), (((9, 17), (10, 15)), 32), (((9, 20), (11, 23)), 32), (((9, 22), (10, 19)), 32), (((9, 25), (13, 19)), 1), (((9, 25), (13, 23)), 3), (((10, 25), (13, 18)), 1), (((10, 25), (13, 22)), 3), (((11, 25), (13, 20)), 1), (((11, 25), (13, 21)), 3)]
GADGET_BASES = [{'ab': (0, 18), 'cd': (2, 15), 'labA': (0, 15), 'labB': (0, 2), 'H': (6, 20), 'A': [((0, 2, 18), 11), ((0, 15, 20), 4), ((6, 20, 2, 18), 4)], 'B': [((0, 15, 18), 11), ((0, 2, 20), 4), ((6, 20, 15, 18), 4)], 'tree': [(0, 15), (6, 15), (6, 20), (2, 20), (2, 18)], 's': [((0, 2), 26), ((0, 15), 26), ((2, 18), 15), ((2, 20), 4), ((6, 20), 4), ((15, 18), 15), ((15, 20), 4)]}, {'ab': (0, 18), 'cd': (2, 15), 'labA': (0, 15), 'labB': (0, 2), 'H': (8, 16), 'A': [((0, 2, 18), 11), ((2, 18, 16), 4), ((8, 16, 0, 15), 4)], 'B': [((0, 15, 18), 11), ((2, 0, 16), 4), ((8, 16, 18, 15), 4)], 'tree': [(0, 15), (0, 16), (8, 16), (8, 18), (2, 18)], 's': [((0, 2), 26), ((0, 15), 26), ((0, 16), 4), ((2, 18), 15), ((8, 16), 4), ((15, 18), 15), ((16, 18), 4)]}, {'ab': (0, 18), 'cd': (2, 15), 'labA': (2, 18), 'labB': (15, 18), 'H': (3, 19), 'A': [((0, 15, 3), 3), ((0, 15, 18), 8), ((0, 15, 19), 4), ((3, 18, 2, 19), 4)], 'B': [((0, 2, 18, 3), 3), ((0, 2, 18), 8), ((0, 2, 19), 4), ((3, 18, 15, 19), 1), ((3, 15, 19), 3)], 'tree': [(0, 15), (3, 15), (3, 18), (2, 18), (2, 19)], 's': [((0, 2), 15), ((0, 15), 15), ((2, 18), 26), ((2, 19), 4), ((3, 15), 3), ((3, 18), 4), ((15, 18), 23), ((15, 19), 4)]}, {'ab': (3, 13), 'cd': (9, 12), 'labA': (3, 12), 'labB': (3, 9), 'H': (4, 15), 'A': [((3, 9, 13), 8), ((4, 9, 13), 4), ((4, 12, 3, 15), 4), ((13, 9, 15), 3)], 'B': [((3, 12, 13), 8), ((4, 12, 13), 4), ((4, 9, 3, 15), 1), ((4, 9, 15), 3), ((13, 12, 3, 15), 3)], 'tree': [(3, 12), (3, 15), (4, 12), (9, 15), (9, 13)], 's': [((3, 9), 23), ((3, 12), 26), ((3, 15), 4), ((4, 9), 4), ((4, 12), 4), ((9, 13), 15), ((9, 15), 3), ((12, 13), 15)]}, {'ab': (3, 13), 'cd': (9, 12), 'labA': (3, 12), 'labB': (3, 9), 'H': (10, 18), 'A': [((3, 9, 13), 11), ((9, 13, 10, 18), 4), ((10, 3, 12), 1), ((12, 3, 18), 3)], 'B': [((3, 12, 13), 11), ((9, 3, 10, 18), 1), ((9, 3, 18), 3), ((10, 13, 12), 1), ((12, 13, 10, 18), 3)], 'tree': [(3, 12), (3, 18), (10, 18), (10, 13), (9, 13)], 's': [((3, 9), 26), ((3, 10), 1), ((3, 12), 26), ((3, 18), 3), ((9, 13), 15), ((10, 13), 4), ((10, 18), 4), ((12, 13), 15)]}, {'ab': (3, 13), 'cd': (12, 9), 'labA': (3, 9), 'labB': (3, 12), 'H': (4, 23), 'A': [((3, 12, 13), 11), ((3, 9, 4, 23), 4), ((4, 12, 13), 4)], 'B': [((3, 9, 13), 11), ((3, 12, 4, 23), 4), ((4, 9, 13), 4)], 'tree': [(3, 12), (4, 12), (4, 23), (9, 23), (9, 13)], 's': [((3, 9), 26), ((3, 12), 26), ((4, 9), 4), ((4, 12), 4), ((4, 23), 4), ((9, 13), 15), ((12, 13), 15)]}, {'ab': (3, 16), 'cd': (5, 15), 'labA': (5, 16), 'labB': (3, 5), 'H': (8, 12), 'A': [((5, 3, 15), 8), ((8, 16, 5, 12), 4), ((8, 3, 15), 4), ((12, 3, 15), 3)], 'B': [((5, 16, 15), 8), ((8, 3, 5, 12), 1), ((8, 3, 12), 3), ((8, 16, 15), 4), ((12, 5, 16, 15), 3)], 'tree': [(3, 15), (3, 12), (5, 12), (5, 16), (8, 16)], 's': [((3, 5), 23), ((3, 8), 4), ((3, 12), 3), ((3, 15), 15), ((5, 12), 4), ((5, 16), 26), ((8, 16), 4), ((15, 16), 15)]}, {'ab': (3, 16), 'cd': (5, 15), 'labA': (5, 16), 'labB': (15, 16), 'H': (0, 19), 'A': [((0, 15, 3), 3), ((0, 16, 5, 19), 4), ((3, 15, 16), 8), ((3, 15, 19), 4)], 'B': [((0, 16, 5, 3), 3), ((0, 16, 15, 19), 1), ((0, 15, 19), 3), ((3, 5, 16), 8), ((3, 5, 19), 4)], 'tree': [(3, 15), (0, 15), (0, 16), (5, 16), (5, 19)], 's': [((0, 15), 3), ((0, 16), 4), ((3, 5), 15), ((3, 15), 15), ((5, 16), 26), ((5, 19), 4), ((15, 16), 23), ((15, 19), 4)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (0, 15), 'A': [((0, 15, 3, 18), 4), ((3, 5, 16), 11), ((5, 16, 15), 4)], 'B': [((0, 15, 16, 18), 4), ((3, 18, 16), 11), ((5, 3, 15), 4)], 'tree': [(3, 18), (3, 15), (0, 15), (0, 16), (5, 16)], 's': [((0, 15), 4), ((3, 5), 26), ((3, 15), 4), ((3, 18), 26), ((5, 16), 15), ((15, 16), 4), ((16, 18), 15)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (10, 12), 'A': [((3, 5, 16), 8), ((10, 18, 3, 12), 4), ((10, 5, 16), 4), ((12, 5, 16), 3)], 'B': [((3, 18, 16), 8), ((10, 5, 3, 12), 1), ((10, 5, 12), 3), ((10, 18, 16), 4), ((12, 3, 18, 16), 3)], 'tree': [(3, 18), (10, 18), (3, 12), (5, 12), (5, 16)], 's': [((3, 5), 23), ((3, 12), 4), ((3, 18), 26), ((5, 10), 4), ((5, 12), 3), ((5, 16), 15), ((10, 18), 4), ((16, 18), 15)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (10, 22), 'A': [((3, 5, 16), 11), ((3, 18, 10, 22), 4), ((10, 5, 16), 4)], 'B': [((3, 18, 16), 11), ((3, 5, 10, 22), 4), ((10, 18, 16), 4)], 'tree': [(3, 18), (10, 18), (10, 22), (5, 22), (5, 16)], 's': [((3, 5), 26), ((3, 18), 26), ((5, 10), 4), ((5, 16), 15), ((10, 18), 4), ((10, 22), 4), ((16, 18), 15)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (11, 12), 'A': [((3, 5, 16), 11), ((11, 16, 5, 12), 4), ((11, 3, 18), 4)], 'B': [((3, 18, 16), 11), ((11, 3, 5, 12), 4), ((11, 16, 18), 4)], 'tree': [(3, 18), (3, 12), (5, 12), (5, 16), (11, 16)], 's': [((3, 5), 26), ((3, 11), 4), ((3, 18), 26), ((5, 12), 4), ((5, 16), 15), ((11, 16), 4), ((16, 18), 15)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (11, 21), 'A': [((3, 5, 16), 11), ((5, 16, 21), 4), ((11, 21, 3, 18), 4)], 'B': [((3, 18, 16), 11), ((5, 3, 21), 4), ((11, 21, 16, 18), 4)], 'tree': [(3, 18), (3, 21), (11, 21), (11, 16), (5, 16)], 's': [((3, 5), 26), ((3, 18), 26), ((3, 21), 4), ((5, 16), 15), ((11, 21), 4), ((16, 18), 15), ((16, 21), 4)]}, {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (16, 18), 'H': (11, 12), 'A': [((5, 16, 18), 11), ((11, 16, 5, 12), 4), ((11, 3, 18), 4)], 'B': [((5, 3, 18), 11), ((11, 3, 5, 12), 4), ((11, 16, 18), 4)], 'tree': [(3, 18), (3, 12), (5, 12), (5, 16), (11, 16)], 's': [((3, 5), 15), ((3, 11), 4), ((3, 18), 26), ((5, 12), 4), ((5, 16), 15), ((11, 16), 4), ((16, 18), 26)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (3, 8), 'H': (0, 21), 'A': [((0, 15, 3, 21), 4), ((3, 8, 16), 11), ((8, 16, 21), 4)], 'B': [((0, 15, 16, 21), 4), ((3, 15, 16), 11), ((8, 3, 21), 4)], 'tree': [(3, 15), (3, 21), (0, 15), (0, 16), (8, 16)], 's': [((0, 15), 4), ((3, 8), 26), ((3, 15), 26), ((3, 21), 4), ((8, 16), 15), ((15, 16), 15), ((16, 21), 4)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (3, 8), 'H': (0, 23), 'A': [((0, 16, 8, 23), 4), ((3, 8, 16), 11), ((3, 15, 23), 4)], 'B': [((0, 16, 15, 23), 4), ((3, 15, 16), 11), ((3, 8, 23), 4)], 'tree': [(3, 15), (0, 15), (0, 16), (8, 16), (8, 23)], 's': [((0, 16), 4), ((3, 8), 26), ((3, 15), 26), ((8, 16), 15), ((8, 23), 4), ((15, 16), 15), ((15, 23), 4)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (3, 8), 'H': (9, 18), 'A': [((3, 8, 16), 7), ((3, 18, 8, 16), 4), ((9, 8, 16), 4), ((9, 15, 18), 4)], 'B': [((3, 15, 16), 7), ((3, 18, 15, 16), 4), ((9, 15, 16), 4), ((9, 8, 18), 4)], 'tree': [(3, 15), (3, 18), (8, 18), (8, 16), (9, 15)], 's': [((3, 8), 22), ((3, 15), 22), ((3, 18), 4), ((8, 9), 4), ((8, 16), 15), ((8, 18), 4), ((9, 15), 4), ((15, 16), 15), ((15, 18), 4)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (3, 8), 'H': (9, 23), 'A': [((3, 8, 16), 11), ((3, 15, 9, 23), 4), ((9, 8, 16), 4)], 'B': [((3, 15, 16), 11), ((3, 8, 9, 23), 4), ((9, 15, 16), 4)], 'tree': [(3, 15), (9, 15), (9, 23), (8, 23), (8, 16)], 's': [((3, 8), 26), ((3, 15), 26), ((8, 9), 4), ((8, 16), 15), ((9, 15), 4), ((9, 23), 4), ((15, 16), 15)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (3, 8), 'H': (11, 21), 'A': [((3, 8, 16), 11), ((8, 16, 11, 21), 4), ((11, 3, 15), 4)], 'B': [((3, 15, 16), 11), ((8, 3, 11, 21), 4), ((11, 16, 15), 4)], 'tree': [(3, 15), (3, 21), (11, 21), (11, 16), (8, 16)], 's': [((3, 8), 26), ((3, 11), 4), ((3, 15), 26), ((8, 16), 15), ((11, 16), 4), ((11, 21), 4), ((15, 16), 15)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (3, 15), 'labB': (15, 16), 'H': (6, 14), 'A': [((3, 15, 6, 14), 4), ((6, 8, 16), 4), ((8, 16, 15), 11)], 'B': [((3, 8, 6, 14), 4), ((6, 15, 16), 4), ((8, 3, 15), 11)], 'tree': [(3, 15), (6, 15), (6, 14), (8, 14), (8, 16)], 's': [((3, 8), 15), ((3, 15), 26), ((6, 8), 4), ((6, 14), 4), ((6, 15), 4), ((8, 16), 15), ((15, 16), 26)]}, {'ab': (3, 16), 'cd': (8, 15), 'labA': (8, 16), 'labB': (15, 16), 'H': (0, 23), 'A': [((0, 15, 3), 3), ((0, 16, 8, 23), 4), ((3, 15, 16), 8), ((3, 15, 23), 4)], 'B': [((0, 16, 8, 3), 3), ((0, 16, 15, 23), 1), ((0, 15, 23), 3), ((3, 8, 16), 8), ((3, 8, 23), 4)], 'tree': [(3, 15), (0, 15), (0, 16), (8, 16), (8, 23)], 's': [((0, 15), 3), ((0, 16), 4), ((3, 8), 15), ((3, 15), 15), ((8, 16), 26), ((8, 23), 4), ((15, 16), 23), ((15, 23), 4)]}, {'ab': (3, 16), 'cd': (8, 21), 'labA': (3, 21), 'labB': (3, 8), 'H': (0, 15), 'A': [((0, 15, 3, 21), 4), ((3, 8, 16), 11), ((8, 16, 15), 4)], 'B': [((0, 15, 16, 21), 4), ((3, 21, 16), 11), ((8, 3, 15), 4)], 'tree': [(3, 21), (3, 15), (0, 15), (0, 16), (8, 16)], 's': [((0, 15), 4), ((3, 8), 26), ((3, 15), 4), ((3, 21), 26), ((8, 16), 15), ((15, 16), 4), ((16, 21), 15)]}, {'ab': (3, 16), 'cd': (8, 21), 'labA': (3, 21), 'labB': (3, 8), 'H': (5, 12), 'A': [((3, 8, 16), 11), ((5, 3, 21), 1), ((8, 16, 5, 12), 4), ((12, 3, 21), 3)], 'B': [((3, 21, 16), 11), ((5, 16, 21), 1), ((8, 3, 5, 12), 1), ((8, 3, 12), 3), ((12, 5, 16, 21), 3)], 'tree': [(3, 21), (3, 12), (5, 12), (5, 16), (8, 16)], 's': [((3, 5), 1), ((3, 8), 26), ((3, 12), 3), ((3, 21), 26), ((5, 12), 4), ((5, 16), 4), ((8, 16), 15), ((16, 21), 15)]}, {'ab': (3, 16), 'cd': (8, 21), 'labA': (3, 21), 'labB': (3, 8), 'H': (5, 18), 'A': [((3, 8, 16), 11), ((5, 16, 8, 18), 4), ((5, 3, 21), 4)], 'B': [((3, 21, 16), 11), ((5, 3, 8, 18), 4), ((5, 16, 21), 4)], 'tree': [(3, 21), (3, 18), (8, 18), (8, 16), (5, 16)], 's': [((3, 5), 4), ((3, 8), 26), ((3, 21), 26), ((5, 16), 4), ((8, 16), 15), ((8, 18), 4), ((16, 21), 15)]}, {'ab': (3, 16), 'cd': (8, 21), 'labA': (3, 21), 'labB': (3, 8), 'H': (7, 14), 'A': [((3, 21, 7, 14), 4), ((3, 8, 16), 11), ((7, 8, 16), 1), ((14, 8, 16), 3)], 'B': [((3, 8, 7, 14), 1), ((3, 8, 14), 3), ((3, 21, 16), 11), ((7, 21, 16), 1), ((14, 7, 21, 16), 3)], 'tree': [(3, 21), (7, 21), (7, 14), (8, 14), (8, 16)], 's': [((3, 8), 26), ((3, 21), 26), ((7, 8), 1), ((7, 14), 4), ((7, 21), 4), ((8, 14), 3), ((8, 16), 15), ((16, 21), 15)]}]
GADGET_PLACEMENTS = [(0, (0, 2, 0, 0, 2)), (0, (0, 2, 2, 0, 1)), (0, (2, 2, 2, 1, 1)), (1, (0, 1, 0, 1, 2)), (2, (0, 1, 0, 1, 1)), (2, (0, 1, 1, 1, 1)), (2, (0, 2, 1, 1, 2)), (2, (0, 2, 2, 1, 2)), (2, (1, 1, 1, 0, 1)), (3, (0, 2, 1, 0, 2)), (3, (1, 1, 2, 2, 2)), (3, (1, 2, 1, 0, 2)), (3, (1, 2, 2, 2, 1)), (3, (2, 2, 2, 0, 2)), (4, (1, 1, 0, 1, 1)), (4, (2, 1, 2, 2, 1)), (4, (2, 2, 0, 2, 2)), (5, (0, 1, 0, 2, 2)), (6, (0, 2, 2, 1, 2)), (6, (1, 1, 2, 2, 1)), (6, (2, 2, 2, 1, 2)), (7, (1, 2, 1, 1, 1)), (7, (2, 1, 0, 1, 1)), (7, (2, 2, 1, 0, 2)), (7, (2, 2, 1, 2, 1)), (8, (0, 1, 1, 0, 2)), (9, (0, 1, 0, 1, 2)), (9, (0, 1, 1, 1, 2)), (9, (1, 1, 0, 1, 1)), (9, (1, 2, 1, 2, 1)), (9, (2, 1, 0, 2, 2)), (9, (2, 2, 1, 1, 1)), (9, (2, 2, 2, 2, 1)), (10, (2, 2, 1, 2, 2)), (11, (1, 2, 1, 0, 1)), (11, (2, 1, 0, 0, 1)), (12, (1, 2, 2, 0, 1)), (13, (0, 2, 2, 1, 2)), (14, (0, 2, 0, 0, 2)), (15, (1, 1, 2, 1, 1)), (16, (1, 2, 0, 0, 2)), (17, (2, 1, 2, 2, 1)), (18, (0, 1, 2, 0, 1)), (18, (1, 2, 2, 1, 2)), (19, (0, 1, 2, 1, 1)), (20, (0, 1, 0, 0, 1)), (21, (0, 1, 2, 1, 2)), (22, (1, 2, 0, 0, 1)), (23, (2, 1, 2, 0, 2)), (24, (0, 1, 1, 2, 2))]
EXAMPLE_GADGET = {'ab': (3, 16), 'cd': (5, 18), 'labA': (3, 18), 'labB': (3, 5), 'H': (10, 22),
                  'A': [((3, 5, 16), 11), ((3, 18, 10, 22), 4), ((10, 5, 16), 4)],
                  'B': [((3, 18, 16), 11), ((3, 5, 10, 22), 4), ((10, 18, 16), 4)],
                  'tree': [(3, 18), (10, 18), (10, 22), (5, 22), (5, 16)],
                  's': [((3, 5), 26), ((3, 18), 26), ((5, 10), 4), ((5, 16), 15), ((10, 18), 4), ((10, 22), 4),
                        ((16, 18), 15)]}


# ===========================================================================
# PART III.  Indirect addressing: circuits, switching, span, barriers
# ===========================================================================

class Rng:
    """deterministic 64-bit LCG (Knuth MMIX constants), integers only."""

    def __init__(self, seed):
        self.s = seed & ((1 << 64) - 1)

    def bits(self, n):
        out = 0
        got = 0
        while got < n:
            self.s = (self.s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            out |= (self.s >> 32) << got
            got += 32
        return out & ((1 << n) - 1)

    def below(self, m):
        check(m >= 1, "rng range")
        c = ceil_log2(m) + 8
        return self.bits(c) % m


# ---------------------------------------------------------------------------
# Boolean circuits (full B2 basis), bitsliced evaluation
# truth-table convention: output bit for inputs (x, y) is (tt >> (2x + y)) & 1
# ---------------------------------------------------------------------------

TT_NOR = 1
TT_NOTX_AND_Y = 2
TT_X_AND_NOTY = 4
TT_XOR = 6
TT_AND = 8
TT_XNOR = 9
TT_NOTX_OR_Y = 11
TT_OR = 14


class Circuit:
    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []

    def gate(self, tt, a, b):
        check(0 <= tt < 16, "truth table range")
        n = self.n_in + len(self.gates)
        check(0 <= a < n and 0 <= b < n, "acyclic gate inputs")
        self.gates.append((tt, a, b))
        return n

    def AND(self, a, b):
        return self.gate(TT_AND, a, b)

    def OR(self, a, b):
        return self.gate(TT_OR, a, b)

    def XOR(self, a, b):
        return self.gate(TT_XOR, a, b)

    def XNOR(self, a, b):
        return self.gate(TT_XNOR, a, b)

    def NOT(self, a):
        return self.gate(TT_NOR, a, a)

    def MUX(self, s, u, v):
        """s ? u : v with three AND, OR type gates (switching form)."""
        t1 = self.gate(TT_AND, s, u)
        t2 = self.gate(TT_X_AND_NOTY, v, s)
        return self.gate(TT_OR, t1, t2)

    def size(self):
        return len(self.gates)

    def evaluate(self, inputs, mask):
        vals = list(inputs)
        check(len(vals) == self.n_in, "input arity")
        for (tt, a, b) in self.gates:
            x = vals[a]
            y = vals[b]
            out = 0
            if tt & 1:
                out |= ~x & ~y
            if tt & 2:
                out |= ~x & y
            if tt & 4:
                out |= x & ~y
            if tt & 8:
                out |= x & y
            vals.append(out & mask)
        return vals


def bitslice(vectors, n_bits):
    """vectors: list of ints (n_bits each).  Returns per-input bitsliced ints."""
    cols = [0] * n_bits
    for v_idx, vec in enumerate(vectors):
        x = vec
        i = 0
        while x:
            if x & 1:
                cols[i] |= 1 << v_idx
            x >>= 1
            i += 1
    return cols


# ---------------------------------------------------------------------------
# Batcher's odd-even merge sort (comparator list for n = 2^p wires)
# ---------------------------------------------------------------------------

def batcher_pairs(n):
    pairs = []

    def merge(lo, hi, r):
        step = r * 2
        if step < hi - lo:
            merge(lo, hi, step)
            merge(lo + r, hi, step)
            for i in range(lo + r, hi - r, step):
                pairs.append((i, i + r))
        else:
            pairs.append((lo, lo + r))

    def srt(lo, hi):
        if hi - lo >= 1:
            mid = lo + ((hi - lo) >> 1)
            srt(lo, mid)
            srt(mid + 1, hi)
            merge(lo, hi, 1)

    srt(0, n - 1)
    return pairs


def batcher_count(p):
    """(p^2 - p + 4) 2^(p-2) - 1 comparators for n = 2^p, p >= 1."""
    return (((p * p - p + 4) << p) >> 2) - 1


def pattern_bit(i, n):
    """bitsliced value of bit i over all 2^n vectors v (bit v set iff bit i of v is 1)."""
    total = 1 << n
    block = ((1 << (1 << i)) - 1) << (1 << i)      # one period of length 2^(i+1)
    period = 1 << (i + 1)
    val = block
    length = period
    while length < total:
        val |= val << length
        length *= 2
    return val & ((1 << total) - 1)


def check_batcher():
    say("[B] Batcher odd-even merge sort networks")
    for p in range(1, 5):
        n = 1 << p
        pairs = batcher_pairs(n)
        check(len(pairs) == batcher_count(p), "Batcher count p=%d" % p)
        for (i, j) in pairs:
            check(0 <= i < j < n, "comparator orientation")
        total = 1 << n
        mask = (1 << total) - 1
        wires = [pattern_bit(i, n) for i in range(n)]
        for (i, j) in pairs:
            lo = wires[i] & wires[j]
            hi = wires[i] | wires[j]
            wires[i] = lo
            wires[j] = hi
        for i in range(n - 1):
            check((wires[i] & ~wires[i + 1]) & mask == 0, "0-1 sortedness n=%d" % n)
        say("  n=%d: %d comparators = (p^2-p+4)2^(p-2)-1, sorts all %d 0-1 inputs"
            % (n, len(pairs), total))
    for p in range(5, 13):
        check(len(batcher_pairs(1 << p)) == batcher_count(p), "Batcher count p=%d" % p)
    say("  comparator-count formula also matches the generator for 2^5..2^12 wires")


# ---------------------------------------------------------------------------
# Section 1: parameters of PermEq_d (Regime I) and Regime II
# ---------------------------------------------------------------------------

def params(d):
    D = 1 << d
    b = d
    k = idiv(D, 2 * d)
    beta = ceil_log2(d)
    B = 1 << beta
    N = D + k * d + k * b
    return D, b, k, beta, B, N


def check_parameters():
    say("[P] parameter accounting")
    for d in range(3, 200):
        D, b, k, beta, B, N = params(d)
        check(k >= 1, "k >= 1")
        check(2 * k * d <= D and D - 2 * d < 2 * k * d, "2kd in (D-2d, D]")
        check(2 * D - 2 * d < N <= 2 * D, "N in (2D-2d, 2D]")
        check(d <= B < 2 * d or (d == B), "d <= B < 2d")
        check(B <= 2 * d - 1 or d == 1, "B <= 2d-1")
        check(k <= (D >> beta), "k B <= D (injective aligned addresses exist)")
        check(beta + b <= 2 * B, "offset + window fit in payload")
        # control entropy H(A) = k d bits, with D - 2d < 2kd <= D
        check(2 * (k * d) <= D and 2 * (k * d) > D - 2 * d, "2 H(A) = 2kd lies in (D - 2d, D]")
        # Regime II
        N2 = D * (d + 2)
        check(N2 == D * d + 2 * D, "Regime II length")
    say("  d=3..199: N = D + 2kd in (2D-2d, 2D], 2kd in (D-2d, D], kB <= D, beta+b <= 2B")


# ---------------------------------------------------------------------------
# [S] sort-and-scan circuits
# ---------------------------------------------------------------------------

def compare_exchange(C, r1, r2, kappa, mode):
    """ascending compare-exchange; keys are r[0:kappa], least significant first."""
    u = r1
    v = r2
    g = C.gate(TT_X_AND_NOTY, u[0], v[0])
    es = [None] * kappa
    for i in range(1, kappa):
        e = C.XOR(u[i], v[i])
        es[i] = e
        g = C.MUX(e, u[i], g)
    L = len(r1)
    if mode == "xor":
        n1 = []
        n2 = []
        for i in range(L):
            if i < kappa and es[i] is not None:
                e = es[i]
            else:
                e = C.XOR(u[i], v[i])
            dl = C.AND(g, e)
            n1.append(C.XOR(u[i], dl))
            n2.append(C.XOR(v[i], dl))
        return n1, n2
    n1 = [C.MUX(g, v[i], u[i]) for i in range(L)]
    n2 = [C.MUX(g, u[i], v[i]) for i in range(L)]
    return n1, n2


def comparator_cost(kappa, w, mode):
    L = kappa + w
    compare = 1 + 4 * (kappa - 1)
    if mode == "xor":
        return compare + 4 * L - (kappa - 1)
    return compare + 6 * L


def input_layout(d):
    D, b, k, beta, B, N = params(d)
    X = list(range(D))
    A = [[D + j * d + l for l in range(d)] for j in range(k)]
    Y = [[D + k * d + j * b + t for t in range(b)] for j in range(k)]
    return X, A, Y


def build_records(C, d, c0, c1, with_index):
    D, b, k, beta, B, N = params(d)
    X, A, Y = input_layout(d)
    nD = D >> beta
    n = nD + k
    p = ceil_log2(n)
    n2 = 1 << p
    kappa = (d - beta) + 2
    w = 2 * B
    jb = ceil_log2(k) if k > 1 else 1
    recs = []
    for c in range(nD):
        key = [c0] + [c1 if (c >> l) & 1 else c0 for l in range(d - beta)] + [c0]
        pay = [X[(c * B + i) % D] for i in range(w)]
        if with_index:
            pay = pay + [c0] * jb
        recs.append(key + pay)
    for j in range(k):
        key = [c1] + [A[j][beta + l] for l in range(d - beta)] + [c0]
        if with_index:
            pay = [A[j][l] for l in range(beta)] + [c0] * (w - beta)
            pay = pay + [c1 if (j >> l) & 1 else c0 for l in range(jb)]
        else:
            pay = [A[j][l] for l in range(beta)] + Y[j] + [c0] * (w - beta - b)
        recs.append(key + pay)
    for _ in range(n2 - n):
        key = [c0] + [c1] * (d - beta) + [c1]
        pay = [c0] * (w + (jb if with_index else 0))
        recs.append(key + pay)
    return recs, kappa, w, n2, jb


def build_permeq(d, mode="xor"):
    """sort-and-scan circuit for the predicate PermEq_d (sort-and-scan theorem)."""
    D, b, k, beta, B, N = params(d)
    C = Circuit(N)
    c0 = C.XOR(0, 0)
    c1 = C.XNOR(0, 0)
    recs, kappa, w, n2, _ = build_records(C, d, c0, c1, False)
    pairs = batcher_pairs(n2)
    for (i, j) in pairs:
        recs[i], recs[j] = compare_exchange(C, recs[i], recs[j], kappa, mode)
    R = [c0] * w
    chks = []
    for pos in range(n2):
        rec = recs[pos]
        tau = rec[0]
        pay = rec[kappa:]
        off = pay[:beta]
        yy = pay[beta:beta + b]
        cur = list(R)
        for l in range(beta):
            sh = 1 << l
            cur = [C.MUX(off[l], cur[i + sh] if i + sh < w else c0, cur[i]) for i in range(w)]
        eqs = [C.XNOR(cur[t], yy[t]) for t in range(b)]
        okb = eqs[0]
        for t in range(1, b):
            okb = C.AND(okb, eqs[t])
        chks.append(C.gate(TT_NOTX_OR_Y, tau, okb))
        R = [C.MUX(tau, R[i], pay[i]) for i in range(w)]
    out = chks[0]
    for pos in range(1, n2):
        out = C.AND(out, chks[pos])
    return C, out, len(pairs), kappa, w, n2


def permeq_gate_formula(d, mode="xor"):
    D, b, k, beta, B, N = params(d)
    nD = D >> beta
    n2 = 1 << ceil_log2(nD + k)
    kappa = (d - beta) + 2
    w = 2 * B
    p = ceil_log2(n2)
    cmp = batcher_count(p) if p >= 1 else 0
    per_pos = 3 * w * beta + 2 * b + 3 * w
    return 2 + cmp * comparator_cost(kappa, w, mode) + n2 * per_pos + (n2 - 1)


def window(Xint, D, a, b):
    return [(Xint >> ((a + t) % D)) & 1 for t in range(b)]


def pack_input(d, Xint, avec, ylist):
    D, b, k, beta, B, N = params(d)
    v = Xint
    for j in range(k):
        v |= avec[j] << (D + j * d)
    for j in range(k):
        for t in range(b):
            v |= ylist[j][t] << (D + k * d + j * b + t)
    return v


def permeq_ref(d, vec):
    D, b, k, beta, B, N = params(d)
    Xint = vec & ((1 << D) - 1)
    for j in range(k):
        a = (vec >> (D + j * d)) & (D - 1)
        for t in range(b):
            y = (vec >> (D + k * d + j * b + t)) & 1
            if y != (Xint >> ((a + t) % D)) & 1:
                return 0
    return 1


def test_vectors_permeq(d, rng, n_base, all_addr=False):
    """structured tests: correct Y, every single-bit corruption of Y, random Y,
    and adversarial addresses (wrap-around, coincident, block boundaries)."""
    D, b, k, beta, B, N = params(d)
    vecs = []
    specials = [0, D - 1, D - 2, B - 1, B, D - B, D - B - 1, 1]
    if all_addr:
        for acode in range(1 << (k * d)):
            avec = [(acode >> (j * d)) & (D - 1) for j in range(k)]
            for _ in range(n_base):
                Xint = rng.bits(D)
                ys = [window(Xint, D, avec[j], b) for j in range(k)]
                base = pack_input(d, Xint, avec, ys)
                vecs.append(base)
                for j in range(k):
                    for t in range(b):
                        vecs.append(base ^ (1 << (D + k * d + j * b + t)))
                vecs.append(pack_input(d, Xint, avec,
                                       [[rng.bits(1) for _ in range(b)] for _ in range(k)]))
        return vecs
    for it in range(n_base):
        Xint = rng.bits(D)
        if it % 4 == 0:
            avec = [specials[(idiv(it, 4) + j) % len(specials)] % D for j in range(k)]
        elif it % 4 == 1:
            a0 = rng.below(D)
            avec = [a0] * k
        else:
            avec = [rng.below(D) for _ in range(k)]
        ys = [window(Xint, D, avec[j], b) for j in range(k)]
        base = pack_input(d, Xint, avec, ys)
        vecs.append(base)
        for j in range(k):
            for t in range(b):
                vecs.append(base ^ (1 << (D + k * d + j * b + t)))
        vecs.append(pack_input(d, Xint, avec, [[rng.bits(1) for _ in range(b)] for _ in range(k)]))
    return vecs


def run_circuit(C, out, vecs, n_in):
    T = len(vecs)
    mask = (1 << T) - 1
    cols = bitslice(vecs, n_in)
    vals = C.evaluate(cols, mask)
    return vals[out], mask


def check_permeq_circuits():
    say("[S] sort-and-scan circuits for the predicate PermEq_d (sort-and-scan theorem)")
    rng = Rng(166)
    table = []
    for d in range(3, 7):
        D, b, k, beta, B, N = params(d)
        C, out, ncmp, kappa, w, n2 = build_permeq(d, "xor")
        check(C.size() == permeq_gate_formula(d, "xor"), "gate formula d=%d" % d)
        if d == 3:
            vecs = list(range(1 << N))
        elif d == 4:
            vecs = test_vectors_permeq(d, rng, 4, True)
        else:
            vecs = test_vectors_permeq(d, rng, {5: 900, 6: 300}[d])
        got, mask = run_circuit(C, out, vecs, N)
        exp = 0
        acc = 0
        for i, v in enumerate(vecs):
            if permeq_ref(d, v):
                exp |= 1 << i
                acc += 1
        check(got == exp, "PermEq circuit correct d=%d" % d)
        table.append((d, D, k, b, N, n2, ncmp, C.size(), len(vecs), acc))
    for (d, D, k, b, N, n2, ncmp, size, T, acc) in table:
        say("  d=%d D=%d k=%d b=%d N=%d: %d records, %d comparators, %d gates; "
            "agrees with the definition on %d inputs (%d accepted)%s"
            % (d, D, k, b, N, n2, ncmp, size, T, acc, " [exhaustive]" if d == 3 else ""))
    # growth of the explicit Batcher-based bound
    say("  explicit Batcher-based gate bound G(d) (formula, verified equal to the built size for d=3..6):")
    for d in (8, 12, 16, 20, 24, 32, 40, 48, 64):
        D, b, k, beta, B, N = params(d)
        G = permeq_gate_formula(d)
        # G <= 10 N d^2 and G >= N d (shows the d^2 = log^2 growth of the Batcher instance)
        check(G <= 10 * N * d * d, "G(d) <= 10 N d^2 at d=%d" % d)
        check(G >= N * d, "G(d) >= N d at d=%d" % d)
        say("    d=%d: N=%d, G=%d, G : N d^2 = %s" % (d, N, G, dec(Fraction(G, N * d * d), 4)))
    for d in range(7, 300):
        D, b, k, beta, B, N = params(d)
        check(permeq_gate_formula(d) <= 10 * N * d * d, "G <= 10 N d^2 for d=%d" % d)
    say("  G(d) <= 10 N d^2 for all 7 <= d < 300 (so the explicit circuit is O(N log^2 N))")


# ---------------------------------------------------------------------------
# [S2] Regime II: D single-bit lookups with d-bit addresses (one-bit lookups)
# ---------------------------------------------------------------------------

def build_permeq2(d, mode="xor"):
    """inputs: X at 0..D-1, a_i bit l at D + i*d + l, Y_i at D + D*d + i;
    predicate: Y_i = X_{a_i} for all i (addresses arbitrary; permutations are a special case)."""
    D = 1 << d
    N = D * (d + 2)
    C = Circuit(N)
    c0 = C.XOR(0, 0)
    c1 = C.XNOR(0, 0)
    recs = []
    for i in range(D):
        recs.append([c0] + [c1 if (i >> l) & 1 else c0 for l in range(d)] + [i])
    for i in range(D):
        recs.append([c1] + [D + i * d + l for l in range(d)] + [D + D * d + i])
    kappa = d + 1
    n2 = 2 * D
    pairs = batcher_pairs(n2)
    for (i, j) in pairs:
        recs[i], recs[j] = compare_exchange(C, recs[i], recs[j], kappa, mode)
    R = c0
    chks = []
    for pos in range(n2):
        tau = recs[pos][0]
        pay = recs[pos][kappa]
        eq = C.XNOR(R, pay)
        chks.append(C.gate(TT_NOTX_OR_Y, tau, eq))
        R = C.MUX(tau, R, pay)
    out = chks[0]
    for pos in range(1, n2):
        out = C.AND(out, chks[pos])
    return C, out, len(pairs)


def permeq2_gate_formula(d, mode="xor"):
    D = 1 << d
    p = d + 1
    return 2 + batcher_count(p) * comparator_cost(d + 1, 1, mode) + 2 * D * 5 + (2 * D - 1)


def permeq2_ref(d, vec):
    D = 1 << d
    for i in range(D):
        a = (vec >> (D + i * d)) & (D - 1)
        if ((vec >> (D + D * d + i)) & 1) != ((vec >> a) & 1):
            return 0
    return 1


def check_permeq2():
    say("[S2] Regime II sort-and-scan circuits (one-bit lookups): D lookups of one bit, d-bit addresses")
    rng = Rng(2166)
    for d in (2, 3):
        D = 1 << d
        N = D * (d + 2)
        C, out, ncmp = build_permeq2(d)
        check(C.size() == permeq2_gate_formula(d), "Regime II gate formula d=%d" % d)
        if d == 2:
            vecs = list(range(1 << N))
        else:
            vecs = []
            for it in range(1500):
                Xint = rng.bits(D)
                if it % 2 == 0:
                    # a uniformly random permutation (Fisher-Yates with the integer RNG)
                    perm = list(range(D))
                    for t in range(D - 1, 0, -1):
                        u = rng.below(t + 1)
                        perm[t], perm[u] = perm[u], perm[t]
                    avec = perm
                else:
                    avec = [rng.below(D) for _ in range(D)]
                v = Xint
                for i in range(D):
                    v |= avec[i] << (D + i * d)
                base = v
                for i in range(D):
                    base |= ((Xint >> avec[i]) & 1) << (D + D * d + i)
                vecs.append(base)
                for i in range(D):
                    vecs.append(base ^ (1 << (D + D * d + i)))
                vecs.append(v | (rng.bits(D) << (D + D * d)))
        got, mask = run_circuit(C, out, vecs, N)
        exp = 0
        acc = 0
        for i, v in enumerate(vecs):
            if permeq2_ref(d, v):
                exp |= 1 << i
                acc += 1
        check(got == exp, "Regime II circuit correct d=%d" % d)
        say("  d=%d D=%d N=D(d+2)=%d: %d records, %d comparators, %d gates (= formula); agrees with "
            "the definition on %d inputs (%d accepted)%s"
            % (d, D, N, 2 * D, ncmp, C.size(), len(vecs), acc, " [exhaustive]" if d == 2 else ""))
    for d in range(4, 200):
        D = 1 << d
        N = D * (d + 2)
        G = permeq2_gate_formula(d)
        check(G <= 6 * N * d * d, "Regime II Batcher circuit <= 6 N d^2 at d=%d" % d)
    say("  explicit Batcher instance: G_II(d) <= 6 N d^2 for 4 <= d < 200, i.e. O(N log^2 N)")


# ---------------------------------------------------------------------------
# [SW] switching circuits for the multi-output lookup BL_d (switching theorem)
# ---------------------------------------------------------------------------

def build_bl_switching(d):
    """two-sort switching circuit for BL_d (multi-output), mux-only data path."""
    D, b, k, beta, B, N0 = params(d)
    n_in = D + k * d
    C = Circuit(n_in)
    c0 = C.XOR(0, 0)
    c1 = C.XNOR(0, 0)
    recs, kappa, w, n2, jb = build_records(C, d, c0, c1, True)
    for (i, j) in batcher_pairs(n2):
        recs[i], recs[j] = compare_exchange(C, recs[i], recs[j], kappa, "mux")
    R = [c0] * w
    recs2 = []
    for pos in range(n2):
        rec = recs[pos]
        tau = rec[0]
        pay = rec[kappa:kappa + w]
        idx = rec[kappa + w:kappa + w + jb]
        # gate the offset by tau: at data positions the first beta payload bits are
        # data bits, and a data-dependent select would break the switching property
        off = [C.AND(tau, pay[l]) for l in range(beta)]
        cur = list(R)
        for l in range(beta):
            sh = 1 << l
            cur = [C.MUX(off[l], cur[i + sh] if i + sh < w else c0, cur[i]) for i in range(w)]
        ntau = C.NOT(tau)
        recs2.append(list(idx) + [ntau] + cur[:b])
        R = [C.MUX(tau, R[i], pay[i]) for i in range(w)]
    kappa2 = jb + 1
    for (i, j) in batcher_pairs(n2):
        recs2[i], recs2[j] = compare_exchange(C, recs2[i], recs2[j], kappa2, "mux")
    outs = []
    for j in range(k):
        outs.extend(recs2[j][kappa2:kappa2 + b])
    return C, outs


def check_switching():
    say("[SW] switching (selector-only) circuits for the multi-output lookup BL_d")
    for d in (3, 4):
        D, b, k, beta, B, N0 = params(d)
        n_in = D + k * d
        C, outs = build_bl_switching(d)
        # evaluate: for each address tuple, all X at once (bitsliced over X)
        TX = 1 << D
        maskX = (1 << TX) - 1
        lits = [pattern_bit(i, D) for i in range(D)]
        litset = {}
        for i in range(D):
            litset[lits[i]] = ("x", i)
            litset[maskX ^ lits[i]] = ("notx", i)
        n_addr = 1 << (k * d)
        step = 1 if d == 3 else 7
        tested = 0
        for acode in range(0, n_addr, step):
            avec = [(acode >> (j * d)) & (D - 1) for j in range(k)]
            cols = lits + [maskX if (acode >> l) & 1 else 0 for l in range(k * d)]
            vals = C.evaluate(cols, maskX)
            for g in range(n_in, n_in + C.size()):
                v = vals[g]
                check(v == 0 or v == maskX or v in litset,
                      "switching property d=%d gate %d" % (d, g))
            for j in range(k):
                for t in range(b):
                    check(vals[outs[j * b + t]] == lits[(avec[j] + t) % D],
                          "BL output d=%d" % d)
            tested += 1
        bound = k * b * (d - beta - 1)
        check(C.size() >= bound, "switching lower bound consistent")
        say("  d=%d: switching BL circuit with %d gates; for %d address tuples every gate is a "
            "constant or a literal of X and all %d outputs are correct for all 2^%d X"
            % (d, C.size(), tested, k * b, D))


def check_switching_arithmetic():
    say("[W] arithmetic of the switching lower bound (switching theorem)")
    # sum_{r=1}^{n} ceil(log2 r) = n*ceil(log2 n) - 2^ceil(log2 n) + 1
    s = 0
    for n in range(1, 5001):
        s += ceil_log2(n)
        c = ceil_log2(n)
        check(s == n * c - (1 << c) + 1, "ceil-log sum formula n=%d" % n)
    for q in range(0, 21):
        n = 1 << q
        s = sum(ceil_log2(r) for r in range(1, n + 1)) if q <= 14 else None
        if s is not None:
            check(s == (q - 1) * n + 1 if q >= 1 else s == 0, "power-of-two sum q=%d" % q)
    # uniform marginal of c_j under uniform injective aligned tuples
    for n0 in range(2, 9):
        for k in range(1, n0 + 1):
            counts = [0] * n0
            for tup in product(range(n0), repeat=k):
                if len(set(tup)) == k:
                    counts[tup[0]] += 1
            check(len(set(counts)) == 1, "uniform marginal n0=%d k=%d" % (n0, k))
    # final inequality: 4kb(d-beta-1) >= N(d-beta-2) for d >= 6
    for d in range(6, 400):
        D, b, k, beta, B, N = params(d)
        check(4 * k * b * (d - beta - 1) >= N * (d - beta - 2), "switching bound in N, d=%d" % d)
        check((1 << (d - 1)) >= d * (d - beta - 1), "2^(d-1) >= d(d-beta-1), d=%d" % d)
    for d in range(7, 400):
        check((1 << (d - 1)) >= d * d, "2^(d-1) >= d^2 for d >= 7")
    say("  ceil-log sums (n<=5000), uniform marginals (n0<=8), 4kb(d-beta-1) >= N(d-beta-2) "
        "for 6 <= d < 400")


# ---------------------------------------------------------------------------
# [L] span dimension of the routing operators (span theorem)
# ---------------------------------------------------------------------------

def rank_f2(vectors):
    basis = {}
    r = 0
    for v in vectors:
        x = v
        while x:
            hb = x.bit_length() - 1
            if hb in basis:
                x ^= basis[hb]
            else:
                basis[hb] = x
                r += 1
                break
    return r


def lookup_matrix(D, k, b, avec):
    v = 0
    for j in range(k):
        for t in range(b):
            row = j * b + t
            col = (avec[j] + t) % D
            v |= 1 << (row * D + col)
    return v


def shift_matrix(k, m, b, svec):
    """bank shift layer of T_N: row (j, i, l) <- bank j block (i + s_j) mod m bit l."""
    n = k * m * b
    v = 0
    for j in range(k):
        for i in range(m):
            for l in range(b):
                row = (j * m + i) * b + l
                col = (j * m + (i + svec[j]) % m) * b + l
                v |= 1 << (row * n + col)
    return v


def check_span():
    say("[L] F2-span of the routing operators (span theorem)")
    for (D, k, b) in [(4, 1, 2), (4, 2, 2), (4, 3, 1), (8, 1, 3), (8, 2, 3), (8, 3, 2),
                      (16, 2, 4), (16, 3, 3), (8, 4, 3)]:
        mats = [lookup_matrix(D, k, b, list(av)) for av in product(range(D), repeat=k)]
        r_all = rank_f2(mats)
        r_diff = rank_f2([m ^ mats[0] for m in mats])
        check(r_all == k * (D - 1) + 1, "span dim lookup (D,k,b)=(%d,%d,%d)" % (D, k, b))
        check(r_diff == k * (D - 1), "difference span lookup (D,k,b)=(%d,%d,%d)" % (D, k, b))
        say("  lookup  D=%2d k=%d b=%d: dim span{S_A} = %3d = k(D-1)+1, dim span{S_A - S_A0} = %3d"
            % (D, k, b, r_all, r_diff))
    for (k, m, b) in [(2, 3, 1), (2, 5, 2), (3, 4, 1), (3, 3, 2), (4, 3, 1), (2, 7, 1)]:
        mats = [shift_matrix(k, m, b, list(sv)) for sv in product(range(m), repeat=k)]
        r_all = rank_f2(mats)
        check(r_all == k * (m - 1) + 1, "span dim shifts (k,m,b)=(%d,%d,%d)" % (k, m, b))
        say("  shifts  k=%d m=%d b=%d: dim span{S_s} = %3d = k(m-1)+1 (input size k*m*b = %d)"
            % (k, m, b, r_all, k * m * b))
    for d in range(3, 400):
        D, b, k, beta, B, N = params(d)
        check(16 * d * k * (D - 1) >= N * N, "16 d k (D-1) >= N^2 at d=%d" % d)
        check(d < 5 or D >= 4 * d + 2, "D >= 4d + 2 at d=%d" % d)
    for d in (3, 4, 5, 10, 20, 32, 64):
        D, b, k, beta, B, N = params(d)
        need = k * (D - 1) + 1
        say("  d=%d: N=%d, total product length must be >= k(D-1)+1 = %d >= N^2 : 16d = %s"
            % (d, N, need, dec(Fraction(N * N, 16 * d), 1)))
    say("  16 d k (D-1) >= N^2 for all 3 <= d < 400")


# ---------------------------------------------------------------------------
# [M] single-letter control information (control information)
# ---------------------------------------------------------------------------

def independent(counts_joint, wvals, avals):
    """counts_joint[(w, a)] integer counts of a uniform finite experiment."""
    total = sum(counts_joint.values())
    cw = {}
    ca = {}
    for (wv, av), c in counts_joint.items():
        cw[wv] = cw.get(wv, 0) + c
        ca[av] = ca.get(av, 0) + c
    for wv in wvals:
        for av in avals:
            if counts_joint.get((wv, av), 0) * total != cw.get(wv, 0) * ca.get(av, 0):
                return False
    return True


def check_synergy():
    say("[M] single-letter control information is not cut-additive (control information)")
    for m in range(1, 5):
        exps = list(product(range(2), repeat=2 * m))   # (a_1..a_m, x_1..x_m)
        nwires = 2 * m
        for e in range(nwires):
            joint = {}
            for ex in exps:
                a = ex[:m]
                x = ex[m:]
                i = e >> 1
                wv = (a[i] ^ x[i]) if e % 2 == 0 else x[i]
                joint[(wv, a)] = joint.get((wv, a), 0) + 1
            check(independent(joint, [0, 1], list(product(range(2), repeat=m))),
                  "wire %d independent of A (m=%d)" % (e, m))
        # A is a function of the boundary vector, and A is uniform on 2^m values
        seen = {}
        for ex in exps:
            a = ex[:m]
            x = ex[m:]
            wvec = tuple(v for i in range(m) for v in (a[i] ^ x[i], x[i]))
            if wvec in seen:
                check(seen[wvec] == a, "A determined by the boundary (m=%d)" % m)
            seen[wvec] = a
        check(len(set(seen.values())) == (1 << m), "A uniform on 2^m values")
        say("  m=%d: each of the %d boundary wires is independent of A (single-letter I = 0), "
            "yet A is a function of the boundary vector (joint I = H(A) = %d bits)" % (m, 2 * m, m))
    for D in (2, 4, 8):
        joint = {}
        for X in range(1 << D):
            for a in range(D):
                wv = (X >> a) & 1
                joint[(wv, a)] = joint.get((wv, a), 0) + 1
        check(independent(joint, [0, 1], list(range(D))), "multiplexer output independent of a")
    say("  multiplexer output X_a is independent of a for D = 2, 4, 8 (uniform X, a)")
    # wire statistics in the d=3 sort-and-scan circuit under the accepting law
    d = 3
    D, b, k, beta, B, N = params(d)
    C, out, ncmp, kappa, w, n2 = build_permeq(d, "xor")
    vecs = []
    amask = {}
    for a in range(D):
        amask[a] = 0
    idx = 0
    for X in range(1 << D):
        for a in range(D):
            ys = [window(X, D, a, b)]
            vecs.append(pack_input(d, X, [a], ys))
            amask[a] |= 1 << idx
            idx += 1
    T = len(vecs)
    mask = (1 << T) - 1
    vals = C.evaluate(bitslice(vecs, N), mask)
    check(vals[out] == mask, "accepting law accepted")
    per_a = idiv(T, D)
    zero_i = 0
    pos_i = 0
    a_only = 0
    const = 0
    zero_nonconst = 0
    for (tt, ga, gb) in C.gates:
        for src in (ga, gb):
            v = vals[src]
            ones = [popcount(v & amask[a]) for a in range(D)]
            isconst = (v == 0 or v == mask)
            if isconst:
                const += 1
            if len(set(ones)) == 1:
                zero_i += 1
                if not isconst:
                    zero_nonconst += 1
            else:
                pos_i += 1
            if all(o == 0 or o == per_a for o in ones):
                a_only += 1
    say("  d=3 sort-and-scan circuit (%d gates, %d wires) under the accepting law "
        "(X, a uniform, Y = BL(X, a)): %d wires have I(W;A) = 0 exactly (%d constant, %d non-constant), "
        "%d have I(W;A) > 0; %d wires are functions of A alone (%d of them non-constant)"
        % (C.size(), 2 * C.size(), zero_i, const, zero_nonconst, pos_i, a_only, a_only - const))
    check(zero_i + pos_i == 2 * C.size(), "wire census")
    check(zero_nonconst > 0, "some non-constant wires carry zero single-letter control information")
    return (C.size(), zero_i, pos_i, a_only)


# ---------------------------------------------------------------------------
# [A] leg counts, [F] Kraft centers
# ---------------------------------------------------------------------------

def check_leg_counts():
    say("[A] leg counts: data-matching legs versus all legs")
    for d in range(3, 200):
        D, b, k, beta, B, N = params(d)
        # data-matching legs: kb pairs; all legs: N
        check(N < 4 * k * b + 4 * d, "N < 4kb + 4d")
        # Regime II: legs D(d+2), data-matching pairs D
        check(D * (d + 2) == N2_len(d), "Regime II legs")
    say("  Regime I: N < 4kb + 4d (ratio of all legs to data-matching legs <= 4 + o(1)); "
        "Regime II: ratio = d + 2")
    say("[F] Kraft centers")
    for T in range(1, 1 << 14):
        c = ceil_log2(T)
        check(T <= (1 << c), "Kraft at the center: T 2^-ceil(log2 T) <= 1")
        check((1 << c) < 2 * T or T == 1, "ceil(log2 T) < log2 T + 1")
    say("  Kraft T*2^(-ceil log2 T) <= 1 and 2^ceil(log2 T) < 2T for 2 <= T < 2^14")


def N2_len(d):
    D = 1 << d
    return D * (d + 2)


# ---------------------------------------------------------------------------
# [C] universal cut barrier (cut barrier)
# ---------------------------------------------------------------------------

def check_cut_barrier():
    say("[C] universal cut barrier (cut barrier)")
    for N in range(2, 11):
        # chain A: gate a_i (1 <= i <= N-1) has input ancestors {1..i+1}
        # input j feeds a_max(1, j-1); chain B: b_i has ancestors {N-i..N}; input j feeds b_max(1, N-j)
        ancA = {}
        ancB = {}
        for i in range(1, N):
            ancA[i] = set(range(1, i + 2))
            ancB[i] = set(range(N - i, N + 1))
        for j in range(1, N + 1):
            fa = max(1, j - 1)
            fb = max(1, N - j)
            check(j in ancA[fa] and j in ancB[fb], "feeding map")
        for r in range(1, N):
            for I1 in combinations(range(1, N + 1), r):
                S = set(I1)
                for u in I1:
                    ga = max(1, u - 1)
                    gb = max(1, N - u)
                    check(not ancA[ga] <= S or not ancB[gb] <= S,
                          "chain export N=%d I1=%s u=%d" % (N, I1, u))
    say("  two opposite chains: for N <= 10 and every proper input set I1, every u in I1 has an "
        "out-edge into a gate depending on an input outside I1 (so |delta+(S)| >= n_S)")
    # undirected part: the 3-cube has edge expansion 1
    V = 8
    edges = [(u, u ^ (1 << i)) for u in range(V) for i in range(3) if u < u ^ (1 << i)]
    worst = None
    for S in range(1, (1 << V) - 1):
        s = popcount(S)
        cut = sum(1 for (u, v) in edges if ((S >> u) & 1) != ((S >> v) & 1))
        m = min(s, V - s)
        check(cut >= m, "cube expansion")
        check(2 * cut >= m + 1, "doubled cube cut >= min + 1")
        q = Fraction(cut, m)
        if worst is None or q < worst:
            worst = q
    check(worst == 1, "cube edge expansion is exactly 1")
    say("  3-cube: |delta(S)| >= min(|S|, 8-|S|) for all 254 proper S (edge expansion exactly 1)")
    # end-to-end: build G_N (two chains + m gadget gates per expander edge + output tree) and
    # compute, by integer max-flow, the minimum cut over all vertex sets with a prescribed
    # input split and sink side (two-sided), and over predecessor-closed sets (one-sided).
    cases = [(N, [(u, v) for u in range(N) for v in range(u + 1, N)]) for N in range(2, 7)]
    cases.append((8, edges))   # the 3-cube on 8 inputs, edge expansion 1
    for (N, Hedges) in cases:
        h = None
        for Tm in range(1, (1 << N) - 1):
            t = popcount(Tm)
            if 2 * t <= N:
                c = sum(1 for (u, v) in Hedges if ((Tm >> u) & 1) != ((Tm >> v) & 1))
                q = Fraction(c, t)
                if h is None or q < h:
                    h = q
        m = -idiv(-3 * h.denominator, h.numerator)          # m = ceil(3 : h)
        check(m * h >= 3, "m h >= 3")
        dag, n_nodes, sink = build_barrier_dag(N, Hedges, m)
        check(len(set(dag)) == len(dag), "no parallel edges in G_N")
        indeg = [0] * n_nodes
        deg = [0] * n_nodes
        for (a, b) in dag:
            check(a < b, "edges go forward (acyclic by construction)")
            indeg[b] += 1
            deg[a] += 1
            deg[b] += 1
        check(all(indeg[g] == 2 for g in range(N, n_nodes)) and all(indeg[u] == 0 for u in range(N)),
              "inputs are sources, every gate has in-degree 2")
        maxdeg_in = max(deg[u] for u in range(N))
        check(maxdeg_in <= 2 + m * max(sum(1 for e in Hedges if u in e) for u in range(N)),
              "input degree <= 2 + m Delta")
        check(all(deg[g] <= 3 for g in range(N, n_nodes)), "gate degree <= 3")
        full = (1 << N) - 1
        for Im in range(0, 1 << N):
            nI = popcount(Im)
            for sink_in in (0, 1):
                if (Im == full and sink_in == 1) or (Im == 0 and sink_in == 0):
                    continue
                need = min(nI, N - nI + 1) if sink_in == 0 else min(N - nI, nI + 1)
                cut = min_cut_two_sided(dag, n_nodes, N, Im, sink, sink_in)
                check(cut >= need, "two-sided cut N=%d I=%d sink_in=%d" % (N, Im, sink_in))
            if Im != 0:
                need = nI if Im != full else 1
                cut = min_cut_one_sided(dag, n_nodes, N, Im, sink)
                check(cut >= need, "one-sided cut N=%d I=%d" % (N, Im))
        say("  G_N built for N=%d (%s, edge expansion %s, m=%d): %d nodes, max input degree %d; "
            "max-flow min cuts dominate the trivial requirements for all %d input splits"
            % (N, "K_N" if N <= 6 else "3-cube", dec(h, 2), m, n_nodes, maxdeg_in, 1 << N))


def build_barrier_dag(N, Hedges, m):
    """inputs 0..N-1; returns (edge list of node pairs, node count, sink)."""
    dag = []
    cnt = [N]

    def gate(p, q):
        g = cnt[0]
        cnt[0] += 1
        dag.append((p, g))
        dag.append((q, g))
        return g

    leaves = []
    g = gate(0, 1)
    for i in range(2, N):
        g = gate(g, i)
    leaves.append(g)
    g = gate(N - 1, N - 2)
    for i in range(N - 3, -1, -1):
        g = gate(g, i)
    leaves.append(g)
    for (u, v) in Hedges:
        for _ in range(m):
            leaves.append(gate(u, v))
    while len(leaves) > 1:
        nxt = []
        for i in range(0, len(leaves) - 1, 2):
            nxt.append(gate(leaves[i], leaves[i + 1]))
        if len(leaves) % 2 == 1:
            nxt.append(leaves[-1])
        leaves = nxt
    return dag, cnt[0], leaves[0]


def maxflow(n, arcs, s, t):
    """Edmonds-Karp on integer capacities; arcs = [(u, v, cap)]."""
    adj = [[] for _ in range(n)]
    to = []
    cap = []
    for (u, v, c) in arcs:
        adj[u].append(len(to))
        to.append(v)
        cap.append(c)
        adj[v].append(len(to))
        to.append(u)
        cap.append(0)
    flow = 0
    while True:
        prev = [-1] * n
        prev[s] = -2
        queue = [s]
        qi = 0
        while qi < len(queue) and prev[t] == -1:
            x = queue[qi]
            qi += 1
            for eid in adj[x]:
                if cap[eid] > 0 and prev[to[eid]] == -1:
                    prev[to[eid]] = eid
                    queue.append(to[eid])
        if prev[t] == -1:
            return flow
        bott = None
        y = t
        while y != s:
            eid = prev[y]
            bott = cap[eid] if bott is None else min(bott, cap[eid])
            y = to[eid ^ 1]
        y = t
        while y != s:
            eid = prev[y]
            cap[eid] -= bott
            cap[eid ^ 1] += bott
            y = to[eid ^ 1]
        flow += bott


BIG = 1 << 30


def min_cut_two_sided(dag, n_nodes, N, Im, sink, sink_in):
    """min over vertex sets S with input set Im and the sink inside (sink_in=1) or outside
    of the number of edges (node pairs) with exactly one end in S."""
    S0 = n_nodes
    T0 = n_nodes + 1
    arcs = []
    for (a, b) in dag:
        arcs.append((a, b, 1))
        arcs.append((b, a, 1))
    for u in range(N):
        if (Im >> u) & 1:
            arcs.append((S0, u, BIG))
        else:
            arcs.append((u, T0, BIG))
    arcs.append((S0, sink, BIG) if sink_in else (sink, T0, BIG))
    return maxflow(n_nodes + 2, arcs, S0, T0)


def min_cut_one_sided(dag, n_nodes, N, Im, sink):
    """min over predecessor-closed S with input set Im and the sink outside of |delta+(S)|."""
    S0 = n_nodes
    T0 = n_nodes + 1
    arcs = []
    for (a, b) in dag:
        arcs.append((a, b, 1))
        arcs.append((b, a, BIG))      # b in S forces a in S
    for u in range(N):
        if (Im >> u) & 1:
            arcs.append((S0, u, BIG))
        else:
            arcs.append((u, T0, BIG))
    arcs.append((sink, T0, BIG))
    return maxflow(n_nodes + 2, arcs, S0, T0)



# ---------------------------------------------------------------------------
# [E] distributed addresses (distributed addresses)
# ---------------------------------------------------------------------------

def rank_q(rows):
    M = [[Fraction(x) for x in row] for row in rows]
    r = 0
    ncols = len(M[0]) if M else 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] * Fraction(pv.denominator, pv.numerator)
                M[i] = [M[i][t] - f * M[r][t] for t in range(ncols)]
        r += 1
    return r


def check_addresses():
    say("[E] distributed addresses on graphs (distributed addresses)")
    for D in range(2, 8):
        i0 = 0
        others = [a for a in range(D) if a != i0]
        cols = list(product(range(2), repeat=D - 1))   # X restricted to the other sites
        rows = []
        for a in others:
            for y in (0, 1):
                pos = others.index(a)
                rows.append([1 if col[pos] == y else 0 for col in cols])
        r = rank_q(rows)
        check(r == D, "index-matrix rank D=%d" % D)
        say("  D=%d: rank_Q [y = X_a] (a != i, X_i := 0) = %d = D, so every protocol sends >= "
            "ceil(log2 D) = %d bits across the boundary of site i" % (D, r, ceil_log2(D)))
    # permutations: the complement protocol, simulated with restricted views
    def all_perms(D):
        out = []

        def gen(prefix, rest):
            if not rest:
                out.append(tuple(prefix))
                return
            for x in rest:
                gen(prefix + [x], [y for y in rest if y != x])

        gen([], list(range(D)))
        return out

    def run_protocol(D, pi, P, X, Y):
        """Alice holds sites P (pi, X, Y there); Bob holds Q = [D] minus P.
        Each party computes only from its own view and the messages it received."""
        Pset = set(P)
        Q = [i for i in range(D) if i not in Pset]
        alice = {i: (pi[i], (X >> i) & 1, (Y >> i) & 1) for i in P}
        bob = {i: (pi[i], (X >> i) & 1, (Y >> i) & 1) for i in Q}
        # Bob -> Alice: X on (image of P) cap Q, in increasing order of position.
        # Bob knows image(Q), hence image(P) = complement (pi is a bijection), and he knows Q.
        imgQ_b = set(v[0] for v in bob.values())
        pos1_b = [p for p in range(D) if p not in imgQ_b and p in bob]
        m1 = [bob[p][1] for p in pos1_b]
        # Alice decodes: she knows image(P) and P, hence (image of P) minus P, in the same order.
        imgP_a = set(v[0] for v in alice.values())
        pos1_a = [p for p in range(D) if p in imgP_a and p not in alice]
        check(len(pos1_a) == len(m1), "message 1 length agrees")
        got_a = dict(zip(pos1_a, m1))
        a_ok = True
        for i, (t, xi, yi) in alice.items():
            val = alice[t][1] if t in alice else got_a[t]
            if val != yi:
                a_ok = False
        # Alice -> Bob: X on (image of Q) cap P = P minus image(P), increasing order; then her verdict.
        pos2_a = [p for p in range(D) if p in alice and p not in imgP_a]
        m2 = [alice[p][1] for p in pos2_a]
        verdict = 1 if a_ok else 0
        # Bob decodes positions (image of Q) minus Q
        pos2_b = [p for p in range(D) if p in imgQ_b and p not in bob]
        check(len(pos2_b) == len(m2), "message 2 length agrees")
        got_b = dict(zip(pos2_b, m2))
        b_ok = True
        for i, (t, xi, yi) in bob.items():
            val = bob[t][1] if t in bob else got_b[t]
            if val != yi:
                b_ok = False
        return (1 if (b_ok and verdict == 1) else 0), len(m1) + len(m2) + 1

    rng = Rng(3166)
    total = 0
    for D in (2, 3, 4, 5, 6):
        perms = all_perms(D)
        cases = 0
        for pi in perms:
            if D == 6 and rng.below(8) != 0:
                continue
            for Pm in range(1 << D):
                P = [i for i in range(D) if (Pm >> i) & 1]
                mn = min(len(P), D - len(P))
                if D <= 4:
                    xys = [(X, Y) for X in range(1 << D) for Y in range(1 << D)]
                else:
                    xys = []
                    for _ in range(6):
                        X = rng.bits(D)
                        Yc = 0
                        for i in range(D):
                            Yc |= ((X >> pi[i]) & 1) << i
                        xys.append((X, Yc))
                        xys.append((X, Yc ^ (1 << rng.below(D))))
                        xys.append((X, rng.bits(D)))
                for (X, Y) in xys:
                    truth = 1
                    for i in range(D):
                        if ((Y >> i) & 1) != ((X >> pi[i]) & 1):
                            truth = 0
                    outv, bits = run_protocol(D, pi, P, X, Y)
                    check(outv == truth, "complement protocol output D=%d" % D)
                    check(bits <= 2 * mn + 1, "complement protocol cost D=%d" % D)
                    cases += 1
        total += cases
        say("  permutations, D=%d: complement protocol (no address bit ever sent) correct with "
            "<= 2 min(|P|,|P^c|) + 1 bits on %d (pi, cut, X, Y) cases%s"
            % (D, cases, " [exhaustive]" if D <= 4 else ""))
    check(total > 0, "protocol cases")


# ===========================================================================
# main
# ===========================================================================

def main():
    self_audit()
    lam = part1_shells()
    part1_lp()
    part1_nogo()
    part1_fano()
    part1_exterior(lam)
    part1_cosets()
    part1_monoid()
    labels, rk, w, wp, Sp, Dp = part2_instance()
    G, GP = p26_group(labels, rk, w, Sp, Dp)
    part2_cuts(w, wp, G)
    SP = part2_paths(rk, Sp, Dp)
    rects = part2_rectangles(rk, Sp, Dp, G)
    part2_unmerged(rk, Dp, rects)
    r15 = part2_rankformula()
    part2_network(rk, Sp, Dp, SP, r15, GP)
    section("[III] indirect addressing and permutation equality")
    check_parameters()
    check_batcher()
    check_permeq_circuits()
    check_permeq2()
    check_switching()
    check_switching_arithmetic()
    check_span()
    check_synergy()
    check_leg_counts()
    check_cut_barrier()
    check_addresses()
    say("")
    say("checks passed: %d" % PASSED[0])
    say("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
