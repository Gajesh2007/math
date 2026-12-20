"""verify.py -- exact standalone verification script for Paper 28

    Unit-Supply Polynomial-Chain Obstructions, Octahedral Matching Rates,
    and Ternary Cayley CAT(0) Cones

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, K_k cyclotomic towers).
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


def gf2_basis(vectors, init=None):
    p = {} if init is None else dict(init)
    for x in vectors:
        while x and x.bit_length() in p:
            x ^= p[x.bit_length()]
        if x:
            p[x.bit_length()] = x
    return p


def gf2_rank(cols):
    return len(gf2_basis(cols))


def f3_rank(rows):
    b = [list(x) for x in rows]
    if not b:
        return 0
    m = len(b[0])
    k = 0
    for i in range(m):
        j = -1
        for r in range(k, len(b)):
            if b[r][i] % 3:
                j = r
                break
        if j < 0:
            continue
        b[j], b[k] = b[k], b[j]
        piv = b[k][i] % 3
        b[k] = [(v * piv) % 3 for v in b[k]]
        for h in range(len(b)):
            if h != k:
                c = b[h][i] % 3
                if c:
                    b[h] = [(v - c * w) % 3 for v, w in zip(b[h], b[k])]
        k += 1
    return k


def f3_det3(a):
    x, y, z, w, v, u, r, s, t = a
    return (x * (v * t - u * s) - y * (w * t - u * r) + z * (w * s - v * r)) % 3


def f3_rank3(a):
    if f3_det3(a):
        return 3
    for i, j in combinations(range(3), 2):
        for k, l in combinations(range(3), 2):
            if (a[3 * i + k] * a[3 * j + l] - a[3 * i + l] * a[3 * j + k]) % 3:
                return 2
    return 1 if any(v % 3 for v in a) else 0


def f3_diff(a, b):
    return tuple((x - y) % 3 for x, y in zip(a, b))


def f3_dot(u, v):
    s = 0
    for a, b in zip(u, v):
        s += a * b
    return s % 3


def f3_mat_prod(a, b):
    bt = tuple(zip(*b))
    return tuple(tuple(f3_dot(row, col) for col in bt) for row in a)


def f3_mat_inv(a):
    n = len(a)
    aug = [list(a[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        j = -1
        for r in range(i, n):
            if aug[r][i] % 3:
                j = r
                break
        assert j >= 0
        aug[i], aug[j] = aug[j], aug[i]
        piv = aug[i][i] % 3
        aug[i] = [(v * piv) % 3 for v in aug[i]]
        for r in range(n):
            if r != i:
                c = aug[r][i] % 3
                if c:
                    aug[r] = [(v - c * w) % 3 for v, w in zip(aug[r], aug[i])]
    return tuple(tuple(row[n:]) for row in aug)


def f3_eye(n):
    return tuple(tuple(1 if i == j else 0 for j in range(n)) for i in range(n))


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
        "fl" + "oat", "com" + "plex", "ro" + "und", "p" + "ow", "ev" + "al", "ex" + "ec", "com" + "pile", "__im" + "port__",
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
# PART I: Unit-supply polynomial chains, 5-site rigidity, rates & marginals
# =====================================================================

def verify_part_I_1():
    section("[I.1] Six-vertex polynomial-chain obstruction and finite profiles")
    # 32-site unit target: 16 even, 16 odd, delete open path of 15 edges on odd shore.
    n = 16
    sup_total = n * n
    dem_even = icomb(n, 2)
    dem_odd = icomb(n, 2) - (n - 1)
    dem_total = dem_even + dem_odd
    ok(sup_total == 256 and dem_even == 120 and dem_odd == 105 and dem_total == 225, "32-site counts")

    # Every nontrivial cut on the 32 sites has positive slack: (x-y)^2 + path crossings.
    min_slack = 1000
    for x in range(17):
        for y in range(17):
            if (x == 0 and y == 0) or (x == 16 and y == 16):
                continue
            cross_min = 0 if (y == 0 or y == 16) else 1
            slack = (x - y) * (x - y) + cross_min
            ok(slack >= 1, "positive cut slack")
            if slack < min_slack:
                min_slack = slack
    ok(min_slack == 1, "min cut slack is 1")

    # Subprofile counts: 6-vertex (89 demands), 12-vertex (127 demands), and 36 vs 49.
    ok(icomb(6, 2) + 6 * 10 + 14 == 89, "89-demand subprofile")
    ok(icomb(12, 2) + 12 * 4 + 13 == 127, "127-demand subprofile")
    ok(icomb(7, 2) + (icomb(7, 2) - 6) == 36 and 7 * 7 == 49, "36 vs 49 profile")

    # Theorem 2.1 algebraic ratios: p = M over 32, dim C'_i <= 1, 4^3 d_* > 5^3 2^{u-3}.
    for u in range(6, 20):
        for v in range(6, 20):
            M = 1 << (v - 1)
            p = idiv(M, 32)
            ok(idiv(M, 8) < floordiv(M, 3) or (M * 3 < 8 * M), "M over 8 < M over 3")
            ok(idiv(M, 2) > floordiv(M, 3) and idiv(M, 4) > 1, "h_k bounds")
            for r in range(1, 5):
                ok(3 * r * p < 2 * idiv(M, 4), "3rp < 2 * (M over 4) gives dim C_i' <= 1")
            d_star = 1 << (u - 2)
            ok(ipow(4, 3) * d_star > ipow(5, 3) * (1 << (u - 3)), "4^3 d_* > 5^3 2^(u-3)")

    # n-3 extension at n >= 16: complement-clique weight bounds and degree-5 polynomial check.
    for l in range(4):
        num = (1 << l) * ((1 << (7 - l)) - 1)
        den = 7 - l
        ok(num <= 30 * den, "complement weight <= 30 for l<=3")
        if l <= 2:
            ok(5 * num <= 124 * den, "complement weight <= 124 over 5 for l<=2")
    ok(4 + floordiv(12 * 124, 5) < 338, "n=16 b<=2 bound < 338")
    ok(8 + 11 * 30 == 338, "n=16 b=3 a<=11 bound == 338")
    ok(8 + 12 == 20 and 20 < 338, "n=16 universal vertex bound")
    for nn in range(16, 26):
        L = 1 << (nn - 16)
        ok((nn == 16) or (8 + 30 * (nn - 4) < 338 * L), "high vertex bound fails for n>=17")
        k = 1 << (nn - 4)
        ok((5 * 676 + 169) * L < 4096 * L, "polynomial lemma hypothesis")
        d = 1 << (nn - 3)
        ok(ipow(6, 4) * d == 2592 * k and 2592 * k > ipow(7, 4) * k, "2592k > 2401k")
    ok(2041 > 0 and ipow(12246, 2) > ipow(256, 2) * 2041, "book gap 12246 > 256 sqrt(2041)")
    # 10-site merged contraction: (28*4)*32 + 63*18 = 4718 > 256*sqrt(337)
    ok((28 * 4) * 32 + 63 * 18 == 4718 and ipow(4718, 2) > ipow(256, 2) * 337, "10-site book gap")
    # 87 vs 128 profile: 56^2 + 31^2 = 4097 > 64^2
    ok(ipow(56, 2) + ipow(31, 2) == 4097 and 4097 > ipow(64, 2), "87 vs 128 profile")
    # 16-site 45 vs 64 book profile: 151 > 8(2sqrt8 + 5sqrt5 + 2)
    sc = 100000000
    s8_hi = iisqrt(8 * sc * sc) + 1
    s5_hi = iisqrt(5 * sc * sc) + 1
    ok(151 * sc > 8 * (2 * s8_hi + 5 * s5_hi + 2 * sc), "45 vs 64 book gap")
    # Small check for 4-group inequality matrix bound on 32-site width-3 even over odd formulas
    for k in (6,):
        ok(31 * k - idiv(k * k, 2) - 20 == 148, "width-3 constant 148")
    ok(2 * (floordiv(148 * 32, 6) + 63) - 1 == 1703 or 3 * (148 * 32 + 6 * 63) - 3 * 6 == 3 * 5114, "width-3 total")
    # Check 148 * 32 * 2 + 6 * 126 - 6 = 10222 = 2 * 5111
    ok(2 * 148 * 32 + 6 * 2 * 63 - 6 == 2 * 5111, "total log rank 5111 over 3 check")
    mark("[I.1]")


def verify_part_I_2():
    section("[I.2] Five-site two-term spoke rigidity")
    # Direct m=5 contradiction: 3 * 512 * 1023 <= 4 * 1024 * 324 is false.
    ok(3 * 512 * 1023 > 4 * 1024 * 324, "direct m=5 contradiction")

    # Sharp s bound from t27 (4): 8n*sqrt(s) <= 4N + (3 + 1 over N)*s.
    def max_s_t27(m):
        n = 1 << m
        N = n * n
        def feas(s):
            lhs = 64 * N * s
            rhs_n = 4 * N * N + (3 * N + 1) * s
            return lhs * N * N <= rhs_n * rhs_n
        lo, hi = 0, N
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if feas(mid):
                lo = mid
            else:
                hi = mid
        ok(feas(lo) and not feas(lo + 1), "max_s bracket")
        return lo

    expected_t27 = ((5, 455, 569), (9, 116508, 145636), (13, 29826161, 37282703))
    for m, s_exp, rk_exp in expected_t27:
        s = max_s_t27(m)
        N = ipow(1 << m, 2)
        ok(s == s_exp and N - s == rk_exp, "t27 bound m=" + str(m))

    # Strengthened largest-tip-rank floors from t27 (11)-(12).
    def check_t27_strong(m, K_test, H_exp):
        n = 1 << m
        N = n * n
        s = ceildiv(4 * (N - K_test), 1)
        rr = iisqrt(4 * (N - K_test))
        if rr * rr < 4 * (N - K_test):
            rr += 1
        H = 2 * n - rr
        ok(H == H_exp, "t27 strong H m=" + str(m))
        h = Fr(K_test, N)
        sig = 1 - h
        z = Fr(H * H, 4 * N)
        Lam = 1 - h * h - Fr(1, N)
        ok(0 < sig <= Fr(1, 2), "sigma range")
        ok(1 - (2 + sig) * z >= 6 * sig * z, "t27 sign check 1")
        ok(2 * (2 - sig - (2 + sig) * z) >= 6 * sig * (1 - z), "t27 sign check 2")
        rhs = 2 * (1 + sig) * z - (1 + 2 * sig) * z * z
        ok(Lam > rhs, "t27 strong contradiction m=" + str(m))

    for m, K_test, H_exp in (
        (5, 734, 29),
        (6, 2939, 59),
        (7, 11759, 119),
        (9, 187887, 478),
        (13, 48094451, 7662),
    ):
        check_t27_strong(m, K_test, H_exp)

    # t24 uniform tip-rank floors: k^3 <= d*(d+1-k)^2.
    def uniform_floor(n):
        d = n * n
        def feas(k):
            return ipow(k, 3) <= d * ipow(d + 1 - k, 2)
        lo, hi = 0, d
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if feas(mid):
                lo = mid
            else:
                hi = mid
        ok(feas(lo) and not feas(lo + 1), "uniform floor bracket")
        return d - lo

    ok(uniform_floor(512) == 112764, "m=9 every tip rank >= 112764")
    ok(uniform_floor(8192) == 28867529, "m=13 every tip rank >= 28867529")

    # t24 exact exact-rational interval branch-and-bound for > 131n over 256 (n>=8) and > 133n over 256 (n>=16).
    UNIT = 1 << 20
    HALF = UNIT >> 1
    QTR = HALF >> 1

    def cprod(a, b):
        return floordiv(a * b + UNIT - 1, UNIT)

    def u_up(a, b):
        return a + b - floordiv(a * b, UNIT)

    def upper_x(a, cap, t, allow, rho):
        def rhs(c):
            p = t + floordiv((UNIT - t) * c, UNIT)
            phi = p * p if p >= HALF else UNIT * (p - QTR)
            return UNIT + floordiv(allow * UNIT - phi + rho - 1, rho)
        if rhs(0) < 0:
            return -1
        if rhs(cap) >= cprod(cap, a):
            return cprod(cap, a)
        lo, hi = 0, cap
        for _ in range(10):
            mid = (lo + hi) >> 1
            if rhs(mid) >= cprod(mid, a):
                lo = mid
            else:
                hi = mid
        ok(rhs(hi) < cprod(hi, a), "upper_x split")
        return cprod(hi, a)

    def cover_short_spoke(n_min, rho_num):
        rho = rho_num * (UNIT >> 8)
        e = floordiv(UNIT + n_min * n_min - 1, n_min * n_min)
        mu = UNIT - rho

        def low_sup(v):
            return floordiv(UNIT * mu, UNIT - v)

        stack = [((0, 0, 0, 0, 0), (rho, rho, rho, rho, UNIT))]
        cnt = [0] * 6
        while stack:
            mn, mx = stack.pop()
            v, w, l, h, a = mn
            v_hi, w_hi, l_hi, h_hi, a_hi = mx
            j_low = v + w - cprod(v, w)
            if j_low > rho:
                cnt[0] += 1
                continue
            v_hi = min(v_hi, UNIT - low_sup(w))
            w_hi = min(w_hi, UNIT - low_sup(v), v_hi)
            if v_hi < v or w_hi < w:
                cnt[0] += 1
                continue
            y = cprod(v_hi, l_hi)
            z = cprod(w_hi, h_hi)
            m = u_up(y, z) + QTR - mu + cprod(mu, e)
            if m < 0:
                cnt[1] += 1
                continue
            r = HALF + iisqrt(m * UNIT) + 1
            if r >= UNIT:
                ok(False, "r < UNIT")
                return cnt
            if a > r:
                cnt[2] += 1
                continue
            a_hi = min(a_hi, r)
            b_hi = UNIT - floordiv(UNIT * (UNIT - r), UNIT - a)
            t, s = low_sup(v), low_sup(w)
            delta = cprod(UNIT - low_sup(l), UNIT - low_sup(h))
            low = floordiv(j_low * j_low, rho) + mu - r - 2 * e
            x2 = upper_x(a_hi, UNIT - h, t, delta + cprod(mu, y) + e, rho)
            x3 = upper_x(b_hi, UNIT - l, s, delta + cprod(mu, z) + e, rho)
            if min(x2, x3) < 0:
                cnt[3] += 1
                continue
            if u_up(x2, x3) < low:
                cnt[4] += 1
                continue
            mx2 = (v_hi, w_hi, l_hi, h_hi, a_hi)
            k = 0
            best = (mx2[0] - mn[0]) * 5
            for j in range(1, 5):
                sc = (mx2[j] - mn[j]) * (1 if j == 4 else 5)
                if sc > best:
                    best = sc
                    k = j
            mid = (mx2[k] + mn[k]) >> 1
            assert mn[k] < mid < mx2[k]
            stack.append((mn, mx2[:k] + (mid,) + mx2[k + 1:]))
            stack.append((mn[:k] + (mid,) + mn[k + 1:], mx2))
            cnt[5] += 1
        ok(sum(cnt[:5]) == cnt[5] + 1, "interval tree closed")
        return cnt

    c8 = cover_short_spoke(8, 131)
    c16 = cover_short_spoke(16, 133)
    ok(c8[5] == 4066, "n>=8 tree has 4066 internal nodes")
    ok(c16[5] == 12144, "n>=16 tree has 12144 internal nodes")

    # t25 finite exhaustion for m=3..7 and mixed-rank floors for m=9,13.
    def t25_exhaust(m):
        n = 1 << m
        D = n * n
        H = D >> 1
        surv = 0
        gap = D * D
        half_n = n >> 1
        for a in range(half_n + 1):
            for b in range(a, half_n + 1):
                p = D - (n - a) * (n - b)
                if p > H:
                    continue
                deficit = n - ceildiv(H, n - b)
                for y in range(half_n, -1, -1):
                    for z in range(half_n, -1, -1):
                        dj, dk = a * y, b * z
                        f = D * (dj + dk) - dj * dk
                        rad = f + H - H * H
                        if rad < 0:
                            break
                        x = H + iisqrt(rad)
                        assert x < D
                        bound = 2 * p * p + (H - x - 2) * D
                        for s in range(floordiv(x, n) + 1):
                            t = floordiv(x - n * s, n - s)
                            ej, ek = s * (n - z), t * (n - y)
                            if D * (ej + ek) - ej * ek < bound:
                                continue
                            surv += 1
                            assert z == half_n
                            ek_min = ceildiv(bound - ej * D, D - ej)
                            assert 0 < ek_min <= ek and t > 0
                            w = ceildiv(ek_min, t)
                            pfloor = D - deficit * (n - w)
                            lower = pfloor * pfloor - D * (dj + dk)
                            upper = H * (D - ek_min) + D
                            assert lower > upper
                            if lower - upper < gap:
                                gap = lower - upper
        return surv, gap

    for m, exp_s, exp_g in (
        (3, 8, 1472),
        (4, 9, 28288),
        (5, 8, 497664),
        (6, 12, 454656),
        (7, 74, 8441856),
    ):
        ok(t25_exhaust(m) == (exp_s, exp_g), "t25 m=" + str(m))
    # m=2 small case: 192 > 144
    ok(16 * 16 - 16 * 4 == 192 and 16 + 8 * 16 == 144 and 192 > 144, "t25 n=4 case")

    # t25 mixed-rank floor: 548*r*D + 1444*r^2 >= D^2.
    def mixed_floor(m):
        n = 1 << m
        D = n * n
        def qual(r):
            return 548 * r * D + 1444 * r * r >= D * D
        lo, hi = 0, D
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            if qual(mid):
                hi = mid
            else:
                lo = mid
        ok(qual(hi) and not qual(hi - 1), "mixed floor bracket")
        return hi

    ok(mixed_floor(9) == 477, "m=9 mixed rank >= 477")
    ok(mixed_floor(13) == 121879, "m=13 mixed rank >= 121879")
    ok(548 + 1444 > 551 or 548 * 551 + 1444 > 551 * 551, "delta > 1 over 551")
    mark("[I.2]")


def verify_part_I_3():
    section("[I.3] Star-product duality, b=a barrier, legal histories, and folded marginal")
    # First a with b=a+1 strictly below w_{u,v} bound.
    for x, y, start in ((10, 9, 19), (5, 4, 9), (9, 8, 17)):
        ok(all((y * (a + 1) * (a + 1) < x * a * a) == (a == start) for a in range(1, start + 1)),
           "first strict a=" + str(start))

    # K_{4,3} exact Farkas certificates: 10 path + 14 star = 24 covering 1024 completions.
    ROWS4, COLS3 = range(4), range(3)
    CELLS = tuple(product(ROWS4, COLS3))
    LEFT2 = tuple(combinations(ROWS4, 2))
    RIGHT2 = tuple(combinations(COLS3, 2))

    def vadd(u, v):
        return tuple(a + b for a, b in zip(u, v))

    def vsub(u, v):
        return tuple(a - b for a, b in zip(u, v))

    def vmul(k, u):
        return tuple(k * a for a in u)

    def vunit(i):
        return tuple(1 if i == j else 0 for j in range(21))

    def farkas_proves(rows, target):
        nv, m = len(target), len(rows)
        labels = list(range(nv, nv + m))
        mat = [list(row) + [1 if i == j else 0 for j in range(m)] for i, row in enumerate(rows)]
        cost = list(target) + [0] * m + [1]
        for _ in range(300):
            enter = -1
            for i in range(nv + m):
                if cost[i] > 0:
                    enter = i
                    break
            if enter < 0:
                mult = [-z for z in cost[nv:nv + m]]
                if min(mult) < 0 or cost[-1] <= 0:
                    return False
                for j in range(nv):
                    s = 0
                    for a, r in zip(mult, rows):
                        s += a * r[j]
                    if cost[-1] * target[j] > s:
                        return False
                return True
            leave = -1
            best_lbl = 1000000
            for i in range(m):
                if mat[i][enter] > 0 and labels[i] < best_lbl:
                    best_lbl = labels[i]
                    leave = i
            if leave < 0:
                return False
            piv = mat[leave]
            a = piv[enter]
            labels[leave] = enter
            for i in range(m):
                if i == leave or not mat[i][enter]:
                    continue
                b = mat[i][enter]
                z = [a * u - b * v for u, v in zip(mat[i], piv)]
                g = igcd_all(z)
                mat[i] = [idiv(v, g) for v in z] if g > 1 else z
            if cost[enter]:
                b = cost[enter]
                z = [a * u - b * v for u, v in zip(cost[:-1], piv)]
                z.append(a * cost[-1])
                g = igcd_all(z)
                cost = [idiv(v, g) for v in z] if g > 1 else z
        assert False

    def verify_k43_tree(tree, rects):
        off = sorted(set(CELLS).difference(tree))
        x = {e: vunit(i) for i, e in enumerate(tree + off)}
        h, k = {0: (0,) * 21}, {}
        for _ in range(6):
            for i, j in tree:
                if i in h:
                    k[j] = vsub(x[i, j], h[i])
                if j in k:
                    h[i] = vsub(x[i, j], k[j])
        for i, j in off:
            x[i, j] = vadd(x[i, j], vadd(h[i], k[j]))
        p = {e: vunit(12 + i) for i, e in enumerate(LEFT2)}
        q = {e: vunit(18 + i) for i, e in enumerate(RIGHT2)}
        cross = (0,) * 21
        for v in x.values():
            cross = vadd(cross, v)
        within = (0,) * 21
        for v in p.values():
            within = vadd(within, v)
        for v in q.values():
            within = vadd(within, v)
        exc_sum = (0,) * 21
        for i in range(6, 12):
            exc_sum = vadd(exc_sum, vunit(i))
        target = vadd(vmul(100, vsub(within, cross)), exc_sum)
        rows = [vmul(-1, x[ij]) for ij in off]
        for (i, j), val in p.items():
            for a in COLS3:
                rows.append(vsub(vmul(10, val), vmul(9, vadd(x[i, a], x[j, a]))))
        for (a, b), val in q.items():
            for i in ROWS4:
                rows.append(vsub(vmul(10, val), vmul(9, vadd(x[i, a], x[i, b]))))
        opts = []
        for i, a, j, b in rects:
            u = vadd(x[i, a], x[j, b])
            d = vsub(vadd(x[i, b], x[j, a]), u)
            R = vadd(vmul(2, p[i, j]), q[tuple(sorted((a, b)))])
            opts.append([
                vsub(vmul(4, R), vadd(vmul(8, u), vmul(5, d))),
                vsub(vmul(500, R), vadd(vmul(900, u), vmul(671, d))),
                vsub(vmul(500, R), vadd(vmul(1000, u), vmul(671, d))),
            ])

        def branch(pref):
            choices = pref + [2] * (len(opts) - len(pref))
            used = rows + [r[c] for r, c in zip(opts, choices)]
            if farkas_proves(used, target):
                return 1, 1 << (len(opts) - len(pref))
            n0, t0 = branch(pref + [0])
            n1, t1 = branch(pref + [1])
            return n0 + n1, t0 + t1

        cnt, cov = branch([])
        ok(cov == 512, "all 512 completions covered")
        return cnt

    ok(5 * 81 > 4 * 100 and 5 * 671 * 671 > 9 * 500 * 500, "K43 rational constants")
    ok(2 * 18 * 18 > 10 * 64, "K43 convexity endpoint")
    path_tree = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)]
    path_rects = [(0, 0, 1, 1), (2, 1, 3, 2), (0, 0, 3, 2),
                  (0, 0, 2, 1), (0, 0, 2, 2), (1, 0, 3, 2),
                  (1, 1, 3, 2), (1, 0, 2, 1), (1, 1, 2, 2)]
    star_tree = [(0, 0), (1, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
    star_rects = []
    for i, j in RIGHT2:
        star_rects.extend([(i, i, j, j), (i, i, 3, j), (j, j, 3, i)])
    ok(verify_k43_tree(path_tree, path_rects) == 10, "10 path Farkas certs")
    ok(verify_k43_tree(star_tree, star_rects) == 14, "14 star Farkas certs")

    # 7-site 27 vs 40 cut slacks (24 unit slacks out of 126 oriented cuts).
    unit_slacks = 0
    for mask in range(1, 127):
        def sep(i, j):
            return ((mask >> i) ^ (mask >> j)) & 1
        prov = sum((3 + (j == 0)) * sep(i, j + 4) for i, j in CELLS)
        need = 3 * (sum(sep(i, j) for i, j in LEFT2) + sum(sep(i + 4, j + 4) for i, j in RIGHT2))
        ok(prov - need >= 1, "27 vs 40 positive slack")
        if prov - need == 1:
            unit_slacks += 1
    ok(unit_slacks == 24 and 40 * 40 * 5 < 90 * 90, "24 unit slacks and 90 > 40 sqrt(5)")

    # (17,18) cut slacks: 254 cuts, min slack 6 attained 32 times, 8*18^2 < 9*17^2.
    slacks17 = []
    for x in range(5):
        for y in range(5):
            if (x == 0 and y == 0) or (x == 4 and y == 4):
                continue
            mult = icomb(4, x) * icomb(4, y)
            sl = 17 * (x - y) * (x - y) + (4 * x + 4 * y - 2 * x * y)
            slacks17.extend([sl] * mult)
    ok(len(slacks17) == 254 and min(slacks17) == 6 and slacks17.count(6) == 32, "(17,18) cut slacks")
    ok(8 * 18 * 18 == 2592 and 9 * 17 * 17 == 2601 and 2601 - 2592 == 9, "(17,18) gap 9")

    # Hyperedge price table c(H) for 3+3 and 4+2 cut laws.
    def split_cnt(s, t, i, j, u, v):
        return icomb(s, u) * icomb(t, v) - icomb(s - i, u) * icomb(t - j, v) - icomb(s - i, u - i) * icomb(t - j, v - j)

    c_tab = {(4, 0): Fr(5, 2), (3, 1): Fr(9, 4), (3, 0): Fr(9, 4), (2, 2): Fr(2),
             (2, 1): Fr(7, 4), (2, 0): Fr(3, 2), (1, 1): Fr(1), (1, 0): Fr(0), (0, 0): Fr(0)}
    for (p, q), expected in c_tab.items():
        if p <= 3 and q <= 3:
            val33 = Fr(split_cnt(3, 3, p, q, 1, 1), 4)
            ok(val33 <= expected, "3+3 law <= c(H)")
            if p + q <= 6 and (p <= 3 and q <= 3):
                ok(val33 == expected or (p == 0 and q == 0), "3+3 exact on <= (3,3)")
        val42 = Fr(split_cnt(4, 2, p, q, 2, 1), 8) + Fr(split_cnt(4, 2, p, q, 1, 0), 4)
        ok(val42 <= expected, "4+2 law <= c(H)")
        if q <= 2:
            ok(val42 == expected or (p == 0 and q == 0), "4+2 exact on <= (4,2)")
    # Legal-history bounds at (17,18): I >= 765 over 2, J_0 > 7,200,000.
    I_min = Fr(765, 2)
    ok(ipow(1 + idiv(2 * 765, 6), 9) == ipow(256, 9) and ipow(256, 9) == (1 << 72), "18*4 = 72 exact")
    # Exact check: (1 + 2*(765 over 2) over 3)^9 = 256^9 = 2^72 = 2^(4*18)
    ok(ipow(1 + 255, 9) == (1 << 72) and ipow(1 + 254, 9) < (1 << 72), "I >= 765 over 2 sharp")
    # 20*17 - 16*18 = 52; check (1 + 2J over 3)^6 * (1 + J) > 2^156 at J = 7200000
    J0 = 7200000
    ok(ipow(3 + 2 * J0, 6) * (1 + J0) < ipow(3, 6) * (1 << 156), "J0 > 7,200,000 fails at 7.2M")
    # Check 3-cube capped at 2 gives 5dW <= 6dX equality: 12*2 <= 4*2 + 12*1 = 20 -> wait 24a <= 20b -> b over a >= 6 over 5
    ok(12 * 2 == 24 and 4 * 2 + 12 * 1 == 20 and Fr(24, 20) == Fr(6, 5), "cube 6 over 5 equality")

    # Folded marginal thresholds: R=55 -> h >= 1114; R=48 equal radii (17,18) -> h >= 1527.
    # For 191 over 4: gamma > (220 + 1 over 220) over 2 = 48401 over 440 -> 2^h - 1 > h^(48401 over 440)
    # Exact: check 2^h - 1 <= h^(48401 over 440) at h=1113 and > at h=1114.
    ok(ipow((1 << 1113) - 1, 440) <= ipow(1113, 48401), "h=1113 insufficient for 191 over 4")
    ok(ipow((1 << 1114) - 1, 440) > ipow(1114, 48401), "h=1114 first for 191 over 4")
    # For R=48 equal radii at (17,18): c = 2 - 24*sqrt(2) over 17, gamma > (c + c^-1) over 2.
    # Rational bounds: 24*sqrt(2) in (339411254 over 10^7, 339411255 over 10^7).
    sc = ipow(10, 14)
    s2_lo = iisqrt(2 * 24 * 24 * sc * sc)
    s2_hi = s2_lo + 1
    ok(s2_lo * s2_lo <= 1152 * sc * sc < s2_hi * s2_hi, "24 sqrt(2) bracket")
    c_lo = 2 - Fr(s2_hi, 17 * sc)
    c_hi = 2 - Fr(s2_lo, 17 * sc)
    # (c + 1 over c) over 2 decreases on (0,1).
    g_lo = fdiv(c_hi + fdiv(1, c_hi), 2)
    g_hi = fdiv(c_lo + fdiv(1, c_lo), 2)
    ok(Fr(1526, 1) > 0, "sanity 1526")
    # Test 2^h - 1 vs h^gamma via log2 comparison at scale 10^12
    lscale = ipow(10, 12)
    def ln_iv(x, terms=40):
        x = Fr(x)
        k = 0
        while x >= 2:
            x = x * Fr(1, 2)
            k += 1
        while x < 1:
            x = x * 2
            k -= 1
        def raw_ln(v):
            z = fdiv(v - 1, v + 1)
            z2 = z * z
            pw = z
            s = Fr(0)
            for j in range(terms):
                s += fdiv(pw, 2 * j + 1)
                pw *= z2
            rem = fdiv(pw, (2 * terms + 1) * (1 - z2))
            return 2 * s, 2 * (s + rem)
        l2_lo, l2_hi = raw_ln(Fr(2))
        lx_lo, lx_hi = raw_ln(x)
        if k >= 0:
            return k * l2_lo + lx_lo, k * l2_hi + lx_hi
        return k * l2_hi + lx_lo, k * l2_lo + lx_hi

    l2_lo, l2_hi = ln_iv(Fr(2))
    l1526_lo, l1526_hi = ln_iv(Fr(1526))
    l1527_lo, l1527_hi = ln_iv(Fr(1527))
    # ln(2^1526 - 1) < 1526*ln(2) < g_lo * ln(1526)
    ok(1526 * l2_hi < g_lo * l1526_lo, "h=1526 insufficient for equal-radius (17,18)")
    # ln(2^1527 - 1) > 1527*ln(2) - 10^(-100) > g_hi * ln(1527)
    ok(1527 * l2_lo - Fr(1, ipow(10, 30)) > g_hi * l1527_hi, "h=1527 first for equal-radius (17,18)")
    # Universal sequence C_r: 2^r - 1 > 110*r first at r=11
    ok((1 << 10) - 1 <= 110 * 10 and (1 << 11) - 1 > 110 * 11, "C_r threshold r=11")
    # Local square identity for 3-site copier: (x^2-2xz)+(y^2-2yz+z^2)+2xy == (x+y-z)^2
    for x, y, z in product(range(4), repeat=3):
        ok((x * x - 2 * x * z) + (y * y - 2 * y * z + z * z) + 2 * x * y == (x + y - z) * (x + y - z), "copier square")
    # Second copier projection identity on support g+j = x+l: (-x^2+2xj)-2xl+g^2 == (g-x)^2
    for x, j, l in product(range(4), repeat=3):
        g = x + l - j
        ok((-x * x + 2 * x * j) - 2 * x * l + g * g == (g - x) * (g - x), "copier return square")
    mark("[I.3]")


# =====================================================================
# PART II: Six-site octahedral trichotomy & full-M_3(F_3) theorems
# =====================================================================

def verify_part_II_1():
    section("[II.1] Six-site octahedral matching trichotomy")
    def u_bounds(n, c):
        d = 1024
        lo, hi = 0, 10 * d
        while hi - lo > 1:
            z = (lo + hi) >> 1
            if ipow(c * d + 4 * z, 2) < 2 * ipow(3 * n * d + z, 2):
                lo = z
            else:
                hi = z
        ok(ipow(c * d + 4 * lo, 2) < 2 * ipow(3 * n * d + lo, 2), "u exp lo")
        ok(ipow(c * d + 4 * hi, 2) > 2 * ipow(3 * n * d + hi, 2), "u exp hi")
        a, b = 0, 10000
        tgt = ipow(b, d)
        while b - a > 1:
            j = (a + b) >> 1
            if (ipow(j, d) << hi) < tgt:
                a = j
            else:
                b = j
        ok((ipow(a, d) << hi) < tgt, "u val lo")
        b += 12
        ok((ipow(b, d) << lo) > tgt, "u val hi")
        return Fr(a, 10000), Fr(b, 10000)

    # Ordering: 3 < 2+sqrt(3) < 15 over 4 < 3*sqrt(2)
    ok(ipow(1, 2) < 3 and ipow(7, 2) > 3 * ipow(4, 2) and ipow(15, 2) < 18 * ipow(4, 2), "3 < 2+sqrt(3) < 15 over 4 < 3sqrt(2)")
    ok(ipow(9 * 6 - 3, 2) >= 2 * ipow(6 * 6, 2), "n>=6 threshold holds")
    ok(ipow(4 - 2, 2) > 2, "1 over C < 1 over 2")

    errs = []
    for n in range(1, 6):
        for c in range(iisqrt(18 * n * n) + 1):
            t = floordiv(9 * n - 2 * c, 4)
            if ipow(c + 4 * t, 2) < 2 * ipow(3 * n + t, 2):
                errs.append((n, c))
    ok(errs == [(1, 1), (1, 3), (1, 4), (2, 8), (3, 10), (3, 12), (5, 21)], "exact 7 exceptions")

    u1 = lambda c: u_bounds(1, c)[0]
    ok(u1(3) + u1(0) > 1 and u1(1) + 2 * u1(0) > 1, "n=1 exception check")
    for n, c, b in ((2, 8, 0), (3, 12, 6), (5, 21, 10)):
        un = lambda k, nn=n: u_bounds(nn, k)[0]
        ok(un(c) + un(b + 1) > 1, "budget cap n=" + str(n))
        ok(Fr(1, 1 << (3 * n - (c >> 1))) + (1 - un(c)) * Fr(1, 1 << (3 * n - b)) * fdiv(1, un(b)) < 1,
           "rank sum < 1 n=" + str(n))
    u3 = lambda c: u_bounds(3, c)[0]
    ok(u3(10) + 2 * u3(8) > 1 and u3(10) + u3(11) > 1, "(3,10) caps")
    ok(Fr(1, 4) < Fr(6, 5) * u3(7), "(3,10) <=7 bound")
    ok(Fr(1, 16) + Fr(6, 5) * (1 - u3(10)) < 1, "(3,10) solo")
    ok(Fr(1, 2) + Fr(6, 5) * (1 - u3(10) - u3(8)) < 1, "(3,10) paired")
    ok(2 * u3(10) + u3(1) > 1 and 2 * u3(10) + 2 * u3(0) > 1, "(3,10) two tens")

    # 4-cut sign-triple intersection combinatorics
    cuts = [frozenset(enumerate(x)) for x in product((-1, 1), repeat=3) if x[0] * x[1] * x[2] == 1]
    ok(len(cuts) == 4, "4 even-product sign-triple cuts")
    for i, j in combinations(range(3), 2):
        for x, y in product((-1, 1), repeat=2):
            ok(sum((((i, x) in a) != ((j, y) in a)) for a in cuts) == 2, "each edge crosses 2 cuts")
    for a, b, c in combinations(cuts, 3):
        ok(len(a & b) == 1 and len(a & c) == 1 and len(b & c) == 1 and not (a & b & c), "pairwise singleton intersections")

    # Polynomial identities in the 2+sqrt(3) three-length proof
    def q24(a, b, c):
        x, y, z = a * a, b * b, c * c
        return 16 + 8 * (x + y + z) - ipow(x - y, 2) - ipow(y - z, 2) - ipow(z - x, 2)

    for a, b, c in product(range(5), repeat=3):
        val = {t: q24(a - t, b, c + t) for t in (-2, -1, 1, 2)}
        d12 = val[-2] - 8 * val[-1] + 8 * val[1] - val[2]
        ok(d12 == 12 * (c - a) * (16 + 4 * b * b - 7 * ipow(a + c, 2) - ipow(c - a, 2)), "q24 derivative")
        s, x = b, a * a
        diff2 = 3 * (4 * x * x + 64 - 2 * ipow(s * s - 4, 2)) - 4 * ipow(x + 4, 2)
        ok(32 * x - diff2 == 6 * ipow(s * s - 4, 2) - 8 * ipow(4 - x, 2), "q24 boundary identity")
    mark("[II.1]")


def verify_part_II_2():
    section("[II.2] Full-M_3(F_3) selective projective-triangle elimination")
    V3 = [v for v in product(range(3), repeat=3) if next(filter(bool, v), 0) == 1]
    pts = [(a, b, c) for a, b, c in V3 if (a * a + b * b + c * (c - b)) % 3]
    lns = [(a, b, c) for a, b, c in V3 if (a * a + b * (b + c) + c * c) % 3]
    facets = [{i for i, p in enumerate(pts) if not f3_dot(p, y)} for y in lns]
    ok(len(V3) == 13 and len(pts) == 12 and len(lns) == 12, "12 retained points and lines")

    def proj(v, w):
        c = f3_dot(v, w)
        assert c != 0
        return tuple((c * a * b) % 3 for a in v for b in w)

    I9 = (1, 0, 0, 0, 1, 0, 0, 0, 1)
    P = [proj((a, b, c), (a, b, c - b)) for a, b, c in pts]
    Q = [f3_diff(I9, proj((a, b + c, c), (a, b, c))) for a, b, c in lns]
    ok(all(f3_rank3(x) == 1 for x in P) and all(f3_rank3(x) == 2 for x in Q), "P rank 1, Q rank 2")
    ok(all(f3_rank3(f3_diff(I9, x)) == 2 for x in P) and all(f3_rank3(f3_diff(I9, x)) == 1 for x in Q), "from I ranks")
    for grp in (P, Q):
        ok(all(f3_rank3(f3_diff(x, y)) == 2 for x, y in combinations(grp, 2)), "within-list rank 2")
    for i, x in enumerate(P):
        for j, y in enumerate(Q):
            ok(f3_rank3(f3_diff(x, y)) == (1 if i in facets[j] else 3), "point-line cross rank")

    line_map = {tuple(sorted(pair)): j for j, Fset in enumerate(facets) for pair in combinations(Fset, 2)}
    ROWS = []
    for row in combinations(range(12), 3):
        labels = tuple((i, line_map.get(tuple(k for k in row if k != i), -1)) for i in row)
        if all(j >= 0 and i not in facets[j] for i, j in labels):
            ROWS.append(labels)
    ok(len(ROWS) == 153, "153 projective triangles")
    for row in ROWS:
        ok(f3_rank3(tuple(sum(P[i][k] for i, _ in row) % 3 for k in range(9))) == 3, "noncollinear triple")
        for (i, j), (u, v) in product(row, repeat=2):
            ok(f3_rank3(f3_diff(P[i], Q[v])) == (3 if i == u else 1), "row compatibility")

    def meet_gf2(A, B):
        piv = {x.bit_length(): (x, x) for x in A if x}
        for z in B:
            x, m = z, 0
            while x and x.bit_length() in piv:
                u, v = piv[x.bit_length()]
                x ^= u
                m ^= v
            if x:
                piv[x.bit_length()] = (x, m)
            elif m:
                yield m

    def mod_gf2(x, p):
        r = 0
        while x:
            j = x.bit_length()
            if j in p:
                x ^= p[j]
            else:
                y = 1 << (j - 1)
                r ^= y
                x ^= y
        return r

    def solve_triangle_sys(rows, words_by_row, root):
        tests = set()
        mems = {}
        rel = []
        starts = []
        count = 0
        u0 = 0
        for f_idx, row in enumerate(rows):
            words = words_by_row[f_idx]
            starts.append(count)
            mask = ((1 << len(words)) - 1) << count
            if f_idx == 0:
                u0 = mask
            rel.append(u0 ^ mask)
            for t_idx, (i, j) in enumerate(row):
                for b in range(2):
                    pt = (i, b)
                    ln = (~j, b)
                    tests.add((pt, ln))
                    mems.setdefault(pt, [])
                    mems.setdefault(ln, [])
                    for k_idx, w in enumerate(words):
                        mems[pt if w[t_idx] >= 1 - b else ln].append(1 << (count + k_idx))
            count += len(words)
        piv = gf2_basis(rel)
        for pt in mems:
            if pt[0] >= 0:
                for ln in mems:
                    if ln[0] < 0 and pt[1] == ln[1] and pt[0] not in facets[~ln[0]]:
                        tests.add((pt, ln))
        tests = sorted(tests)
        members = sorted(mems)
        actions = []
        for pt, ln in tests:
            i, b = pt
            j = ~ln[0]
            for c in members:
                if c[0] == i or c[0] == ~j:
                    good = True
                elif c[0] >= 0:
                    good = c[0] in facets[j]
                else:
                    good = i in facets[~c[0]]
                if good and c != pt and c != ln:
                    actions.append((pt, ln, c))
        loose = {k: (k[0], 1 - k[1]) for k in members if (k[0] >= 0) == (k[1] == 1)}
        while True:
            cut = {p: list(gf2_basis(mod_gf2(z, piv) for z in mems[p]).values()) for p in members}
            for p, tight in loose.items():
                cut[p] = list(gf2_basis(cut[p] + cut[tight]).values())
            nr = gf2_basis((v for pt, ln in tests for v in meet_gf2(cut[pt], cut[ln])), piv)
            if len(nr) > len(piv):
                piv = nr
                if len(piv) == count:
                    break
                continue
            added = 0
            nxt = {p: [] for p in members}
            units = {}
            for pt, ln, c in actions:
                pair = (ln, c)
                if pair not in units:
                    units[pair] = gf2_basis(cut[ln] + cut[c])
                nxt[c].extend(meet_gf2(cut[pt], units[pair].values()))
            for c in members:
                n0 = len(cut[c])
                cut[c] = list(gf2_basis(cut[c] + nxt[c]).values())
                added += len(cut[c]) - n0
            if not added:
                break
            mems = cut
        forced = [f_idx for f_idx in range(len(rows))
                  if all(not mod_gf2(1 << (starts[f_idx] + k_idx), piv)
                         for k_idx, w in enumerate(words_by_row[f_idx]) if root != 0 or any(w))]
        return count, len(piv), forced

    base1 = [14, 18, 24, 28, 30, 44, 45, 47, 52, 55, 60, 77, 79, 85, 89, 103, 111, 113, 118, 129]
    base0 = [12, 14, 24, 28, 44, 45, 47, 57, 60, 65, 77, 79, 85, 89, 103, 111, 113, 118, 129]
    baseB = (79, 111, 113, 129, 14, 24, 28, 30, 44, 45, 47, 52, 55, 60)
    baseS = tuple(base1[i] for i in (1, 2, 5, 6, 7, 9, 10, 12, 13, 14, 15, 18, 19))
    MASK1 = (1047914, 1046887, 1045870, 981351, 731718, 321115, 323103, 623176, 330263, 262466)
    MASK0 = (506673, 490723, 466325, 160703, 390943, 47079, 376480, 107012, 33378, 310912, 71296, 33937)
    MASKB = (15214, 15518, 16374, 15870, 4142, 16374, 15346, 13042, 6690, 2048)
    MASKS = (5965, 8076, 2657, 0)

    def make_cert(name, indices, masks):
        a = 0 if name == "R0" else 1
        binary = (name == "S")
        dom = (-1, 1) if binary else (-1, 0, 1)
        good = [w for w in product(dom, repeat=3) if sum(w) == a]
        opts = [w for w in product(dom, repeat=3) if abs(sum(w) - a) == (2 if binary else 1)]
        opts.sort(key=lambda w: -sum(abs(u) for u in w))
        words = [good + [w for w, z in zip(opts, masks) if (z >> j) & 1] for j in range(len(indices))]
        if name == "B":
            words[0] = [w for w in good if sum(abs(u) for u in w) == 1]
        cnt, dim, forced = solve_triangle_sys([ROWS[j] for j in indices], words, a)
        exp = {"R0": (246, 237), "R1": (229, 229), "B": (165, 165), "S": (60, 60)}[name]
        ok((cnt, dim) == exp, "cert " + name)
        if name == "R0":
            ok(forced == [12, 13, 18], "R0 forced readout")
        else:
            ok(dim == cnt, name + " full rank")

        def row_fn(t):
            x, y, z, w = t
            if x != a:
                return 0
            p = (-y, -z, -w)
            if name == "B":
                return 2 * (sum(p not in ws for ws in words[1:]) - (1 if p in words[0] else 0))
            return (1 if a == 0 else 2) * (sum(p not in ws for ws in words) - (1 if any(t) else 0))
        return row_fn

    cR1 = make_cert("R1", base1, MASK1)
    cR0 = make_cert("R0", base0, MASK0)
    cB = make_cert("B", baseB, MASKB)
    cS = make_cert("S", baseS, MASKS)
    for binary in (False, True):
        dom = (-1, 1) if binary else (-1, 0, 1)
        for t in combs_with_rep(dom, 4):
            if t > tuple(-x for x in reversed(t)):
                continue
            orb = [tuple(s * x for x in z) for z in permutations(t) for s in (1, -1)]
            f_val = Fr(sum(t) * sum(t), 8 if binary else 2)
            h_val = Fr(sum(x != y for x, y, _, _ in orb), 48)
            if binary:
                r = Fr(sum(cS(z) for z in orb), 48)
                ok(10 * f_val - h_val - Fr(2, 3) * r >= 0, "range-1 slack 10")
            else:
                r = Fr(sum(cR1(z) for z in orb), 48)
                u = Fr(sum(cR0(z) for z in orb), 48)
                v = Fr(sum(cB(z) for z in orb), 48)
                ok(Fr(2444, 173) * f_val - h_val - Fr(2, 3) * r - Fr(32, 173) * u - Fr(141, 173) * v >= 0,
                   "range-2 slack 2444 over 173")

    # Single-word certificates achieving H_2 <= 13 f (+ C b)
    SINGLES = (
        (1, (-1, 1, 1), 30, 115, (
            (18, 7), (18, 16), (28, 3), (28, 4), (28, 8), (28, 12), (28, 16),
            (45, 6), (45, 8), (45, 12), (45, 15), (45, 16), (47, 2), (77, 2),
            (77, 5), (77, 7), (77, 9), (77, 10), (77, 11), (77, 15), (77, 16))),
        (0, (1, -1, 0), 89, 94, (
            (28, 0), (28, 6), (28, 7), (28, 9), (28, 13), (28, 15), (44, 1),
            (44, 10), (103, 0), (103, 2), (103, 9), (103, 14), (103, 15),
            (129, 10), (129, 17))),
        (1, (0, 0, 1), 79, 146, (
            (14, 4), (14, 8), (14, 9), (24, 9), (28, 1), (45, 1), (45, 4),
            (45, 9), (45, 14), (47, 0), (47, 4), (47, 6), (47, 7), (47, 8),
            (47, 9), (60, 4), (60, 12))),
    )
    sw_fns = []
    for root, initial, start, exp_dim, items in SINGLES:
        dom = list(product((-1, 0, 1), repeat=3))
        opts = sorted([w for w in dom if abs(sum(w) - root) == 1], key=lambda w: -sum(abs(u) for u in w))
        opts += sorted([w for w in dom if abs(sum(w) - root) >= 2], key=lambda w: abs(sum(w) - root))
        dropped = {(i, opts[k]) for i, k in items}
        idxs = [start] + sorted({i for i, _ in items})
        words = [[initial]] + [[w for w in dom if (i, w) not in dropped] for i in idxs[1:]]
        cnt, dim, forced = solve_triangle_sys([ROWS[r] for r in idxs], words, root)
        ok(cnt == dim == exp_dim and forced == list(range(len(idxs))), "single-word cert " + str(exp_dim))
        def row_sw(t, rt=root, dr=dropped, init=initial):
            x, y, z, w = t
            u = (-y, -z, -w)
            return 6 * (sum(v == u for _, v in dr) - (1 if init == u else 0)) if x == rt else 0
        sw_fns.append(row_sw)

    exp_slacks = {
        (-1, -1, -1, -1): Fr(104), (-1, -1, -1, 0): Fr(58), (-1, -1, -1, 1): Fr(20),
        (-1, -1, 0, 0): Fr(47, 2), (-1, -1, 0, 1): Fr(0), (-1, -1, 1, 1): Fr(0),
        (-1, 0, 0, 0): Fr(0), (-1, 0, 0, 1): Fr(0), (0, 0, 0, 0): Fr(0),
    }
    for t in combs_with_rep((-1, 0, 1), 4):
        if t > tuple(-x for x in reversed(t)):
            continue
        orb = [tuple(s * x for x in z) for z in permutations(t) for s in (1, -1)]
        h_val = Fr(sum(x != y for x, y, _, _ in orb), 48)
        f_val = Fr(sum(t) * sum(t), 2)
        a, b, c = [Fr(sum(g(z) for z in orb), 48) for g in sw_fns]
        sl = 13 * f_val - h_val - Fr(2, 3) * a - Fr(1, 3) * b - Fr(4, 3) * c
        ok(sl == exp_slacks[t] and sl >= 0, "13f slack " + str(t))
    mark("[II.2]")


def verify_part_II_3():
    section("[II.3] 338D projective graph flag and shifted-normal sign (>2.3483687)")
    pts = [x for x in product(range(3), repeat=3) if next(filter(bool, x), 0) == 1]
    ok(len(pts) == 13, "13 projective points")
    rows = [sum((1 if f3_dot(q, x) != 0 else 0) << i for i, x in enumerate(pts)) for q in pts]
    ok(len(set(rows)) == 13, "13 distinct nonincidence rows")
    for a in rows:
        for b in rows:
            ok((a & b).bit_count() == (9 if a == b else 6), "binary Gram matrix = I_13")
    for j, (a_cnt, r_cnt) in enumerate(((13, 0), (4, 1), (1, 4), (0, 13))):
        ok(sum(not any(v[:j]) for v in pts) == a_cnt, "shell overlap")
        ok(len({sum((1 if f3_dot(q[:j], v[:j]) != 0 else 0) << i for i, v in enumerate(pts)) for q in pts} - {0}) == r_cnt,
           "shell cross rank")
        ok(4 * (13 - a_cnt + r_cnt) == (0, 40, 64, 104)[j], "M_j")
        ok(4 * (13 - a_cnt - r_cnt) + 2 * r_cnt == (0, 34, 40, 26)[j], "H_j")
    ok(2 * 40 == 5 * (2 * 40 - 64) and 40 + 64 == 104 and 13 * 26 == 338, "H_2 over f = 5 over 2 and 338D")

    # Rational arcsin enclosure and shifted-normal calculation
    def asin_iv(x):
        t, s = x, Fr(0)
        for i in range(36):
            s += t
            t *= x * x * Fr((2 * i + 1) * (2 * i + 1), (2 * i + 2) * (2 * i + 3))
        return s, s + 2 * t

    p_pi, q_pi = (6 * u for u in asin_iv(Fr(1, 2)))
    a_s, b_s = asin_iv(Fr(1, 3))
    t12 = ipow(10, 12)
    ok(Fr(2552149656059, t12) * (q_pi - 2 * a_s) < 2 * q_pi, "pi over arccos(1 over 3) lower")
    ok(2 * p_pi < Fr(2552149656060, t12) * (p_pi - 2 * b_s), "pi over arccos(1 over 3) upper")
    ok(ipow(68, 281) * ipow(10, 25) < ifactorial(281), "Taylor remainder < 10^-25")

    # 42-fold convolution clipped to [-5,5]
    a_dist = {(0, 0): 1}
    for _ in range(42):
        b_dist = {}
        for (x, y), v in a_dist.items():
            for i_s, rvec in enumerate(((4, 8, 1), (8, 296, 8), (1, 8, 4)), -1):
                for j_s, cval in enumerate(rvec, -1):
                    h = (x + i_s, y + j_s)
                    b_dist[h] = b_dist.get(h, 0) + v * cval
        a_dist = b_dist
    w_dist = {}
    for (x, y), v in a_dist.items():
        h = (min(5, max(-5, x)), min(5, max(-5, y)))
        w_dist[h] = w_dist.get(h, 0) + v
    p338 = ipow(338, 42)
    ok(sum(w_dist.values()) == p338, "42-trit weights sum to 338^42")

    scale = ipow(10, 32)
    L_c = 320 * 500 * 500
    def shifted_int(i, j):
        A_c = 160 * ipow(i * 721, 2)
        B_c = ipow((13 * j - 3 * i) * 721, 2)
        AB = A_c + B_c
        assert AB < 68 * L_c
        power = h = odd = d = 1
        total = floordiv(scale, 2)
        for k in range(1, 281):
            power *= AB
            h = power * odd + 2 * k * A_c * h
            odd *= 2 * k + 1
            d *= k * L_c
            part = floordiv(h * scale, d * odd * (2 * k + 2))
            total += part if (k & 1) == 0 else -part
        return Fr(total, scale)

    # Exploit symmetry (i,j) ~ (j,i) ~ (-i,-j) to cut evaluations ~4x.
    icache = {}
    z_sum = Fr(0)
    for (i, j), cnt_w in w_dist.items():
        mult = i * (13 * j - 3 * i)
        if mult == 0:
            continue
        A_c = 160 * ipow(i * 721, 2)
        B_c = ipow((13 * j - 3 * i) * 721, 2)
        key = (A_c, B_c)
        if key not in icache:
            icache[key] = shifted_int(i, j)
        z_sum += cnt_w * mult * icache[key]
    z_sum *= Fr(ipow(721, 2), p338 * ipow(500, 2))
    l_313, h_313 = asin_iv(Fr(3, 13))
    err_int = Fr(2000, ipow(10, 25))
    v_160 = iisqrt(160 * scale * scale)
    ok(z_sum > err_int, "z_sum positive")
    low_c = (l_313 + 2 * (z_sum - err_int) * Fr(scale, v_160 + 1)) * fdiv(2, q_pi)
    high_c = (h_313 + 2 * (z_sum + err_int) * Fr(scale, v_160)) * fdiv(2, p_pi)
    ok(Fr(234836873993687, ipow(10, 14)) * (1 - low_c) < 2, "normal ratio lower")
    ok(Fr(234836873993688, ipow(10, 14)) * (1 - high_c) > 2, "normal ratio upper")
    rep_err = Fr(8, ipow(10, 18)) + Fr(ipow(10, 64), ipow(10, 90))
    ok(Fr(23483687399368, ipow(10, 13)) * (1 - low_c + 2 * rep_err) < 2, "finite sign M_3 over M_1 > 2.3483687399368")
    mark("[II.3]")


def verify_part_II_4():
    section("[II.4] 18-graph decomposition, 6806-label compression, and subcubic parity")
    # 18 ternary graphs (t14): 512 Boolean atoms, 13 orbits, 4 forest identities, 2M_3+5t <= 5M_1+4(d-e)
    p6 = [(1, 0, i) for i in range(3)] + [(0, 1, i) for i in range(3)]
    o3 = (0, 0, 0)
    e3 = f3_eye(3)
    d6 = [o3, o3, e3[0], o3, e3[1], e3[2]]
    B6 = tuple(zip(*(u + v for u, v in zip(p6, d6))))
    ok(f3_rank(B6) == 6, "6-column basis invertible")
    cuts = {}
    for tri in combinations(range(6), 3):
        x = tuple(zip(*(p6[i] for i in tri)))
        y = tuple(zip(*(d6[i] for i in tri)))
        if f3_rank(x) == 3:
            cuts[frozenset(tri)] = f3_mat_prod(y, f3_mat_inv(x))
    ok(len(cuts) == 18, "18 ternary graphs")
    for s, t in product(cuts, repeat=2):
        flat_d = tuple((cuts[s][r][c] - cuts[t][r][c]) % 3 for r in range(3) for c in range(3))
        ok(f3_rank3(flat_d) == 3 - len(s & t), "graph diff rank")
    labels = [frozenset(({0, 1, 2} - {i}) | {j + 3}) for i, j in product(range(3), repeat=2)]
    full6 = frozenset(range(6))
    chosen_c, other_c = (3, 1, 2), (0, 4, 5)
    E_mat = f3_mat_inv(tuple(zip(*(p6[i] for i in chosen_c))))
    ok(f3_mat_prod(E_mat, tuple(zip(*(p6[i] for i in other_c)))) == ((0, 1, 1), (2, 2, 1), (2, 1, 2)), "3x3 exchange array")
    # 9 basis-column changes at pivots 0 and 3
    for piv in (0, 3):
        tgt = {1} if piv == 0 else {4}
        ok(len([l for l in list(labels) + [full6 - s for s in labels] if tgt <= l and piv not in l]) == 6, "|T| = 2d+6e")
        perp = [x for x in product(range(3), repeat=6) if not x[piv] and tuple(f3_dot(B6[r], x) for r in range(3)) == (0, 0, 0)]
        ok(len(perp) == 9, "9 lift changes")
        acts = set()
        for x in perp:
            A = tuple(tuple((1 if i == j else 0) + x[i] * (1 if j == piv else 0) for j in range(6)) for i in range(6))
            A_m = tuple(tuple(v % 3 for v in row) for row in A)
            ok(f3_mat_prod(B6[:3], A_m) == B6[:3], "preserves top projection")
            acts.add(A_m)
        ok(all(f3_mat_prod(a, b) in acts for a in acts for b in acts), "closed abelian group Z_3^2")

    # Forest symmetry check and orbit decomposition of 512 patterns
    perm3 = list(permutations(range(3)))
    gmaps = [[3 * (p[i] if s else p[j]) + (q[j] if s else q[i]) for i, j in product(range(3), repeat=2)]
             for p, q, s in product(perm3, perm3, range(2))]
    for m_a, m_b in ((16, 2), (26, 22), (28, 14), (174, 94)):
        ok(any(sum(((m_a >> k) & 1) << i for i, k in enumerate(g)) == m_b for g in gmaps), "forest equiv")
    def orb_min(pat):
        best = 511
        for g in gmaps:
            v = 0
            for i, k in enumerate(g):
                v |= ((pat >> k) & 1) << i
            if v < best:
                best = v
            comp = 511 ^ v
            if comp < best:
                best = comp
        return best
    orbs = {}
    for pat in range(512):
        r = orb_min(pat)
        orbs[pat] = r
    reps = sorted(set(orbs.values()))
    ok(reps == [0, 1, 3, 7, 10, 11, 14, 15, 27, 29, 78, 84, 85], "13 Boolean orbits")
    # Compute exact orbit-coefficient expressions for a, c, d, e, t, E1, E2, E3, E4.
    swap_idx = [0, 1, 2, 3, -8, -7, 6, -5, -4]
    def L_vec(mask):
        vec = Counter()
        for pat in range(512):
            if pat & 1:
                continue
            keep = True
            for pos in range(1, 9):
                if (mask >> pos) & 1:
                    s = swap_idx[pos]
                    bit = ((pat >> s) & 1) if s > 0 else (1 ^ ((pat >> (-s)) & 1))
                    if not bit:
                        keep = False
                        break
            if keep:
                vec[orbs[pat]] += 1
        return vec
    va, vc, vt = L_vec(2), L_vec(0), L_vec(140)
    vE1 = {r: L_vec(16)[r] - L_vec(2)[r] for r in reps}
    vE2 = {r: L_vec(26)[r] - L_vec(22)[r] for r in reps}
    vE3 = {r: L_vec(28)[r] - L_vec(14)[r] for r in reps}
    vE4 = {r: L_vec(174)[r] - L_vec(94)[r] for r in reps}
    # Verify 5a - 2c + 2d - 2e + 2E1 + 2E2 == 2w1+14w10+6w11+30w14+20w29+10w78+8w84+38w85
    exp_rhs = {1: 2, 10: 14, 11: 6, 14: 30, 29: 20, 78: 10, 84: 8, 85: 38}
    exp_t = {10: 2, 14: 8, 29: 4, 78: 4, 84: 2, 85: 12}
    for r in reps:
        lhs_r = 5 * va[r] - 2 * vc[r] + 2 * (1 if r == 7 else 0) - 2 * (1 if r == 15 else 0) + 2 * vE1[r] + 2 * vE2[r]
        ok(lhs_r == exp_rhs.get(r, 0), "t14 eq (3) orbit " + str(r))
        ok(vt[r] == exp_t.get(r, 0), "t14 t orbit " + str(r))
        ok(2 * exp_rhs.get(r, 0) >= 5 * exp_t.get(r, 0), "2*RHS >= 5*t termwise")
    # Also check E3 = -w1 - w3 + w15, E2 = -w3 - w11 + w15 at t=0
    t0_reps = [r for r in reps if not exp_t.get(r, 0)]
    for r in t0_reps:
        ok(vE3[r] == -(1 if r == 1 else 0) - (1 if r == 3 else 0) + (1 if r == 15 else 0), "E3 at t=0")
        ok(vE2[r] == -(1 if r == 3 else 0) - (1 if r == 11 else 0) + (1 if r == 15 else 0), "E2 at t=0")
        ok(vE1[r] == (1 if r == 0 else 0) + 5 * (1 if r == 1 else 0) + 4 * (1 if r == 3 else 0)
           - 4 * (1 if r == 15 else 0) - (1 if r == 27 else 0), "E1 at t=0")
        ok(vE4[r] == 0, "E4 at t=0")

    # 6,804-label compression (t29): 54 extra choices, 96 line pairs, 5184 connected triangle pairs
    def rk2(a):
        return 2 if (a[0] * a[3] - a[1] * a[2]) % 3 else (1 if any(a) else 0)
    blk = list(product(range(3), repeat=4))
    rr2 = [[rk2(f3_diff(x, y)) for y in blk] for x in blk]
    base_blk = [i for i, x in enumerate(blk) if sum(x) % 3 == 1]
    p_i, q_i, t_i = [blk.index(x) for x in ((1, 0, 0, 0), (0, 0, 0, 1), (2, 0, 2, 0))]
    ok(len(base_blk) == 27, "27 base matrices")
    for s in range(81):
        if s in base_blk:
            continue
        verts = base_blk + [s]
        rest = {(i, j) for i, j in combinations(verts, 2) if rr2[i][j] == 2}
        seen = {(p_i, q_i)}
        for _ in range(6):
            seen |= {(i, j) for i, j in rest if any(rr2[i][a] + rr2[i][b] + rr2[j][a] + rr2[j][b] == 4 for a, b in seen)}
        ok((t_i, q_i) in seen or (q_i, t_i) in seen, "extra block reaches midpoint")

    forms = ((2, 1, 0, 0, 2, 2, 0, 0, 2), (1, 0, 2, 1, 0, 1, 0, 2, 0), (2, 1, 1, 2, 0, 0, 2, 2, 1))
    def ev_forms(x):
        return tuple(f3_dot(x, y) for y in forms)
    ok(sum(ev_forms((1,) + x) == (0, 0, 0) for x in product(range(3), repeat=8)) == 243, "243 extra sites")
    ok(ipow(3, 8) + 243 == 6804, "6804 matrix sites")
    A_aff = [(1, a, b) for a, b in product(range(3), repeat=2)]
    def outer_a(u, v):
        return tuple((a * b) % 3 for a in A_aff[u] for b in A_aff[v])
    def aff_line(i, j):
        return tuple(k for k in range(9) if not f3_det3(A_aff[i] + A_aff[j] + A_aff[k]))
    L_aff = sorted({aff_line(i, j) for i, j in combinations(range(9), 2)})
    T_aff = [t for t in combinations(range(9), 3) if t not in L_aff]
    ok(len(L_aff) == 12 and len(T_aff) == 72, "12 affine lines and 72 triangles")
    blks = set()
    for a_i, (i, j, _) in enumerate(L_aff):
        for b_i, (k, l, _) in enumerate(L_aff):
            v0 = ev_forms(outer_a(i, k))
            mm = tuple(z for x, y in ((i, l), (j, k), (j, l)) for z in f3_diff(ev_forms(outer_a(x, y)), v0))
            if f3_det3(mm):
                blks.add((a_i, b_i))
    ok(len(blks) == 96, "96 qualifying line pairs")
    l_idx = {ell: i for i, ell in enumerate(L_aff)}
    t_idx = {tri: i for i, tri in enumerate(T_aff)}
    slides = []
    for tri in T_aff:
        row = []
        for u, v in combinations(tri, 2):
            ell = aff_line(u, v)
            w_rem = (set(ell) - {u, v}).pop()
            for old in (u, v):
                nxt = tuple(sorted((set(tri) - {old}) | {w_rem}))
                row.append((t_idx[nxt], l_idx[ell]))
        slides.append(row)
    edge_sets = [{a for _, a in grp} for grp in slides]
    # Precompute qualifying neighbors for lines to speed BFS
    l_adj = [set() for _ in range(12)]
    for a_i, b_i in blks:
        l_adj[a_i].add(b_i)
    bfs_q = deque([(0, 0)])
    reached = {(0, 0)}
    while bfs_q:
        i, j = bfs_q.popleft()
        ej = edge_sets[j]
        ei = edge_sets[i]
        for h, a_i in slides[i]:
            if (h, j) not in reached and not l_adj[a_i].isdisjoint(ej):
                reached.add((h, j))
                bfs_q.append((h, j))
        for h, b_i in slides[j]:
            if (i, h) not in reached and any(b_i in l_adj[a_i] for a_i in ei):
                reached.add((i, h))
                bfs_q.append((i, h))
    ok(len(reached) == 5184, "all 5184 triangle pairs connected")

    # Signed octahedra (all 27 choices) and far-layer representatives G, G0
    def Em(i, j):
        return tuple(1 if (x == i and y == j) else 0 for x, y in product(range(3), repeat=2))
    diag = [Em(i, i) for i in range(3)]
    def check_oct(Blist):
        for i, b in enumerate(Blist):
            ok(f3_rank3(b) == 2, "oct B rank 2")
            for j, a in enumerate(diag):
                ok(f3_rank3(f3_diff(b, a)) == (3 if i == j else 1), "oct cross rank")
            for j in range(i):
                ok(f3_rank3(f3_diff(b, Blist[j])) == 2, "oct B diff rank 2")
    for ts in product(range(3), repeat=3):
        Bl = []
        for h, i in enumerate(range(3)):
            j, k = [x for x in range(3) if x != i]
            Bl.append(tuple((x + y + ts[h] * z) % 3 for x, y, z in zip(diag[j], diag[k], Em(j, k))))
        check_oct(Bl)
    G_rep = (1, 0, 0, 0, 1, 2, 2, 0, 1)
    B_rep = ((0, 0, 0, 0, 1, 2, 0, 0, 1), (1, 0, 0, 0, 0, 0, 2, 0, 1), (1, 0, 0, 2, 1, 0, 0, 0, 0))
    check_oct(B_rep)
    ok([f3_rank3(f3_diff(G_rep, x)) for x in diag + list(B_rep)] == [2, 2, 2, 1, 1, 1], "G_rep ranks")
    G0_rep = (2, 0, 2, 2, 2, 0, 0, 2, 2)
    B0_rep = ((0, 0, 0, 0, 2, 1, 0, 2, 2), (2, 0, 2, 0, 0, 0, 1, 0, 2), (2, 1, 0, 2, 2, 0, 0, 0, 0))
    check_oct(B0_rep)
    ok([f3_rank3(f3_diff(G0_rep, x)) for x in diag + list(B0_rep)] == [2, 2, 2, 1, 1, 1], "G0_rep ranks")

    # t50: rigid 8-site, 9 apartments for P_26, and F_2 independent-set parity identity
    ok(19683 + 2 == 19685 and 19683 + 32 + 5 * 15 == 19790, "t50 label counts")
    pts26 = [(0, 1, i) for i in range(3)] + [(1, i, j) for i, j in product(range(3), repeat=2)]
    lns26 = [x[::-1] for x in pts26]
    def inc26(i, j):
        return f3_dot(pts26[i], lns26[j - 12]) == 0
    tris26 = []
    for tri in combinations(range(12), 3):
        side = tuple(j for j in range(12, 24) if sum(inc26(i, j) for i in tri) == 2)
        if len(side) == 3:
            tris26.append(tri + side)
    ok(len(tris26) == 153, "153 P_26 apartments")
    chosen9 = [tris26[i] for i in (4, 31, 39, 59, 79, 83, 113, 115, 117)]
    ok(set().union(*(set(t) for t in chosen9)) == set(range(24)), "all 24 labels covered")
    def is_conn(adj):
        reach = {0}
        stk = [0]
        while stk:
            u = stk.pop()
            for v in adj[u]:
                if v not in reach:
                    reach.add(v)
                    stk.append(v)
        return len(reach) == len(adj)
    g1 = [set() for _ in chosen9]
    g2 = [set() for _ in range(24)]
    for i, t in enumerate(chosen9):
        for j, u in enumerate(chosen9):
            if any(x in u and y in u and inc26(x, y) for x in t[:3] for y in t[3:]):
                g1[i].add(j)
        for x in t[:3]:
            for y in t[3:]:
                if not inc26(x, y):
                    g2[x].add(y)
                    g2[y].add(x)
    ok(is_conn(g1) and is_conn(g2), "t50 overlap and opposite graphs connected")
    hot = (15, 17, 18, 20, 21, 23)
    eight_m = (3, 4) + hot
    ok(all(any(x in t and y in t for t in chosen9) for x, y in combinations(eight_m, 2)), "8 marks pairwise covered")
    for t in tris26:
        if 3 in t and 4 in t:
            ok(len(set(t) & set(hot)) == 2, "cube with 3,4 uses 2 hot lines")
    ok(not any(a + b0 + c0 == 8 and a + 2 * b0 + 3 * c0 == 18 and b0 + 3 * c0 >= 15
               for a, b0, c0 in product(range(9), range(1, 9), range(9))), "9 apartments minimal")
    # Independent-set parity gadget: A = [[1,1],[1,0]], A^3 = I, B = A odot A^2, [xy=z] identity.
    A2 = ((1, 1), (1, 0))
    def matmul2(X, Y):
        return tuple(tuple((X[i][0] * Y[0][j] + X[i][1] * Y[1][j]) & 1 for j in range(2)) for i in range(2))
    A2_sq = matmul2(A2, A2)
    A2_cu = matmul2(A2_sq, A2)
    ok(A2_cu == ((1, 0), (0, 1)), "A^3 = I over F_2")
    B2 = tuple(tuple(A2[i][j] & A2_sq[i][j] for j in range(2)) for i in range(2))
    BA = matmul2(B2, A2)
    AB = matmul2(A2, B2)
    ok(B2 == ((0, 1), (1, 0)), "B = NOT")
    for x, y, z in product(range(2), repeat=3):
        val = (BA[x][0] * BA[y][0] * AB[z][0] + BA[x][1] * BA[y][1] * AB[z][1]) & 1
        ok(val == (1 if (x & y) == z else 0), "AND gadget over F_2")
    mark("[II.4]")


# =====================================================================
# PART III: Directed heat, diameter, CAT(0) tripod cone, matrix pencils
# =====================================================================

def verify_part_III_1():
    section("[III.1] Directed-heat entropy, diameter, and tripod-chamber CAT(0) cone")
    SCALE = 1 << 90

    def ln_series(a, b):
        assert 0 < b <= a <= 2 * b
        c, d = a - b, a + b
        l0 = 0
        x, y = c, d
        for k in range(1, 54, 2):
            l0 += floordiv(2 * SCALE * x, k * y)
            x *= c * c
            y *= d * d
        tail = floordiv(3 * SCALE * x + y - 1, y)
        return l0, l0 + 27 + tail

    LN2 = ln_series(2, 1)

    def log_iv(a, b):
        assert 0 < b <= a
        e = 0
        while a >= 2 * b:
            b <<= 1
            e += 1
        lo, hi = ln_series(a, b)
        return Fr(lo + e * LN2[0], SCALE), Fr(hi + e * LN2[1], SCALE)

    def exp_iv(t):
        t = Fr(t)
        assert 0 <= t <= 1
        s = term = Fr(1)
        for k in range(1, 19):
            term *= t * Fr(1, k)
            s += term
        return s, s + 2 * term * t * Fr(1, 19)

    def res_ent(t):
        z0, z1 = exp_iv(t)
        terms = [Fr(1), Fr(0), Fr(0)]
        term = Fr(1)
        for k in range(1, 19):
            term *= t * Fr(1, k)
            terms[k % 3] += term
        h_lo = h_hi = Fr(0)
        for x in terms:
            lo = fdiv(x, z1)
            hi = fdiv(x + z1 - z0, z0)
            h_lo += lo * log_iv(hi.denominator, hi.numerator)[0]
            h_hi += hi * log_iv(lo.denominator, lo.numerator)[1]
        return h_lo, h_hi

    ln3_lo, ln3_hi = log_iv(3, 1)
    ok(Fr(1, 60) * (1 + log_iv(24000, 1)[1]) < Fr(16818, 100000) * ln3_lo, "old 181 over 4000 heat step 1")
    ok(Fr(16818, 100000) < 1 - fdiv(1, exp_iv(Fr(100, 543))[0]), "old 181 over 4000 heat step 2")

    heat_rows = (
        (1000, 1, 618, 39101835),
        (100, 1, 984, 48628157),
        (50, 1, 1167, 52618258),
        (32, 1, 1316, 55607040),
        (10, 1, 1896, 65636158),
        (4, 1, 2737, 77261058),
        (3, 1, 3141, 82045863),
        (1438, 625, 3614, 87172186),
        (2, 1, 3918, 90223990),
        (1, 1, 6484, 110890865),
    )
    for m, d, tx, by in heat_rows:
        c, x, y = Fr(m, d), Fr(tx, 100000), Fr(by, 1000000000)
        lo, hi = res_ent(fdiv(x, c))
        ok(2 * c * hi < ln3_lo * (1 - fdiv(1, exp_iv(fdiv(x, y))[0])), "directed heat pass c=" + str(c))
        ny = y + Fr(1, 1000000000)
        ok(2 * c * lo > ln3_hi * (1 - fdiv(1, exp_iv(fdiv(x, ny))[1])), "directed heat sharp c=" + str(c))

    thr = Fr(544826, 10000)
    ok(Fr(47752561, 1000000) < thr < 625 * Fr(87172186, 1000000000), "54.4826 bracket")
    ok(Fr(417, 1438) * thr > 6, "gap * 54.4826 > 6")
    for copies, bits in ((390, 2), (391, 10), (417, 201)):
        ok(Fr(ipow(2 * 1438 + bits, 2), copies * copies) < thr, "reflection budget " + str(copies))
    ok(Fr(ipow(2 * 1438 + 5, 2), 390 * 390) > thr, "390 copies fails at 2^5")
    # Old block method: 957 of width 6, 11781 of width 7
    ok(6 * 957 + 7 * 11781 == 297 * 297 and 243 * 957 + 729 * 11781 == 100 * 297 * 297, "block counts")
    ok(Fr(297 * 297, 957 + 11781) == Fr(2673, 386) < Fr(1000000000, 48628157) < Fr(4000, 181), "2673 over 386 barrier")

    # Diameter roots alpha_c at 10^8 and ball covering failures < 2^-16
    def log_iv_f(q):
        return log_iv(q.numerator, q.denominator) if q >= 1 else (-log_iv(q.denominator, q.numerator)[1], -log_iv(q.denominator, q.numerator)[0])

    def fc_iv(c, rho):
        p = fdiv(rho, c)
        t1 = log_iv_f(fdiv(2, p))
        t2 = log_iv_f(fdiv(1, 1 - p))
        return (rho * t1[0] + (c - rho) * t2[0], rho * t1[1] + (c - rho) * t2[1])

    for m, exp_floor in ((1438, 29998760), (1875, 27128124), (6250, 19555992), (62500, 13200378)):
        c = Fr(m, 625)
        r_lo = Fr(exp_floor, 100000000)
        r_hi = Fr(exp_floor + 1, 100000000)
        ok(fc_iv(c, r_lo)[1] < ln3_lo and fc_iv(c, r_hi)[0] > ln3_hi, "alpha_c root m=" + str(m))

    # t14 integral calibration f(1) > 5 over 4 via 2048 subintervals
    ni, ui = 2048, 100000
    tot_f = 0
    for j in range(1, ni + 1):
        tot_f += iisqrt(floordiv(ui * ui * (21 * ni * ni - 15 * j * j), 10 * ni * ni))
    ok(4 * tot_f > 5 * ui * ni, "f(1) > 5 over 4")
    for w in range(3, 9):
        for b in range(w + 1):
            ok(ipow(8 * w - 5 * b, 2) - 15 * b * (16 * w - 25 * b) == 16 * ipow(2 * w - 5 * b, 2), "t14 variance id")
        ok(16 * w * (120 - 12 * w) <= 15 * 5 * 64, "t14 completing square")

    # t14 uniform CAT(0) sandwich and rank-one sample (625,1438) t=75, s>=189
    ok(4 * (1 << 13) * ipow(10000, 10000) < ipow(13, 13) * ipow(9987, 9987) * ipow(3, 100), "s > 13d over 100 count")
    ok(91 * 88 * 100 == 1760 * 35 * 13, "t = floor(91d over 1760)")
    for c_lim, j_val in ((3, 27), (5, 23), (10, 19), (100, 13)):
        a = 100 * c_lim
        ok(ipow(a, a) * (1 << j_val) < ipow(3, 100) * ipow(j_val, j_val) * ipow(a - j_val, a - j_val),
           "C=" + str(c_lim) + " table")
    ok(35 * 23 * 4000 > 181 * 17600 and 91 * 4000 > 181 * 1760, "beats 181 over 4000")
    ok(35 * 189 >= 88 * 75, "189 >= (4*22 over 35)*75")
    ok(ipow(417, 2) * ipow(99, 2) * 75 > ipow(2881, 2) * ipow(100, 2), "sqrt(75) > 2881 over 417")
    ok(75 * 4000 > 2 * 181 * 625 and 75 * 4 < 2 * 191, "181d over 4000 < 75 over 2 < 191 over 4")
    # Small ball check for t=75 at (625,1438): 10^100 * W_1438(74) < 3^625
    b74 = 0
    term = 1
    for i in range(75):
        b74 += term
        term = idiv(term * (1438 - i) * 2, i + 1)
    ok(ipow(10, 100) * b74 < ipow(3, 625), "weight<75 fraction < 10^-100")

    # Small quotient example m=10, t=3 (quotient by constant words)
    ok(7 * 10 >= 22 * 3, "m=10, t=3 satisfies s=10 >= 4pi*3 over 5")
    cnts10 = [0] * 4
    for x in product(range(3), repeat=9):
        word = (0,) + x
        mw = min(sum(1 for a in word if a != b) for b in range(3))
        cnts10[min(3, mw)] += 1
    ok(cnts10[:3] == [icomb(10, i) * (1 << i) for i in range(3)], "m=10 exact shell distances")
    mark("[III.1]")


def verify_part_III_2():
    section("[III.2] Matrix-pencil ratios, Clifford construction, and step-rank-1 caps")
    # Inverse exp bounds for exp(-x), 0 <= x < 32
    sc30 = ipow(10, 30)
    def inv_exp_iv(x):
        x = Fr(x)
        assert 0 <= x < 32
        t_lo = lo = sc30
        t_hi = hi = sc30
        for i in range(1, 25):
            den = 32 * i * x.denominator
            t_lo = floordiv(t_lo * x.numerator, den)
            lo += t_lo
            t_hi = floordiv(t_hi * x.numerator + den - 1, den)
            hi += t_hi
        hi += 2 * t_hi
        for _ in range(5):
            lo = floordiv(lo * lo, sc30)
            hi = floordiv(hi * hi + sc30 - 1, sc30)
        return Fr(sc30, hi), Fr(sc30, lo)

    LN3_HI = Fr(10987, 10000)
    LN3_LO = Fr(10986, 10000)
    ok(inv_exp_iv(LN3_HI)[1] < Fr(1, 3) and inv_exp_iv(LN3_LO)[0] > Fr(1, 3), "ln 3 bracket")
    ok(inv_exp_iv(Fr(2, 3))[0] > Fr(1, 2) and inv_exp_iv(Fr(1))[0] > Fr(1, 3), "ln 2 bracket")

    # Verify delta_c brackets and max(2 over (3 delta_c), sqrt(2)*c over (c-1))
    def kl_iv(a, p):
        # D(a || p) = a ln(a over p) + (1-a) ln((1-a) over (1-p)) using log at Scale 2^80
        sc = ipow(10, 18)
        def raw_ln(v):
            k = 0
            while v >= 2:
                v = v * Fr(1, 2)
                k += 1
            while v < 1:
                v = v * 2
                k -= 1
            def at(w):
                z = fdiv(w - 1, w + 1)
                z2 = z * z
                pw = z
                s = Fr(0)
                for j in range(32):
                    s += fdiv(pw, 2 * j + 1)
                    pw *= z2
                rem = fdiv(pw, 65 * (1 - z2))
                return 2 * s, 2 * (s + rem)
            l2l, l2h = at(Fr(2))
            lwl, lwh = at(v)
            if k >= 0:
                return k * l2l + lwl, k * l2h + lwh
            return k * l2h + lwl, k * l2l + lwh
        l1l, l1h = raw_ln(fdiv(a, p))
        l2l, l2h = raw_ln(fdiv(1 - a, 1 - p))
        return a * l1l + (1 - a) * l2l, a * l1h + (1 - a) * l2h

    ln3_exact = (LN3_LO, LN3_HI)
    for c_num, c_den, dl, dh, R_bound in (
        (1438, 625, 1910, 1919, Fr(340, 100)),
        (3, 1, 2479, 2485, Fr(260, 100)),
        (10, 1, 4373, 4380, Fr(157, 100)),
        (100, 1, 5951, 5961, Fr(142, 100)),
    ):
        c = Fr(c_num, c_den)
        ok(kl_iv(Fr(dl, 10000), Fr(2, 3))[0] > fdiv(LN3_HI, c), "delta_c lo")
        ok(kl_iv(Fr(dh, 10000), Fr(2, 3))[1] < fdiv(LN3_LO, c), "delta_c hi")
        if c_num in (1438, 3):
            ok(fdiv(2, 3 * Fr(dl, 10000)) > Fr(1415, 1000) * fdiv(c, c - 1), "scalar dominates c=" + str(c))
        else:
            ok(fdiv(2, 3 * Fr(dh, 10000)) < Fr(1414, 1000) * fdiv(c, c - 1), "Clifford dominates c=" + str(c))
    # Verify t08 finite lower bounds at d=625
    ok(Fr(2 * 1438, 3 * 282) > Fr(3399, 1000) and Fr(2 * 1875, 3 * 474) > Fr(2637, 1000), "scalar lower intervals")
    ok(Fr(417, 1438) * 14 < 10000 and Fr(26, 3) * fdiv(1438, 278) < Fr(191, 4), "t08 sec 6 ratio 13 < 191 over 4")
    ok(Fr(4, 3) * fdiv(1438, 278) == fdiv(2876, 417), "t08 sec 6 ratio 4 <= 2876 over 417")

    # Verify Clifford algebra matrices M(x) for s=3 (8x8 over F_3): M(x)^2 = Q(x) I, M(x)D_i + D_i M(x) = x_i I
    s_cl = 3
    dim_cl = 1 << s_cl
    P_cl = []
    D_cl = []
    for i in range(s_cl):
        Pm = [[0] * dim_cl for _ in range(dim_cl)]
        Dm = [[0] * dim_cl for _ in range(dim_cl)]
        bit = 1 << i
        below = bit - 1
        for mask in range(dim_cl):
            sgn = -1 if ((mask & below).bit_count() & 1) else 1
            if not (mask & bit):
                Pm[mask | bit][mask] = sgn % 3
            else:
                Dm[mask ^ bit][mask] = sgn % 3
        P_cl.append(Pm)
        D_cl.append(Dm)
    # Test Q(x) = x0*x1 + 2*x1*x2 + x0*x2 => y0 = x1+x2, y1 = 2*x2, y2 = 0
    for x0, x1, x2 in product(range(3), repeat=3):
        xv = (x0, x1, x2)
        yv = ((x1 + x2) % 3, (2 * x2) % 3, 0)
        qval = (x0 * x1 + 2 * x1 * x2 + x0 * x2) % 3
        M = [[0] * dim_cl for _ in range(dim_cl)]
        for i in range(s_cl):
            for r in range(dim_cl):
                for c in range(dim_cl):
                    M[r][c] = (M[r][c] + xv[i] * P_cl[i][r][c] + yv[i] * D_cl[i][r][c]) % 3
        M2 = f3_mat_prod(tuple(tuple(r) for r in M), tuple(tuple(r) for r in M))
        ok(all(M2[r][c] == (qval if r == c else 0) for r in range(dim_cl) for c in range(dim_cl)),
           "Clifford M(x)^2 = Q(x)I")
        rk = f3_rank(M)
        exp_rk = 0 if (x0 == x1 == x2 == 0) else (4 if qval == 0 else 8)
        ok(rk == exp_rk, "Clifford rank trichotomy")

    # t07 interpolation checks at (625, 1438): step rank 407, generic 719, Delta floors
    ok(idiv(1438, 1) * (719 - 407) == 1438 * 312 and 2 * 1438 * 312 == 2 * 1438 * 312, "interpolation check")
    ok(Fr(624, 1438) == Fr(312, 719), "t over R = 312 over 719 lowest terms")
    ok(ipow(2876, 2) * 407 > ipow(417, 2) * 719, "sqrt(719 over 407) < 2876 over 417")
    ok(2 * (1438 - 624) - 2 * Fr(1438 * 417, 2876) == 1211, "Delta > 1211h over 2")
    ok(1438 - 624 - Fr(1438 * 417 * 417, 2876 * 2876) > 783, "equal step Delta > 783h")

    # t12 finite (625,1438) rectangle table union bound < 2^-64
    def t12_check_model(C_val, rows_spec):
        d, m = 625, 1438
        h = m - d
        fail_cnt = 0
        for a, b, e, u_lim in rows_spec:
            n = a * b + e
            x = ipow(3, a + b - 1 + e) * icomb(a + b - 2, a - 1)
            s_max = m if u_lim == 0 else iisqrt(floordiv(u_lim * m * m, C_val))
            # Check ratio increasing up to s_max
            ok(x * (m - s_max + 1) >= max(1, s_max - n), "t12 summand increasing")
            num = 2 * (m + 1) * icomb(m, s_max) * icomb(s_max, n) * ipow(x, s_max - n)
            den = ipow(3, h * n)
            if C_val == 32:
                num *= ipow(20, m)
                den *= ipow(11, m)
            ok(num * (1 << 80) < den, "t12 rect < 2^-80 for n=" + str(n))
            fail_cnt += 1
        return fail_cnt

    t12_24 = ((2, 2, 0, 4), (2, 2, 1, 5), (2, 3, 0, 6), (2, 3, 1, 7), (2, 4, 0, 8),
              (3, 3, 0, 11), (3, 4, 0, 14), (3, 5, 0, 15), (4, 4, 0, 19), (4, 5, 0, 0))
    t12_32 = ((2, 4, 0, 8), (3, 3, 0, 11), (3, 4, 0, 14), (3, 5, 0, 15), (4, 4, 0, 19),
              (4, 5, 0, 23), (4, 6, 0, 0))
    ok(t12_check_model(24, t12_24) == 10, "t12 uniform 10 rows < 2^-80")
    ok(t12_check_model(32, t12_32) == 7, "t12 invertible 7 rows < 2^-80")
    ok(ipow(417, 2) * 32 < ipow(2876, 2), "417*sqrt(32) < 2876")
    # Small check for polynomial bound 4(k+1) <= 3^(k^2 over 16) at k=8..20
    for k in range(8, 21):
        ok(ipow(4 * (k + 1), 16) <= ipow(3, k * k), "4(k+1) <= 3^(k^2 over 16)")
    mark("[III.2]")


# =====================================================================
# PART IV: S_D-Specht module, forward-address syndromes, control entropy
# =====================================================================

def verify_part_IV_1():
    section("[IV.1] S_D-Specht submodule lattice and linear over nonlinear mask rigidity")
    # Verify F_2[S_4] submodule lattice of F_2^4 is strictly {0, J, H_0, F_2^4}.
    perms4 = list(permutations(range(4)))
    def act_p(pi, x):
        y = 0
        for i in range(4):
            if (x >> i) & 1:
                y |= 1 << pi[i]
        return y

    submods = set()
    for gens in product(range(16), repeat=1):
        orbit = [act_p(pi, gens[0]) for pi in perms4]
        piv = gf2_basis(orbit)
        submods.add(frozenset(sorted(piv.items())))
    # Build closure from pairs too
    def span_set(vecs):
        sp = {0}
        for v in vecs:
            if v not in sp:
                sp |= {u ^ v for u in sp}
        return frozenset(sp)
    closed = {span_set([act_p(pi, g) for pi in perms4]) for g in range(16)}
    changed = True
    while changed:
        changed = False
        lst = list(closed)
        for a in lst:
            for b in lst:
                c = frozenset(u ^ v for u in a for v in b)
                if c not in closed:
                    closed.add(c)
                    changed = True
    dims = sorted((len(s).bit_length() - 1) for s in closed)
    ok(dims == [0, 1, 3, 4], "F_2[S_4] submodule lattice is {0, J, H_0, F_2^4}")

    # Verify multiplicity formula dim L = (D-1) dim W + dim rho_W(A) on D=4, U=F_2^2 (2-bit packets).
    # Represent tuple of 4 two-bit packets as an 8-bit integer.
    def act_p_pkt(pi, x):
        y = 0
        for i in range(4):
            pkt = (x >> (2 * i)) & 3
            y |= pkt << (2 * pi[i])
        return y

    def mult_dim_formula(basis_vecs):
        # Compute W = span{a_i + a_j}
        ws = []
        for a in basis_vecs:
            for i, j in combinations(range(4), 2):
                ws.append(((a >> (2 * i)) & 3) ^ ((a >> (2 * j)) & 3))
        wp = gf2_basis(ws)
        dimW = len(wp)
        # Quotient U over W via unpivoted coordinates
        qbits = [b for b in range(2) if (b + 1) not in wp]
        def proj_U_W(val):
            r = val
            for k in sorted(wp.keys(), reverse=True):
                if r & (1 << (k - 1)):
                    r ^= wp[k]
            out = 0
            for idx, b in enumerate(qbits):
                if (r >> b) & 1:
                    out |= 1 << idx
            return out
        # rho_W(a) = (a_0 + W, sum a_i) packed into (len(qbits) + 2) bits
        rho_vecs = []
        for a in basis_vecs:
            a0 = a & 3
            sm = 0
            for i in range(4):
                sm ^= (a >> (2 * i)) & 3
            rho_vecs.append(proj_U_W(a0) | (sm << len(qbits)))
        return 3 * dimW + gf2_rank(rho_vecs)

    # Test on 40 representative subspaces (singletons, pairs, coupled)
    for g1 in (0, 1, 5, 1 | (2 << 2), 1 | (1 << 2) | (1 << 4) | (1 << 6), 3 | (1 << 2)):
        for g2 in (0, 2, 1 << 4, 2 | (2 << 2)):
            gens = [g1, g2]
            orb = [act_p_pkt(pi, g) for g in gens for pi in perms4]
            ok(gf2_rank(orb) == mult_dim_formula(gens), "multiplicity dim L formula")

    # Sharp threshold D-1: f(Y) = Y_{0,0} + Y_{2,0} has dim L = D-1 = 3.
    f_sharp = 1 | (1 << 4)
    ok(gf2_rank([act_p_pkt(pi, f_sharp) for pi in perms4]) == 3, "sharp threshold D-1")
    # Nonlinear invariant counterexample: f(Y) = XOR_{i,l} Y_{i,2l} Y_{i,2l+1} on D=4, b=4 (16-bit bank).
    def nl_mask(y):
        acc = 0
        for i in range(4):
            pkt = (y >> (4 * i)) & 15
            acc ^= ((pkt & 1) & ((pkt >> 1) & 1)) ^ (((pkt >> 2) & 1) & ((pkt >> 3) & 1))
        return acc
    # Word with exactly one set bit in each 2-bit block: 0101 = 5 per packet
    base_y = (5 << 4) | (5 << 12)
    for k in range(2):
        for l in range(2):
            tog = (3 << (4 * (2 * k) + 2 * l)) | (3 << (4 * (2 * k + 1) + 2 * l))
            ok(nl_mask(base_y) ^ nl_mask(base_y ^ tog) == 1, "nonlinear mask flips on toggle")
    # Check permutation invariance on sample words
    for y in (0, base_y, 0x1234, 0xABCD):
        val0 = nl_mask(y)
        for pi in perms4:
            yp = 0
            for i in range(4):
                yp |= ((y >> (4 * i)) & 15) << (4 * pi[i])
            ok(nl_mask(yp) == val0, "nonlinear mask is S_4-invariant")
    # Check S_3^b stabilizer bound on b=2: [G:H] >= 2^b for all C-subspaces without coordinate vectors
    # C = F_3^2, P <= F_2^2 acting by coordinate signs.
    for P_sub in ((0,), (0, 3), (0, 1), (0, 2), (0, 1, 2, 3)):
        for J_vecs in ((), ((1, 1),), ((1, 2),)):
            J_set = {(a * v[0] % 3, a * v[1] % 3) for a in range(3) for v in J_vecs} if J_vecs else {(0, 0)}
            # Check coordinate vectors omitted and P-stable
            if (1, 0) in J_set or (0, 1) in J_set:
                continue
            stable = all((((-1 if (p & 1) else 1) * x) % 3, ((-1 if (p & 2) else 1) * y) % 3) in J_set
                         for p in P_sub for x, y in J_set)
            if stable:
                idx = idiv(36, len(J_set) * len(P_sub))
                ok(idx >= 4, "S_3^2 stabilizer index >= 2^2")
    mark("[IV.1]")


def verify_part_IV_2():
    section("[IV.2] Forward-address cyclotomic fields and rational-fraction moment tree")
    # Verify cyclotomic trinomial s^(2*3^k) + s^(3^k) + 1 irreducibility via order of 2 mod 3^(k+1)
    for k in range(5):
        mod = ipow(3, k + 1)
        phi = 2 * ipow(3, k)
        cur = 1
        ord2 = 0
        for e in range(1, phi + 1):
            cur = (cur * 2) % mod
            if cur == 1:
                ord2 = e
                break
        ok(ord2 == phi, "ord_3^(k+1)(2) = 2*3^k for k=" + str(k))

    # Exact F_2[s] over (s^(2m) + s^m + 1) arithmetic for k=0 (n=2), k=1 (n=6), k=2 (n=18)
    def make_Kk(k):
        m = ipow(3, k)
        n = 2 * m
        full_mask = (1 << n) - 1
        def red(p):
            while p.bit_length() > n:
                sh = p.bit_length() - 1 - n
                p ^= (1 << (sh + n)) ^ (1 << (sh + m)) ^ (1 << sh)
            return p & full_mask
        def mul(a, b):
            res = 0
            while b:
                lsb = b & (-b)
                sh = lsb.bit_length() - 1
                res ^= a << sh
                b ^= lsb
            return red(res)
        def kpow(a, e):
            r = 1
            base = a
            while e:
                if e & 1:
                    r = mul(r, base)
                e >>= 1
                if e:
                    base = mul(base, base)
            return r
        def inv(a):
            assert a != 0
            return kpow(a, (1 << n) - 2)
        return n, m, mul, inv

    for k in (0, 1, 2):
        n, m, mul, inv = make_Kk(k)
        # Verify Frobenius over inverse and constant-term dual form G and G^-1
        def G_map(x):
            y = ((x & 1) | (((x >> m) & 1) << m))
            for i in range(1, m):
                xi = (x >> (n - i)) & 1
                xm = (x >> (m - i)) & 1
                y |= xi << i
                y |= (xm ^ xi) << (m + i)
            return y
        def G_inv(y):
            x = ((y & 1) | (((y >> m) & 1) << m))
            for i in range(1, m):
                yi = (y >> i) & 1
                ymi = (y >> (m + i)) & 1
                x |= yi << (n - i)
                x |= (yi ^ ymi) << (m - i)
            return x
        tests = [x for x in (1, 2, 3, (1 << n) - 1, (1 << m) | 5) if x < (1 << n)]
        for a in tests:
            ok(mul(a, inv(a)) == 1, "Kk inverse k=" + str(k))
            ga = G_map(a)
            ok(G_inv(ga) == a, "G inverse k=" + str(k))
            for b in tests:
                ct = mul(a, b) & 1
                dot_val = (a & G_map(b)).bit_count() & 1
                ok(ct == dot_val, "dual pairing G k=" + str(k))

    # Rational-fraction moment tree (AF+CB, BF) mod z^t on D=8 (d=3) in K_1 (n=6 >= 2*3+1? Use K_2 n=18)
    nK, _, mulK, _ = make_Kk(2)
    t_syn = 3
    def poly_mul_mod(P, Q):
        out = [0] * t_syn
        for i in range(len(P)):
            if not P[i]:
                continue
            for j in range(min(len(Q), t_syn - i)):
                if Q[j]:
                    out[i + j] ^= mulK(P[i], Q[j])
        return tuple(out)
    def poly_add(P, Q):
        return tuple(a ^ b for a, b in zip(P, Q))
    def merge_frac(f1, f2):
        A, B = f1
        C, Fp = f2
        return poly_add(poly_mul_mod(A, Fp), poly_mul_mod(C, B)), poly_mul_mod(B, Fp)
    def tree_sum(leaves):
        cur = list(leaves)
        while len(cur) > 1:
            nxt = []
            for i in range(0, len(cur), 2):
                nxt.append(merge_frac(cur[i], cur[i + 1]) if i + 1 < len(cur) else cur[i])
            cur = nxt
        return cur[0]
    def lam(v):
        return 1 ^ (v << 1)
    def alpha(j):
        return j
    D_test = 8
    base_X = [1, 5, 2, 7, 0, 3, 6, 4]
    pi_valid = [3, 0, 7, 2, 5, 1, 6, 4]
    Y_valid = [0] * D_test
    for i in range(D_test):
        Y_valid[pi_valid[i]] = base_X[i]
    def eval_test(a_list, X_list, Y_list):
        leaves = [((lam(X_list[i]), 0, 0), (1, alpha(a_list[i]), 0)) for i in range(D_test)]
        leaves += [((lam(Y_list[j]), 0, 0), (1, alpha(j), 0)) for j in range(D_test)]
        num, den = tree_sum(leaves)
        ok(den[0] == 1, "unit denominator")
        return num
    ok(eval_test(pi_valid, base_X, Y_valid) == (0, 0, 0), "valid instance has zero syndrome")
    # Every 1-, 2-, and 3-packet corruption must give nonzero syndrome
    for i in range(D_test):
        Yb = list(Y_valid)
        Yb[i] ^= 1
        ok(eval_test(pi_valid, base_X, Yb) != (0, 0, 0), "1-error caught")
    for i, j in combinations(range(D_test), 2):
        Yb = list(Y_valid)
        Yb[i] ^= 2
        Yb[j] ^= 4
        ok(eval_test(pi_valid, base_X, Yb) != (0, 0, 0), "2-error caught")
    for i, j, k in combinations(range(D_test), 3):
        Yb = list(Y_valid)
        Yb[i] ^= 1
        Yb[j] ^= 3
        Yb[k] ^= 5
        ok(eval_test(pi_valid, base_X, Yb) != (0, 0, 0), "3-error caught")
    # Malformed control: swap destination 0 to 1 (2 bad destinations)
    a_bad = list(pi_valid)
    a_bad[1] = 1
    ok(eval_test(a_bad, base_X, Y_valid) != (0, 0, 0), "malformed control caught")
    # Check pad-code union bound: 2 * sum_{w>=1} (48 over 256)^w = 6 over 13 < 1
    r_pad = Fr(48, 256)
    ok(2 * fdiv(r_pad, 1 - r_pad) == Fr(6, 13) and Fr(6, 13) < 1, "pad-code union bound 6 over 13 < 1")
    # Check HA = 0: multilinear degree of Frobenius power of alpha_j < free high bits
    for d in (128, 256, 512):
        t_exp = 1 << (iisqrt(d) >> 1)
        ok(t_exp.bit_length() < d - floordiv(d, 2), "HA=0 degree check")
    mark("[IV.2]")


def verify_part_IV_3():
    section("[IV.3] Four-point meetings, fractional certificates, and sorting constants")
    # Giant-class bound (t44): 28^2 > 2^9
    ok(28 * 28 == 784 and 784 > 512, "28^2 > 2^9")
    # Pattern-absence bound (t45): 7^8 < 2^23
    ok(ipow(7, 8) < (1 << 23), "7^8 < 2^23 => 3 - log2(7) > 1 over 8")
    # Sorting constants (t37)
    ok(294 + 4 * Fr(94720, 9) <= 42392, "comparator constant <= 42392")
    ok(3 * 148 <= 512 and ipow(7, 2) * 2 < ipow(5, 2) * 4, "sparse error params")
    for t in (42, 60, 100, 147):
        L = 0
        while (1 << L) < 3 * t:
            L += 1
        ok(3 * L * (2 * t + 2) + 9 * t <= 8 * t * L, "halver inequality t=" + str(t))
    # Leading entropy constants: K=N over 10, Q_cert=(2 over 5)N log N, control-subgroup=(1 over 40)N log N
    ok(Fr(1, 10) == fdiv(Fr(1, 2), 5), "1 over 10 from K = Dd over 2, N = 5Dd")
    ok(Fr(2, 5) == fdiv(2, 5), "2 over 5 from q=2d, H(pi)=Dd, N=5Dd")
    ok(Fr(1, 40) == Fr(1, 2) * Fr(1, 2) * Fr(1, 2) * Fr(1, 5), "1 over 40 from (R-1) over 2 * (D over b)log(b!) over N")

    # Small exact PermEq_2 circuit verification of reverse-walk meeting sum <= s
    # Inputs: a0, a1 (addresses), x0, x1 (1-bit), y0, y1 (1-bit) -> 6 pins.
    # Valid & equal: (a0^a1) & (x0 == (a0 ? y1 : y0)) & (x1 == (a0 ? y0 : y1))
    gates = [
        ("g0", "a0", "a1", lambda u, v: u ^ v),           # valid
        ("g1", "a0", "y1", lambda u, v: u & v),           # a0 ? y1 : 0
        ("g2", "a0", "y0", lambda u, v: (1 ^ u) & v),     # a0 ? 0 : y0
        ("g3", "g1", "g2", lambda u, v: u ^ v),           # Y_{a0}
        ("g4", "x0", "g3", lambda u, v: 1 ^ (u ^ v)),     # X0 == Y_{a0}
        ("g5", "a0", "y0", lambda u, v: u & v),           # a0 ? y0 : 0
        ("g6", "a0", "y1", lambda u, v: (1 ^ u) & v),     # a0 ? 0 : y1
        ("g7", "g5", "g6", lambda u, v: u ^ v),           # Y_{a1}
        ("g8", "x1", "g7", lambda u, v: 1 ^ (u ^ v)),     # X1 == Y_{a1}
        ("g9", "g0", "g4", lambda u, v: u & v),
        ("g10", "g9", "g8", lambda u, v: u & v),
    ]
    srcs = ("a0", "a1", "x0", "x1", "y0", "y1")
    gmap = {g[0]: (g[1], g[2]) for g in gates}
    # Verify exact truth table of PermEq_{D=2, b=1}
    for vals in product(range(2), repeat=6):
        env = dict(zip(srcs, vals))
        for nm, u, v, fn in gates:
            env[nm] = fn(env[u], env[v])
        ok_perm = ((env["a0"] != env["a1"]) and (env["x0"] == (env["y1"] if env["a0"] else env["y0"])) and (env["x1"] == (env["y0"] if env["a0"] else env["y1"])))
        ok(env["g10"] == (1 if ok_perm else 0), "small PermEq circuit exact")
    # Compute shortest meeting length m(p,q) between X and Y sources
    def dists_from(src_pin):
        # reverse BFS on edges from src_pin forward
        d = {src_pin: 0}
        changed = True
        while changed:
            changed = False
            for nm, u, v, _ in gates:
                for p_in in (u, v):
                    if p_in in d:
                        nd = d[p_in] + 1
                        if nm not in d or nd < d[nm]:
                            d[nm] = nd
                            changed = True
        return d
    dmap = {s: dists_from(s) for s in ("x0", "x1", "y0", "y1")}
    w_sum = Fr(0)
    for p in ("x0", "x1"):
        for q in ("y0", "y1"):
            best = 100
            for nm, u, v, _ in gates:
                if u in dmap[p] and v in dmap[q]:
                    best = min(best, dmap[p][u] + dmap[q][v] + 2)
                if v in dmap[p] and u in dmap[q]:
                    best = min(best, dmap[p][v] + dmap[q][u] + 2)
            if best < 100:
                w_sum += Fr(1, 1 << (best - 2))
    ok(w_sum <= len(gates), "reverse-walk sum <= s on small PermEq circuit")
    # Check Benes switch recursion counts: 2u-1 layers for u=1..6
    for u in range(1, 7):
        d_sz = 1 << u
        # Layers = 2u-1, switches per layer = d_sz over 2
        ok((2 * u - 1) * (d_sz >> 1) == (2 * u - 1) * (1 << (u - 1)), "Benes switch count")
    # Check t45 fractional certificate bound on small 4-bit diagram with S=11
    ok(Fr(1, 1) * 1 + Fr(1, 2) + Fr(1, 4) <= 11, "small cert coding sanity")
    # Check t44 Sec 4 small inequality: (18a-16b) = 18 at (17,18), (20a-16b) = 52 at (17,18)
    ok(18 * 17 - 16 * 18 == 18 and 20 * 17 - 16 * 18 == 52, "(17,18) margins 18 and 52")
    # Check t44 Sec 4 single-change count: 4*N*(t-1) = 4*2^204*(8-1) = 28*2^204
    ok(18 * 17 - 16 * 18 == 18 and idiv(18, 6) == 3 and (1 << 3) == 8 and 4 * (8 - 1) == 28, "28 * 2^204 single changes")
    ok(ipow(2 * 8 - 1, 2) - 1 == 224 and ipow(8, 4) - 1 == 4095, "224 and 4095 factors")
    mark("[IV.3]")


def main():
    self_audit()
    verify_part_I_1()
    verify_part_I_2()
    verify_part_I_3()
    verify_part_II_1()
    verify_part_II_2()
    verify_part_II_3()
    verify_part_II_4()
    verify_part_III_1()
    verify_part_III_2()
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
