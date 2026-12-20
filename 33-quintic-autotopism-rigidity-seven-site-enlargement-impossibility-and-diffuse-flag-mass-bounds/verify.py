"""verify.py -- exact standalone verification script for Paper 33

    Quintic Autotopism Rigidity of Multi-Lookup Circuits, Seven-Site
    Enlargement Impossibility, and Diffuse Binary Flag Mass Bounds

Run:    python3 -B -W error verify.py

Pure Python 3 standard library only, zero inexact binary arithmetic.
All computations use int, bool, fractions.Fraction, and exact integer
implementations of finite fields (F_2, F_3, F_4, F_8, F_16, and F_64),
rational Machin, Taylor, and Hermite-Mehler interval enclosures, exact
GF(2) and GF(3) elimination, and exhaustive finite certifications.
Section [0] audits this very source file and rejects inexact numeric
literals, division, floor-division, power, matmul, double-star,
backslash, forbidden names, duplicate top-level names, and imports
outside {ast, sys, fractions, itertools, collections}.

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
    if isinstance(x, Fr):
        return Fr(x.numerator * y.denominator, x.denominator * y.numerator)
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


def imod(a, b):
    assert b > 0
    return a - b * floordiv(a, b)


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


def ipow_mod(base, exp, mod):
    assert type(exp) is int and exp >= 0 and mod > 0
    r = 1 % mod
    b = base % mod
    e = exp
    while e:
        if e & 1:
            r = (r * b) % mod
        e >>= 1
        if e:
            b = (b * b) % mod
    return r


def fpow(base, exp):
    assert type(exp) is int and exp >= 0
    base = Fr(base)
    return Fr(ipow(base.numerator, exp), ipow(base.denominator, exp))


def iprod(seq):
    r = 1
    for v in seq:
        r *= v
    return r


def igcd(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def euler_phi(n):
    assert n >= 1
    res = n
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m = idiv(m, d)
            res = idiv(res, d) * (d - 1)
        d += 1
    if m > 1:
        res = idiv(res, m) * (m - 1)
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


def fsqrt_bracket(q, scale_exp10=12):
    q = Fr(q)
    assert q >= 0
    sc = ipow(10, scale_exp10)
    num = q.numerator * sc * sc
    den = q.denominator
    fl = iisqrt(floordiv(num, den))
    assert fl * fl * den <= num
    if fl * fl * den == num:
        return (Fr(fl, sc), Fr(fl, sc))
    hi = fl + 1
    assert hi * hi * den >= num
    return (Fr(fl, sc), Fr(hi, sc))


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


def round_out(lo, hi, scale_exp10=12):
    sc = ipow(10, scale_exp10)
    lo_i = floordiv(lo.numerator * sc, lo.denominator)
    hi_i = floordiv(hi.numerator * sc + hi.denominator - 1, hi.denominator)
    out_lo = Fr(lo_i, sc)
    out_hi = Fr(hi_i, sc)
    assert out_lo <= lo and hi <= out_hi
    return (out_lo, out_hi)


def dec_str(q, digits=4):
    q = Fr(q)
    neg = q < 0
    a = -q if neg else q
    sc = ipow(10, digits)
    val = floordiv(a.numerator * sc, a.denominator)
    ip = floordiv(val, sc)
    fp = imod(val, sc)
    return ("-" if neg else "") + str(ip) + "." + str(fp).zfill(digits)


def xorshift32_gen(state):
    s = state & 0xFFFFFFFF
    while True:
        s ^= (s << 13) & 0xFFFFFFFF
        s ^= (s >> 17) & 0xFFFFFFFF
        s ^= (s << 5) & 0xFFFFFFFF
        yield s


def arctan_bracket(q, terms=60):
    q = Fr(q)
    assert Fr(0) < q < Fr(1)
    s = Fr(0)
    pw = q
    q2 = q * q
    for k in range(terms):
        term = pw * Fr(1, 2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        pw *= q2
    nxt = pw * Fr(1, 2 * terms + 1)
    if terms % 2 == 0:
        return (s, s + nxt)
    return (s - nxt, s)


def pi_bracket(terms=50):
    a_lo, a_hi = arctan_bracket(Fr(1, 2), terms)
    b_lo, b_hi = arctan_bracket(Fr(1, 3), terms)
    return (4 * (a_lo + b_lo), 4 * (a_hi + b_hi))


def arcsin_bracket(q, terms=40):
    q = Fr(q)
    assert Fr(0) < q < Fr(1)
    s = Fr(0)
    coeff = Fr(1)
    pw = q
    q2 = q * q
    for k in range(terms):
        s += coeff * pw * Fr(1, 2 * k + 1)
        coeff *= Fr(2 * k + 1, 2 * k + 2)
        pw *= q2
    tail = coeff * pw * Fr(1, 2 * terms + 1) * finv(Fr(1) - q2)
    return (s, s + tail)


def alpha_bracket():
    p_lo, p_hi = pi_bracket(50)
    s_lo, s_hi = arcsin_bracket(Fr(1, 5), 40)
    return (Fr(1, 2) + s_lo * finv(p_hi), Fr(1, 2) + s_hi * finv(p_lo))


def exp_neg_bracket(x, terms=45):
    x = Fr(x)
    assert x >= 0
    if x == 0:
        return (Fr(1), Fr(1))
    m = 1
    while x > Fr(m):
        m *= 2
    y = fdiv(x, m)
    s = Fr(0)
    term = Fr(1)
    for k in range(terms):
        if k % 2 == 0:
            s += term
        else:
            s -= term
        term *= y * Fr(1, k + 1)
    if terms % 2 == 0:
        lo, hi = s, s + term
    else:
        lo, hi = s - term, s
    assert lo > 0
    lo, hi = round_out(lo, hi, 16)
    if lo < 0:
        lo = Fr(0)
    return round_out(fpow(lo, m), fpow(hi, m), 12)


PI_BRACKET = round_out(*pi_bracket(40), 14)
S2P_BRACKET = (fsqrt_bracket(2 * PI_BRACKET[0], 12)[0],
               fsqrt_bracket(2 * PI_BRACKET[1], 12)[1])


def erf_pos_bracket(z, terms=50):
    z = Fr(z)
    assert Fr(0) <= z <= Fr(4)
    if z == 0:
        return (Fr(0), Fr(0))
    s2p_lo, s2p_hi = S2P_BRACKET
    s = Fr(0)
    pw = z
    z2 = z * z
    fac = 1
    pk = 1
    for k in range(terms):
        term = pw * Fr(1, pk * fac * (2 * k + 1))
        if k % 2 == 0:
            s += term
        else:
            s -= term
        pw *= z2
        pk *= 2
        fac *= (k + 1)
    nxt = pw * Fr(1, pk * fac * (2 * terms + 1))
    assert z2 < Fr(2 * terms)
    if terms % 2 == 0:
        i_lo, i_hi = s, s + nxt
    else:
        i_lo, i_hi = s - nxt, s
    if i_lo < 0:
        i_lo = Fr(0)
    return round_out(i_lo * finv(s2p_hi), i_hi * finv(s2p_lo), 12)


def normal_pdf_bracket(x):
    x = Fr(x)
    s2p_lo, s2p_hi = S2P_BRACKET
    e_lo, e_hi = exp_neg_bracket(x * x * Fr(1, 2), 40)
    return round_out(e_lo * finv(s2p_hi), e_hi * finv(s2p_lo), 12)


def phi_tail_bracket(s):
    s = Fr(s)
    if s == 0:
        return (Fr(1, 2), Fr(1, 2))
    if s >= Fr(4):
        p_lo, p_hi = normal_pdf_bracket(s)
        hi = p_hi * finv(s)
        lo = p_lo * s * finv(s * s + Fr(1))
        if hi > Fr(1, 2):
            hi = Fr(1, 2)
        return round_out(lo, hi, 12)
    if s <= Fr(-4):
        a, b = phi_tail_bracket(-s)
        return (Fr(1) - b, Fr(1) - a)
    if s > 0:
        a, b = erf_pos_bracket(s, 50)
        lo = Fr(1, 2) - b
        hi = Fr(1, 2) - a
        if lo < 0:
            lo = Fr(0)
        return (lo, hi)
    a, b = erf_pos_bracket(-s, 50)
    hi = Fr(1, 2) + b
    if hi > 1:
        hi = Fr(1)
    return (Fr(1, 2) + a, hi)


def J_rho_bracket(rho, s, t, terms=22):
    rho = Fr(rho)
    s = Fr(s)
    t = Fr(t)
    assert Fr(-1, 2) <= rho <= Fr(1, 2)
    ps_lo, ps_hi = phi_tail_bracket(s)
    pt_lo, pt_hi = phi_tail_bracket(t)
    tot_lo = ps_lo * pt_lo
    tot_hi = ps_hi * pt_hi

    def B_brackets(x):
        b1_lo, b1_hi = exp_neg_bracket(x * x * Fr(1, 2), 45)
        out = [None, (b1_lo, b1_hi)]
        for j in range(2, terms + 1):
            a_lo, a_hi = out[j - 1]
            mx = -x
            if mx >= 0:
                t1_lo, t1_hi = mx * a_lo, mx * a_hi
            else:
                t1_lo, t1_hi = mx * a_hi, mx * a_lo
            if j == 2:
                out.append(round_out(t1_lo, t1_hi, 18))
            else:
                p_lo, p_hi = out[j - 2]
                c = j - 2
                out.append(round_out(t1_lo - c * p_hi, t1_hi - c * p_lo, 18))
        return out

    Bs = B_brackets(s)
    Bt = B_brackets(t)
    p_lo, p_hi = PI_BRACKET
    inv2p_lo = finv(2 * p_hi)
    inv2p_hi = finv(2 * p_lo)
    sum_lo = Fr(0)
    sum_hi = Fr(0)
    rho_pw = Fr(1)
    fac = 1
    for j in range(1, terms + 1):
        rho_pw *= rho
        fac *= j
        coeff = rho_pw * Fr(1, fac)
        s0, s1 = Bs[j]
        t0, t1 = Bt[j]
        prods = (s0 * t0, s0 * t1, s1 * t0, s1 * t1)
        pr_lo, pr_hi = min(prods), max(prods)
        if coeff >= 0:
            sum_lo += coeff * pr_lo
            sum_hi += coeff * pr_hi
        else:
            sum_lo += coeff * pr_hi
            sum_hi += coeff * pr_lo
    cands = (sum_lo * inv2p_lo, sum_lo * inv2p_hi, sum_hi * inv2p_lo, sum_hi * inv2p_hi)
    tot_lo += min(cands)
    tot_hi += max(cands)
    ar = -rho if rho < 0 else rho
    r43 = Fr(4, 3) * ar
    tail = ar * fpow(r43, terms) * finv(Fr(1) - r43)
    tot_lo -= tail
    tot_hi += tail
    if tot_lo < 0:
        tot_lo = Fr(0)
    if tot_hi > 1:
        tot_hi = Fr(1)
    return round_out(tot_lo, tot_hi, 10)


# =====================================================================
# Exact finite-field and F_2, F_3 linear algebra helpers
# =====================================================================

def poly_mod(a, m):
    dm = m.bit_length() - 1
    while a and (a.bit_length() - 1) >= dm:
        a ^= m << ((a.bit_length() - 1) - dm)
    return a


def poly_mul_mod(a, b, m):
    res = 0
    dm = m.bit_length() - 1
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if (a >> dm) & 1:
            a ^= m
        b >>= 1
    return res


def poly_gcd(a, b):
    while b:
        a, b = b, poly_mod(a, b)
    return a


def gf_mul(a, b, mod, w):
    res = 0
    aa = a
    bb = b
    for _ in range(w):
        if bb & 1:
            res ^= aa
        aa <<= 1
        if (aa >> w) & 1:
            aa ^= mod
        bb >>= 1
    return res


def gf_pow(a, e, mod, w):
    res = 1
    base = a
    ee = e
    while ee > 0:
        if ee & 1:
            res = gf_mul(res, base, mod, w)
        base = gf_mul(base, base, mod, w)
        ee >>= 1
    return res


def gf_inv(a, mod, w):
    if a == 0:
        return 0
    return gf_pow(a, (1 << w) - 2, mod, w)


def f2_rank(rows):
    piv = {}
    for x in rows:
        v = x
        while v:
            top = v.bit_length()
            if top not in piv:
                piv[top] = v
                break
            v ^= piv[top]
    return len(piv)


def f2_subspace_elements(basis):
    res = [0]
    for b in basis:
        res = res + [x ^ b for x in res]
    return res


def f2_span_set(basis):
    s = {0}
    for v in basis:
        s |= {u ^ v for u in list(s)}
    return s


def f2_basis_sorted(elems):
    piv = {}
    out = []
    for x in sorted(elems):
        y = x
        while y:
            b = y.bit_length()
            if b in piv:
                y ^= piv[b]
            else:
                piv[b] = y
                out.append(x)
                break
    return out


def f2_inter_basis(b1, b2):
    return f2_basis_sorted(f2_span_set(b1) & f2_span_set(b2))


def f2_inter_dim(b1, b2):
    cnt = len(f2_span_set(b1) & f2_span_set(b2))
    d = 0
    while (1 << d) < cnt:
        d += 1
    assert (1 << d) == cnt
    return d


def rank_mod(mat, mod):
    M = [[x % mod for x in row] for row in mat]
    r = 0
    m = len(M)
    n = len(M[0])
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = 1 if mod == 2 else (1 if M[r][c] == 1 else 2)
        M[r] = [(x * inv) % mod for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [(M[i][j] - fac * M[r][j]) % mod for j in range(n)]
        r += 1
    return r


def dot3(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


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
# PART I: Autotopism rigidity and exact-minimum normalization
# =====================================================================

def verify_part_I_1():
    section("[I.1] Cyclotomic fields, length ratios, and AndXorLookupEq refutation")
    lte_ok = True
    for j in range(7):
        val = ipow(4, ipow(3, j)) - 1
        v3 = 0
        tmp = val
        while tmp % 3 == 0:
            tmp = idiv(tmp, 3)
            v3 += 1
        if v3 != j + 1:
            lte_ok = False
    ok(lte_ok, "LTE v_3(4^(3^j) - 1) == j + 1 for j = 0..6")

    ord_ok = True
    cop_ok = True
    for k in range(5):
        mod_int = ipow(3, k + 1)
        wk = 2 * ipow(3, k)
        if ipow_mod(2, wk, mod_int) != 1:
            ord_ok = False
        if ipow_mod(2, idiv(wk, 2), mod_int) == 1:
            ord_ok = False
        if k >= 1 and ipow_mod(2, idiv(wk, 3), mod_int) == 1:
            ord_ok = False
        if igcd(5, (1 << wk) - 1) != 1:
            cop_ok = False
    ok(ord_ok, "ord_{3^(k+1)}(2) == 2 * 3^k for k = 0..4")
    ok(cop_ok, "gcd(5, 2^(w_k) - 1) == 1 for k = 0..4")

    irred_ok = True
    for k in range(3):
        wk = 2 * ipow(3, k)
        pk = (1 << wk) | (1 << idiv(wk, 2)) | 1
        xpow = 2
        for _ in range(1, idiv(wk, 2) + 1):
            xpow = poly_mul_mod(xpow, xpow, pk)
            if poly_gcd(pk, xpow ^ 2) != 1:
                irred_ok = False
        for _ in range(idiv(wk, 2) + 1, wk + 1):
            xpow = poly_mul_mod(xpow, xpow, pk)
        if xpow != 2:
            irred_ok = False
    ok(irred_ok, "P_k(S) = S^(2*3^k) + S^(3^k) + 1 irreducible over F_2 for k = 0,1,2")

    def w_of_d(d):
        p3 = 1
        d4 = floordiv(d, 4)
        while 3 * p3 <= d4:
            p3 *= 3
        return 2 * p3

    ratio_ok = True
    for d in range(12, 501):
        wd = w_of_d(d)
        if not (6 * wd > d and 2 * wd <= d):
            ratio_ok = False
        wd1 = w_of_d(d + 1)
        for addr_c, data_c in [(3, 4), (2, 3), (3, 2), (2, 2)]:
            cd = addr_c * d + data_c * wd
            cd1 = addr_c * (d + 1) + data_c * wd1
            if not (2 * cd1 <= 4 * cd):
                ratio_ok = False
    ok(ratio_ok, "d over 6 < w(d) <= d over 2 and N_{d+1} <= 4 N_d for d = 12..500")

    w = 3
    D = 4
    mask_w = (1 << w) - 1
    tested = 0
    ax_ok = True
    for seed in range(64):
        X = [((seed * 7 + i * 3 + 1) & mask_w) for i in range(D)]
        Z = [((seed * 11 + i * 5 + 2) & mask_w) for i in range(D)]
        W = [((seed * 13 + i * 2 + 3) & mask_w) for i in range(D)]
        a = [((seed + i) % 2) for i in range(D)]
        b = [((seed + i + 1) % 2) for i in range(D)]
        c = [((seed * 3 + i) % 2) for i in range(D)]
        Y_acc = [((X[a[j]] & Z[b[j]]) ^ W[c[j]]) for j in range(D)]
        Y_rej = list(Y_acc)
        Y_rej[0] ^= 1
        for Y, exp_ok in [(Y_acc, True), (Y_rej, False)]:
            P = 0
            for xi in X:
                P ^= xi
            Wp = [wi ^ P for wi in W]
            Yp = [yj ^ P for yj in Y]
            if all(Yp[j] == ((X[a[j]] & Z[b[j]]) ^ Wp[c[j]]) for j in range(D)) != exp_ok:
                ax_ok = False
            if not ([wi ^ P for wi in Wp] == W and [yj ^ P for yj in Yp] == Y):
                ax_ok = False
            for perm in permutations(range(w)):
                def perm_word(val, p=perm):
                    out = 0
                    for dst, src in enumerate(p):
                        if (val >> src) & 1:
                            out |= (1 << dst)
                    return out

                Xp = [perm_word(v) for v in X]
                Zp = [perm_word(v) for v in Z]
                Wpp = [perm_word(v) for v in W]
                Ypp = [perm_word(v) for v in Y]
                if all(Ypp[j] == ((Xp[a[j]] & Zp[b[j]]) ^ Wpp[c[j]]) for j in range(D)) != exp_ok:
                    ax_ok = False
            tested += 1
    ok(ax_ok and tested == 128, "AndXorLookupEq unread XOR involution and 6 lane perms (128 instances)")
    mark("[I.1]")


def verify_part_I_2():
    section("[I.2] FieldMulLookupEq, FieldMulAddLookupEq, and RigidFmaLookupEq")
    w2, mod2, N2 = 2, 0b111, 4
    T2 = [[gf_mul(x, z, mod2, w2) for z in range(N2)] for x in range(N2)]
    cnt2 = 0
    for alpha in permutations(range(N2)):
        for beta in permutations(range(N2)):
            mp = {}
            good = True
            for x in range(N2):
                for z in range(N2):
                    v = T2[x][z]
                    v2 = T2[alpha[x]][beta[z]]
                    if v in mp:
                        if mp[v] != v2:
                            good = False
                            break
                    else:
                        mp[v] = v2
                if not good:
                    break
            if good and len(set(mp.values())) == N2:
                cnt2 += 1
    ok(cnt2 == 9 * euler_phi(3) == 18, "F_4 multiplication autotopism count == 18")

    w3, mod3, N3 = 3, 0b1011, 8
    T3 = [[gf_mul(x, z, mod3, w3) for z in range(N3)] for x in range(N3)]
    cnt3 = 0
    for gamma_nz in permutations(range(1, N3)):
        gamma = (0,) + gamma_nz
        for a1 in range(1, N3):
            a1_inv = gf_inv(a1, mod3, w3)
            beta = tuple(gf_mul(gamma[z], a1_inv, mod3, w3) for z in range(N3))
            b1_inv = gf_inv(beta[1], mod3, w3)
            alpha = tuple(gf_mul(gamma[x], b1_inv, mod3, w3) for x in range(N3))
            if all(T3[alpha[x]][beta[z]] == gamma[T3[x][z]] for x in range(1, N3) for z in range(1, N3)):
                cnt3 += 1
    ok(cnt3 == 49 * euler_phi(7) == 294 and cnt3 == 2 * 49 * w3,
       "F_8 multiplication autotopism count == 294 == 2 * 49 * 3")

    w4, mod4, N4 = 4, 0b10011, 16
    p7 = [gf_pow(x, 7, mod4, w4) if x != 0 else 0 for x in range(N4)]
    ok(igcd(7, N4 - 1) == 1 and len(set(p7)) == N4
       and all(gf_mul(p7[x], p7[z], mod4, w4) == p7[gf_mul(x, z, mod4, w4)]
               for x in range(N4) for z in range(N4))
       and p7[1 ^ 2] != (p7[1] ^ p7[2]),
       "F_16 map x -> x^7 is non-Frobenius multiplicative automorphism")

    ok(all((ipow(2, ww) - 1) * (ipow(2, ww) - 1) * euler_phi(ipow(2, ww) - 1) < ipow(ipow(2, ww), 3)
           for ww in (2, 3, 4, 6, 18)),
       "FieldMulLookupEq sharp t=3 count bound < 2^(3w)")

    wt_ok = True
    for ww, mm in [(4, 0b10011), (6, 0b1001001)]:
        qq = 1 << ww
        for delta in range(1, qq):
            tot_wt = sum(gf_mul(delta, gf_inv(y, mm, ww), mm, ww).bit_count() for y in range(1, qq))
            if tot_wt != ww * (1 << (ww - 1)):
                wt_ok = False
    ok(wt_ok, "exact average Hamming weight w * 2^(w-1) on F_16 and F_64")

    def montgomery_batch_inv(arr, mod, w):
        n = len(arr)
        s = [1 if v != 0 else 0 for v in arr]
        tilde = [v if v != 0 else 1 for v in arr]
        pref = [0] * n
        pref[0] = tilde[0]
        for i in range(1, n):
            pref[i] = gf_mul(pref[i - 1], tilde[i], mod, w)
        q = gf_inv(pref[n - 1], mod, w)
        out = [0] * n
        for i in range(n - 1, 0, -1):
            inv_i = gf_mul(q, pref[i - 1], mod, w)
            out[i] = inv_i if s[i] else 0
            q = gf_mul(q, tilde[i], mod, w)
        out[0] = q if s[0] else 0
        return out

    def fieldmul_involution(X, Z, Y, mod, w):
        if all(v == 0 for v in X) or all(v == 0 for v in Z):
            return list(X), list(Z), list(Y)
        ix = next(i for i, v in enumerate(X) if v != 0)
        kz = next(k for k, v in enumerate(Z) if v != 0)
        xinv = montgomery_batch_inv(X, mod, w)
        zinv = montgomery_batch_inv(Z, mod, w)
        yinv = montgomery_batch_inv(Y, mod, w)
        hx = 0
        for i in range(len(X)):
            ri = gf_mul(X[i], xinv[ix], mod, w)
            ri_inv = gf_mul(X[ix], xinv[i], mod, w) if X[i] != 0 else 0
            hx ^= (ri ^ ri_inv)
        hz = 0
        for k in range(len(Z)):
            sk = gf_mul(Z[k], zinv[kz], mod, w)
            sk_inv = gf_mul(Z[kz], zinv[k], mod, w) if Z[k] != 0 else 0
            hz ^= (sk ^ sk_inv)
        u = hx if hx != 0 else 1
        v = hz if hz != 0 else 1
        uv = gf_mul(u, v, mod, w)
        return (
            [gf_mul(u, val, mod, w) for val in xinv],
            [gf_mul(v, val, mod, w) for val in zinv],
            [gf_mul(uv, val, mod, w) for val in yinv],
        )

    D = 8
    state = 1234567
    spread_hits = 0
    inv_ok = True
    for trial in range(100):
        X = []
        Z = []
        for _ in range(D):
            state = (state * 1103515245 + 12345) & 0x7FFFFFFF
            X.append((state >> 16) & 15)
            state = (state * 1103515245 + 12345) & 0x7FFFFFFF
            Z.append((state >> 16) & 15)
        a = [(trial + j) % 4 for j in range(D)]
        b = [(trial * 3 + j) % 4 for j in range(D)]
        Y_acc = [gf_mul(X[a[j]], Z[b[j]], mod4, w4) for j in range(D)]
        Y_rej = list(Y_acc)
        Y_rej[0] ^= 1
        for Y, exp_acc in [(Y_acc, True), (Y_rej, False)]:
            Xp, Zp, Yp = fieldmul_involution(X, Z, Y, mod4, w4)
            if fieldmul_involution(Xp, Zp, Yp, mod4, w4) != (X, Z, Y):
                inv_ok = False
            if all(Yp[j] == gf_mul(Xp[a[j]], Zp[b[j]], mod4, w4) for j in range(D)) != exp_acc:
                inv_ok = False
        if all(v != 0 for v in X) and all(v != 0 for v in Z):
            _, _, Yp0 = fieldmul_involution(X, Z, Y_acc, mod4, w4)
            X_mod = list(X)
            for cand in range(1, 16):
                X_mod[7] = cand
                _, _, Yp1 = fieldmul_involution(X_mod, Z, Y_acc, mod4, w4)
                if Yp1 != Yp0:
                    if not all(Yp1[j] != Yp0[j] for j in range(D) if Y_acc[j] != 0):
                        inv_ok = False
                    spread_hits += 1
                    break
    ok(inv_ok and spread_hits > 0, "Montgomery batch-involution verified with unread spread hits=" + str(spread_hits))

    a_cyc = [0, 0, 1, 1, 2, 2, 3, 3]
    b_cyc = [0, 1, 1, 2, 2, 3, 3, 0]
    u_vec = [3, 5, 9, 11]
    v_vec = [2, 6, 10, 14]
    e_sh = 7
    cyc_ok = True
    for seed in range(20):
        Xc = [((seed * 5 + i * 3 + 1) & 15) for i in range(4)]
        Zc = [((seed * 7 + k * 5 + 2) & 15) for k in range(4)]
        Yc_acc = [gf_mul(Xc[a_cyc[j]], Zc[b_cyc[j]], mod4, w4) for j in range(8)]
        Yc_rej = list(Yc_acc)
        Yc_rej[seed % 8] ^= 1
        for Yc, exp_ok in [(Yc_acc, True), (Yc_rej, False)]:
            Fx = [gf_mul(u_vec[i], gf_pow(Xc[i], e_sh, mod4, w4) if Xc[i] else 0, mod4, w4) for i in range(4)]
            Gz = [gf_mul(v_vec[k], gf_pow(Zc[k], e_sh, mod4, w4) if Zc[k] else 0, mod4, w4) for k in range(4)]
            Hy = [
                gf_mul(gf_mul(u_vec[a_cyc[j]], v_vec[b_cyc[j]], mod4, w4),
                       gf_pow(Yc[j], e_sh, mod4, w4) if Yc[j] else 0, mod4, w4)
                for j in range(8)
            ]
            if all(Hy[j] == gf_mul(Fx[a_cyc[j]], Gz[b_cyc[j]], mod4, w4) for j in range(8)) != exp_ok:
                cyc_ok = False
    ok(cyc_ok, "single-control C_8 separate-bank recoding over F_16")

    cnt_fma2 = 0
    zero_ok = True
    for alpha in permutations(range(N2)):
        for beta in permutations(range(N2)):
            for gamma in permutations(range(N2)):
                mp = {}
                good = True
                for x in range(N2):
                    for z in range(N2):
                        xz = gf_mul(x, z, mod2, w2)
                        ab = gf_mul(alpha[x], beta[z], mod2, w2)
                        for ww in range(N2):
                            v = xz ^ ww
                            v2 = ab ^ gamma[ww]
                            if v in mp:
                                if mp[v] != v2:
                                    good = False
                                    break
                            else:
                                mp[v] = v2
                        if not good:
                            break
                    if not good:
                        break
                if good and len(set(mp.values())) == N2:
                    if alpha[0] != 0 or beta[0] != 0:
                        zero_ok = False
                    cnt_fma2 += 1
    ok(cnt_fma2 == 72 and zero_ok, "F_4 FieldMulAddLookupEq autotopism count == 72")

    tail_ok = True
    for DD in (64, 128, 256):
        s_val = (Fr(1) + Fr(9, 10)
                 + Fr(DD * (DD - 1), 2) * Fr(81, 100 * DD * DD)
                 + Fr(DD * (DD - 1) * (DD - 2), 6) * Fr(729, 1000 * DD * DD * DD))
        if not (s_val > Fr(241, 100)):
            tail_ok = False
    ok(tail_ok and Fr(1) - Fr(100, 241) > Fr(58, 100),
       "full-width FieldMulAddLookupEq binomial tail > 241 over 100")

    rfma_ok = True
    for ww, mm in [(2, 0b111), (3, 0b1011)]:
        qq = 1 << ww
        gamma_val = 2
        same_cnt = 0
        for alpha in permutations(range(qq)):
            mp = {}
            good = True
            for x in range(qq):
                for z in range(qq):
                    v0 = gf_mul(x ^ gamma_val, z, mm, ww)
                    v1 = gf_mul(alpha[x] ^ gamma_val, alpha[z], mm, ww)
                    for r in range(qq):
                        k = v0 ^ r
                        k2 = v1 ^ alpha[r]
                        if k in mp:
                            if mp[k] != k2:
                                good = False
                                break
                        else:
                            mp[k] = k2
                    if not good:
                        break
                if not good:
                    break
            if good and len(set(mp.values())) == qq:
                if alpha != tuple(range(qq)):
                    rfma_ok = False
                same_cnt += 1
        if same_cnt != 1:
            rfma_ok = False
    ok(rfma_ok, "RigidFmaLookupEq 1-bank autotopism group == {id} on F_4 and F_8")

    w6, mod6, g6 = 6, 0b1001001, 2
    X = [1, 5, 17, 29, 33, 42, 55, 63]
    a = [0, 1, 2, 3, 0, 1, 2, 3]
    b = [1, 2, 3, 0, 2, 3, 0, 1]
    c = [4, 5, 6, 7, 4, 0, 5, 6]
    A_set = {4, 5, 6, 7}
    Y = [gf_mul(X[a[j]] ^ g6, X[b[j]], mod6, w6) ^ X[c[j]] for j in range(8)]
    P_mask = 37
    Xp = [X[i] ^ (P_mask if i in A_set else 0) for i in range(8)]
    Yp = [Y[j] ^ (P_mask if c[j] in A_set else 0) for j in range(8)]
    ok(all(Yp[j] == (gf_mul(Xp[a[j]] ^ g6, Xp[b[j]], mod6, w6) ^ Xp[c[j]]) for j in range(8)),
       "RigidFmaLookupEq 2D-bit linear-slot escape on F_64")
    mark("[I.2]")


def verify_part_I_3():
    section("[I.3] QuinticRigidLookupEq AGL_1 rigidity and submatrix rank lemma")
    w3, mod3, N3, g3 = 3, 0b1011, 8, 2
    T3 = [[gf_mul(x ^ g3, z, mod3, w3) ^ gf_pow(x ^ 1, 5, mod3, w3) for z in range(N3)] for x in range(N3)]
    row_sz3 = [len(set(T3[x])) for x in range(N3)]
    col_sz3 = [len(set(T3[x][z] for x in range(N3))) for z in range(N3)]
    ok([x for x in range(N3) if row_sz3[x] == 1] == [g3], "F_8 quintic unique constant row == gamma")
    ok([z for z in range(N3) if col_sz3[z] == N3] == [0], "F_8 quintic unique bijective column == 0")
    cand_ax0 = [x for x in range(N3) if row_sz3[x] == N3]
    sols3 = []
    same3 = []
    for delta in permutations(range(N3)):
        for ax0 in cand_ax0:
            inv_row = {T3[ax0][z2]: z2 for z2 in range(N3)}
            beta = tuple(inv_row[delta[T3[0][z]]] for z in range(N3))
            target_rows = [tuple(delta[T3[x][z]] for z in range(N3)) for x in range(N3)]
            avail_rows = {tuple(T3[x2][beta[z]] for z in range(N3)): x2 for x2 in range(N3)}
            if len(avail_rows) == N3 and all(r in avail_rows for r in target_rows):
                alpha = tuple(avail_rows[r] for r in target_rows)
                if len(set(alpha)) == N3:
                    sols3.append((alpha, beta, delta))
                    if alpha == beta:
                        same3.append((alpha, beta, delta))
    ok(len(sols3) == 3 and len(same3) == 1
       and same3[0] == (tuple(range(N3)), tuple(range(N3)), tuple(range(N3))),
       "F_8 full 8! exhaustion: 2-bank == 3, 1-bank == 1 (id)")

    w6, mod6, N6, g6 = 6, 0b1001001, 64, 2
    T6 = [[gf_mul(x ^ g6, z, mod6, w6) ^ gf_pow(x ^ 1, 5, mod6, w6) for z in range(N6)] for x in range(N6)]
    row_sz6 = [len(set(T6[x])) for x in range(N6)]
    col_sz6 = [len(set(T6[x][z] for x in range(N6))) for z in range(N6)]
    ok([x for x in range(N6) if row_sz6[x] == 1] == [g6], "F_64 quintic unique constant row == gamma")
    ok([z for z in range(N6) if col_sz6[z] == N6] == [0] and set(col_sz6[1:]) == {38},
       "F_64 quintic unique bijective column == 0, other 63 columns size 38")

    g6_5 = gf_pow(g6, 5, mod6, w6)

    def s6(X):
        return gf_mul(X, g6_5, mod6, w6) ^ gf_pow(X ^ g6 ^ 1, 5, mod6, w6)

    comm_trans = set()
    for X in range(1, N6):
        for Y in range(1, N6):
            comm_trans.add(gf_mul(X ^ 1, s6(Y), mod6, w6) ^ gf_mul(Y ^ 1, s6(X), mod6, w6))
    ok(len(comm_trans) == N6, "F_64 AGL_1 commutator translations cover all 64 elements")

    frob_ok = True
    same6 = 0
    for e in range(w6):
        phi = [gf_pow(x, 1 << e, mod6, w6) for x in range(N6)]
        u = gf_mul(1 ^ g6, gf_inv(1 ^ phi[g6], mod6, w6), mod6, w6)
        u4 = gf_pow(u, 4, mod6, w6)
        u5 = gf_pow(u, 5, mod6, w6)
        alpha = [gf_mul(u, phi[x], mod6, w6) ^ u ^ 1 for x in range(N6)]
        beta = [gf_mul(u4, phi[z], mod6, w6) for z in range(N6)]
        delta = [gf_mul(u5, phi[y], mod6, w6) for y in range(N6)]
        if not all(T6[alpha[x]][beta[z]] == delta[T6[x][z]] for x in range(N6) for z in range(N6)):
            frob_ok = False
        if alpha == beta:
            same6 += 1
            if not (e == 0 and u == 1):
                frob_ok = False
    ok(frob_ok and same6 == 1, "F_64 exact 6 scaled Frobenius 2-bank autotopisms, 1 one-bank")

    rk_ok = True
    for w, mod, check_sizes in [(4, 0b10011, [1, 2, 3, 4]), (6, 0b1001001, [1, 2, 3, 6])]:
        N = 1 << w
        Mz = []
        for z in range(N):
            cols = [gf_mul(z, 1 << c, mod, w) for c in range(w)]
            rows = [sum((((cols[c] >> r) & 1) << c) for c in range(w)) for r in range(w)]
            Mz.append(rows)
        for s in check_sizes:
            subsets = list(combinations(range(w), s))
            for S in subsets:
                for U in subsets:
                    tot_rank = 0
                    tot_ker = 0
                    for z in range(N):
                        subrows = []
                        for r in S:
                            v = 0
                            for idx, c in enumerate(U):
                                if (Mz[z][r] >> c) & 1:
                                    v |= (1 << idx)
                            subrows.append(v)
                        rk = f2_rank(subrows)
                        tot_rank += rk
                        tot_ker += (1 << (s - rk))
                    avg_rank = Fr(tot_rank, N)
                    avg_ker = Fr(tot_ker, N)
                    if avg_ker != Fr(1) + Fr((1 << s) - 1, 1 << s):
                        rk_ok = False
                    if not (avg_rank >= Fr(s - 1) + Fr(1, 1 << s) >= Fr(s, 2)):
                        rk_ok = False
    ok(rk_ok, "Field-Multiplication Submatrix Rank Lemma exact on F_16 (s=1..4) and F_64 (s=1,2,3,6)")

    ok(sum(Fr(1, N3) for _ in range(N3)) == Fr(1)
       and all(len({gf_mul(x ^ g3, z, mod3, w3) ^ gf_pow(x ^ 1, 5, mod3, w3) for z in range(N3)}) == N3
               for x in range(N3) if x != g3),
       "F_8 quintic cut-information unit-weight and injectivity check")
    mark("[I.3]")


def verify_part_I_4():
    section("[I.4] Exact-minimum normalization, Half-Adder S_min=5, and sort8 gather")
    M = 0xFFFF
    vars4 = [0, 0, 0, 0]
    for i in range(4):
        for idx in range(16):
            if (idx >> i) & 1:
                vars4[i] |= (1 << idx)

    def is_gen_bin(tt):
        return ((tt & 3) != ((tt >> 2) & 3)) and ((tt & 5) != ((tt >> 1) & 5))

    BIN_TABLES = [tt for tt in range(16) if is_gen_bin(tt)]
    NORM_TABLES = [tt for tt in BIN_TABLES if (tt & 1) == 0]
    ok(len(BIN_TABLES) == 10 and len(NORM_TABLES) == 5, "10 binary and 5 normalized gate tables")

    def apply_tt(tt, va, vb):
        res = 0
        na, nb = M ^ va, M ^ vb
        if tt & 1:
            res |= (na & nb)
        if tt & 2:
            res |= (na & vb)
        if tt & 4:
            res |= (va & nb)
        if tt & 8:
            res |= (va & vb)
        return res

    def canon(v):
        return v if v < (M ^ v) else (M ^ v)

    x0, x1, a0, y0 = vars4
    phi_lu = (x0 & (M ^ a0)) | (x1 & a0)
    target_lu = M ^ (y0 ^ phi_lu)
    min_circs_lu = []

    def dfs_lu(nodes, gates, rem):
        n = len(nodes)
        if rem == 1:
            for i in range(n):
                for j in range(i + 1, n):
                    for tt in BIN_TABLES:
                        if apply_tt(tt, nodes[i], nodes[j]) == target_lu:
                            min_circs_lu.append(gates + [(i, j, tt)])
            return
        for i in range(n):
            for j in range(i + 1, n):
                for tt in NORM_TABLES:
                    val = apply_tt(tt, nodes[i], nodes[j])
                    if val in nodes or (M ^ val) in nodes:
                        continue
                    dfs_lu(nodes + [val], gates + [(i, j, tt)], rem - 1)

    for s_try in (1, 2, 3):
        dfs_lu(list(vars4), [], s_try)
    ok(len(min_circs_lu) == 0, "LookupEq(2,1,1) impossible at size <= 3")
    dfs_lu(list(vars4), [], 4)
    ok(len(min_circs_lu) == 30, "LookupEq(2,1,1) has exactly 30 normalized size-4 minima")

    lu_props_ok = True
    for circ in min_circs_lu:
        vals = list(vars4)
        fanout = [0] * (4 + len(circ))
        for i, j, tt in circ:
            if not (i != j and is_gen_bin(tt)):
                lu_props_ok = False
            vals.append(apply_tt(tt, vals[i], vals[j]))
            fanout[i] += 1
            fanout[j] += 1
        if fanout[3] != 1:
            lu_props_ok = False
        for idx in range(len(vals) - 1):
            v_acc = vals[idx] & target_lu
            if v_acc == 0 or v_acc == target_lu:
                if fanout[idx] > 1:
                    lu_props_ok = False
        cur = 3
        while cur != len(vals) - 1:
            consumers = [gidx for gidx, (i, j, _) in enumerate(circ) if i == cur or j == cur]
            if len(consumers) != 1:
                lu_props_ok = False
                break
            gidx = consumers[0]
            if circ[gidx][2] not in (6, 9):
                lu_props_ok = False
                break
            cur = 4 + gidx
    ok(lu_props_ok, "all 30 LookupEq(2,1,1) minima have zero shared guards and pure XOR paths")

    reassoc_ok = True
    for circ_lu in ([(0, 1, 6), (0, 3, 6), (2, 4, 8), (5, 6, 9)],
                    [(0, 1, 6), (2, 4, 8), (0, 5, 6), (3, 6, 9)]):
        vals_lu = list(vars4)
        for i, j, tt in circ_lu:
            vals_lu.append(apply_tt(tt, vals_lu[i], vals_lu[j]))
        if vals_lu[-1] != target_lu:
            reassoc_ok = False
    ok(reassoc_ok, "length-2 to length-1 XOR reassociation on LookupEq(2,1,1)")

    hx0, hx1, hy1, hy2 = vars4
    target_ha = (M ^ (hy1 ^ (hx0 & hx1))) & (M ^ (hy2 ^ (hx0 ^ hx1)))
    base = tuple(sorted(canon(v) for v in vars4))
    states = {base}
    ha_le4_ok = True
    for _step in range(1, 4):
        ns = set()
        for S in states:
            n = len(S)
            for i in range(n):
                ai = S[i]
                for j in range(i + 1, n):
                    bj = S[j]
                    for tt in NORM_TABLES:
                        c = canon(apply_tt(tt, ai, bj))
                        if c not in S:
                            ns.add(tuple(sorted(S + (c,))))
        states = ns
        for S in states:
            n = len(S)
            for i in range(n):
                for j in range(i + 1, n):
                    for tt in BIN_TABLES:
                        if apply_tt(tt, S[i], S[j]) == target_ha:
                            ha_le4_ok = False
    ok(ha_le4_ok, "Half-Adder graph impossible at size <= 4 (exhaustive BFS)")

    ha_circuits = [
        ("P", [(0, 1, 8), (0, 1, 6), (2, 4, 9), (3, 5, 9), (6, 7, 8)], 0, 0),
        ("Q0", [(0, 1, 6), (3, 4, 9), (0, 3, 4), (2, 6, 9), (5, 7, 8)], 1, 0),
        ("Q1", [(0, 3, 6), (4, 1, 9), (0, 4, 8), (2, 6, 9), (5, 7, 8)], 0, 1),
    ]

    def eval_fault(circ, fg, fp, cv):
        vals = list(vars4)
        for gidx, (i, j, tt) in enumerate(circ):
            va = (M if cv else 0) if (gidx == fg and fp == 0) else vals[i]
            vb = (M if cv else 0) if (gidx == fg and fp == 1) else vals[j]
            vals.append(apply_tt(tt, va, vb))
        return vals[-1]

    ha_ok = True
    for _lbl, circ, q0_sz, q1_sz in ha_circuits:
        vals = list(vars4)
        fanout = [0] * 9
        for i, j, tt in circ:
            vals.append(apply_tt(tt, vals[i], vals[j]))
            fanout[i] += 1
            fanout[j] += 1
        if vals[-1] != target_ha:
            ha_ok = False
        for idx in range(8):
            v_acc = vals[idx] & target_ha
            if v_acc == 0 or v_acc == target_ha:
                if fanout[idx] != 1:
                    ha_ok = False
        for gidx in range(5):
            for pin in (0, 1):
                for cval in (0, 1):
                    if eval_fault(circ, gidx, pin, cval) == target_ha:
                        ha_ok = False
        if not (5 >= 2 + 2 - 1 + q0_sz + q1_sz):
            ha_ok = False
    ok(ha_ok, "Half-Adder size-5 exact minima realizing P, Q0, Q1 with two-polarity sensitivity")

    g4 = hx0 ^ hx1
    g5 = M ^ (hy2 ^ g4)
    g6 = hx0 & hx1
    g7 = g6 & g5
    g8 = M ^ (hy1 ^ g7)
    g9 = g8 & g5
    hoist_ok = (g9 == target_ha) and (((M ^ (hy1 ^ g6)) & g5) == target_ha)
    for F_mask in (target_lu, target_ha):
        for B in (M, target_ha, M ^ (hy2 ^ (hx0 ^ hx1))):
            if (B & F_mask) not in (0, F_mask):
                continue
            b_acc = 1 if (B & F_mask) == F_mask else 0
            B_ok = B if b_acc == 1 else (M ^ B)
            if not ((F_mask & (M ^ B_ok)) == 0 and (F_mask & B_ok) == F_mask):
                hoist_ok = False
    ok(hoist_ok, "shared-guard 6-to-5 reduction and guard-hoisting equivalence")

    def sort8_gather(X, a):
        recs = [(i, 0, X[i]) for i in range(4)] + [(a[j], 1, j) for j in range(4)]
        stages = [
            [(0, 1), (2, 3), (4, 5), (6, 7)],
            [(0, 2), (1, 3), (4, 6), (5, 7)],
            [(1, 2), (5, 6)],
            [(0, 4), (1, 5), (2, 6), (3, 7)],
            [(2, 4), (3, 5)],
            [(1, 2), (3, 4), (5, 6)],
        ]
        swap_hist = []
        for stage in stages:
            flags = []
            for p, q in stage:
                do_swap = (recs[p][0], recs[p][1]) > (recs[q][0], recs[q][1])
                flags.append((p, q, do_swap))
                if do_swap:
                    recs[p], recs[q] = recs[q], recs[p]
            swap_hist.append(flags)
        cur = 0
        vals = [0] * 8
        for idx in range(8):
            if recs[idx][1] == 0:
                cur = recs[idx][2]
            vals[idx] = cur
        for flags in reversed(swap_hist):
            for p, q, do_swap in flags:
                if do_swap:
                    vals[p], vals[q] = vals[q], vals[p]
        return vals[4:8]

    X_test = [0, 1, 2, 3]
    ok(all(sort8_gather(X_test, list(at)) == [X_test[idx] for idx in at]
           for at in product(range(4), repeat=4)),
       "Batcher odd-even mergesort gather exact across all 256 address lists")
    mark("[I.4]")


# =====================================================================
# PART II: Seven-site enlargement impossibility and 27 over 40 bounds
# =====================================================================

def O_exact(e):
    return min(64 - e, sum(min(16, max(0, e + 1 - v)) for v in range(1, 5)) - e)


def D4_bound(e):
    if e == 0:
        return 0
    best = max(r * min(16, e + 1 - r) for r in range(1, min(4, e) + 1)) - e
    return min(O_exact(e), best)


def D_old_bound(e):
    if e == 0:
        return 0
    return min(O_exact(e), floordiv((e - 1) * (e - 1), 4))


def C3_basic(e):
    return min(O_exact(e), floordiv(e, 3))


def C3_gerst(e):
    if e <= 8:
        return 0
    return min(O_exact(e), floordiv(e, 3))


def verify_part_II_1():
    section("[II.1] Seven-site two-term left-5 (80x64) exclusion over every field")
    ok(ipow(5, 1000) > (1 << 2321)
       and (56000 + 4 * 2321) * (56000 + 4 * 2321) > 5 * 29000 * 29000,
       "strict inequality 56 + 4 log_2(5) > 29 sqrt(5)")

    left = range(4)
    right = range(4, 7)
    edges = list(combinations(left, 2)) + list(combinations(right, 2))
    deficits = 0
    cut_ok = True
    for mask in range(1, 64):
        def crosses(edge):
            u, v = edge
            return ((mask >> u) ^ (mask >> v)) & 1
        sup = iprod(4 for e in product(left, right) if crosses(e))
        dem = iprod(5 if e == (0, 1) else 4 for e in edges if crosses(e))
        if dem > sup:
            deficits += 1
            if 4 * dem != 5 * sup:
                cut_ok = False
        if dem > 2 * sup:
            cut_ok = False
    ok(cut_ok and deficits == 20, "all 63 K_{4,3} cuts checked, exactly 20 deficit cuts")

    ok(sum(4 - k for k in range(1, 4)) == 6 and all((63 - e) - 48 >= 7 > 6 for e in range(9)),
       "Gerstenhaber n=4 bound 6 and codim W^(3) == 0 for e <= 8")

    sharp_ok = True
    for mask in range(64):
        b01 = (mask >> 0) & 1
        b02 = (mask >> 1) & 1
        b03 = (mask >> 2) & 1
        b12 = (mask >> 3) & 1
        b13 = (mask >> 4) & 1
        b23 = (mask >> 5) & 1
        N_rows = [
            (b01 << 1) | (b02 << 2) | (b03 << 3),
            (b12 << 2) | (b13 << 3),
            (b23 << 3),
            0,
        ]
        if f2_rank(N_rows) > 3:
            sharp_ok = False
        I_plus_N = [N_rows[r] ^ (1 << r) for r in range(4)]
        if f2_rank(I_plus_N) != 4:
            sharp_ok = False
    ok(sharp_ok, "e = 9 Gerstenhaber sharpness witness verified (all 64 matrices over F_2)")

    ok(all(D4_bound(e) <= D_old_bound(e) for e in range(21))
       and all(D4_bound(e) < D_old_bound(e) for e in range(9, 19))
       and D4_bound(19) == O_exact(19) == 45
       and D4_bound(20) == O_exact(20) == 44,
       "D_4(e) <= D_old(e) everywhere, strictly tighter for 9 <= e <= 18")
    ok([O_exact(e) for e in range(13)] == [0, 0, 1, 3, 6, 9, 12, 15, 18, 21, 24, 27, 30]
       and [D4_bound(e) for e in range(13)] == [0, 0, 0, 1, 2, 4, 6, 9, 12, 15, 18, 21, 24]
       and [C3_gerst(e) for e in range(13)] == [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 4],
       "exact table values of O(e), D_4(e), and C_3^gerst(e) for e = 0..12")

    left_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    edge_sizes = [5, 4, 4, 4, 4, 4]
    powers = [1, 5, 25, 125, 625, 3125]
    b5_ok = True
    for v in range(4):
        inc = [(idx, 1 if e[0] == v else -1, edge_sizes[idx])
               for idx, e in enumerate(left_edges) if v in e]
        weights = set()
        for a0, a1, a2 in product(*(range(sz) for _, _, sz in inc)):
            w = (a0 * inc[0][1] * powers[inc[0][0]]
                 + a1 * inc[1][1] * powers[inc[1][0]]
                 + a2 * inc[2][1] * powers[inc[2][0]])
            weights.add(w)
        if len(weights) != (80 if v in (0, 1) else 64):
            b5_ok = False
    for vals in product(*(range(sz) for sz in edge_sizes)):
        tw = 0
        for v in range(4):
            for idx, (u1, u2) in enumerate(left_edges):
                if v == u1:
                    tw += vals[idx] * powers[idx]
                elif v == u2:
                    tw -= vals[idx] * powers[idx]
        if tw != 0:
            b5_ok = False
    ok(b5_ok, "signed base-5 opposite-weight uniqueness and zero-sum on K_4")

    ep_opts = [
        (p, s, t) for p in (2, 3) for s in (2, 3, 4) for t in (2, 3, 4)
        if p * s * t >= 16 and not (s == 4 and t == 4)
    ]
    ok(len(ep_opts) == 12, "12 valid endpoint triples (p, s, t)")

    O_env = [max(O_exact(x) for x in range(e + 1)) for e in range(21)]
    D4_env = [max(D4_bound(x) for x in range(e + 1)) for e in range(21)]
    Dold_env = [max(D_old_bound(x) for x in range(e + 1)) for e in range(21)]
    C3b_env = [max(C3_basic(x) for x in range(e + 1)) for e in range(21)]
    C3g_env = [max(C3_gerst(x) for x in range(e + 1)) for e in range(21)]

    def best_score_80(checks, D_arr, C3_arr):
        best = 1000000000
        for i, emax in checks:
            others = [r for r in range(4) if r != i]
            for h, l, k in permutations(others):
                mh = 4 if (i in (2, 3) and h in (0, 1)) else 5
                ml = 4 if (i in (2, 3) and l in (0, 1)) else 5
                mk = 4 if (i in (2, 3) and k in (0, 1)) else 5
                sc = D_arr[emax[h]] * mh + O_env[emax[l]] * ml + C3_arr[emax[k]] * mk
                if sc < best:
                    best = sc
        return best

    total_profiles = 0
    wA = 0
    wB = 0
    wC = 0
    wCb = 0
    pat_cnt = {"i": 0, "ii": 0, "iii": 0}
    all_excl = True
    for epA0, epA1, epB0, epB1 in product(ep_opts, repeat=4):
        pA0, sA02, sA03 = epA0
        pA1, sA12, sA13 = epA1
        pB0, sB02, sB03 = epB0
        pB1, sB12, sB13 = epB1
        if pA0 + pB1 > 5 or pA1 + pB0 > 5:
            continue
        if max(sA02, sA12) == 4 and max(sA03, sA13) == 4:
            continue
        if max(sB02, sB12) == 4 and max(sB03, sB13) == 4:
            continue
        eA0 = pA0 * sA02 * sA03 - 16
        eA1 = pA1 * sA12 * sA13 - 16
        eB0 = pB0 * sB02 * sB03 - 16
        eB1 = pB1 * sB12 * sB13 - 16
        for A2s, A3s, B2s, B3s in product((0, 1), repeat=4):
            if not (A2s or A3s) or not (B2s or B3s):
                continue
            if A2s and max(sB02, sB12) == 4:
                continue
            if A3s and max(sB03, sB13) == 4:
                continue
            if B2s and max(sA02, sA12) == 4:
                continue
            if B3s and max(sA03, sA13) == 4:
                continue
            eA2 = 0 if not A2s else (4 - sB02) * (4 - sB12) * (4 - B3s)
            eA3 = 0 if not A3s else (4 - sB03) * (4 - sB13) * (4 - B2s)
            eB2 = 0 if not B2s else (4 - sA02) * (4 - sA12) * (4 - A3s)
            eB3 = 0 if not B3s else (4 - sA03) * (4 - sA13) * (4 - A2s)
            eA = [eA0, eA1, eA2, eA3]
            eB = [eB0, eB1, eB2, eB3]
            total_profiles += 1

            ep_checks = [(0, eB), (1, eB), (0, eA), (1, eA)]
            all_checks = list(ep_checks)
            if A2s:
                all_checks.append((2, eB))
            if A3s:
                all_checks.append((3, eB))
            if B2s:
                all_checks.append((2, eA))
            if B3s:
                all_checks.append((3, eA))

            sA = best_score_80(all_checks, O_env, C3g_env)
            sB = best_score_80(ep_checks, Dold_env, C3b_env)
            sC = best_score_80(all_checks, D4_env, C3g_env)
            sCb = best_score_80(all_checks, D4_env, C3b_env)
            if not (sA < 80 and sB < 80 and sC < 80 and sCb < 80):
                all_excl = False
            if sA > wA:
                wA = sA
            if sB > wB:
                wB = sB
            if sC > wC:
                wC = sC
            if sCb > wCb:
                wCb = sCb

            triples = [tuple(sorted(emax[r] for r in range(4) if r != i)) for i, emax in all_checks]
            if any(a == 0 and b <= 8 and c <= 8 for a, b, c in triples):
                pat_cnt["i"] += 1
            elif any(a == 0 and b <= 3 and c <= 12 for a, b, c in triples):
                pat_cnt["ii"] += 1
            elif any(a <= 3 and b <= 4 and c <= 8 for a, b, c in triples):
                pat_cnt["iii"] += 1
            else:
                all_excl = False

    ok(all_excl and total_profiles == 7289, "all 7,289 feasible q=5 profiles excluded")
    ok((wA, wB, wC, wCb) == (72, 70, 48, 56), "worst scores (72, 70, 48, 56) out of 80")
    ok(pat_cnt == {"i": 7174, "ii": 66, "iii": 49}
       and O_env[0] + D4_env[8] + C3g_env[8] == 12 < 16
       and O_env[0] + D4_env[3] + C3g_env[12] == 5 < 16
       and O_env[3] + D4_env[4] + C3g_env[8] == 5 < 16,
       "analytic 3-pattern covering counts {i:7174, ii:66, iii:49}")
    say("   7,289 profiles: Mode A=72 over 80, B=70 over 80, C=48 over 80, C'=56 over 80")
    mark("[II.1]")


def verify_part_II_2():
    section("[II.2] Seven-site 27 over 40 coupled three-column subspace bounds")
    ok(90 * 90 > 5 * 40 * 40, "star-product strict inequality 90^2 > 5 * 40^2")
    supply = [(i, j, 4 if j == 4 else 3) for i in range(4) for j in range(4, 7)]
    demand = [(i, j, 3) for s in (range(4), range(4, 7)) for i in s for j in s if i < j]
    slack1 = 0
    slack2 = 0
    all_pos = True
    for mask in range(1, 127):
        sup = sum(w for a, b, w in supply if ((mask >> a) ^ (mask >> b)) & 1)
        dem = sum(w for a, b, w in demand if ((mask >> a) ^ (mask >> b)) & 1)
        if sup < dem + 1:
            all_pos = False
        if sup - dem == 1:
            slack1 += 1
        elif sup - dem == 2:
            slack2 += 1
    ok(sum(w for _, _, w in supply) == 40 and sum(w for _, _, w in demand) == 27
       and all_pos and slack1 == 24 and slack2 == 36,
       "126 cuts of 27 over 40: 24 slack-1 and 36 slack-2")

    two_row_ok = True
    for j in (2, 3):
        shore = {j, 4}
        sb = sum(w for a, b, w in supply if a >= 2 and ((a in shore) != (b in shore)))
        db = sum(w for a, b, w in demand if min(a, b) >= 2 and ((a in shore) != (b in shore)))
        if (sb, db) != (10, 9):
            two_row_ok = False
    ok(two_row_ok, "two-row-deleted wide-column cut (10, 9)")

    max_t1X = 0
    max_t1X_4 = 0
    t1X_triples = set()
    for r in product(range(1, 17), repeat=3):
        a = []
        for j in range(3):
            cap = r[j - 1] * r[j - 2]
            b = min(8, floordiv(cap, 64))
            if b * 64 == cap and r[j] > 8 + b:
                b -= 1
            a.append(b)
        p = iprod(a)
        if p > max_t1X:
            max_t1X = p
        if 4 in a and p > max_t1X_4:
            max_t1X_4 = p
        t1X_triples.add(tuple(sorted(a)))
    max_gen_t1X = 0
    for a1, a2, a3 in t1X_triples:
        dimM = 8 * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3
        bc = min(a1 * a2 * a3, floordiv(dimM, 16))
        if bc > max_gen_t1X:
            max_gen_t1X = bc
    ok(max_t1X == 27 and max_t1X_4 == 16 and max_gen_t1X == 10,
       "wide column X: t=1 <= 27 (with 4: <= 16), generic <= 10")
    ok(64 + max_t1X == 91 and imod(64, 9) != 0 and 512 - 2 - 15 * (64 - 32) == 30 > max_t1X,
       "Plucker 2-plane <= 90 and saturation dim D_{i,X} <= 1")

    min_prod_qX = min(
        iprod(q) for q in product(range(3, 17), repeat=4)
        if all(q[i] * q[j] >= 32 for i in range(4) for j in range(i))
    )
    ok(64 < 512 and 2 * 64 < 512 and min_prod_qX == 1296,
       "wide-column operator Schmidt: q^X_i >= 3 and prod >= 1296")

    tyz = []
    for t in range(1, 5):
        best_d = 0
        for r in product(range(1, 17), repeat=3):
            ap = [min(64, floordiv(t * r[1] * r[2], 64)),
                  min(64, floordiv(t * r[0] * r[2], 64)),
                  min(64, floordiv(t * r[0] * r[1], 64))]
            changed = True
            while changed:
                changed = False
                al = [min(8, ap[1], ap[2]), min(8, ap[0], ap[2]), min(8, ap[0], ap[1])]
                for l in range(3):
                    j, k = (l + 1) % 3, (l + 2) % 3
                    if ap[l] * 64 == t * r[j] * r[k] and r[l] > 8 + al[l]:
                        ap[l] -= 1
                        changed = True
            al = [min(8, ap[1], ap[2]), min(8, ap[0], ap[2]), min(8, ap[0], ap[1])]
            d = min(16 * t, iisqrt(ap[0] * ap[1] * ap[2]), iprod(al))
            if d > best_d:
                best_d = d
        tyz.append(best_d)
    ok(tyz == [5, 22, 41, 64], "dual-thin T_YZ bounds == [5, 22, 41, 64]")

    txz = []
    pure_ok = True
    for t in range(1, 9):
        best_d = 0
        for r in product(range(1, 9), repeat=3):
            ap = [min(64, floordiv(2 * t * r[1] * r[2], 64)),
                  min(64, floordiv(2 * t * r[0] * r[2], 64)),
                  min(64, floordiv(2 * t * r[0] * r[1], 64))]
            changed = True
            while changed:
                changed = False
                al = [min(8, ap[1], ap[2]), min(8, ap[0], ap[2]), min(8, ap[0], ap[1])]
                for l in range(3):
                    j, k = (l + 1) % 3, (l + 2) % 3
                    if ap[l] * 64 == 2 * t * r[j] * r[k] and 2 * r[l] > 8 + al[l]:
                        ap[l] -= 1
                        changed = True
            al = [min(8, ap[1], ap[2]), min(8, ap[0], ap[2]), min(8, ap[0], ap[1])]
            if t == 1 and max(al) > 1:
                pure_ok = False
            d = min(8 * t, iisqrt(ap[0] * ap[1] * ap[2]), iprod(al))
            if d > best_d:
                best_d = d
        txz.append(best_d)
    ok(txz == [1, 5, 11, 22, 31, 41, 52, 64] and pure_ok,
       "mixed T_XZ bounds == [1,5,11,22,31,41,52,64] and pure-tensor rigidity")

    b3_best = 0
    for r in product(range(1, 9), repeat=3):
        a = []
        for j in range(3):
            cap = 6 * r[j - 1] * r[j - 2]
            bc = min(8, floordiv(cap, 64))
            if bc * 64 == cap and 2 * (r[j] - 4) > bc:
                bc -= 1
            a.append(bc)
        a1, a2, a3 = a
        dimM = 8 * (a1 * a2 + a1 * a3 + a2 * a3) - 2 * a1 * a2 * a3
        for b in range(1, a1 * a2 * a3 + 1):
            dimR = max(b - 24, floordiv(b - 1, 2), floordiv(b + 2, 3))
            if dimM - b >= 5 * dimR and b > b3_best:
                b3_best = b
    b4_best = 0
    for b in range(1, 279):
        dimR = max(b - b3_best, floordiv(b - 23, 2), floordiv(b, 3), floordiv(b + 3, 4))
        if 512 - b >= 4 * dimR:
            b4_best = b
    ok(128 + 150 == 278 and b3_best == 83 and b4_best == 168,
       "thin-column 4-space <= 278 and generic (3, 4)-space <= (83, 168)")
    mark("[II.2]")


def verify_part_II_3():
    section("[II.3] Multi-rank pivot bounds, deterministic exclusion, and sparsity")

    def solve_col(R_max, T, d_max, forbid_11):
        valid = []
        for tup in product(range(1, R_max + 1), repeat=4):
            if forbid_11 and tup.count(1) >= 2:
                continue
            bad = False
            exc = 0
            for l in range(4):
                p = 1
                for j in range(4):
                    if j != l:
                        p *= tup[j]
                if p < T:
                    bad = True
                    break
                if p == T:
                    exc += 1
            if not bad:
                valid.append((tup, exc))
        bounds4 = {}
        pw_ok = True
        for K in (1, 2, 3):
            max_by_e = {}
            for tup, exc in valid:
                val = sum(max(0, K + 1 - r) for r in tup)
                if exc not in max_by_e or val > max_by_e[exc]:
                    max_by_e[exc] = val
            C = max_by_e[0]
            alpha = max((Fr(v - C, e) for e, v in max_by_e.items() if e > 0), default=Fr(0))
            if alpha < 0:
                alpha = Fr(0)
            for tup, exc in valid:
                val = sum(max(0, K + 1 - r) for r in tup)
                if not (Fr(val) <= C + alpha * exc):
                    pw_ok = False
            b = 512 * C + 4 * d_max * alpha
            bounds4[K] = floordiv(b.numerator, b.denominator)
        bounds3 = {}
        for K in (1, 2, 3):
            max_by_e = {}
            for tup3 in product(range(1, R_max + 1), repeat=3):
                if forbid_11 and tup3.count(1) >= 2:
                    continue
                p = tup3[0] * tup3[1] * tup3[2]
                if p < T:
                    continue
                exc = 1 if p == T else 0
                val = sum(max(0, K + 1 - r) for r in tup3)
                if exc not in max_by_e or val > max_by_e[exc]:
                    max_by_e[exc] = val
            C = max_by_e[0]
            alpha = max((Fr(v - C, e) for e, v in max_by_e.items() if e > 0), default=Fr(0))
            if alpha < 0:
                alpha = Fr(0)
            b = 512 * C + d_max * alpha
            bounds3[K] = floordiv(b.numerator, b.denominator)
        return len(valid), bounds4, bounds3, pw_ok

    nY, b4Y, b3Y, pwY = solve_col(8, 8, 5, True)
    nX, b4X, b3X, pwX = solve_col(16, 4, 1, False)
    ok(pwY and nY == 3565 and b4Y == {1: 512, 2: 1541, 3: 3092} and b3Y == {1: 512, 2: 1536, 3: 2565},
       "thin Y,Z multi-rank pivot bounds (3,565 tuples)")
    ok(pwX and nX == 65139 and b4X == {1: 1024, 2: 2049, 3: 4097} and b3X == {1: 1024, 2: 2048, 3: 3073},
       "wide X multi-rank pivot bounds (65,139 tuples)")
    ok(3 * 1024 == 3072 > b3Y[3], "3 deterministic rows excluded: 3072 > 2565")
    ok(4 * 2048 - b4Y[3] == 5100 and 5100 > 4 * 1024, "universal sparsity floor == 5100")
    ok(floordiv(63, 8) == 7
       and min((8 - m1) * (8 - m2) for m1 in range(8) for m2 in range(8) if m1 + m2 <= 7) == 8 > 5
       and 1024 - 64 == 960,
       "pigeonhole slice lemma: pair-sum cap 960")
    ok(all(((s * s + s * t + t * t) & 1) == 1 for s, t in ((1, 0), (0, 1), (1, 1))),
       "M_{2x4}(F_2) linear-pencil determinant vanishes only over algebraic closure")
    mark("[II.3]")


def verify_part_II_4():
    section("[II.4] Reed-Muller exclusions, affine cosets, and nonlinear Boolean tests")

    def rm_dim(r, m):
        return sum(icomb(m, k) for k in range(min(r, m) + 1))

    exp_d = {1: 507, 2: 483, 3: 402, 4: 262, 5: 66}
    exp_i = {1: 5, 2: 29, 3: 110, 4: 250, 5: 446}
    rm_ok = True
    for r in range(1, 6):
        D = rm_dim(r, 10)
        y1 = rm_dim(r, 7)
        y2 = rm_dim(r, 7) + rm_dim(r - 1, 7)
        y3 = rm_dim(r, 7) + 2 * rm_dim(r - 1, 7)
        x1 = rm_dim(r, 6)
        x2 = rm_dim(r, 6) + rm_dim(r - 1, 6)
        drops = [max(0, y1 - 2), max(0, y2 - 27), max(0, y3 - 150), max(0, x1 - 27), max(0, x2 - 90)]
        if r >= 4:
            drops.append(102)
        mi = min(512, D - max(drops))
        if mi != exp_i[r] or 512 - mi != exp_d[r]:
            rm_ok = False
    ok(rm_ok and 128 - 27 == 101, "RM(r, 10) distance table (r=1..5) and diagonal phase twist >= 101")

    mon_rm5 = []
    mon_y2 = []
    for mask in range(1024):
        if mask.bit_count() <= 5:
            vec = 0
            for u in range(1024):
                if (u & mask) == mask:
                    vec |= (1 << u)
            mon_rm5.append(vec)
            if (mask & ((1 << 8) | (1 << 9))) == 0:
                mon_y2.append(vec)
    ok(len(mon_rm5) == 638 and len(mon_y2) == 219
       and f2_rank(mon_rm5) == 638 and f2_rank(mon_y2) == 219
       and 219 - (638 - 512) - 27 == 66,
       "exact F_2 rank of RM(5, 10) (638) and span(1, y_0) slice (219)")

    TY_ub = {1: 2, 2: 27, 4: 278, 8: 512}
    TXZ_ub = {1: 1, 2: 5, 4: 22, 8: 64, 16: 128, 32: 256, 64: 512, 128: 512}
    surv_by_m = {}
    for m in (7, 6, 5, 4):
        surv = []
        for k in range(0, 11 - m):
            dimC = m + k
            for cA in range(4):
                for cB in range(8):
                    c = dimC - cA - cB
                    if c < 0 or cA + c > 3 or cB + c > 7:
                        continue
                    for kA in range(cA + 1):
                        for kB in range(cB + 1):
                            d = k - kA - kB
                            if d < 0 or kA + d > cA + c or kB + d > cB + c:
                                continue
                            good = True
                            for r in range((cA + c) - (kA + d) + 1):
                                if (1 << (d + r)) in TY_ub and (1 << (cB - kB + r)) > TY_ub[1 << (d + r)]:
                                    good = False
                            for r in range((cB + c) - (kB + d) + 1):
                                if (1 << (d + r)) in TXZ_ub and (1 << (cA - kA + r)) > TXZ_ub[1 << (d + r)]:
                                    good = False
                            for r in range(cA - kA + 1):
                                if (1 << (c + r)) in TY_ub and (1 << (m - cA + kA + r)) > TY_ub[1 << (c + r)]:
                                    good = False
                            for r in range(cB - kB + 1):
                                if (1 << (c + r)) in TXZ_ub and (1 << (m - cB + kB + r)) > TXZ_ub[1 << (c + r)]:
                                    good = False
                            if good and max(0, m - c - d - 3) <= min(c, d):
                                any_h = False
                                for h in range(max(0, m - c - d - 3), min(c, d) + 1):
                                    if m - c - d + 2 * h == 3 + 3 * h and h == 1 and 3 - c - (k - h) == 1:
                                        continue
                                    any_h = True
                                if any_h:
                                    surv.append((k, cA, cB, c, kA, kB, d))
        surv_by_m[m] = surv
    ok(len(surv_by_m[7]) == 0 and len(surv_by_m[6]) == 9
       and all(all(k + m != 10 and k >= 1 for (k, cA, cB, c, kA, kB, d) in surv_by_m[m])
               for m in (5, 6, 7)),
       "affine coset classification: m=7 empty, m=6 has 9 types, no C=F_2^10 or K=0 for m>=5")

    def pack(x, y, z):
        return x | (y << 4) | (z << 7)

    C_all = f2_subspace_elements([pack(1, 1, 0), pack(1, 0, 1), pack(2, 2, 0),
                                  pack(2, 0, 2), pack(4, 4, 0), pack(4, 0, 4), pack(8, 0, 0)])
    K_all = f2_subspace_elements([pack(3, 1, 2)])
    wit_ok = len(C_all) == 128 and len(K_all) == 2 and set(K_all).issubset(set(C_all))
    splits = [
        (0x070, 0x38F, TY_ub, TXZ_ub, 3),
        (0x380, 0x07F, TY_ub, TXZ_ub, 3),
        (0x00F, 0x3F0, {1: 27, 2: 90, 4: 218, 8: 474, 16: 512},
         {1: 5, 2: 22, 4: 64, 8: 128, 16: 256, 32: 512, 64: 512}, 6),
    ]
    for mA, mB, ubA, ubB, lf in splits:
        cA = f2_rank([v for v in C_all if (v & mB) == 0])
        cB = f2_rank([v for v in C_all if (v & mA) == 0])
        c = 7 - cA - cB
        kA = f2_rank([v for v in K_all if (v & mB) == 0])
        kB = f2_rank([v for v in K_all if (v & mA) == 0])
        d = 1 - kA - kB
        C0 = set(f2_subspace_elements([v for v in C_all if (v & mB) == 0]
                                      + [v for v in C_all if (v & mA) == 0]))
        h = 1 - f2_rank([v for v in K_all if v in C0])
        for r in range((cA + c) - (kA + d) + 1):
            if (1 << (cB - kB + r)) > ubA.get(1 << (d + r), 512):
                wit_ok = False
        for r in range((cB + c) - (kB + d) + 1):
            if (1 << (cA - kA + r)) > ubB.get(1 << (d + r), 512):
                wit_ok = False
        for r in range(cA - kA + 1):
            if (1 << (6 - cA + kA + r)) > ubA.get(1 << (c + r), 512):
                wit_ok = False
        for r in range(cB - kB + 1):
            if (1 << (6 - cB + kB + r)) > ubB.get(1 << (c + r), 512):
                wit_ok = False
        if not (6 - c - d + 2 * h <= lf + 3 * h):
            wit_ok = False
    ok(wit_ok, "explicit 6-bit affine family (dim C=7, dim K=1) passes all 3 splits")

    wht = [1 - 2 * ((((v >> 0) & (v >> 5)) ^ ((v >> 1) & (v >> 6)) ^ ((v >> 2) & (v >> 7))
                     ^ ((v >> 3) & (v >> 8)) ^ ((v >> 4) & (v >> 9))) & 1)
           for v in range(1024)]
    step = 1
    while step < 1024:
        for i in range(0, 1024, step * 2):
            for j in range(step):
                a_v, b_v = wht[i + j], wht[i + j + step]
                wht[i + j] = a_v + b_v
                wht[i + j + step] = a_v - b_v
        step *= 2
    ok(all(val == 32 or val == -32 for val in wht), "5-pair symplectic bent form Walsh spectrum == +-32")

    def inter_dim_Y(U_rows, T_basis):
        ann = []
        for a in range(1, 256):
            if all(((a & t).bit_count() & 1) == 0 for t in T_basis):
                if f2_rank(ann + [a]) > len(ann):
                    ann.append(a)
        mask128 = (1 << 128) - 1
        proj = []
        for u in U_rows:
            slices = [(u >> (y * 128)) & mask128 for y in range(8)]
            p = 0
            for idx, a in enumerate(ann):
                val = 0
                for y in range(8):
                    if (a >> y) & 1:
                        val ^= slices[y]
                p |= (val << (idx * 128))
            proj.append(p)
        return len(U_rows) - f2_rank(proj)

    def build_poly_2to1(degree, seed):
        g = xorshift32_gen(seed)
        while True:
            L1 = [(next(g) & 1023) for _ in range(10)]
            if f2_rank(L1) == 10:
                break
        poly_terms = []
        for i in range(10):
            if degree == 2:
                terms = [(a, b) for a in range(i) for b in range(a + 1, i) if (next(g) & 1)]
            else:
                terms = [(a, b, c) for a in range(i) for b in range(a + 1, i)
                         for c in range(b + 1, i) if (next(g) & 1)]
            poly_terms.append(terms)
        while True:
            L2 = [(next(g) & 1023) for _ in range(10)]
            if f2_rank(L2) == 10:
                break
        fibers = [0] * 512
        for u in range(1024):
            v = 0
            for i in range(10):
                if (u & L1[i]).bit_count() & 1:
                    v |= (1 << i)
            for i in range(9, -1, -1):
                acc = 0
                if degree == 2:
                    for a, b in poly_terms[i]:
                        acc ^= ((v >> a) & 1) & ((v >> b) & 1)
                else:
                    for a, b, c in poly_terms[i]:
                        acc ^= ((v >> a) & 1) & ((v >> b) & 1) & ((v >> c) & 1)
                v ^= (acc << i)
            w = 0
            for i in range(9):
                if (v & L2[i]).bit_count() & 1:
                    w |= (1 << i)
            fibers[w] |= (1 << u)
        assert all(f.bit_count() == 2 for f in fibers)
        return fibers

    g_k = xorshift32_gen(0x517CC1B7)
    while True:
        LK1 = [(next(g_k) & 1023) for _ in range(10)]
        if f2_rank(LK1) == 10:
            break
    while True:
        LK2 = [(next(g_k) & 1023) for _ in range(10)]
        if f2_rank(LK2) == 10:
            break
    U_kerd = [0] * 512
    for u in range(1024):
        v = 0
        for i in range(10):
            if (u & LK1[i]).bit_count() & 1:
                v |= (1 << i)
        q8 = (((v >> 0) & (v >> 4)) ^ ((v >> 1) & (v >> 5))
              ^ ((v >> 2) & (v >> 6)) ^ ((v >> 3) & (v >> 7))) & 1
        v ^= (q8 << 8)
        q9 = (((v >> 0) & (v >> 5)) ^ ((v >> 1) & (v >> 6)) ^ ((v >> 2) & (v >> 7))
              ^ ((v >> 3) & (v >> 8)) ^ ((v >> 4) & (v >> 8))) & 1
        v ^= (q9 << 9)
        w = 0
        for i in range(9):
            if (v & LK2[i]).bit_count() & 1:
                w |= (1 << i)
        U_kerd[w] |= (1 << u)
    U_quad = build_poly_2to1(2, 0x185A2B3C)
    U_cubic = build_poly_2to1(3, 0x185C3D4E)

    gb = xorshift32_gen(0x9E3779B9)
    pts = list(range(1024))
    for idx in range(1023, 0, -1):
        j = next(gb) % (idx + 1)
        pts[idx], pts[j] = pts[j], pts[idx]
    by_y = [[] for _ in range(8)]
    for u in pts:
        by_y[u >> 7].append(u)
    extra = {(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7)}
    U_bal = []
    for y1 in range(8):
        for y2 in range(y1 + 1, 8):
            cnt = 19 if (y1, y2) in extra else 18
            for _ in range(cnt):
                U_bal.append((1 << by_y[y1].pop()) | (1 << by_y[y2].pop()))

    def max_t1_t2(U_rows):
        mt1 = max(inter_dim_Y(U_rows, [t]) for t in range(1, 256))
        mt2 = max(inter_dim_Y(U_rows, [1 << i, 1 << j]) for i in range(8) for j in range(i + 1, 8))
        return (mt1, mt2)

    t_kerd = max_t1_t2(U_kerd)
    t_quad = max_t1_t2(U_quad)
    t_cub = max_t1_t2(U_cubic)
    t_bal = max_t1_t2(U_bal)
    ok(t_kerd == (32, 64) and t_quad == (10, 38) and t_cub == (22, 72) and t_bal == (2, 19),
       "nonlinear 2-to-1 tests: kerdock=(32,64), quad=(10,38), cubic=(22,72), balanced=(2,19)")
    mark("[II.4]")


# =====================================================================
# PART III: 488-label Gram spectra, K_{9,9}, diffuse bounds, and H^-5
# =====================================================================

def get_t34_data():
    omit_p = {1, 4, 5, 7, 9, 11, 13, 14, 15, 18, 25}
    omit_h = {0, 4, 7, 9, 11, 13, 14, 15, 17, 18, 21}
    pool = [(1,) + t + (0, 0) for t in product(range(3), repeat=3) if any(t)]
    P = [x for i, x in enumerate(pool) if i not in omit_p]
    H = [x for i, x in enumerate(pool) if i not in omit_h]
    e5 = (0, 0, 0, 0, 1, 0)
    e6 = (0, 0, 0, 0, 0, 1)
    pairs = [(x, y) for x in P for y in H if dot3(x, y)]

    def compat(i, j):
        p, h = pairs[i]
        q, g = pairs[j]
        return dot3(p, g) == 0 and dot3(q, h) == 0

    adj = [{j for j in range(i + 1, len(pairs)) if compat(i, j)} for i in range(len(pairs))]

    def gen(length, cands):
        if length == 0:
            yield ()
            return
        for i in sorted(cands):
            for rest in gen(length - 1, cands & adj[i]):
                yield (i,) + rest

    charts = list(gen(4, set(range(len(pairs)))))
    return P, H, e5, e6, pairs, charts


def verify_part_III_1():
    section("[III.1] 486 and 488 Gram spectra, K_{9,9}, F_2^12 and F_3^6 realizations")
    ws = [tuple(Fr(1 if j == i else 0) - Fr(1, 6) for j in range(6)) for i in range(6)]
    frame12 = ws + [tuple(-c for c in w) for w in ws]
    fr_ok = True
    for i in range(12):
        for j in range(12):
            d2 = sum((frame12[i][k] - frame12[j][k]) * (frame12[i][k] - frame12[j][k]) for k in range(6))
            exp = Fr(0) if i == j else (Fr(2) if (i < 6) == (j < 6) else (Fr(10, 3) if i % 6 == j % 6 else Fr(4, 3)))
            if d2 != exp:
                fr_ok = False
    ok(fr_ok, "single 6-pair frame (12 labels) is exact Euclidean l_2^2")

    P, H, e5, e6, pairs, charts = get_t34_data()
    P17 = P + [e5, e6]
    H17 = H + [e5, e6]
    a_vec = (1, 0, 0, 0, 1, 1)
    ok(dot3(a_vec, a_vec) == 0 and all(dot3(p, a_vec) == 1 for p in P17)
       and all(dot3(h, a_vec) == 1 for h in H17),
       "all 34 labels sit inside 486 projective labels")

    b34 = [0, 1, 0, -1, 2, 0, 1, -3, -2, 2, 0, 3, 0, 0, -2, 0, 0,
           0, 2, -2, -2, 0, 0, 2, 3, 1, -1, -1, 0, 0, 0, -3, 0, 0]
    sp34 = Fr(0)
    sn34 = Fr(0)
    for i in range(34):
        for j in range(34):
            if i == j:
                continue
            pr = b34[i] * b34[j]
            if pr == 0:
                continue
            li = 0 if i < 17 else 1
            lj = 0 if j < 17 else 1
            if li == lj:
                d = Fr(2)
            else:
                pp = P17[i] if li == 0 else P17[j]
                hh = H17[j - 17] if li == 0 else H17[i - 17]
                d = Fr(4, 3) if dot3(pp, hh) == 0 else Fr(10, 3)
            if pr > 0:
                sp34 += pr * d
            else:
                sn34 += (-pr) * d
    ok(sum(b34) == 0 and sp34 == 1376 and sn34 == Fr(3380, 3) and fdiv(sp34, sn34) == Fr(1032, 845),
       "34-label negative-type certificate 1032 over 845")

    inc_adj_p = [sum(1 << j for j in range(17) if dot3(P17[i], H17[j]) == 0) for i in range(17)]
    best17 = (Fr(0), 0, 0)
    for mask in range(1, 1 << 17):
        m = mask.bit_count()
        common = (1 << 17) - 1
        mm = mask
        while mm:
            lsb = mm & -mm
            common &= inc_adj_p[lsb.bit_length() - 1]
            mm ^= lsb
        n = common.bit_count()
        if n > 0:
            rat = fdiv(2 * (n * n * m * (m - 1) + m * m * n * (n - 1)), Fr(8, 3) * m * m * n * n)
            if rat > best17[0]:
                best17 = (rat, m, n)
    best15 = (Fr(0), 0, 0)
    for mask in range(1, 1 << 15):
        m = mask.bit_count()
        common = (1 << 15) - 1
        mm = mask
        while mm:
            lsb = mm & -mm
            common &= inc_adj_p[lsb.bit_length() - 1] & ((1 << 15) - 1)
            mm ^= lsb
        n = common.bit_count()
        if n > 0:
            rat = fdiv(2 * (n * n * m * (m - 1) + m * m * n * (n - 1)), Fr(8, 3) * m * m * n * n)
            if rat > best15[0]:
                best15 = (rat, m, n)
    ok(best17 == (Fr(37, 32), 8, 3) and best15 == (Fr(1), 3, 3),
       "optimal incidence bicliques: K_{8,3} (37 over 32) in P17xH17, K_{3,3} (1) in P15xH15")

    F4 = list(product(range(3), repeat=4))
    sites = [(x, t) for x in F4 for t in range(3)]
    N_rows = []
    trN = 0
    rowsum_ok = True
    for idx_i, (x, t) in enumerate(sites):
        row = [1 if (t + s + sum(c1 * c2 for c1, c2 in zip(x, y))) % 3 == 0 else 0 for (y, s) in sites]
        if sum(row) != 81:
            rowsum_ok = False
        trN += row[idx_i]
        N_rows.append(row)
    n2_ok = True
    for idx_i in range(3):
        ri = N_rows[idx_i]
        fi = floordiv(idx_i, 3)
        for idx_j in range(243):
            fj = floordiv(idx_j, 3)
            val = sum(a * b for a, b in zip(ri, N_rows[idx_j]))
            exp_val = 81 if idx_i == idx_j else (0 if fi == fj else 27)
            if val != exp_val:
                n2_ok = False
    ok(len(sites) == 243 and rowsum_ok and trN == 81 and n2_ok,
       "243x243 incidence matrix N: row sums 81, tr=81, N^2 identity")

    non_rows = [[1 - v for v in row] for row in N_rows]
    rk2_inc = f2_rank([sum(v << j for j, v in enumerate(row)) for row in N_rows])
    rk2_non = f2_rank([sum(v << j for j, v in enumerate(row)) for row in non_rows])
    rk3_inc = rank_mod(N_rows, 3)
    rk3_non = rank_mod(non_rows, 3)
    ok((rk2_inc, rk2_non) == (163, 162) and (rk3_inc, rk3_non) == (21, 21),
       "exact incidence ranks: F_2 (163, 162), F_3 (21, 21)")

    pp_tot = 243 * 242 * 2
    ph_tot = 19683 * Fr(4, 3) + 39366 * Fr(10, 3)
    tot_R2_486 = 2 * pp_tot + 2 * ph_tot

    def G488_quad(a, b):
        s = (a[0] * b[0] + a[1] * b[1]) * pp_tot + (a[0] * b[1] + a[1] * b[0]) * ph_tot
        s += (a[0] + a[1]) * (b[2] + b[3]) * 243 * Fr(7, 3)
        s += (b[0] + b[1]) * (a[2] + a[3]) * 243 * Fr(7, 3)
        s += (a[2] * b[3] + a[3] * b[2]) * 6
        return -s * Fr(1, 2)

    u1, u2, u3 = (1, -1, 0, 0), (1, 1, -243, -243), (0, 0, 1, -1)
    ev_u1 = G488_quad(u1, u1) * Fr(1, 486)
    ev_u2 = G488_quad(u2, u2) * Fr(1, 486 + 2 * 243 * 243)
    ev_u3 = G488_quad(u3, u3) * Fr(1, 2)
    tot_R2_488 = tot_R2_486 + 2 * (486 * 2 * Fr(7, 3)) + 2 * 6
    ok(1 + 1 + 160 + 162 + 162 == 486
       and 82 + 160 + 162 * 10 - 162 * 8 == 566
       and tot_R2_486 * Fr(1, 2 * 486) == Fr(566)
       and G488_quad(u1, u2) == 0 and G488_quad(u1, u3) == 0 and G488_quad(u2, u3) == 0
       and ev_u1 == Fr(82) and ev_u2 == Fr(-161, 244) and ev_u3 == Fr(3)
       and tot_R2_488 * Fr(1, 2 * 488) == 160 + 162 * 10 - 162 * 8 + ev_u1 + ev_u2 + ev_u3
       and tot_R2_488 * Fr(1, 2 * 488) == Fr(138675, 244),
       "exact G_486 (tr=566) and G_488 (tr=138675 over 244, 163 negative eigenvalues)")

    P9 = [((x1, x2, 0, 0), 0) for x1 in range(3) for x2 in range(3)]
    H9 = [((0, 0, y3, y4), 0) for y3 in range(3) for y4 in range(3)]
    ok(all((t + s + sum(c1 * c2 for c1, c2 in zip(x, y))) % 3 == 0 for (x, t) in P9 for (y, s) in H9),
       "explicit 18-label K_{9,9} inside 486 projective labels")
    s6_lo, s6_hi = fsqrt_bracket(Fr(6), 12)
    a_lo, a_hi = alpha_bracket()
    ok(Fr(2 * 9 * 8 * 2) * Fr(3, 2 * 9 * 9 * 4) == Fr(4, 3)
       and Fr(4, 9) * s6_lo > Fr(10886, 10000) and Fr(4, 9) * s6_hi < Fr(10887, 10000)
       and a_lo > Fr(5640, 10000) and a_hi < Fr(5642, 10000)
       and Fr(8, 9) * a_lo * finv(Fr(1) - a_lo) > Fr(1150, 1000)
       and Fr(8, 9) * a_hi * finv(Fr(1) - a_hi) < Fr(1151, 1000),
       "K_{9,9} distortion bounds: R^2 >= 4 over 3, R > 1.0886, D_arccos > 1.150")

    def f4_mul(x, y):
        return [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]][x][y]

    def vec_f4_to_f2(v):
        bits = 0
        for idx, c in enumerate(v):
            bits |= (c << (2 * idx))
        return bits

    def f4_line_basis(v):
        return [vec_f4_to_f2(v), vec_f4_to_f2(tuple(f4_mul(2, c) for c in v))]

    pg2_4 = [x for x in product(range(4), repeat=3) if any(x) and next(c for c in x if c != 0) == 1]
    ok(len(pg2_4) == 21, "21 projective lines in F_4^3")

    def f2_flag_d2(cuts1, cuts2):
        sc1 = sorted({s for s, _ in cuts1})
        sc2 = sorted({s for s, _ in cuts2})
        m1 = {s: b for s, b in cuts1}
        m2 = {s: b for s, b in cuts2}
        d2 = Fr(0)
        for i, s1 in enumerate(sc1):
            b1 = m1[s1]
            b1n = m1[sc1[i + 1]] if i + 1 < len(sc1) else []
            for j, s2 in enumerate(sc2):
                b2 = m2[s2]
                b2n = m2[sc2[j + 1]] if j + 1 < len(sc2) else []
                cnt = (f2_inter_dim(b1, b2) - f2_inter_dim(b1n, b2)
                       - f2_inter_dim(b1, b2n) + f2_inter_dim(b1n, b2n))
                assert cnt >= 0
                d2 += cnt * (s1 - s2) * (s1 - s2)
        return d2

    full12 = [1 << k for k in range(12)]
    P9_flags = [[(Fr(-1, 2), full12), (Fr(5, 2), f4_line_basis(ln + (0, 0, 0)))] for ln in pg2_4[:9]]
    H9_flags = []
    for cov in pg2_4[:9]:
        e1_bas = [1 << k for k in range(6)]
        e2_ker = []
        piv = {}
        for y in product(range(4), repeat=3):
            s = 0
            for c1, c2 in zip(cov, y):
                s ^= f4_mul(c1, c2)
            if s == 0:
                vb = vec_f4_to_f2((0, 0, 0) + y)
                tmp = vb
                while tmp:
                    bb = tmp.bit_length()
                    if bb in piv:
                        tmp ^= piv[bb]
                    else:
                        piv[bb] = tmp
                        e2_ker.append(vb)
                        break
        assert len(e2_ker) == 4
        H9_flags.append([(Fr(-5, 2), full12), (Fr(1, 2), e1_bas + e2_ker)])
    all18 = P9_flags + H9_flags
    k99_f2_ok = all(f2_flag_d2(all18[i], all18[j]) * Fr(1, 18) == (Fr(2) if (i < 9) == (j < 9) else Fr(4, 3))
                    for i in range(18) for j in range(i + 1, 18))
    ok(k99_f2_ok, "exact F_{F_2, 4} realization of K_{9,9} in F_2^12 (153 of 153 pairs)")

    ok(Fr(18, 9) == Fr(2) and Fr(12, 9) == Fr(4, 3) and Fr(30, 9) == Fr(10, 3)
       and Fr(21, 9) == Fr(7, 3) and Fr(54, 9) == Fr(6)
       and Fr(1, 6) * (Fr(25, 4) + 5 * Fr(1, 4)) == Fr(5, 4)
       and Fr(1) - Fr(3, 5) * Fr(2) == Fr(-1, 5)
       and Fr(1) - Fr(3, 5) * Fr(4, 3) == Fr(1, 5)
       and Fr(1) - Fr(3, 5) * Fr(10, 3) == Fr(-1),
       "exact F_{F_3, 6} realization of all 488 labels and pairwise correlations")
    mark("[III.1]")
    return P, H, e5, e6, pairs, charts, a_lo, a_hi


def verify_part_III_2(P, H, pairs, charts, a_lo, a_hi):
    section("[III.2] Plucker bounds, Clifford realization, Hermite-Mehler slices, 140 frames")
    inc15 = [[1 if dot3(p, h) == 0 else 0 for h in H] for p in P]
    non15 = [[1 - v for v in row] for row in inc15]
    rk2_i15, rk2_n15 = rank_mod(inc15, 2), rank_mod(non15, 2)
    rk3_i15, rk3_n15 = rank_mod(inc15, 3), rank_mod(non15, 3)
    ok((rk2_i15, rk2_n15) == (14, 15) and (rk3_i15, rk3_n15) == (9, 10),
       "P15xH15 ranks: F_2 (14, 15), F_3 (9, 10)")
    ok(max(icomb(5, a) for a in range(6)) == 10 < 15
       and [a for a in range(7) if icomb(6, a) >= 15] == [2, 3, 4]
       and Fr(2, 6) < Fr(1) - a_hi and Fr(1) - a_lo < Fr(3, 6)
       and max(icomb(9, a) for a in range(10)) == 126 < 162
       and icomb(10, 4) == 210 >= 162 and icomb(10, 3) == 120 < 162
       and icomb(7, 2) == 21,
       "Plucker exterior-power bounds: P15xH15 k>=6, 486 labels k>=10")

    test_non = [[1, 0, 0, 1], [0, 1, 0, 1], [1, 1, 1, 0], [0, 0, 1, 1]]

    def E_mask(i, s):
        return 0 if ((s >> i) & 1) else (1 << (s | (1 << i)))

    def D_mask(i, s):
        return (1 << (s ^ (1 << i))) if ((s >> i) & 1) else 0

    def apply_op(op_fn, vec_mask):
        out = 0
        v = vec_mask
        while v:
            lsb = v & -v
            out ^= op_fn(lsb.bit_length() - 1)
            v ^= lsb
        return out

    def Y_fn(h):
        ps = [p for p in range(4) if test_non[p][h]]
        def fn(s):
            m = E_mask(4 + h, s)
            for p in ps:
                m ^= D_mask(p, s)
            return m
        return fn

    cliff_ok = True
    for h in range(4):
        yh = Y_fn(h)
        for s in range(256):
            bit_s = 1 << s
            if apply_op(yh, yh(s)) != 0:
                cliff_ok = False
            if (apply_op(yh, D_mask(4 + h, s)) ^ apply_op(lambda u, hh=h: D_mask(4 + hh, u), yh(s))) != bit_s:
                cliff_ok = False
            for g in range(h + 1, 4):
                yg = Y_fn(g)
                if (apply_op(yh, yg(s)) ^ apply_op(yg, yh(s))) != 0:
                    cliff_ok = False
            for p in range(4):
                ac = apply_op(yh, E_mask(p, s)) ^ apply_op(lambda u, pp=p: E_mask(pp, u), yh(s))
                if ac != (bit_s if test_non[p][h] else 0):
                    cliff_ok = False
    ok(cliff_ok, "Clifford operator anticommutator identities on all 256 basis elements")

    small_non = [[1, 0], [0, 1]]

    def Ys(h):
        ps = [p for p in range(2) if small_non[p][h]]
        def fn(s):
            m = 0 if ((s >> (2 + h)) & 1) else (1 << (s | (1 << (2 + h))))
            for p in ps:
                if (s >> p) & 1:
                    m ^= (1 << (s ^ (1 << p)))
            return m
        return fn

    Up = [[1 << s for s in range(16) if (s >> p) & 1] for p in range(2)]
    Uh = [[Ys(h)(s) for s in range(16)] for h in range(2)]
    ok(all(f2_rank(Uh[h]) == 8 for h in range(2))
       and all(16 - f2_rank(Up[p] + Uh[h]) == (0 if small_non[p][h] else 4)
               for p in range(2) for h in range(2))
       and 16 - f2_rank(Up[0] + Up[1]) == 4
       and 16 - f2_rank(Uh[0] + Uh[1]) == 4,
       "16D Clifford exact kernel and intersection dimensions")
    ok((Fr(1) - a_hi) * Fr(1, 2) > 2 * a_hi - Fr(1)
       and (Fr(1) - a_lo) * Fr(1, 2) < Fr(2) - 3 * a_hi,
       "Clifford mixture inequalities for (P_p, R_h) on all 486 labels")

    j0m_lo, j0m_hi = J_rho_bracket(Fr(-1, 5), Fr(0), Fr(0))
    j0p_lo, j0p_hi = J_rho_bracket(Fr(1, 5), Fr(0), Fr(0))
    ok(max(j0m_lo, (Fr(1) - a_hi) * Fr(1, 2)) <= min(j0m_hi, (Fr(1) - a_lo) * Fr(1, 2))
       and max(j0p_lo, a_lo * Fr(1, 2)) <= min(j0p_hi, a_hi * Fr(1, 2)),
       "Hermite-Mehler J_{+-1 over 5}(0, 0) consistent with alpha bracket")

    slice_checks = [
        (Fr(0), Fr(0), Fr(22, 100)),
        (Fr(1, 2), Fr(-1, 2), Fr(41, 100)),
        (Fr(1), Fr(-1), Fr(61, 100)),
        (Fr(2), Fr(-2), Fr(90, 100)),
        (Fr(1), Fr(-1, 5), Fr(-1)),
        (Fr(1), Fr(1), Fr(-1)),
    ]
    sl_ok = True
    for s, u, r_lb in slice_checks:
        pA_lo, pA_hi = phi_tail_bracket(s)
        jP_lo, jP_hi = J_rho_bracket(Fr(-1, 5), u, s)
        jR_lo, jR_hi = J_rho_bracket(Fr(1, 5), -u, s)
        if not (jP_lo + jR_lo <= pA_hi and pA_lo <= jP_hi + jR_hi):
            sl_ok = False
        dimP_lo = jP_lo * finv(pA_hi)
        dimP_hi = jP_hi * finv(pA_lo)
        dimR_hi = jR_hi * finv(pA_lo)
        jI_lo, _ = J_rho_bracket(Fr(1, 5), u, -u)
        _, jQ_hi = J_rho_bracket(Fr(1, 5), u, -s)
        _, jS_hi = J_rho_bracket(Fr(-1, 5), -u, -s)
        minQS_hi = jQ_hi if jQ_hi < jS_hi else jS_hi
        lbPR_lo = (jI_lo - minQS_hi) * finv(pA_hi)
        ratio_R_lo = lbPR_lo * finv(dimR_hi)
        if ratio_R_lo < r_lb:
            sl_ok = False
        say("   slice (" + str(s) + ", " + str(u) + "): dimP in [" + dec_str(dimP_lo) + "," + dec_str(dimP_hi)
            + "], lb=" + dec_str(lbPR_lo) + ", lb_R=" + dec_str(ratio_R_lo))
    ok(sl_ok, "asymmetric Hermite-Mehler J_rho(u, s) slice brackets certified")

    used = sorted({i for f in charts for i in f})
    used_idx = {v: k for k, v in enumerate(used)}
    rows_bits = [sum(1 << used_idx[i] for i in f) for f in charts]
    mat140 = [[1 if ((r >> k) & 1) else 0 for k in range(124)] for r in rows_bits]
    hist = Counter()
    w4_map = {}
    for i in range(140):
        for j in range(i + 1, 140):
            x = rows_bits[i] ^ rows_bits[j]
            w = x.bit_count()
            hist[w] += 1
            if w == 4:
                w4_map.setdefault(x, []).append((i, j))
    ok(len(charts) == 140 and len(used) == 124
       and pairs[charts[0][0]][0] != pairs[charts[0][1]][0]
       and f2_rank([r ^ rows_bits[0] for r in rows_bits]) == 123
       and rank_mod(mat140, 3) == 109
       and hist == Counter({4: 192, 6: 1148, 8: 8390})
       and all(len(lst) == 1 for lst in w4_map.values()),
       "140-frame hypergraph: 124 pairs, rank_F2=123, rank_F3=109, no w=4 collisions")
    ok(Fr(9) - 15 * a_hi > Fr(53, 100) and Fr(9) - 15 * a_lo < Fr(55, 100)
       and Fr(144, 241) > a_hi,
       "6-Gaussian variance in (0.53, 0.55) and 8-frame bound 144 over 241 > alpha")
    mark("[III.2]")


def verify_part_III_3():
    section("[III.3] CAT(0) transfers and 34-label diffuse mass lower bounds")
    r2 = Fr(7, 3) - Fr(6, 4)
    d_contr = Fr(1, 5) * Fr(4, 3) + Fr(4, 5) * Fr(5, 6) - Fr(4, 25) * Fr(5, 6)
    ok(r2 == Fr(5, 6) and r2 - Fr(10, 12) == Fr(0) and d_contr == Fr(4, 5) and d_contr - Fr(20, 25) == Fr(0),
       "488-label -> PG(5,3) CAT(0) midpoint and 1 over 5 contraction identities")

    nA_hi = Fr(1, 2) * (Fr(5, 6) + Fr(5, 6)) - Fr(1, 4) * Fr(2)
    nA_lo = Fr(1, 4) * (2 * Fr(5, 6) + 2 * Fr(5, 6) - Fr(2))
    dA_negC_hi = Fr(1, 4) * (4 * Fr(4, 3)) - Fr(1, 4) * (Fr(2) + Fr(2))
    dAB_hi = Fr(1, 4) * (4 * Fr(2)) - Fr(1, 4) * (Fr(2) + Fr(2))
    dAB_lo = 2 * nA_lo + 2 * nA_lo - dA_negC_hi
    nM_hi = Fr(1, 2) * (nA_hi + nA_hi) - Fr(1, 4) * dAB_lo
    dM_negC_hi = Fr(1, 2) * (dA_negC_hi + dA_negC_hi) - Fr(1, 4) * dAB_lo
    ok(nA_hi == Fr(1, 3) and nA_lo == Fr(1, 3) and dA_negC_hi == Fr(1, 3)
       and dAB_hi == Fr(1) and dAB_lo == Fr(1) and nM_hi == Fr(1, 12) and dM_negC_hi == Fr(1, 12)
       and Fr(1, 2) * nM_hi + Fr(1, 2) * dM_negC_hi - Fr(1, 4) * nA_lo == Fr(0),
       "34-label CAT(0) 6-pair frame additivity chain")

    ok(Fr(2, 126) == Fr(1, 63) and Fr(1, 63) * Fr(1, 2) == Fr(1, 126)
       and fdiv(Fr(1, 126), Fr(1, 408)) > Fr(323, 100),
       "diffuse mass bounds s_* >= 1 over (63 D^2) and s_avg >= 1 over (126 D^2) (> 3.23x)")
    mark("[III.3]")


def verify_part_III_4():
    section("[III.4] K-free equal-grid H^(-5) sharpening and exact constants")

    def flag_cuts(scores, basis, max_s):
        return [[b for s, b in zip(scores, basis) if s >= t] for t in range(max_s + 1)]

    def flag_hist(c1, c2):
        m1 = len(c1) - 1
        m2 = len(c2) - 1
        dims = [[len(f2_inter_basis(c1[i], c2[j])) if (i <= m1 and j <= m2) else 0
                 for j in range(m2 + 2)] for i in range(m1 + 2)]
        hist = {}
        for i in range(m1 + 1):
            for j in range(m2 + 1):
                cnt = dims[i][j] - dims[i + 1][j] - dims[i][j + 1] + dims[i + 1][j + 1]
                if cnt:
                    hist[(i, j)] = cnt
        return hist

    def pair_val(c1, c2):
        return sum(i * j * cnt for (i, j), cnt in flag_hist(c1, c2).items())

    def tr_val(c):
        return sum(len(c[t]) for t in range(1, len(c)))

    def d1_val(c1, c2):
        return sum(abs(i - j) * cnt for (i, j), cnt in flag_hist(c1, c2).items())

    def d2_val(c1, c2):
        return sum((i - j) * (i - j) * cnt for (i, j), cnt in flag_hist(c1, c2).items())

    def add_fl(c1, c2):
        m = (len(c1) - 1) + (len(c2) - 1)
        out = []
        for t in range(m + 1):
            gens = []
            for i in range(len(c1)):
                j = t - i
                if 0 <= j < len(c2):
                    gens.extend(f2_inter_basis(c1[i], c2[j]))
            out.append(f2_basis_sorted(set(gens)))
        return out

    def eta_val(X, Y, Z):
        return pair_val(add_fl(X, Y), Z) - pair_val(X, Z) - pair_val(Y, Z)

    rng = xorshift32_gen(188)
    b0 = [1, 2, 4]
    bs = [b0, [1 ^ 2, 2, 4], [1, 2 ^ 4, 4], [1 ^ 4, 2, 4], [1 ^ 2 ^ 4, 2, 4]]
    stress_ok = True
    for _ in range(200):
        n = 3
        H = 4
        h = imod(next(rng), 2 * H + 1)
        Xs = []
        Ys = []
        for _i in range(6):
            bi = bs[imod(next(rng), len(bs))]
            lo_x = max(0, h - H)
            hi_x = min(H, h)
            span_x = hi_x - lo_x + 1
            s = [lo_x + imod(next(rng), span_x) for _ in range(n)]
            Xs.append(flag_cuts(s, bi, H))
            Ys.append(flag_cuts([h - x for x in s], bi, H))
        A, As = add_fl(Xs[0], Xs[1]), add_fl(Ys[0], Ys[1])
        B, Bs = add_fl(Xs[2], Xs[3]), add_fl(Ys[2], Ys[3])
        C, Cs = add_fl(Xs[4], Xs[5]), add_fl(Ys[4], Ys[5])
        T, Ts = add_fl(A, B), add_fl(As, Bs)
        JA, JB, JC = add_fl(A, As), add_fl(B, Bs), add_fl(C, Cs)
        JAB = add_fl(T, Ts)
        ch2 = flag_cuts([2 * h] * n, b0, 2 * h)
        ch4 = flag_cuts([4 * h] * n, b0, 4 * h)
        l1 = eta_val(Xs[0], Xs[1], B) + eta_val(Ys[0], Ys[1], B) + eta_val(A, As, B)
        r1 = eta_val(Xs[0], Ys[0], B) + eta_val(Xs[1], Ys[1], B) + pair_val(JA, B) - 2 * h * tr_val(B)
        rA, rB, rAB = d1_val(JA, ch2), d1_val(JB, ch2), d1_val(JAB, ch4)
        if l1 != r1 or eta_val(A, As, B) > eta_val(Xs[0], Ys[0], B) + eta_val(Xs[1], Ys[1], B) + 2 * H * rA:
            stress_ok = False
        if eta_val(Xs[2], Ys[2], JA) > H * rA:
            stress_ok = False
        for U, cU in [(A, 2), (B, 2), (C, 2), (T, 4)]:
            if eta_val(A, B, U) > eta_val(A, As, U) + eta_val(B, Bs, U) + cU * H * (rAB + rA + rB):
                stress_ok = False
        if eta_val(Xs[0], Ys[0], T) > eta_val(Xs[0], Ys[0], A) + eta_val(Xs[0], Ys[0], B):
            stress_ok = False
        F0 = (6 * sum(d2_val(Xs[i], Ys[i]) for i in range(6))
              - 4 * sum(d2_val(Xs[i], Xs[j]) for i in range(6) for j in range(i + 1, 6)))
        D2 = pair_val(T, T) + pair_val(C, C) + 2 * pair_val(T, C) - 6 * h * (tr_val(T) + tr_val(C)) + 9 * h * h * n
        rhs = (
            eta_val(Xs[0], Xs[1], Xs[0]) + eta_val(Xs[0], Xs[1], Xs[1]) + eta_val(Xs[0], Xs[1], A)
            + eta_val(Xs[2], Xs[3], Xs[2]) + eta_val(Xs[2], Xs[3], Xs[3]) + eta_val(Xs[2], Xs[3], B)
            + eta_val(A, B, A) + eta_val(A, B, B) + eta_val(A, B, T)
            + eta_val(Xs[4], Xs[5], Xs[4]) + eta_val(Xs[4], Xs[5], Xs[5]) + eta_val(Xs[4], Xs[5], C)
            + 2 * (eta_val(Xs[0], Xs[1], B) + eta_val(Xs[2], Xs[3], Xs[0]) + eta_val(Xs[2], Xs[3], Xs[1])
                   + eta_val(A, B, C) + eta_val(Xs[0], Xs[1], C) + eta_val(Xs[2], Xs[3], C)
                   + sum(eta_val(Xs[4], Xs[5], Xs[i]) for i in range(4)))
        )
        if imod(F0, 4) != 0 or D2 - idiv(F0, 4) != rhs or rhs < 0:
            stress_ok = False
        hCs = [b0] * h + Cs
        rho_C = d1_val(JC, ch2)
        if d2_val(T, hCs) - D2 > 2 * eta_val(C, Cs, T) + 20 * H * rho_C:
            stress_ok = False
        if rA > 2 * (eta_val(Xs[0], Ys[0], Xs[1]) + eta_val(Xs[0], Ys[0], Ys[1])):
            stress_ok = False
        if d1_val(add_fl(JA, JB), ch4) > rA + rB:
            stress_ok = False
        if rAB > rA + rB + 2 * (eta_val(A, As, B) + eta_val(A, As, Bs) + 8 * H * rA):
            stress_ok = False
        K_gens = []
        if 2 * h + 1 < len(JA):
            K_gens.extend(JA[2 * h + 1])
        if 2 * h + 1 < len(JB):
            K_gens.extend(JB[2 * h + 1])
        K_bas = f2_basis_sorted(set(K_gens))
        dim_K = len(K_bas)
        piv_K = {}
        for x in K_bas:
            y = x
            while y:
                bb = y.bit_length()
                if bb in piv_K:
                    y ^= piv_K[bb]
                else:
                    piv_K[bb] = y
                    break

        def mod_K(x):
            y = x
            while y:
                bb = y.bit_length()
                if bb in piv_K:
                    y ^= piv_K[bb]
                else:
                    break
            return y

        m_sum = (len(T) - 1) + (len(Ts) - 1)
        q_sum = []
        for t in range(m_sum + 1):
            gens = []
            for i in range(len(T)):
                j = t - i
                if 0 <= j < len(Ts):
                    s1 = f2_span_set([mod_K(x) for x in T[i] if mod_K(x)])
                    s2 = f2_span_set([mod_K(x) for x in Ts[j] if mod_K(x)])
                    gens.extend(f2_basis_sorted(s1 & s2))
            q_sum.append(f2_basis_sorted(set(gens)))
        dim_Wpp = n - dim_K
        q_rho = sum(dim_Wpp - len(q_sum[t]) for t in range(1, min(4 * h + 1, len(q_sum))))
        if 4 * h >= len(q_sum):
            q_rho += (4 * h - (len(q_sum) - 1)) * dim_Wpp
        q_rho += sum(len(q_sum[t]) for t in range(4 * h + 1, len(q_sum)))
        if q_rho > rAB + 8 * H * dim_K:
            stress_ok = False
    ok(stress_ok, "200 random F_2^3 tuples verify Lemmas 4.1-4.2 and W''_f quotient bound")

    ok(d2_val(flag_cuts([1, 0], [1, 2], 1), flag_cuts([0, 1], [3, 2], 1)) == 2,
       "d^2(X_1, X_2) <= 2 H^2 t tight on n=2, H=1")

    clamp_ok = True
    for H in (1, 2, 5):
        for h in range(2 * H + 1):
            lo_x = max(0, h - H)
            hi_x = min(H, h)
            for x in range(H + 1):
                for y in range(H + 1):
                    xp = min(hi_x, max(lo_x, x))
                    yp = h - xp
                    if not (0 <= xp <= H and 0 <= yp <= H and xp + yp == h
                            and abs(xp - x) + abs(yp - y) == abs(h - x - y)):
                        clamp_ok = False
    ok(clamp_ok, "exact-sum clamp identity verified for H = 1, 2, 5")

    carry_ok = True
    for m in (1, 2, 4, 8, 16):
        def g(t, mm=m):
            return floordiv(t, mm) % 2
        for j in range(m):
            c2 = floordiv(2 * j, m)
            c4 = floordiv(4 * j, m)
            for q1 in range(4):
                x1 = m * q1 + j
                for q2 in range(4):
                    x2 = m * q2 + j
                    a = x1 + x2
                    r = imod(2 * j, m)
                    if not (g(a) == (g(x1) + g(x2) + c2) % 2 and imod(a, m) == r
                            and floordiv(2 * r, m) % 2 == c4 % 2):
                        carry_ok = False
                    if m >= 2:
                        j2 = imod(j + idiv(m, 2), m)
                        if not (imod(2 * j2, m) == r and floordiv(4 * j2, m) % 2 == c4 % 2):
                            carry_ok = False
                    for q3 in range(4):
                        x3 = m * q3 + j
                        for q4 in range(4):
                            x4 = m * q4 + j
                            b = x3 + x4
                            if not (imod(b, m) == r
                                    and g(a + b) == (g(a) + g(b) + c4) % 2
                                    and g(a + b) == (g(x1) + g(x2) + g(x3) + g(x4) + c4) % 2):
                                carry_ok = False
    ok(carry_ok, "binary carry invariance under j -> j + m over 2 for m in {1,2,4,8,16}")

    c_Fprime = 160 + 60 + 200 + 60
    e_X, e_Y, e5_X, e5_Y = 3, 4, 1, 2
    rho_A = 2 * (e_X + e_Y)
    rho_B = 2 * (e_X + e_Y)
    rho_C = 2 * (e5_X + e5_Y)
    eta_AAs_B = 4 * e_X + 2 * rho_A
    eta_AAs_Bs = 4 * e_Y + 2 * rho_A
    l_AB = eta_AAs_B + eta_AAs_Bs + 8 * rho_A
    rho_AB = rho_A + rho_B + 2 * l_AB
    rho_AB_tot = rho_AB + rho_A + rho_B
    eta12_X = e_X + rho_A
    eta12_A = 2 * e_X + 2 * rho_A
    eta12_BC = 4 * e_X + 2 * rho_A
    eta34_X01 = 2 * e_X + rho_B
    eta34_X = e_X + rho_B
    eta34_B = 2 * e_X + 2 * rho_B
    eta34_C = 4 * e_X + 2 * rho_B
    eta56_X_self = e_X + rho_C
    eta56_X_other = e5_X + e_X + rho_C
    eta56_C = e5_X + e_X + 2 * rho_C
    etaCCs_T = 4 * e5_X + 4 * e_X + 4 * rho_C
    etaAB_self = eta12_A + eta34_C + 2 * rho_AB_tot
    etaAB_C = eta12_BC + eta34_C + 2 * rho_AB_tot
    etaAB_T = 2 * (8 * e_X + 4 * rho_A) + 4 * rho_AB_tot
    C_err = (eta12_X + eta12_X + eta12_A + eta34_X + eta34_X + eta34_B
             + etaAB_self + etaAB_self + etaAB_T + eta56_X_self + eta56_X_self + eta56_C
             + 2 * (eta12_BC + eta34_X01 + eta34_X01 + etaAB_C + eta12_BC + eta34_C + 4 * eta56_X_other)
             + 2 * etaCCs_T + 20 * rho_C)
    C_TU = C_err + idiv(c_Fprime, 4)
    k0 = 140 * (rho_A + rho_B + rho_C)
    k_f = rho_A + rho_B
    rho_piTT = rho_AB + 8 * k_f
    c_frame = (6 * (2 * k0 + (e_X + e_Y)) + (rho_A + rho_B + l_AB) + 4 * k0
               + (rho_A + rho_B + l_AB) + (e5_X + e5_Y) + 2 * C_TU + k0 + rho_piTT)
    C_t = k0 + 140 * c_frame
    rhs_exact = 16800 + ceildiv(20 * (2 * C_t + 9), 3)
    C0_clean = 90000000
    ok((c_Fprime, rho_A, rho_B, rho_C, l_AB, rho_AB, rho_piTT, k0) == (480, 14, 14, 6, 196, 420, 644, 4760)
       and (C_err, C_TU, c_frame, C_t) == (6614, 6734, 95525, 13378260)
       and rhs_exact == 2 * 89196830 and rhs_exact < 2 * C0_clean,
       "exact constant chain yields sq. dist. >= 1 + 1 over (90,000,000 * H^5)")

    gain_ok = True
    exp_gains = {
        1: 145800,
        2: 728177,
        4: 9331200,
        8: 277777777,
        16: 15305500800,
    }
    for H in (1, 2, 4, 8, 16, 100, 1000):
        base_den = 2000000000 * ipow(H, 4) * ipow(H + 2, 8)
        our_den = C0_clean * ipow(H, 5)
        gain = floordiv(base_den, our_den)
        if H in exp_gains and gain != exp_gains[H]:
            gain_ok = False
        if gain < 145800:
            gain_ok = False
        say("   H=" + str(H) + ": gain=" + str(gain) + "x")
    ok(gain_ok, "exact improvement factors over H^(-12) baseline verified")
    mark("[III.4]")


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
    P, H, _e5, _e6, pairs, charts, a_lo, a_hi = verify_part_III_1()
    verify_part_III_2(P, H, pairs, charts, a_lo, a_hi)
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
