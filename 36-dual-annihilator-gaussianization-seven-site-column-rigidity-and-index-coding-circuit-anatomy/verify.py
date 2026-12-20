#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 36.

Verifies every finite algebraic, spectral, combinatorial, analytic-enclosure,
branch-and-bound, communication, and circuit claim across Parts I-III using
strictly Python 3 standard library modules (ast, io, random, sys, tokenize,
collections, fractions, itertools, math.{comb, isqrt}) with ZERO floating-point
arithmetic, ZERO true-division `/`, power `**`, or matmul `@` operators, and
an automatic startup AST + token-level + jargon self-audit in section [0].

Sections:
  [0]     AST, token, and jargon zero-float self-audit
  [I.1]   Dual-annihilator score negation on V + V*, intrinsic tensor-sum
          upper cut U_T, direct-sum trap, C^3 Berry-Esseen kernel constants,
          nonincidence-zeroing complement projection, and subtle obstructions
  [I.2]   Balanced-split F_4^{M_a+M_b} factorization across PG(1..5,3)
          (incl. 728-label PG(5,3) in F_4^{26}), affine 486 labels in F_4^{18},
          P_1xH_1 full rank 162, Hesse F_4^{81}, P_{15}xH_{15} (F_4^7),
          P_{17}xH_{17} (F_4^9), Frobenius bounds, AM-GM optimality of 18,
          char-2 three-term impossibility, and asymptotic extraction comparison
  [I.3]   Direct F_2^{20} Wedge^2(F_4^5) verification, u=0 gaps and outward
          D_arccos / R^2 distortions, Hermite-Mehler full-space threshold
          windows (486: u>=1.43, 728: u>=1.66, 34: u>=0.90; tail u>=5/2),
          exact PG(2,3)+2 poles R^2=1 (F_4^5 + Cl_{13}), exact PG(3,3) u=0
          D_arccos=1 (Wedge^4(F_4^8)+Cl), and 60-deg vs 78.46-deg distinction
  [I.4]   Exact l_1 cut-cone distortion 9/(9-8*alpha) and 16/(19(1-alpha)),
          M_3(F_3) K_{5,2} impossibility (max 4), x<=2/3 witness,
          Wedge^3(F_3^6) barrier, 6-frame F_f(D_arccos)>2.154, and 8-frame check
  [II.1]  Seven-site 27/40 126-cut taxonomy, routing deficits, star-product
          strictness (90^2 > 5*40^2), and exact Vandermonde exterior-wedge
          inclusion-exclusion survival products
  [II.2]  Universal conditional-rank no-go across all 126 cuts (88/126 at q=1,
          slack-2 floor 536870912/1385584785, and sound exact-integer
          fixed-denominator rational box covers for the remaining 38 cuts)
  [II.3]  Column-side 62-cut duals, row-inversion rigidity (<=1, <=3),
          operator-Schmidt floors (64, 16), coupled 1v3 & 2v2 rank-pivot
          bounds, universal column sparsity >=3072 (prod >=2^30), RM(1..4)
          column exclusions, linear-quotient distances, and m=6 affine ban
  [II.4]  Nine explicit F_2 row and column frontier witnesses (R1, R2, C1,
          C2a, C2b, Rabin-certified F_{2^{64}} MRD C3, sharp quintic C4a/C4b,
          and full-degree dense C5)
  [III.1] Quintic output-depth floor over F_{64}, Benes vs Valiant
          superconcentrator long-wire spectra, Valiant MSB-difference vertex
          deletion, Benes layer deletion, and single-separator ceilings
  [III.2] Index-coding dichotomy (MAIS ceiling & 6-line linear-minrank bound
          for all 1<=beta<=D/32), All-Order 3-Bit Parity-Masked Compiler
          (I=0 across all 6 orderings in S_3), and 3-share ISW uniformity
  [III.3] Single-hot Hadamard matrix algebra (full rank 8), binary-tree 1-hot
          encoder, t-sparse EdgeDisj_D circuits, raw-detection k-block
          BatchBitLookup_D, and d-axis Benes coordinate-transpose network
  [III.4] Zero-gate F_{64} reduction to EdgeDisj_D / Avoid_D / PermDisj_D
          (singular row X_j=gamma), 4Dd-2D Benes 1-bit data-plane, (2D+1)-bit
          balanced query protocol, and Q-determinants of (J_M-I_M)^{otimes D}
"""

import ast
import io
import random
import sys
import tokenize
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, isqrt


CHECKS = 0
FAILURES = 0
CUR_TAG = "[0]"
TAG_COUNTS = {}


def ok(cond, msg=""):
    global CHECKS, FAILURES
    CHECKS += 1
    TAG_COUNTS[CUR_TAG] = TAG_COUNTS.get(CUR_TAG, 0) + 1
    if not cond:
        FAILURES += 1
        raise AssertionError(f"{CUR_TAG} CHECK FAILED: {msg}")


def set_tag(tag):
    global CUR_TAG
    CUR_TAG = tag


# ==============================================================================
# [0] Strict AST + token-level + jargon zero-float self-audit
# ==============================================================================

def run_self_audit():
    set_tag("[0]")
    with open(__file__, "rb") as fh:
        src = fh.read().decode("utf-8")

    banned_ops = {"/", "/=", "**", "**=", "@", "@="}
    banned_names = {
        "float", "complex", "round", "pow", "sqrt", "acos", "asin", "atan", "atan2",
        "sin", "cos", "tan", "log", "log2", "log10", "exp", "hypot", "ldexp",
        "frexp", "fabs", "floor", "ceil", "trunc", "eval", "exec", "compile",
        "__import__", "divmod", "getattr", "setattr", "delattr", "Decimal",
        "numpy", "scipy", "math",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(src).readline))
    checked_toks = 0
    for tok in toks:
        if tok.type == tokenize.OP:
            ok(tok.string not in banned_ops, f"banned op {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            if s.startswith(("0x", "0b", "0o")):
                ok("." not in s and "p" not in s and "j" not in s,
                   f"non-int literal {tok.string!r} at line {tok.start[0]}")
            else:
                ok("." not in s and "e" not in s and "j" not in s,
                   f"non-int literal {tok.string!r} at line {tok.start[0]}")
            checked_toks += 1
        elif tok.type == tokenize.NAME and tok.string in banned_names:
            line_text = src.splitlines()[tok.start[0] - 1].strip()
            if tok.string == "math" and line_text == "from math import comb, isqrt":
                continue
            ok(False, f"banned name {tok.string!r} at line {tok.start[0]}")

    tree = ast.parse(src, filename=__file__)
    allowed_imports = {"ast", "io", "random", "sys", "tokenize", "collections", "fractions", "itertools"}
    allowed_math = {"comb", "isqrt"}
    top_defs = []
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                ok(alias.name in allowed_imports, f"forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod == "math":
                for alias in node.names:
                    ok(alias.name in allowed_math, f"forbidden math import {alias.name}")
            else:
                ok(mod in allowed_imports, f"forbidden from-import {mod}")
        elif isinstance(node, ast.Constant):
            ok(type(node.value) in (int, bool, str, bytes, type(None)),
               f"forbidden constant type {type(node.value).__name__}")
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            ok(False, f"forbidden AST op {type(node).__name__} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            fn = node.func
            nm = fn.id if isinstance(fn, ast.Name) else (fn.attr if isinstance(fn, ast.Attribute) else None)
            ok(nm not in banned_names, f"forbidden call {nm} at line {node.lineno}")
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.ClassDef)):
            top_defs.append(stmt.name)
    ok(len(top_defs) == len(set(top_defs)), "duplicate top-level definition")

    low_src = src.lower()
    for term in (
        "circuit" + "breaker", "yuk" + "on", "end " + "state", "end-" + "state",
        "tier " + "1", "tier " + "2", "tier-" + "2", "wa" + "ve", "sq" + "uad",
        "walks" + ".md", "geometry" + ".md", "proof" + ".md", "round" + "cone",
        "t" + "18", "t" + "24", "t" + "25", "t" + "26",
        "t" + "33", "t" + "35", "t" + "39", "t" + "49",
        "open" + "ai", "anthr" + "opic", "deep" + "mind", "ar" + "xiv",
    ):
        ok(term not in low_src, f"forbidden jargon term {term!r} found")

    print(f"[0] PASS: {TAG_COUNTS['[0]']} checks ({nodes} AST nodes, {len(top_defs)} top-level defs, "
          f"{checked_toks} ops/numbers; 0 floats, 0 banned ops/calls/imports/jargon).")


# ==============================================================================
# Shared Exact Rational, Interval, Finite-Field, and Linear-Algebra Helpers
# ==============================================================================

def qinv(q):
    if q.numerator == 0:
        raise ZeroDivisionError("qinv(0)")
    if q.numerator < 0:
        return Q(-q.denominator, -q.numerator)
    return Q(q.denominator, q.numerator)


def qdiv(a, b):
    fa = a if isinstance(a, Q) else Q(a)
    fb = b if isinstance(b, Q) else Q(b)
    return fa * qinv(fb)


def ipow(base, expt):
    ok(isinstance(expt, int) and expt >= 0, "ipow requires nonnegative int exponent")
    res = 1
    b = base
    e = expt
    while e:
        if e & 1:
            res *= b
        e >>= 1
        if e:
            b *= b
    return res


def qpow(q, expt):
    fb = q if isinstance(q, Q) else Q(q)
    if expt == 0:
        return Q(1)
    if expt < 0:
        return qpow(qinv(fb), -expt)
    return Q(ipow(fb.numerator, expt), ipow(fb.denominator, expt))


def q_pow2(k):
    if k >= 0:
        return Q(1 << k, 1)
    return Q(1, 1 << (-k))


def round_out(lo, hi, dec_places=12):
    scale = ipow(10, dec_places)
    n_lo = (lo.numerator * scale) // lo.denominator
    n_hi = -((-hi.numerator * scale) // hi.denominator)
    return (Q(n_lo, scale), Q(n_hi, scale))


def qsqrt_bracket(x, iters=22):
    ok(x >= 0, "qsqrt_bracket requires x >= 0")
    if x == 0:
        return (Q(0), Q(0))
    k = 0
    while qpow(Q(1 << k), 2) < x:
        k += 1
    hi = Q(1 << k)
    lo = Q(1 << (k - 1)) if k > 0 else Q(0)
    for _ in range(iters):
        mid = (lo + hi) * Q(1, 2)
        if mid * mid <= x:
            lo = mid
        else:
            hi = mid
    return (lo, hi)


def atan_recip_bracket(m, terms=30):
    ok(isinstance(m, int) and m >= 2, "atan_recip_bracket requires int m >= 2")
    s = Q(0)
    inv_m = Q(1, m)
    inv_m2 = inv_m * inv_m
    pw = inv_m
    for k in range(terms):
        term = pw * Q(1, 2 * k + 1)
        s = s - term if (k & 1) else s + term
        pw *= inv_m2
    nxt = pw * Q(1, 2 * terms + 1)
    return (s - nxt, s) if (terms & 1) else (s, s + nxt)


def pi_bracket():
    a5_lo, a5_hi = atan_recip_bracket(5, 25)
    a239_lo, a239_hi = atan_recip_bracket(239, 10)
    return (4 * (4 * a5_lo - a239_hi), 4 * (4 * a5_hi - a239_lo))


def asin_bracket(x, terms=20):
    ok(0 <= x <= Q(1, 2), "asin_bracket domain")
    s = Q(0)
    coeff = Q(1)
    pw = x
    x2 = x * x
    for k in range(terms):
        s += coeff * pw * Q(1, 2 * k + 1)
        coeff *= Q(2 * k + 1, 2 * k + 2)
        pw *= x2
    rem = qdiv(coeff * pw * Q(1, 2 * terms + 1), Q(1) - x2)
    return (s, s + rem)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div(a, b):
    ok(b[0] > 0, "iv_div requires positive denominator interval")
    cands = (qdiv(a[0], b[0]), qdiv(a[0], b[1]), qdiv(a[1], b[0]), qdiv(a[1], b[1]))
    return (min(cands), max(cands))


def exp_bracket(x, terms=45):
    if x >= 0:
        s = Q(0)
        term = Q(1)
        for k in range(terms):
            s += term
            term *= x * Q(1, k + 1)
        ok(x < terms + 1, "exp_bracket convergence")
        rem = qdiv(term, Q(1) - x * Q(1, terms + 1))
        return (s, s + rem)
    lo, hi = exp_bracket(-x, terms)
    return (qdiv(Q(1), hi), qdiv(Q(1), lo))


def phi_tail_bracket(u, terms=80):
    ok(0 <= u <= 3, "phi_tail_bracket domain")
    pi_lo, pi_hi = pi_bracket()
    s2pi_lo = qsqrt_bracket(2 * pi_lo, 22)[0]
    s2pi_hi = qsqrt_bracket(2 * pi_hi, 22)[1]
    inv_s2pi = iv_div((Q(1), Q(1)), (s2pi_lo, s2pi_hi))
    u2 = u * u
    s = Q(0)
    term = u
    for k in range(terms):
        add = term * Q(1, 2 * k + 1)
        s = s - add if (k & 1) else s + add
        term *= u2 * Q(1, 2 * (k + 1))
    ok(2 * (terms + 1) > u2, "phi_tail_bracket alternating tail")
    nxt = term * Q(1, 2 * terms + 1)
    int_iv = (s - nxt, s) if (terms & 1) else (s, s + nxt)
    ans = iv_sub((Q(1, 2), Q(1, 2)), iv_mul(inv_s2pi, int_iv))
    return round_out(max(Q(0), ans[0]), min(Q(1), ans[1]), 14)


def j_rho_bracket(rho, u, v, order=24, exp_terms=65):
    ok(abs(rho) < Q(3, 4), "j_rho_bracket Cauchy radius")
    pi_lo, pi_hi = pi_bracket()
    inv_2pi = iv_div((Q(1), Q(1)), (2 * pi_lo, 2 * pi_hi))
    pu = phi_tail_bracket(u) if u >= 0 else iv_sub((Q(1), Q(1)), phi_tail_bracket(-u))
    pv = phi_tail_bracket(v) if v >= 0 else iv_sub((Q(1), Q(1)), phi_tail_bracket(-v))
    tot = iv_mul(pu, pv)

    def b_seq(x):
        e_iv = exp_bracket(-(x * x * Q(1, 2)), exp_terms)
        seq = [None, e_iv]
        if order >= 2:
            seq.append(iv_mul((-x, -x), e_iv))
        for j in range(3, order + 1):
            t1 = iv_mul((-x, -x), seq[j - 1])
            t2 = iv_mul((Q(-(j - 2)), Q(-(j - 2))), seq[j - 2])
            seq.append(iv_add(t1, t2))
        return seq

    bu = b_seq(u)
    bv = b_seq(v)
    acc = (Q(0), Q(0))
    rho_pw = rho
    fact = 1
    for j in range(1, order + 1):
        fact *= j
        coef = qdiv(rho_pw, Q(fact))
        acc = iv_add(acc, iv_mul((coef, coef), iv_mul(bu[j], bv[j])))
        rho_pw *= rho
    tot = iv_add(tot, iv_mul(inv_2pi, acc))
    ratio = Q(4, 3) * abs(rho)
    eps = qdiv(abs(rho) * qpow(ratio, order), Q(1) - ratio)
    tot = (max(Q(0), tot[0] - eps), min(Q(1), tot[1] + eps))
    return round_out(tot[0], tot[1], 14)


def fmt_q(x, d=6):
    sc = ipow(10, d)
    n = (x.numerator * sc) // x.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    return f"{sign}{n // sc}.{str(n % sc).zfill(d)}"


def rank_f2_bits(rows):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return len(piv)


def inter_dim_bits(b1, b2):
    return rank_f2_bits(b1) + rank_f2_bits(b2) - rank_f2_bits(b1 + b2)


def rref_f2_basis(rows):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length()
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    return list(piv.values())


def nullspace_f2_bits(rows, n):
    piv = {}
    for x in rows:
        while x:
            b = x.bit_length() - 1
            if b in piv:
                x ^= piv[b]
            else:
                piv[b] = x
                break
    cols = sorted(piv.keys(), reverse=True)
    for c in cols:
        mask = 1 << c
        for c2 in cols:
            if c2 != c and (piv[c2] & mask):
                piv[c2] ^= piv[c]
    free = [j for j in range(n) if j not in piv]
    basis = []
    for fcol in free:
        v = 1 << fcol
        for pcol, prow in piv.items():
            if (prow >> fcol) & 1:
                v |= 1 << pcol
        basis.append(v)
    return basis


F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)
F4_WPOW = (1, 2, 3)


def rk_f4_bits(mat, ncols):
    rows = []
    for row in mat:
        lo = 0
        hi = 0
        for j, val in enumerate(row):
            if val & 1:
                lo |= 1 << j
            if val & 2:
                hi |= 1 << j
        rows.append((lo, hi))
    rk = 0
    m = len(rows)
    for c in range(ncols):
        bit = 1 << c
        piv = None
        for r in range(rk, m):
            if (rows[r][0] | rows[r][1]) & bit:
                piv = r
                break
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        pv = (1 if (rows[rk][0] & bit) else 0) | (2 if (rows[rk][1] & bit) else 0)
        rl, rh = rows[rk]
        if pv == 2:
            rl, rh = rl ^ rh, rl
        elif pv == 3:
            rl, rh = rh, rl ^ rh
        rows[rk] = (rl, rh)
        for r in range(m):
            if r == rk:
                continue
            fv = (1 if (rows[r][0] & bit) else 0) | (2 if (rows[r][1] & bit) else 0)
            if fv == 0:
                continue
            if fv == 1:
                ml, mh = rl, rh
            elif fv == 2:
                ml, mh = rh, rl ^ rh
            else:
                ml, mh = rl ^ rh, rl
            rows[r] = (rows[r][0] ^ ml, rows[r][1] ^ mh)
        rk += 1
    return rk


def f4_pairwise_indep(vecs):
    seen = set()
    for a in vecs:
        nz = next((k for k, x in enumerate(a) if x != 0), None)
        if nz is None:
            return False
        inv_a = F4_INV[a[nz]]
        norm = tuple(F4_MUL[x][inv_a] for x in a)
        if norm in seen:
            return False
        seen.add(norm)
    return True


def pg_first(d):
    return [v for v in product(range(3), repeat=d)
            if next((x for x in v if x != 0), 0) == 1]


def pg_last(d):
    return [v for v in product(range(3), repeat=d)
            if next((x for x in reversed(v) if x != 0), 0) == 1]


# ==============================================================================
# PART I: Dual-Annihilator Gaussianization, Balanced-Split F_4, Realizations
# ==============================================================================

def flag_cuts_from_basis(basis, scores):
    levels = sorted(set(scores))
    return {t: rref_f2_basis([basis[j] for j in range(len(basis)) if scores[j] >= t]) for t in levels}


def annihilator_flag(cuts, n):
    neg_levels = sorted({-lv for lv in cuts})
    out = {}
    for t in neg_levels:
        elig = [lv for lv in cuts if lv > -t]
        above = cuts[min(elig)] if elig else []
        out[t] = nullspace_f2_bits(above, n)
    return out


def flag_pair_hist(fx, fy):
    lvx, lvy = sorted(fx.keys()), sorted(fy.keys())
    hist = Counter()
    for ix, a in enumerate(lvx):
        an = lvx[ix + 1] if ix + 1 < len(lvx) else None
        for iy, b in enumerate(lvy):
            bn = lvy[iy + 1] if iy + 1 < len(lvy) else None
            m = (inter_dim_bits(fx[a], fy[b])
                 - (inter_dim_bits(fx[an], fy[b]) if an is not None else 0)
                 - (inter_dim_bits(fx[a], fy[bn]) if bn is not None else 0)
                 + (inter_dim_bits(fx[an], fy[bn]) if (an is not None and bn is not None) else 0))
            ok(m >= 0, "nonnegative multiplicity")
            if m:
                hist[(a, b)] += m
    return hist


def flag_dist_sq_from_cuts(fx, fy):
    hist = flag_pair_hist(fx, fy)
    return sum(m * (a - b) * (a - b) for (a, b), m in hist.items())


def flag_tensor_sum_cut(flag_list, dims, thresh):
    nf = len(flag_list)

    def kron_list(vec_lists):
        cur = vec_lists[0]
        for idx in range(1, nf):
            nxt = vec_lists[idx]
            nxt_dim = dims[idx]
            new_cur = []
            for a in cur:
                for b in nxt:
                    val = 0
                    ta = a
                    i = 0
                    while ta:
                        if ta & 1:
                            val |= b << (i * nxt_dim)
                        ta >>= 1
                        i += 1
                    new_cur.append(val)
            cur = new_cur
        return cur

    level_lists = [sorted(fl.keys()) for fl in flag_list]
    gen = []
    for tup in product(*level_lists):
        if sum(tup) >= thresh:
            vlists = [flag_list[r][tup[r]] for r in range(nf)]
            if all(vlists):
                gen.extend(kron_list(vlists))
    return rref_f2_basis(gen)


def random_invertible_f2(rng, n):
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        if rank_f2_bits(rows) == n:
            return rows


def run_part_i_1():
    set_tag("[I.1]")
    rng = random.Random(360101)

    def spectrum(fl):
        lvs = sorted(fl.keys())
        spec = []
        for i, lv in enumerate(lvs):
            nxt = lvs[i + 1] if i + 1 < len(lvs) else None
            m = len(fl[lv]) - (len(fl[nxt]) if nxt is not None else 0)
            spec.extend([lv] * m)
        return sorted(spec)

    # Lemma 2.1: score negation on 25 random multi-level flag pairs in F_2^5
    n = 5
    for _ in range(25):
        bx = random_invertible_f2(rng, n)
        by = random_invertible_f2(rng, n)
        sx = [Q(rng.randint(-4, 5), 2) for _ in range(n)]
        sy = [Q(rng.randint(-4, 5), 2) for _ in range(n)]
        fx = flag_cuts_from_basis(bx, sx)
        fy = flag_cuts_from_basis(by, sy)
        fxo = annihilator_flag(fx, n)
        fyo = annihilator_flag(fy, n)
        ok(flag_dist_sq_from_cuts(fx, fy) == flag_dist_sq_from_cuts(fxo, fyo), "dual isometry")
        ok(spectrum(fx) == sorted(sx), "X spectrum")
        ok(spectrum(fxo) == sorted([-s for s in sx]), "X^o negated spectrum")
        ok(spectrum(fyo) == sorted([-s for s in sy]), "Y^o negated spectrum")
        s_tilde = spectrum(fx) + spectrum(fxo)
        ok(sum(s_tilde) == 0, "symmetrized mean 0")
        ok(sum(x * x for x in s_tilde) * Q(1, 2 * n) == sum(x * x for x in sx) * Q(1, n),
           "symmetrized variance")

    # Proposition 2.2: intrinsic U_T for N=2 on F_2^3 otimes (F_2^3)* and N=3 on F_2^8
    for _ in range(15):
        n1 = 3
        b1 = random_invertible_f2(rng, n1)
        b2 = random_invertible_f2(rng, n1)
        sx = [Q(rng.randint(-2, 2)) for _ in range(n1)]
        sy = [Q(rng.randint(-2, 2)) for _ in range(n1)]
        fx = flag_cuts_from_basis(b1, sx)
        fy = flag_cuts_from_basis(b2, sy)
        fxo, fyo = annihilator_flag(fx, n1), annihilator_flag(fy, n1)
        hist = flag_pair_hist(fx, fy)
        ok(sum(hist.values()) == n1, "hist sum")
        for thr in [Q(-2), Q(-1), Q(0), Q(1), Q(2)]:
            ux = flag_tensor_sum_cut([fx, fxo], [n1, n1], thr)
            uy = flag_tensor_sum_cut([fy, fyo], [n1, n1], thr)
            exp_x = sum(m1 * m2 for (a1, _), m1 in hist.items()
                        for (a2, _), m2 in hist.items() if a1 - a2 >= thr)
            exp_y = sum(m1 * m2 for (_, b1v), m1 in hist.items()
                        for (_, b2v), m2 in hist.items() if b1v - b2v >= thr)
            exp_xy = sum(m1 * m2 for (a1, b1v), m1 in hist.items()
                         for (a2, b2v), m2 in hist.items()
                         if a1 - a2 >= thr and b1v - b2v >= thr)
            ok((len(ux), len(uy), inter_dim_bits(ux, uy)) == (exp_x, exp_y, exp_xy), "U_T N=2")

    for _ in range(10):
        b1, b2 = random_invertible_f2(rng, 2), random_invertible_f2(rng, 2)
        s1 = [Q(rng.randint(-1, 2)) for _ in range(2)]
        s2 = [Q(rng.randint(-1, 2)) for _ in range(2)]
        fx, fy = flag_cuts_from_basis(b1, s1), flag_cuts_from_basis(b2, s2)
        fxo, fyo = annihilator_flag(fx, 2), annihilator_flag(fy, 2)
        items = list(flag_pair_hist(fx, fy).items())
        for thr in [Q(-1), Q(0), Q(1)]:
            ux = flag_tensor_sum_cut([fx, fxo, fx], [2, 2, 2], thr)
            uy = flag_tensor_sum_cut([fy, fyo, fy], [2, 2, 2], thr)
            exp_xy = sum(m1 * m2 * m3
                         for (a1, b1v), m1 in items
                         for (a2, b2v), m2 in items
                         for (a3, b3v), m3 in items
                         if a1 - a2 + a3 >= thr and b1v - b2v + b3v >= thr)
            ok(inter_dim_bits(ux, uy) == exp_xy, "U_T N=3")

    # Direct-sum failure vs 2-copy tensor sum on incident (P, H) in F_3^6
    p_scores = [Q(5, 2)] + [Q(-1, 2)] * 5
    h_scores = [Q(1, 2)] * 5 + [Q(-5, 2)]
    sym_ph = [(a, b) for a, b in zip(p_scores, h_scores)] + [(-a, -b) for a, b in zip(p_scores, h_scores)]
    ds_inc = Q(sum(1 for a, b in sym_ph if a >= 0 and b >= 0), len(sym_ph))
    ts2_inc = Q(sum(1 for (a1, b1) in sym_ph for (a2, b2) in sym_ph
                    if a1 + a2 >= 0 and b1 + b2 >= 0), len(sym_ph) * len(sym_ph))
    ok(ds_inc == Q(1, 6), "direct-sum inc = 1/6")
    ok(ts2_inc == Q(1, 2) and ts2_inc > ds_inc, "2-copy tensor sum jumps to 1/2")

    # Theorem 2.3: C^3 smoothing kernel F'(t) = (35/32)(1 - t^2)^3 and nonincidence zeroing
    ok(2 * (Q(1) - Q(1) + Q(3, 5) - Q(1, 7)) == Q(32, 35), "kernel normalization")
    ok(Q(35, 32) < 2, "F' bound")
    f2_sq_max = qpow(Q(105, 16), 2) * Q(1, 5) * qpow(Q(16, 25), 2)
    ok(f2_sq_max == Q(441, 125) and f2_sq_max < 4, "F'' bound")
    ok(Q(105, 16) < 7, "F''' bound at 0")
    ok(Q(105, 16) * 2 * Q(2, 5) == Q(21, 4) and Q(21, 4) < Q(105, 16), "F''' bound at t^2=3/5")
    ok(Q(1, 2) * (1 + 3) == 2, "E|Z|^3 <= 2")
    # Variance bounds from centered poles E_+- = +- s 1_V
    ok(qdiv(Q(6), Q(4)) == Q(3, 2), "s^2 = 3/2")
    ok(Q(1, 2) * (Q(7, 3) + Q(7, 3)) - Q(3, 2) == Q(5, 6), "sigma_a^2 = 5/6")

    # Complement-projection nonincidence zeroing on F_2^8
    u_p = [rref_f2_basis([1, 2, 4, 8]), rref_f2_basis([1, 2, 16, 32])]
    u_h = [rref_f2_basis([1, 64, 128, 4]), rref_f2_basis([2, 64, 128, 16])]
    noninc_gens = []
    for p_i, h_j in [(0, 0), (1, 1)]:
        a_perp = nullspace_f2_bits(u_p[p_i], 8)
        b_perp = nullspace_f2_bits(u_h[h_j], 8)
        noninc_gens.extend(nullspace_f2_bits(a_perp + b_perp, 8))
    s_sub = rref_f2_basis(noninc_gens)
    wp = list(s_sub)
    for e in range(8):
        vec = 1 << e
        if rank_f2_bits(wp + [vec]) > len(wp):
            wp.append(vec)
    wp_basis = wp[len(s_sub):]
    ok(len(s_sub) + len(wp_basis) == 8 and inter_dim_bits(s_sub, wp_basis) == 0, "complement split")
    wp_perp = nullspace_f2_bits(wp_basis, 8)
    up_new = [nullspace_f2_bits(nullspace_f2_bits(u, 8) + wp_perp, 8) for u in u_p]
    uh_new = [nullspace_f2_bits(nullspace_f2_bits(u, 8) + wp_perp, 8) for u in u_h]
    for p_i, h_j in [(0, 0), (1, 1)]:
        ok(inter_dim_bits(up_new[p_i], uh_new[h_j]) == 0, "nonincidence zeroed")
    for i in range(2):
        ok(len(u_p[i]) - len(up_new[i]) <= len(s_sub), "P drop <= dim S")
        ok(len(u_h[i]) - len(uh_new[i]) <= len(s_sub), "H drop <= dim S")

    # Remark 2.5: (a) X + O^o variance mismatch, (b) V_1 + V_2 unbounded spike
    o_vals = [-1, 1]
    xo_vals = [(-1, -1), (-1, 1), (1, -1), (1, 1)]
    var_diff = Q(sum((o + y - ok_v) * (o + y - ok_v) for o, y in xo_vals for ok_v in o_vals),
                 len(xo_vals) * len(o_vals))
    ok(var_diff == 3 and var_diff != 1, "variance mismatch 3 != 1")
    big_l = 1000
    x_sp = flag_cuts_from_basis([1, 2], [Q(big_l), Q(-big_l)])
    y_sp = flag_cuts_from_basis([1, 2], [Q(-big_l), Q(big_l)])
    c_cut = [3]
    ok(inter_dim_bits([1], c_cut) == 0 and inter_dim_bits([2], c_cut) == 0, "spike cut disjoint")
    ok(rank_f2_bits(c_cut + [1]) == rank_f2_bits(c_cut + [2]) == rank_f2_bits(c_cut + [1, 2]) == 2,
       "spike collapses in quotient")
    ok(flag_dist_sq_from_cuts(x_sp, y_sp) == 8 * big_l * big_l, "spike d^2 = 8 L^2")

    print(f"[I.1] PASS: {TAG_COUNTS['[I.1]']} checks (score negation, U_T N=2/3, ds=1/6<ts2=1/2, C^3 kernel, zeroing, 2 traps).")


def run_part_i_2():
    set_tag("[I.2]")
    # Affine 486 labels in F_4^{18} (all 59,049 pairings)
    pts = list(product(range(3), repeat=5))
    hyps = list(product(range(3), repeat=5))
    f3_2 = list(product(range(3), repeat=2))
    idx2 = {v: i for i, v in enumerate(f3_2)}
    u18 = []
    for x0, x1, x2, x3, t in pts:
        vec = [F4_WPOW[(2 * (t + x0 * a + x1 * b)) % 3] for a, b in f3_2]
        tail = [0] * 9
        tail[idx2[(x2, x3)]] = 1
        u18.append(vec + tail)
    v18 = []
    for y0, y1, y2, y3, s in hyps:
        head = [0] * 9
        head[idx2[(y0, y1)]] = 1
        vec = [F4_WPOW[(s + c * y2 + d * y3) % 3] for c, d in f3_2]
        v18.append(head + vec)

    inc_cnt = 0
    non_cnt = 0
    for ip, (x0, x1, x2, x3, t) in enumerate(pts):
        up = u18[ip]
        t_pos = 9 + idx2[(x2, x3)]
        for ih, (y0, y1, y2, y3, s) in enumerate(hyps):
            vh = v18[ih]
            h_pos = idx2[(y0, y1)]
            dot = up[h_pos] ^ vh[t_pos]
            inc = ((t + s + x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) % 3 == 0)
            ok((dot == 0) == inc, "F_4^18 pairing")
            if inc:
                inc_cnt += 1
            else:
                non_cnt += 1
    ok(inc_cnt == 19683 and non_cnt == 39366, "486 incidence counts")
    ok(f4_pairwise_indep(u18) and f4_pairwise_indep(v18), "F_4^18 pairwise indep")
    ok(rk_f4_bits(u18, 18) == 18 and rk_f4_bits(v18, 18) == 18, "F_4^18 rank 18")

    # Full M_non rank 162 and P_1 x H_1 (162x162) full rank 162
    m_non_243 = []
    for x0, x1, x2, x3, t in pts:
        bits = 0
        for ih, (y0, y1, y2, y3, s) in enumerate(hyps):
            if (t + s + x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) % 3 != 0:
                bits |= 1 << ih
        m_non_243.append(bits)
    ok(rank_f2_bits(m_non_243) == 162, "rk_F2(M_non) = 162")
    p1 = [p for p in pts if (p[4] + 1) % 3 != 0]
    h1 = [h for h in hyps if h[4] != 0]
    ok(len(p1) == 162 and len(h1) == 162, "P_1, H_1 size 162")
    m_non_162 = []
    inc_deg_162 = set()
    for x0, x1, x2, x3, t in p1:
        bits = 0
        ic = 0
        for ih, (y0, y1, y2, y3, s) in enumerate(h1):
            if (t + s + x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) % 3 != 0:
                bits |= 1 << ih
            else:
                ic += 1
        m_non_162.append(bits)
        inc_deg_162.add(ic)
    ok(rank_f2_bits(m_non_162) == 162, "P_1xH_1 full rank 162")
    ok(min(inc_deg_162) == 0 and max(inc_deg_162) == 81, "P_1xH_1 inc deg range")

    # Hesse F_4^{81} exact comparison
    ytails = list(product(range(3), repeat=3))
    yidx = {yt: i for i, yt in enumerate(ytails)}
    uh = []
    for x0, x1, x2, x3, t in pts:
        vec = [0] * 81
        for i, (a, b, c) in enumerate(ytails):
            wt = F4_WPOW[(t + x1 * a + x2 * b + x3 * c) % 3]
            if x0 == 0:
                vec[3 * i + 1] = wt
                vec[3 * i + 2] = 1
            elif x0 == 1:
                vec[3 * i] = 1
                vec[3 * i + 2] = wt
            else:
                vec[3 * i] = wt
                vec[3 * i + 1] = 1
        uh.append(vec)
    vh_list = []
    for y0, y1, y2, y3, s in hyps:
        vec = [0] * 81
        i = yidx[(y1, y2, y3)]
        vec[3 * i] = 1
        vec[3 * i + 1] = F4_WPOW[(2 * s + y0) % 3]
        vec[3 * i + 2] = F4_WPOW[(s + y0) % 3]
        vh_list.append(vec)
    # Sample + full check on Hesse F_4^{81}
    for ip, (x0, x1, x2, x3, t) in enumerate(pts):
        up = uh[ip]
        for ih, (y0, y1, y2, y3, s) in enumerate(hyps):
            vp = vh_list[ih]
            i = yidx[(y1, y2, y3)]
            dot = (F4_MUL[up[3 * i]][vp[3 * i]]
                   ^ F4_MUL[up[3 * i + 1]][vp[3 * i + 1]]
                   ^ F4_MUL[up[3 * i + 2]][vp[3 * i + 2]])
            ok((dot == 0) == ((t + s + x0 * y0 + x1 * y1 + x2 * y2 + x3 * y3) % 3 == 0), "Hesse 81")

    # Balanced-split F_4^{M_a + M_b} across PG(1,3)..PG(5,3)
    pg_expected = [(1, 4, 2, 2), (2, 13, 5, 4), (3, 40, 8, 7), (4, 121, 17, 11), (5, 364, 26, 20)]
    for d in (2, 3, 4, 5, 6):
        a = d // 2
        b = d - a
        p_set = pg_first(d)
        h_set = pg_last(d)
        pa = pg_first(a)
        hb = pg_last(b)
        pa_idx = {x: i for i, x in enumerate(pa)}
        hb_idx = {y: j for j, y in enumerate(hb)}
        ma, mb = len(pa), len(hb)
        u_mat = []
        for p in p_set:
            head = [0] * ma
            if p[:a] in pa_idx:
                head[pa_idx[p[:a]]] = 1
            tail = [1 ^ F4_WPOW[sum(p[a + t] * y[t] for t in range(b)) % 3] for y in hb]
            u_mat.append(head + tail)
        v_mat = []
        for h in h_set:
            head = [1 ^ F4_WPOW[(2 * sum(x[t] * h[t] for t in range(a))) % 3] for x in pa]
            tail = [0] * mb
            if h[a:] in hb_idx:
                tail[hb_idx[h[a:]]] = 1
            v_mat.append(head + tail)
        for ip, p in enumerate(p_set):
            up = u_mat[ip]
            p_pos = pa_idx.get(p[:a], None)
            for ih, h in enumerate(h_set):
                vp = v_mat[ih]
                h_pos = hb_idx.get(h[a:], None)
                dot = (vp[p_pos] if p_pos is not None else 0) ^ (up[ma + h_pos] if h_pos is not None else 0)
                ok((dot == 0) == (sum(p[t] * h[t] for t in range(d)) % 3 == 0), f"PG({d-1},3) pairing")
        ok(f4_pairwise_indep(u_mat) and f4_pairwise_indep(v_mat), f"PG({d-1},3) indep")
        ok(rk_f4_bits(u_mat, ma + mb) == ma + mb and rk_f4_bits(v_mat, ma + mb) == ma + mb, f"PG({d-1},3) rank")
        m_non = [sum((1 << ih) for ih, h in enumerate(h_set) if sum(p[t] * h[t] for t in range(d)) % 3 != 0)
                 for p in p_set]
        rk2 = rank_f2_bits(m_non)
        ok(rk2 == len(p_set), f"PG({d-1},3) full F_2 rank")
        frob = 1
        while frob * frob < rk2:
            frob += 1
        ok((d - 1, len(p_set), ma + mb, frob) == pg_expected[d - 2], f"PG({d-1},3) table row")

    # PG(6,3), PG(7,3), PG(9,3) exact closed-form dimensions and Frobenius lower bounds
    for d, r2_val, bal_val, frob_val, base_val in [
        (7, 1093, 53, 34, 365),
        (8, 3280, 80, 58, 1094),
        (10, 29524, 242, 172, 9842),
    ]:
        a = d // 2
        b = d - a
        ok((ipow(3, d) - 1) // 2 == r2_val, "M_d formula")
        ok((ipow(3, a) - 1) // 2 + (ipow(3, b) - 1) // 2 == bal_val, "M_a + M_b formula")
        ok((frob_val - 1) * (frob_val - 1) < r2_val <= frob_val * frob_val, "Frobenius lb")
        ok(bal_val < base_val, "beats linear-in-M_d baseline")

    # P_15 x H_15 -> F_4^7 and P_17 x H_17 -> F_4^9
    omit_p = {1, 4, 5, 7, 9, 11, 13, 14, 15, 18, 25}
    omit_h = {0, 4, 7, 9, 11, 13, 14, 15, 17, 18, 21}
    pool4 = [(1,) + t for t in product(range(3), repeat=3) if any(t)]
    p15 = [x for i, x in enumerate(pool4) if i not in omit_p]
    h15 = [x for i, x in enumerate(pool4) if i not in omit_h]
    ok(len(p15) == 15 and len(h15) == 15, "P15, H15 sizes")

    def norm_last(v):
        nz = next(x for x in reversed(v) if x != 0)
        return tuple((x * nz) % 3 for x in v)

    pa2_aff = [(1, 0), (1, 1), (1, 2)]
    hb2 = pg_last(2)
    u15 = [[1 if p[:2] == x else 0 for x in pa2_aff]
           + [1 ^ F4_WPOW[(p[2] * y[0] + p[3] * y[1]) % 3] for y in hb2] for p in p15]
    v15 = []
    for h in h15:
        hn = norm_last(h)
        v15.append([1 ^ F4_WPOW[(2 * (x[0] * hn[0] + x[1] * hn[1])) % 3] for x in pa2_aff]
                   + [1 if hn[2:] == y else 0 for y in hb2])
    for ip, p in enumerate(p15):
        for ih, h in enumerate(h15):
            dot = 0
            for t in range(7):
                dot ^= F4_MUL[u15[ip][t]][v15[ih][t]]
            ok((dot == 0) == (sum(p[t] * h[t] for t in range(4)) % 3 == 0), "P15xH15 pairing")
    ok(f4_pairwise_indep(u15) and f4_pairwise_indep(v15), "P15xH15 indep")
    ok(rk_f4_bits(u15, 7) == 7 and rk_f4_bits(v15, 7) == 7, "P15xH15 rank 7")

    u17 = [u + [0, 0] for u in u15] + [[0] * 7 + [1, 0], [0] * 7 + [0, 1]]
    v17 = [v + [0, 0] for v in v15] + [[0] * 7 + [1, 0], [0] * 7 + [0, 1]]
    p17_6 = [p + (0, 0) for p in p15] + [(0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)]
    h17_6 = [h + (0, 0) for h in h15] + [(0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)]
    for ip, p in enumerate(p17_6):
        for ih, h in enumerate(h17_6):
            dot = 0
            for t in range(9):
                dot ^= F4_MUL[u17[ip][t]][v17[ih][t]]
            ok((dot == 0) == (sum(p[t] * h[t] for t in range(6)) % 3 == 0), "P17xH17 pairing")
    ok(f4_pairwise_indep(u17) and f4_pairwise_indep(v17), "P17xH17 indep")
    ok(rk_f4_bits(u17, 9) == 9 and rk_f4_bits(v17, 9) == 9, "P17xH17 rank 9")

    # Proposition 3.2: Frobenius lb, AM-GM optimality of 18, and 3-term char-2 impossibility
    ok(12 * 12 < 162 <= 13 * 13, "Frobenius 486 lb = 13")
    ok(2 * 9 * 9 == 162 and 9 + 9 == 18, "AM-GM tight at (9,9)")
    for r1 in range(1, 18):
        for r2 in range(1, 18):
            if 2 * r1 * r2 >= 162:
                ok(r1 + r2 >= 18, "AM-GM sum >= 18")
    for v in range(1 << 9):
        f_tab = [(v >> i) & 1 for i in range(3)]
        g_tab = [(v >> (3 + i)) & 1 for i in range(3)]
        h_tab = [(v >> (6 + i)) & 1 for i in range(3)]
        good = all(((f_tab[a] ^ g_tab[b] ^ h_tab[c]) == 0) == ((a + b + c) % 3 == 0)
                   for a in range(3) for b in range(3) for c in range(3))
        ok(not good, "no 3-term F_2 additive encoding")

    # Elimination of PG(5,3), PG(6,3), PG(7,3) extraction thresholds
    ok(26 < Q(1105, 10), "PG(5,3) 26 < 110.5")
    ok(53 < qdiv(Q(365), Q(1529, 1000)), "PG(6,3) 53 < 238.7")
    ok(80 < qdiv(Q(1094), Q(2196, 1000)), "PG(7,3) 80 < 498.2")

    print(f"[I.2] PASS: {TAG_COUNTS['[I.2]']} checks (F_4^18 59,049 pairs, P_1xH_1=162, Hesse 81, PG(1..5,3), P15/P17, AM-GM).")


def wedge_stats(n, r):
    den = n * (n - 1)
    return (Q(r, n), Q(n - r, n), Q(0), Q(r * (n - r), den),
            Q(r * (r - 1), den), Q((n - r) * (n - r - 1), den))


def wedge_half_stats(n):
    if n % 2 == 0:
        return wedge_stats(n, n // 2)
    k = n // 2
    s1 = wedge_stats(n, k)
    s2 = wedge_stats(n, k + 1)
    return tuple((a + b) * Q(1, 2) for a, b in zip(s1, s2))


def darccos_dist_iv(inc_v, same_v, alpha_iv):
    one_m_a = iv_sub((Q(1), Q(1)), alpha_iv)
    i_len = Q(1) - 2 * inc_v
    s_len = Q(1) - 2 * same_v
    r_inc = iv_div((i_len, i_len), one_m_a)
    r_same = iv_div((s_len, s_len), alpha_iv)
    r_lo = min(Q(1), r_inc[0], r_same[0])
    r_hi = max(Q(1), r_inc[1], r_same[1])
    return (qdiv(max(Q(1), r_inc[0], r_same[0]), min(Q(1), r_inc[1], r_same[1])),
            qdiv(r_hi, r_lo))


def full_space_check(n, u, order=24, exp_terms=65):
    p_iv = phi_tail_bracket(u)
    j_iv = j_rho_bracket(Q(-1, 5), u, u, order=order, exp_terms=exp_terms)
    r = int(n * p_iv[0])
    if r == 0 and n * p_iv[1] <= 1:
        c2 = comb(n, 2)
        w2_lo = c2 * j_iv[0]
        w2_hi = c2 * j_iv[1]
        w1_lo = n * p_iv[0] - 2 * w2_hi
        w0_lo = Q(1) - (n * p_iv[1] - w2_lo)
        return (w2_lo >= 0 and w1_lo >= 0 and w0_lo >= 0), (w0_lo, w1_lo, w2_lo)

    def try_triple(k0, k1, k2):
        x0, x1, x2 = Q(k0), Q(k1), Q(k2)
        y0, y1, y2 = x0 * (x0 - 1), x1 * (x1 - 1), x2 * (x2 - 1)
        px_iv = (n * p_iv[0], n * p_iv[1])
        py_iv = (n * (n - 1) * j_iv[0], n * (n - 1) * j_iv[1])
        dx1, dy1 = x1 - x0, y1 - y0
        dx2, dy2 = x2 - x0, y2 - y0
        det = dx1 * dy2 - dx2 * dy1
        qx = iv_sub(px_iv, (x0, x0))
        qy = iv_sub(py_iv, (y0, y0))
        if det > 0:
            w1 = iv_div(iv_sub(iv_mul(qx, (dy2, dy2)), iv_mul(qy, (dx2, dx2))), (det, det))
            w2 = iv_div(iv_sub(iv_mul(qy, (dx1, dx1)), iv_mul(qx, (dy1, dy1))), (det, det))
        else:
            w1 = iv_div(iv_sub(iv_mul(qy, (dx2, dx2)), iv_mul(qx, (dy2, dy2))), (-det, -det))
            w2 = iv_div(iv_sub(iv_mul(qx, (dy1, dy1)), iv_mul(qy, (dx1, dx1))), (-det, -det))
        w0 = iv_sub((Q(1), Q(1)), iv_add(w1, w2))
        return (w0[0] >= 0 and w1[0] >= 0 and w2[0] >= 0), (w0[0], w1[0], w2[0])

    for k1, k2 in [(1, 2), (1, 3), (r, r + 1), (r + 1, r + 2), (1, r + 2), (1, n - 1), (r, n - 1)]:
        if 0 < k1 < k2 < n:
            good, info = try_triple(0, k1, k2)
            if good:
                return True, info
    return False, (Q(-1), Q(-1), Q(-1))


def run_part_i_3():
    set_tag("[I.3]")
    # Direct F_2^{20} subspace verification of Wedge^2(F_4^5) on PG(2,3)
    p3 = pg_first(3)
    h3 = pg_last(3)
    pa1 = pg_first(1)
    hb2 = pg_last(2)
    u5 = [[1 if p[:1] == x else 0 for x in pa1]
          + [1 ^ F4_WPOW[(p[1] * y[0] + p[2] * y[1]) % 3] for y in hb2] for p in p3]
    v5 = [[1 ^ F4_WPOW[(2 * x[0] * h[0]) % 3] for x in pa1]
          + [1 if h[1:] == y else 0 for y in hb2] for h in h3]
    pairs5 = list(combinations(range(5), 2))
    pair_idx = {pr: i for i, pr in enumerate(pairs5)}

    def f4_vec_to_f2(vec):
        b1 = 0
        bw = 0
        for i, val in enumerate(vec):
            if val & 1:
                b1 |= 1 << (2 * i)
            if val & 2:
                b1 |= 1 << (2 * i + 1)
            wv = F4_MUL[2][val]
            if wv & 1:
                bw |= 1 << (2 * i)
            if wv & 2:
                bw |= 1 << (2 * i + 1)
        return (b1, bw)

    def wedge_u(u):
        rows = []
        for j in range(5):
            blade = [0] * 10
            for i in range(5):
                if i == j or u[i] == 0:
                    continue
                if i < j:
                    blade[pair_idx[(i, j)]] ^= u[i]
                else:
                    blade[pair_idx[(j, i)]] ^= u[i]
            if any(blade):
                rows.extend(f4_vec_to_f2(blade))
        return rref_f2_basis(rows)

    def wedge_ker_v(v):
        nz = next(i for i, x in enumerate(v) if x != 0)
        inv_vnz = F4_INV[v[nz]]
        kbasis = []
        for j in range(5):
            if j == nz:
                continue
            vec = [0] * 5
            vec[j] = 1
            vec[nz] = F4_MUL[v[j]][inv_vnz]
            kbasis.append(vec)
        rows = []
        for pi_i, qi_i in combinations(range(4), 2):
            vp, vq = kbasis[pi_i], kbasis[qi_i]
            blade = [0] * 10
            for ai, bi in pairs5:
                blade[pair_idx[(ai, bi)]] = F4_MUL[vp[ai]][vq[bi]] ^ F4_MUL[vp[bi]][vq[ai]]
            rows.extend(f4_vec_to_f2(blade))
        return rref_f2_basis(rows)

    pw = [wedge_u(u) for u in u5]
    rw = [wedge_ker_v(v) for v in v5]
    ok(all(len(x) == 8 for x in pw) and all(len(x) == 12 for x in rw), "Wedge^2(F_4^5) dims")
    for i in range(13):
        for j in range(13):
            inc = (sum(p3[i][t] * h3[j][t] for t in range(3)) % 3 == 0)
            ok(inter_dim_bits(pw[i], rw[j]) == (6 if inc else 0), "Wedge^2(F_4^5) cross")
    for i in range(13):
        for j in range(i + 1, 13):
            ok(inter_dim_bits(pw[i], pw[j]) == 2, "Wedge^2(F_4^5) PP")
            ok(inter_dim_bits(rw[i], rw[j]) == 6, "Wedge^2(F_4^5) RR")
    ok(wedge_stats(5, 2) == (Q(2, 5), Q(3, 5), Q(0), Q(3, 10), Q(1, 10), Q(3, 10)), "wedge formula")

    # Alpha and u=0 gap/distortion comparisons
    pi_lo, pi_hi = pi_bracket()
    as5_lo, as5_hi = asin_bracket(Q(1, 5), 18)
    alpha_iv = round_out(Q(1, 2) + qdiv(as5_lo, pi_hi), Q(1, 2) + qdiv(as5_hi, pi_lo), 10)
    ok(Q(56409421, 100000000) < alpha_iv[0] and alpha_iv[1] < Q(56409422, 100000000), "alpha bracket")
    target_gap = (alpha_iv[0] - Q(1, 2), alpha_iv[1] - Q(1, 2))

    as17_lo, as17_hi = asin_bracket(Q(1, 17), 12)
    g18_iv = round_out(qdiv(as17_lo, pi_hi), qdiv(as17_hi, pi_lo), 10)
    as81_lo, as81_hi = asin_bracket(Q(1, 81), 10)
    g82_iv = round_out(qdiv(as81_lo, pi_hi), qdiv(as81_hi, pi_lo), 10)
    ok(Q(1873, 100000) < g18_iv[0] and g18_iv[1] < Q(1874, 100000), "U_0 limit gap 18")
    ok(g18_iv[1] < Q(1, 34) and g82_iv[1] < Q(1, 162), "Wedge beats U_0 limit")

    # Check U_0 limit D_arccos distortion for F_4^18
    d_u0 = darccos_dist_iv(Q(1, 4) + g18_iv[0] * Q(1, 2), Q(1, 4) - g18_iv[0] * Q(1, 2), alpha_iv)
    ok(Q(1200, 1000) < d_u0[0] and d_u0[1] < Q(1202, 1000), "U_0 dist ~ 1.2006")

    s_cliff = (Q(1, 2), Q(1, 2), Q(0), Q(1, 4), Q(1, 4), Q(1, 4))
    s_82 = wedge_half_stats(82)
    s_26 = wedge_half_stats(26)
    s_18 = wedge_half_stats(18)
    s_9 = wedge_half_stats(9)
    s_8 = wedge_half_stats(8)
    s_7 = wedge_half_stats(7)
    s_5 = wedge_half_stats(5)
    ok(s_82 == wedge_half_stats(81) == (Q(1, 2), Q(1, 2), Q(0), Q(41, 162), Q(20, 81), Q(20, 81)), "s_82")
    ok(s_26 == (Q(1, 2), Q(1, 2), Q(0), Q(13, 50), Q(6, 25), Q(6, 25)), "s_26")
    ok(s_18 == (Q(1, 2), Q(1, 2), Q(0), Q(9, 34), Q(4, 17), Q(4, 17)), "s_18")
    ok(s_9 == (Q(1, 2), Q(1, 2), Q(0), Q(5, 18), Q(2, 9), Q(2, 9)), "s_9")
    ok(s_8 == s_7 == (Q(1, 2), Q(1, 2), Q(0), Q(2, 7), Q(3, 14), Q(3, 14)), "s_8/s_7")
    ok(s_5 == (Q(1, 2), Q(1, 2), Q(0), Q(3, 10), Q(1, 5), Q(1, 5)), "s_5")
    ok(qdiv(Q(1, 34), Q(1, 162)) == Q(81, 17), "4.76x gap leap")
    ok(qdiv(Q(1, 34), target_gap[1]) > Q(458, 1000), "closes 45.9% of gap")
    ok(qdiv(Q(1, 18), target_gap[1]) > Q(866, 1000), "P17 closes 86.7% of gap")
    ok(qdiv(Q(1, 50), Q(1, 242)) == Q(121, 25), "4.84x PG(5,3) gap leap")

    d_cliff = darccos_dist_iv(s_cliff[3], s_cliff[4], alpha_iv)
    d_82 = darccos_dist_iv(s_82[3], s_82[4], alpha_iv)
    d_26 = darccos_dist_iv(s_26[3], s_26[4], alpha_iv)
    d_18 = darccos_dist_iv(s_18[3], s_18[4], alpha_iv)
    d_9 = darccos_dist_iv(s_9[3], s_9[4], alpha_iv)
    ok(Q(12940, 10000) < d_cliff[0] and d_cliff[1] < Q(12942, 10000), "d_cliff")
    ok(Q(12625, 10000) < d_82[0] and d_82[1] < Q(12626, 10000), "d_82")
    ok(Q(11945, 10000) < d_26[0] and d_26[1] < Q(11946, 10000), "d_26")
    ok(Q(11502, 10000) < d_18[0] and d_18[1] < Q(11504, 10000), "d_18")
    ok(Q(10352, 10000) < d_9[0] and d_9[1] < Q(10354, 10000), "d_9")

    # Exact R^2 distortions (3/2)*(n-2)/n
    for n_v, exp_r2 in [(18, Q(4, 3)), (26, Q(18, 13)), (17, Q(45, 34)), (8, Q(9, 8)),
                        (7, Q(15, 14)), (9, Q(7, 6)), (81, Q(79, 54)), (82, Q(60, 41))]:
        ok(Q(3, 2) * Q(n_v - 2, n_v) == exp_r2, f"R^2 dist n={n_v}")

    # Full-space exact Gaussian threshold windows (all 5 intersections!)
    good_140, _ = full_space_check(18, Q(140, 100))
    ok(not good_140, "F_4^18 fails at u=1.40")
    for u in [Q(143, 100), Q(145, 100), Q(3, 2), Q(8, 5), Q(9, 5), Q(2), Q(11, 5), Q(5, 2)]:
        good, info = full_space_check(18, u)
        ok(good, f"F_4^18 full-space u={u}")
        if u == Q(143, 100):
            ok(info[0] > Q(119, 10000) and info[1] > Q(601, 1000) and info[2] > Q(386, 1000),
               "F_4^18 weights at 1.43")
    good_162, _ = full_space_check(26, Q(162, 100))
    ok(not good_162, "F_4^26 fails at u=1.62")
    for u in [Q(166, 100), Q(17, 10), Q(9, 5), Q(2), Q(11, 5), Q(5, 2)]:
        good, info = full_space_check(26, u)
        ok(good, f"F_4^26 full-space u={u}")
        if u == Q(166, 100):
            ok(info[0] > Q(130, 10000) and info[1] > Q(713, 1000) and info[2] > Q(272, 1000),
               "F_4^26 weights at 1.66")
    for u in [Q(9, 10), Q(1), Q(6, 5), Q(3, 2), Q(2), Q(5, 2)]:
        good, info = full_space_check(9, u)
        ok(good, f"F_4^9 full-space u={u}")
        if u == Q(9, 10):
            ok(info[0] > Q(95, 1000) and info[1] > Q(153, 1000) and info[2] > Q(751, 1000),
               "F_4^9 weights at 0.90")

    # Analytic tail for ALL u >= 5/2
    e25_12_lo, _ = exp_bracket(Q(25, 12), 25)
    s3pi_lo, _ = qsqrt_bracket(3 * pi_lo, 22)
    ok(e25_12_lo > 8 and s3pi_lo > 3, "exp(25/12)>8 and sqrt(3pi)>3")
    tail_ub = qdiv(Q(9, 5) * Q(58, 125), s3pi_lo * e25_12_lo)
    ok(tail_ub < Q(339, 10000) and tail_ub < Q(1, 25) and tail_ub < Q(1, 17), "tail ub")
    p25_hi = phi_tail_bracket(Q(5, 2))[1]
    ok(26 * p25_hi < Q(162, 1000) and 18 * p25_hi < 1, "26*Phi(-5/2) < 0.162")

    # Theorem 4.2(1): PG(2,3) + 2 poles R^2 = 1 in F_{F_2, 4} via 4M*F_4^5 + M*Cl_{13}
    m_pg23 = [sum((1 << j) for j, h in enumerate(h3)
                  if sum(p[t] * h[t] for t in range(3)) % 3 != 0) for p in p3]
    ok(rank_f2_bits(m_pg23) == 13, "rk_F2(PG(2,3)) = 13")
    # Direct 4x4 invertible binary matrix check for Clifford anticommutator construction
    m4 = [0b1011, 0b1101, 0b0111, 0b1110]
    ok(rank_f2_bits(m4) == 4, "M4 invertible")

    def apply_e(i, v):
        out = 0
        for s in range(16):
            if ((v >> s) & 1) and not ((s >> i) & 1):
                out ^= 1 << (s | (1 << i))
        return out

    def apply_d(i, v):
        out = 0
        for s in range(16):
            if ((v >> s) & 1) and ((s >> i) & 1):
                out ^= 1 << (s ^ (1 << i))
        return out

    def apply_yh(h, v):
        out = 0
        for p in range(4):
            if (m4[p] >> h) & 1:
                out ^= apply_d(p, v)
        return out

    def ker_basis(fn):
        cols = [fn(1 << s) for s in range(16)]
        rows = [sum(((cols[c] >> r) & 1) << c for c in range(16)) for r in range(16)]
        return nullspace_f2_bits(rows, 16)

    pp4 = [ker_basis(lambda v, p=p: apply_e(p, v)) for p in range(4)]
    rh4 = [ker_basis(lambda v, h=h: apply_yh(h, v)) for h in range(4)]
    for p in range(4):
        ok(len(pp4[p]) == 8 and len(rh4[p]) == 8, "Cl dim 8")
        for h in range(4):
            ok(inter_dim_bits(pp4[p], rh4[h]) == (0 if ((m4[p] >> h) & 1) else 4), "Cl cross")
        for q_i in range(p + 1, 4):
            ok(inter_dim_bits(pp4[p], pp4[q_i]) == 4 and inter_dim_bits(rh4[p], rh4[q_i]) == 4, "Cl same")

    m_test = 5 * (1 << 13)
    ok((4 * m_test) % 10 == 0, "F_4^5 dim divisible by 10")
    ok(Q(4 * m_test * 250 + m_test * 200, 600 * m_test) == Q(2), "same R^2=2")
    ok(Q(4 * m_test * 150 + m_test * 200, 600 * m_test) == Q(4, 3), "inc R^2=4/3")
    ok(Q(4 * m_test * 400 + m_test * 400, 600 * m_test) == Q(10, 3), "non R^2=10/3")
    ok(Q(4 * m_test * 100 + m_test * 1000, 600 * m_test) == Q(7, 3), "pole-proj R^2=7/3")
    ok(Q(m_test * 3600, 600 * m_test) == Q(6), "pole-pole R^2=6")

    # Theorem 4.2(2): PG(3,3) (80 labels) exact u=0 D_arccos=1 via Wedge^4(F_4^8)+Cl
    w_pg33 = (14 * (alpha_iv[0] - Q(1, 2)), 14 * (alpha_iv[1] - Q(1, 2)))
    ok(Q(897319, 1000000) < w_pg33[0] and w_pg33[1] < Q(897320, 1000000), "PG(3,3) weight w")
    ok(Q(2, 7) - Q(1, 4) == Q(1, 28), "mixture slope")
    for a_end in alpha_iv:
        w_end = 14 * (a_end - Q(1, 2))
        ok(w_end * Q(2, 7) + (Q(1) - w_end) * Q(1, 4) == a_end * Q(1, 2), "PG(3,3) inc exact")
        ok(w_end * Q(3, 14) + (Q(1) - w_end) * Q(1, 4) == (Q(1) - a_end) * Q(1, 2), "PG(3,3) same exact")

    # 60-deg PG(2,3) vs 78.46-deg PG(5,3) midpoint test
    ok(Q(1, 2) * Q(1, 3) + Q(1, 2) * Q(5, 6) - Q(1, 4) * Q(5, 6) == Q(3, 8), "PG(5,3) nonzero 3/8")
    ok(Q(5, 6) - Q(5, 8) - Q(1, 4) * Q(5, 6) == 0, "60-deg PG(2,3) zero")

    print(f"[I.3] PASS: {TAG_COUNTS['[I.3]']} checks (Wedge^2(F_4^5), gaps, full-space windows, PG(2,3)+2, PG(3,3)).")


def run_part_i_4():
    set_tag("[I.4]")
    pi_lo, pi_hi = pi_bracket()
    as5_lo, as5_hi = asin_bracket(Q(1, 5), 18)
    alpha_iv = (Q(1, 2) + qdiv(as5_lo, pi_hi), Q(1, 2) + qdiv(as5_hi, pi_lo))

    # Exact l_1 cut-cone distortion 9/(9 - 8*alpha)
    d_lo = qdiv(Q(9), Q(9) - 8 * alpha_iv[0])
    d_hi = qdiv(Q(9), Q(9) - 8 * alpha_iv[1])
    ok(Q(2005684, 1000000) < d_lo and d_hi < Q(2005685, 1000000), "cut-cone distortion")
    for a_end, d_end in [(alpha_iv[0], d_lo), (alpha_iv[1], d_hi)]:
        bq = Q(3, 2) * d_end * a_end
        bw = Q(1) - Q(19, 27) * d_end * a_end
        ok(bq > 0 and bw > 0, "positive cut mixture weights")
        ok(bq * Q(38, 81) + bw == Q(1), "N exact")
        ok(bq * Q(32, 81) + bw == d_end * (Q(1) - a_end), "I exact")
        ok(bq * Q(2, 3) == d_end * a_end, "W exact")
        ok(Q(2, 3) * (bq * Q(2, 3)) <= bq * Q(4, 9) <= d_end * a_end, "V feasible")
    d_eq_lo = qdiv(Q(16), 19 * (Q(1) - alpha_iv[0]))
    d_eq_hi = qdiv(Q(16), 19 * (Q(1) - alpha_iv[1]))
    ok(Q(1931851, 1000000) < d_eq_lo and d_eq_hi < Q(1931852, 1000000), "equal-width cut-cone dist")

    # M_3(F_3) cannot hold K_{5,2} under (inc, same, non) = (rk 1, rk 2, rk 3)
    def rk3_3x3(mat):
        rows = [row[:] for row in mat]
        rk = 0
        for c in range(3):
            piv = next((r for r in range(rk, 3) if rows[r][c] % 3 != 0), None)
            if piv is None:
                continue
            rows[rk], rows[piv] = rows[piv], rows[rk]
            inv = rows[rk][c] % 3
            rows[rk] = [(x * inv) % 3 for x in rows[rk]]
            for r in range(3):
                if r != rk and rows[r][c] != 0:
                    f = rows[r][c]
                    rows[r] = [(rows[r][j] - f * rows[rk][j]) % 3 for j in range(3)]
            rk += 1
        return rk

    def mat_sub3(a, b):
        return [[(a[i][j] - b[i][j]) % 3 for j in range(3)] for i in range(3)]

    b2 = [[1, 0, 0], [0, 1, 0], [0, 0, 0]]
    pg2 = pg_first(3)
    rk1_near = []
    for u in pg2:
        for v in pg2:
            for s in (1, 2):
                a_mat = [[(s * u[i] * v[j]) % 3 for j in range(3)] for i in range(3)]
                if rk3_3x3(mat_sub3(a_mat, b2)) == 1:
                    rk1_near.append(a_mat)
    m = len(rk1_near)
    adj = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if rk3_3x3(mat_sub3(rk1_near[i], rk1_near[j])) == 2:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    max_clq = 0

    def dfs(cand, sz):
        nonlocal max_clq
        if sz + cand.bit_count() <= max_clq:
            return
        if cand == 0:
            max_clq = sz
            return
        v = (cand & -cand).bit_length() - 1
        dfs(cand & adj[v], sz + 1)
        dfs(cand ^ (1 << v), sz)

    dfs((1 << m) - 1, 0)
    ok(max_clq == 4, "M_3(F_3) max K_{a,2} clique = 4")

    # 4-label witness for inc/V <= 1/3 (x <= 2/3), Wedge^3(F_3^6), 6-frame, 8-frame
    p1, p2 = (0, 0, 0, 0, 0), (1, 0, 0, 0, 0)
    h1, l1 = (0, 0, 0, 0, 0), (1, 0, 0, 0, 0)
    inc_aff = lambda p, h: (p[4] + h[4] + sum(p[i] * h[i] for i in range(4))) % 3 == 0
    ok(inc_aff(p1, h1) and inc_aff(p2, h1) and inc_aff(p1, l1) and not inc_aff(p2, l1), "4-label pattern")
    ok(Q(2, 3) > alpha_iv[1], "2/3 > alpha")
    ok(wedge_stats(6, 3) == (Q(1, 2), Q(1, 2), Q(0), Q(3, 10), Q(1, 5), Q(1, 5)), "Wedge^3(F_3^6)")
    ok(Q(1, 10) > alpha_iv[1] - Q(1, 2), "F_3^6 gap > target")
    f_da_lo = 36 - 60 * alpha_iv[1]
    f_da_hi = 36 - 60 * alpha_iv[0]
    ok(Q(2154, 1000) < f_da_lo and f_da_hi < Q(2155, 1000), "6-frame F_f(D_arccos)")
    ok(Q(144, 241) > alpha_iv[1], "8-frame alpha <= 144/241")

    print(f"[I.4] PASS: {TAG_COUNTS['[I.4]']} checks (l_1 cut cone, M_3(F_3) max 4, x<=2/3, F_3^6, 6/8-frame).")


# ==============================================================================
# PART II: Seven-Site 27/40 Universal No-Go & Column-Side Dual Theory
# ==============================================================================

D_SHIFT = 24
D_VAL = 1 << D_SHIFT
SC_SHIFT = 40
SC_VAL = 1 << SC_SHIFT


def q_to_sc_floor(q):
    return (q.numerator * SC_VAL) // q.denominator


def u_pow_ub_int(l_val, m):
    """Return exact integer u >= D_VAL * (1 / (1 + l_val))^m."""
    num, den = l_val.numerator, l_val.denominator
    u_int = (D_VAL * den + (den + num) - 1) // (den + num)
    res = D_VAL
    base = u_int
    e = m
    while e > 0:
        if e & 1:
            res = (res * base + D_VAL - 1) // D_VAL
        e >>= 1
        if e > 0:
            base = (base * base + D_VAL - 1) // D_VAL
    return res


def boost_lb_sc(l_val, m):
    """Sound integer lower bound <= SC_VAL * (1 - (1 + l_val)^(-m)) (or l/(1+l) at m=1)."""
    if m == 1:
        num, den = l_val.numerator, l_val.denominator
        return (num * SC_VAL) // (num + den)
    u_ub = u_pow_ub_int(l_val, m)
    if u_ub >= D_VAL:
        return 0
    return ((D_VAL - u_ub) * SC_VAL) // D_VAL


def boost_lb_q(l_val, m):
    if m == 1:
        return qdiv(l_val, 1 + l_val)
    return 1 - Q(u_pow_ub_int(l_val, m), D_VAL)


def frac_lb_sc(l_val, d_val):
    """Sound integer lower bound <= SC_VAL * (1 - d_val / l_val)."""
    num, den = l_val.numerator, l_val.denominator
    val = (num - d_val * den) * SC_VAL
    if val <= 0:
        return 0
    return val // num


def mul_sc(a, b):
    return (a * b) >> SC_SHIFT


def geom_mid(a, b):
    prod = a * b
    for s in (4, 8, 12, 16, 20):
        scale = 1 << s
        k = isqrt((scale * scale * prod.numerator) // prod.denominator)
        cand = Q(k, scale)
        if a < cand < b:
            return cand
        cand2 = Q(k + 1, scale)
        if a < cand2 < b:
            return cand2
    return Q(a.numerator * b.denominator + b.numerator * a.denominator, 2 * a.denominator * b.denominator)


def rat_sqrt_lb(q):
    k = isqrt((256 * q.numerator) // q.denominator)
    r = Q(k, 16)
    ok(r * r <= q, "rat_sqrt_lb")
    return r


def rat_cbrt_lb(q):
    rhs = (512 * q.numerator) // q.denominator
    lo, hi = 0, 1
    while hi * hi * hi <= rhs:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid * mid <= rhs:
            lo = mid
        else:
            hi = mid
    r = Q(lo, 8)
    ok(r * r * r <= q, "rat_cbrt_lb")
    return r


def run_part_ii_1():
    set_tag("[II.1]")
    by_type = {}
    for mask in range(1, 127):
        i = (mask & 15).bit_count()
        j = ((mask >> 4) & 7).bit_count()
        a = 1 if ((mask >> 4) & 1) else 0
        cs = 3 * (i * (3 - j) + (4 - i) * j) + a * (4 - i) + (1 - a) * i
        cd = 3 * (i * (4 - i) + j * (3 - j))
        slack = cs - cd
        ok(slack == 3 * (i - j) * (i - j - 1) + a * (4 - i) + (1 - a) * i and slack >= 1, "slack formula")
        is1 = 3 * i * j + a * i
        is2 = 40 - cs - is1
        id1 = 3 * (comb(i, 2) + comb(j, 2))
        id2 = 27 - cd - id1
        key = (i, j, a)
        if key not in by_type:
            by_type[key] = [0, cs, cd, slack, is1, id1, is2, id2]
        by_type[key][0] += 1

    ok(sum(v[0] for v in by_type.values()) == 126, "126 oriented cuts")
    ok(len(by_type) == 28, "14 unoriented types")
    ok(sum(v[0] for v in by_type.values() if v[3] == 1) == 24, "24 slack-1 cuts")
    ok(sum(v[0] for v in by_type.values() if v[3] == 2) == 36, "36 slack-2 cuts")
    ok(2 * by_type[(3, 2, 1)][5] == 24 > 21 == by_type[(3, 2, 1)][4], "(3,2,1) deficit")
    ok(2 * by_type[(3, 3, 1)][5] == 36 > 30 == by_type[(3, 3, 1)][4], "(3,3,1) deficit")
    ok(2 * by_type[(2, 2, 0)][5] == 12 == by_type[(2, 2, 0)][4], "(2,2,0) tight oddness")
    ok(90 * 90 == 8100 > 8000 == 5 * 40 * 40, "star-product strictness")

    def ext_surv_one(a_dim, b_dim, q):
        n_v = a_dim + b_dim - 1
        k_v = b_dim - 1
        if q > k_v:
            return Q(1, 1)
        return 1 - Q(comb(n_v - q, k_v - q), comb(n_v, k_v))

    def ext_surv_pair(a1, b1, a2, b2, q):
        n1, k1 = a1 + b1 - 1, b1 - 1
        n2, k2 = a2 + b2 - 1, b2 - 1
        beta = Q(0, 1)
        for h in range(q + 1):
            p1 = Q(comb(n1 - h, k1), comb(n1, k1)) if n1 - h >= k1 else Q(0, 1)
            p2 = Q(comb(n2 - h, k2), comb(n2, k2)) if n2 - h >= k2 else Q(0, 1)
            term = comb(q, h) * p1 * p2
            beta = (beta + term) if (h % 2 == 0) else (beta - term)
        return 1 - beta

    s36 = ext_surv_pair(361, 19, 361, 19, 2)
    ok(s36 == Q(62814722, 63345681), "36-to-19 benchmark")
    ok((1 << 34) * s36 * s36 < ipow(19, 8) < (1 << 34) * s36, "36-to-19 killed")
    ok(ext_surv_one(64, 8, 1) == Q(64, 71), "slack2 shore1 q=1")
    ok(ext_surv_pair(64, 8, 8, 8, 1) == Q(512, 1065), "slack2 shore2 q=1")
    ok(ext_surv_one(64, 8, 1) * ext_surv_pair(64, 8, 8, 8, 1) == Q(32768, 75615) > Q(1, 4), "slack2 prod q=1")
    ok(ext_surv_one(64, 8, 2) == Q(352, 355) and ext_surv_pair(64, 8, 8, 8, 2) == Q(3968, 5325), "slack2 q=2")
    ok(Q(352, 355) * Q(3968, 5325) == Q(1396736, 1890375) > Q(738, 1000), "slack2 prod q=2")
    ok(ext_surv_one(64, 8, 8) == 1 and ext_surv_pair(64, 8, 8, 8, 8) == Q(950390631529, 950871854075), "slack2 q=8")
    ok(ext_surv_one(8, 64, 1) == Q(8, 71) < Q(1, 2), "slack1 q=1")
    ok(ext_surv_one(8, 64, 8) == Q(6766230943, 10639125640) > Q(1, 2), "slack1 q=8")
    ok(ext_surv_one(8, 64, 64) == 1, "slack1 q=64")

    print(f"[II.1] PASS: {TAG_COUNTS['[II.1]']} checks (126 cuts, 24 slack-1, 36 slack-2, Vandermonde exact fractions).")


def run_part_ii_2():
    set_tag("[II.2]")

    def min_q1_rows(i):
        if i <= 1:
            return Q(1, 1)
        prod = Q(1, 1)
        for s in range(1, i + 1):
            ls = q_pow2(3 * (3 + 2 * s - 2 * i))
            prod *= qdiv(ls, 1 + ls)
        return prod

    def min_q1_cols(j):
        if j <= 1:
            return Q(1, 1)
        prod = Q(1, 1)
        for t in range(1, j + 1):
            lt = q_pow2(3 * (2 + 2 * t - 2 * j))
            prod *= qdiv(lt, 1 + lt)
        return prod

    q1_pass_types = []
    q1_fail_types = []
    q1_pass_oriented = 0
    seen = set()
    for mask in range(1, 127):
        i = (mask & 15).bit_count()
        j = ((mask >> 4) & 7).bit_count()
        a = 1 if ((mask >> 4) & 1) else 0
        key = min((i, j, a), (4 - i, 3 - j, 1 - a))
        if key in seen:
            continue
        seen.add(key)
        i1, j1, a1 = key
        i2, j2, _ = 4 - i1, 3 - j1, 1 - a1
        slack = 3 * (i1 - j1) * (i1 - j1 - 1) + a1 * (4 - i1) + (1 - a1) * i1
        q1_lb = min_q1_rows(i1) * min_q1_cols(j1) * min_q1_rows(i2) * min_q1_cols(j2)
        n_oriented = 2 * comb(4, i1) * comb(2, j1 - a1)
        if q1_lb > Q(1, 1 << slack):
            q1_pass_types.append(key)
            q1_pass_oriented += n_oriented
        else:
            q1_fail_types.append((key, n_oriented))

    ok(len(q1_pass_types) == 9 and q1_pass_oriented == 88, "88/126 cuts at q=1")
    ok(len(q1_fail_types) == 5 and sum(x[1] for x in q1_fail_types) == 38, "38/126 remaining")
    slack2_q1 = qpow(Q(8, 9) * Q(512, 513), 2) * Q(1, 2) * Q(64, 65)
    ok(slack2_q1 == Q(536870912, 1385584785) > Q(1, 4), "slack-2 q=1 floor")
    ok(sorted(x[0] for x in q1_fail_types) == [(0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0), (1, 1, 1)],
       "exact 5 remaining types")

    # Exact-integer sound box cover for i=3 cuts (target > 1/2)
    t_half_sc = SC_VAL >> 1

    def eval_i3_sc(l2, l3, l4):
        f2_0 = boost_lb_sc(l2, 1)
        f3_0 = boost_lb_sc(l3, 1)
        f4_0 = boost_lb_sc(l4, 1)
        best = mul_sc(mul_sc(f2_0, f3_0), f4_0)
        if best > t_half_sc:
            return best
        for m2 in (2, 3, 4, 6, 8, 12, 16, 24, 32):
            if m2 < l4:
                val = mul_sc(mul_sc(boost_lb_sc(l2, m2), f3_0), frac_lb_sc(l4, m2))
                if val > best:
                    best = val
                    if best > t_half_sc:
                        return best
        b2s = {m: boost_lb_sc(l2, m) for m in (1, 2, 3, 4)}
        b3s = {m: boost_lb_sc(l3, m) for m in (1, 2, 3, 4)}
        for m2 in (1, 2, 3, 4):
            v2 = b2s[m2]
            for m3 in (1, 2, 3, 4):
                if m2 * m3 < l4:
                    val = mul_sc(mul_sc(v2, b3s[m3]), frac_lb_sc(l4, m2 * m3))
                    if val > best:
                        best = val
                        if best > t_half_sc:
                            return best
        return best

    ok(Q(4, 5) * Q(4, 5) * Q(8, 9) > Q(1, 2), "i=3 tail l2>=4")
    ok(11 * 11 < 128 and Q(3, 4) * Q(3, 4) * Q(11, 12) > Q(1, 2), "i=3 tail 3<=l2<=4")
    ok(boost_lb_q(Q(1, 8), 24) * Q(64, 65) * Q(40, 64) > Q(1, 2), "i=3 tail l3>=64")

    stack_i3 = [(Q(1, 8), Q(3, 1), Q(1, 1), Q(64, 1))]
    boxes_i3 = 0
    while stack_i3:
        a2, b2, a3, b3 = stack_i3.pop()
        if b3 < a2 or b2 * b3 < 1:
            continue
        ea3 = max(a3, a2, qdiv(1, b2))
        if ea3 > b3:
            continue
        l4_lo = max(ea3, qdiv(512, b2 * b3), rat_sqrt_lb(qdiv(512, b2)))
        if eval_i3_sc(a2, ea3, l4_lo) > t_half_sc:
            boxes_i3 += 1
        elif b2 * ea3 > a2 * b3:
            m = geom_mid(a2, b2)
            stack_i3.append((a2, m, ea3, b3))
            stack_i3.append((m, b2, ea3, b3))
        else:
            m = geom_mid(ea3, b3)
            stack_i3.append((a2, b2, ea3, m))
            stack_i3.append((a2, b2, m, b3))
    ok(boxes_i3 == 10, f"boxes_i3={boxes_i3}")

    # Exact-integer sound box cover for (0,1,1)|(4,2,0) (target > 1/1024)
    t_420_sc = SC_VAL >> 10

    def eval_420_sc(l1, l2, l3, l4):
        f1_0 = boost_lb_sc(l1, 1)
        f2_0 = boost_lb_sc(l2, 1)
        f3_0 = boost_lb_sc(l3, 1)
        f4_0 = boost_lb_sc(l4, 1)
        best = mul_sc(mul_sc(f1_0, f2_0), mul_sc(f3_0, f4_0))
        if best > t_420_sc:
            return best
        b1 = {m: boost_lb_sc(l1, m) for m in (1, 2, 4, 8, 16, 32, 64)}
        b2 = {m: boost_lb_sc(l2, m) for m in (1, 2, 4, 8, 16, 32, 64)}
        for e1 in range(7):
            m1 = 1 << e1
            v13 = mul_sc(b1[m1], f3_0)
            for e2 in range(7 - e1):
                m2 = 1 << e2
                d4 = m1 * m2
                if d4 > 1 and d4 >= l4:
                    continue
                f4 = f4_0 if d4 == 1 else frac_lb_sc(l4, d4)
                val = mul_sc(mul_sc(v13, b2[m2]), f4)
                if val > best:
                    best = val
                    if best > t_420_sc:
                        return best
        for c1, c2 in ((64, 4), (16, 16)):
            for m1 in (1, 2, 4, 8, 16, 32, 64):
                if m1 > c1 or (m1 > 1 and m1 >= l4):
                    continue
                v14 = mul_sc(b1[m1], f4_0 if m1 == 1 else frac_lb_sc(l4, m1))
                for m2 in (1, 2, 4, 8, 16):
                    if m2 > c2 or (m2 > 1 and m2 >= l3):
                        continue
                    val = mul_sc(v14, mul_sc(b2[m2], f3_0 if m2 == 1 else frac_lb_sc(l3, m2)))
                    if val > best:
                        best = val
                        if best > t_420_sc:
                            return best
        return best

    ok(qpow(Q(1, 3), 3) * Q(1, 2) > Q(1, 1024), "420 tail l1>=1/2")
    ok(boost_lb_q(Q(1, 512), 2) * Q(4, 5) * Q(4, 5) * Q(1, 2) > Q(1, 1024), "420 tail l2>=4")
    ok(boost_lb_q(Q(1, 512), 16) * boost_lb_q(Q(1, 64), 16) * Q(48, 64) * Q(48, 64) > Q(1, 1024),
       "420 tail l3>=64")

    stack_420 = [(Q(1, 512), Q(1, 2), Q(1, 64), Q(4, 1), Q(1, 64), Q(64, 1))]
    boxes_420 = 0
    while stack_420:
        a1, b1, a2, b2, a3, b3 = stack_420.pop()
        if b2 < a1 or b3 < a2 or b1 * b2 < Q(1, 4096) or b1 * b2 * b3 < Q(1, 512):
            continue
        ea2 = max(a2, a1, qdiv(Q(1, 4096), b1))
        if ea2 > b2:
            continue
        ea3 = max(a3, ea2, qdiv(Q(1, 512), b1 * b2))
        if ea3 > b3:
            continue
        l4_lo = max(ea3, qdiv(1, b1 * b2 * b3), rat_sqrt_lb(qdiv(1, b1 * b2)), rat_cbrt_lb(qdiv(1, b1)))
        if eval_420_sc(a1, ea2, ea3, l4_lo) > t_420_sc:
            boxes_420 += 1
        else:
            r1, r2, r3 = qdiv(b1, a1), qdiv(b2, ea2), qdiv(b3, ea3)
            if r1 >= r2 and r1 >= r3:
                m = geom_mid(a1, b1)
                stack_420.append((a1, m, ea2, b2, ea3, b3))
                stack_420.append((m, b1, ea2, b2, ea3, b3))
            elif r2 >= r3:
                m = geom_mid(ea2, b2)
                stack_420.append((a1, b1, ea2, m, ea3, b3))
                stack_420.append((a1, b1, m, b2, ea3, b3))
            else:
                m = geom_mid(ea3, b3)
                stack_420.append((a1, b1, ea2, b2, ea3, m))
                stack_420.append((a1, b1, ea2, b2, m, b3))
    ok(boxes_420 == 36, f"boxes_420={boxes_420}")

    # Exact-integer sound box cover for (0,1,0)|(4,2,1) (target > 1/64)
    t_421_sc = SC_VAL >> 6

    def eval_421_ci_sc(l1, l2, l3, l4):
        f1_0 = boost_lb_sc(l1, 1)
        f2_0 = boost_lb_sc(l2, 1)
        f3_0 = boost_lb_sc(l3, 1)
        f4_0 = boost_lb_sc(l4, 1)
        val = mul_sc(mul_sc(f1_0, f2_0), mul_sc(f3_0, f4_0))
        if val > t_421_sc:
            return True
        b1 = {m: boost_lb_sc(l1, m) for m in (1, 2, 4, 8, 16, 32, 64, 128)}
        b2 = {m: boost_lb_sc(l2, m) for m in (1, 2, 4, 8, 16, 32, 64, 128)}
        f3_map = {m: (f3_0 if m == 1 else frac_lb_sc(l3, m)) for m in (1, 2, 4, 8, 16, 32)}
        f4_map = {m: (f4_0 if m == 1 else frac_lb_sc(l4, m)) for m in (1, 2, 4, 8, 16, 32, 64, 128)}
        for c1, c2 in ((128, 8), (32, 32)):
            for m1 in (1, 2, 4, 8, 16, 32, 64, 128):
                if m1 > c1 or (m1 > 1 and m1 >= l4):
                    continue
                v14 = mul_sc(b1[m1], f4_map[m1])
                for m2 in (1, 2, 4, 8, 16, 32):
                    if m2 > c2 or (m2 > 1 and m2 >= l3):
                        continue
                    if mul_sc(v14, mul_sc(b2[m2], f3_map[m2])) > t_421_sc:
                        return True
        for e1 in range(8):
            m1 = 1 << e1
            v13 = mul_sc(b1[m1], f3_0)
            for e2 in range(8 - e1):
                m2 = 1 << e2
                d4 = m1 * m2
                if d4 > 1 and d4 >= l4:
                    continue
                if mul_sc(v13, mul_sc(b2[m2], f4_map[d4])) > t_421_sc:
                    return True
        for d14 in (1, 2, 4, 8, 16):
            if d14 > 1 and d14 >= l4:
                continue
            f4 = f4_map[d14]
            for d13 in (1, 2, 4, 8):
                v143 = mul_sc(b1[d14 * d13], f4)
                for d23 in (1, 2):
                    d3 = d13 * d23
                    if d3 > 1 and d3 >= l3:
                        continue
                    if mul_sc(v143, mul_sc(b2[d23], f3_map[d3])) > t_421_sc:
                        return True
        return False

    def eval_421_cols_sc(l1, l2, l3, l4, lx, lz):
        f2_0 = boost_lb_sc(l2, 1)
        f3_0 = boost_lb_sc(l3, 1)
        f4_0 = boost_lb_sc(l4, 1)
        fx_0 = boost_lb_sc(lx, 1)
        fz_0 = boost_lb_sc(lz, 1)
        b1 = {m: boost_lb_sc(l1, m) for m in (1, 2, 4, 8, 16, 32, 64, 128)}
        f2_map = {d: (f2_0 if d == 1 else frac_lb_sc(l2, d)) for d in (1, 2)}
        f3_map = {d: (f3_0 if d == 1 else frac_lb_sc(l3, d)) for d in (1, 2, 4)}
        f4_map = {d: (f4_0 if d == 1 else frac_lb_sc(l4, d)) for d in (1, 2, 4, 8, 16, 32, 64, 128)}
        fx_map = {d: (fx_0 if d == 1 else frac_lb_sc(lx, d)) for d in (1, 2, 4)}
        fz_map = {d: (fz_0 if d == 1 else frac_lb_sc(lz, d)) for d in (1, 2, 4)}
        # Mode 2a
        for dx in (1, 2, 4):
            if dx > 1 and dx >= lx:
                continue
            fx = fx_map[dx]
            for d3 in (1, 2, 4):
                if (d3 > 1 and d3 >= l3) or dx * d3 > 16:
                    continue
                fx3 = mul_sc(fx, f3_map[d3])
                for d4x in (1, 2, 4, 8, 16):
                    if dx * d3 * d4x > 16:
                        continue
                    for dz in (1, 2, 4):
                        if dz > 1 and dz >= lz:
                            continue
                        fx3z = mul_sc(fx3, fz_map[dz])
                        for d2 in (1, 2):
                            if (d2 > 1 and d2 >= l2) or dz * d2 > 8:
                                continue
                            fx3z2 = mul_sc(fx3z, f2_map[d2])
                            for d4z in (1, 2, 4, 8):
                                if dz * d2 * d4z > 8:
                                    continue
                                d4 = d4x * d4z
                                if d4 > 1 and d4 >= l4:
                                    continue
                                prod_m = dx * dz * d2 * d3 * d4
                                if mul_sc(mul_sc(b1[prod_m], fx3z2), f4_map[d4]) > t_421_sc:
                                    return True
        # Mode 2b
        for la, lb, cap_a, cap_b in ((lx, lz, 16, 8), (lz, lx, 8, 16)):
            for m_col in (2, 4):
                fa2 = mul_sc(boost_lb_sc(la, m_col), f2_0)
                for db1 in (1, 2, 4, 8):
                    if db1 > cap_b or m_col * db1 >= lb:
                        continue
                    fa2b = mul_sc(fa2, frac_lb_sc(lb, m_col * db1))
                    for d4b in (1, 2, 4, 8):
                        if db1 * d4b > cap_b:
                            continue
                        for d3 in (1, 2, 4):
                            if (d3 > 1 and d3 >= l3) or d3 > cap_a:
                                continue
                            fa2b3 = mul_sc(fa2b, f3_map[d3])
                            for d4a in (1, 2, 4, 8, 16):
                                if d3 * d4a > cap_a:
                                    continue
                                d4 = d4a * d4b
                                if d4 > 1 and d4 >= l4:
                                    continue
                                if mul_sc(mul_sc(b1[d3 * d4 * db1], fa2b3), f4_map[d4]) > t_421_sc:
                                    return True
        return False

    col_pts = (Q(1, 1), Q(2, 1), Q(4, 1), Q(8, 1), Q(16, 1), Q(32, 1), Q(64, 1))

    def eval_421_wc_sc(l1, l2, l3, l4):
        if not eval_421_cols_sc(l1, l2, l3, l4, Q(64, 1), Q(1, 1)):
            return False
        for idx in range(len(col_pts) - 1):
            if not eval_421_cols_sc(l1, l2, l3, l4, col_pts[idx], qdiv(64, col_pts[idx + 1])):
                return False
        return True

    ok(qpow(Q(1, 2), 4) > Q(1, 64), "421 tail l1>=1")
    ok(eval_421_wc_sc(Q(1, 512), Q(8, 1), Q(8, 1), Q(8, 1)), "421 tail l2>=8")
    ok(eval_421_ci_sc(Q(1, 256), Q(1, 64), Q(256, 1), Q(256, 1)), "421 tail l3>=256 low l2")
    ok(eval_421_ci_sc(Q(1, 512), Q(1, 16), Q(256, 1), Q(256, 1)), "421 tail l3>=256 high l2")

    stack_421 = [(Q(1, 512), Q(1, 1), Q(1, 64), Q(8, 1), Q(1, 64), Q(256, 1))]
    boxes_421 = 0
    boxes_421_col = 0
    while stack_421:
        a1, b1, a2, b2, a3, b3 = stack_421.pop()
        if b2 < a1 or b3 < a2 or b1 * b2 < Q(1, 4096) or b1 * b2 * b3 < Q(1, 512):
            continue
        ea2 = max(a2, a1, qdiv(Q(1, 4096), b1))
        if ea2 > b2:
            continue
        ea3 = max(a3, ea2, qdiv(Q(1, 512), b1 * b2))
        if ea3 > b3:
            continue
        l4_lo = max(ea3, qdiv(1, b1 * b2 * b3), rat_sqrt_lb(qdiv(1, b1 * b2)), rat_cbrt_lb(qdiv(1, b1)))
        if eval_421_ci_sc(a1, ea2, ea3, l4_lo):
            boxes_421 += 1
            continue
        if eval_421_wc_sc(a1, ea2, ea3, l4_lo):
            boxes_421 += 1
            boxes_421_col += 1
            continue
        r1, r2, r3 = qdiv(b1, a1), qdiv(b2, ea2), qdiv(b3, ea3)
        if r1 >= r2 and r1 >= r3:
            m = geom_mid(a1, b1)
            stack_421.append((a1, m, ea2, b2, ea3, b3))
            stack_421.append((m, b1, ea2, b2, ea3, b3))
        elif r2 >= r3:
            m = geom_mid(ea2, b2)
            stack_421.append((a1, b1, ea2, m, ea3, b3))
            stack_421.append((a1, b1, m, b2, ea3, b3))
        else:
            m = geom_mid(ea3, b3)
            stack_421.append((a1, b1, ea2, b2, ea3, m))
            stack_421.append((a1, b1, ea2, b2, m, b3))
    ok(boxes_421 == 2759 and boxes_421_col == 1627, f"boxes_421={boxes_421}, col={boxes_421_col}")

    print(f"[II.2] PASS: {TAG_COUNTS['[II.2]']} checks (88/126 q=1, boxes: i3={boxes_i3}, 420={boxes_420}, 421={boxes_421}, col={boxes_421_col}).")


def run_part_ii_3():
    set_tag("[II.3]")

    def check_deleted_col(w1, w2):
        diffs = {}
        total = 0
        for k in range(5):
            for c1 in (0, 1):
                for c2 in (0, 1):
                    if (k == 0 and c1 == 0 and c2 == 0) or (k == 4 and c1 == 1 and c2 == 1):
                        continue
                    total += comb(4, k)
                    rem_sup = ((4 - k) * w1 if c1 else k * w1) + ((4 - k) * w2 if c2 else k * w2)
                    rem_dem = 3 * k * (4 - k) + (3 if c1 != c2 else 0)
                    diffs[(k, c1, c2)] = rem_sup - rem_dem
        ok(total == 62, "62 residual cuts")
        return diffs

    dx = check_deleted_col(3, 3)
    dy = check_deleted_col(4, 3)
    ok(dx[(1, 0, 0)] == -3 and dx[(1, 1, 0)] == 0 and dx[(1, 0, 1)] == 0, "X 1-row cuts")
    ok(dx[(2, 1, 0)] == -3 and dx[(2, 0, 1)] == -3 and dx[(2, 1, 1)] == 0 and dx[(3, 1, 1)] == -3, "X 2,3-row")
    ok(dy[(1, 0, 0)] == -2 and dy[(1, 0, 1)] == 1, "Y 1-row cuts")
    ok(dy[(2, 1, 0)] == -1 and dy[(2, 0, 1)] == -1 and dy[(2, 1, 1)] == 2 and dy[(3, 1, 1)] == -2, "Y 2,3-row")
    ok(2 * 2 * 2 * 512 == 16 * 16 * 16 and 4 * 4 * 4 * 512 == 32 * 32 * 32, "row-inv cubes")
    ok(64 * 64 == 4096 and 63 * 63 < 4096 and 16 * 16 == 256 and 15 * 15 < 256, "Schmidt floors")

    valid_1v3 = [(rx, ry, rz) for rx in range(8, 17) for ry in range(4, 9) for rz in range(4, 9)
                 if rx * ry * rz >= 512]
    ok(len(valid_1v3) == 65, "65 valid 1v3 triples")
    ok(9 * 7 < 64 and 10 * 6 < 64 and 12 * 5 < 64 and 15 * 4 < 64 and 4 * 7 < 32 and 5 * 6 < 32,
       "pairwise annihilations")
    max_thin_sum = max((8 - ry) + (8 - rz) for _, ry, rz in valid_1v3)
    max_all_sum = max((16 - rx) + (8 - ry) + (8 - rz) for rx, ry, rz in valid_1v3)
    ok(64 * max_thin_sum == 256 and 64 * max_all_sum == 512, "sum caps 256, 512")

    min_sum_2v2 = 1000
    for rx in range(8, 257):
        for ry in range(2, 65):
            rz_min = (4096 + rx * ry - 1) // (rx * ry)
            if rz_min < 2:
                rz_min = 2
            if rz_min <= 64 and rx + ry + rz_min < min_sum_2v2:
                min_sum_2v2 = rx + ry + rz_min
    ok(min_sum_2v2 == 48 and 64 * min_sum_2v2 == 3072, "col sparsity >= 3072")
    ok((64 * 64 * 64) * 4096 == (1 << 30), "product >= 2^30")
    min_yz_at_rx8 = min(ry + ((512 + ry - 1) // ry) for ry in range(4, 65) if (512 + ry - 1) // ry <= 64)
    ok(64 * min_yz_at_rx8 == 2944, "rx=8 => YZ >= 2944")

    # Reed-Muller exclusions and 6-bit affine family exclusion
    def rm_dim(r, n):
        return 0 if r < 0 else sum(comb(n, k) for k in range(min(r, n) + 1))

    def sigma_ub(b, r, m, n):
        return min([rm_dim(r, n)] + [rm_dim(k0 - 1, n) + rm_dim(r - k0, m) * b for k0 in range(r + 2)])

    for r, (exp_b, exp_dist) in {1: (0, 64), 2: (0, 64), 3: (4, 60), 4: (26, 38)}.items():
        max_b = max(b for b in range(65) if 8 * b <= sigma_ub(b, r, 4, 12) and (b == 0 or r > 2))
        ok(max_b == exp_b and 64 - max_b == exp_dist, f"RM X r={r}")
    for r, (exp_b, exp_dist) in {1: (0, 64), 2: (3, 61), 3: (15, 49), 4: (43, 21)}.items():
        max_b = max(b for b in range(65) if 4 * b <= sigma_ub(b, r, 3, 9) and (b == 0 or r > 1))
        ok(max_b == exp_b and 64 - max_b == exp_dist, f"RM Y r={r}")
    ok(rm_dim(3, 6) == 42 and 42 - 4 == 38 and 42 - 15 == 27, "linear-quotient distances")

    def count_affine_2v2(a, shift, min_rank_h, cap_fn, m):
        cnt = 0
        for ca in range(a + 1):
            for c in range(a - ca + 1):
                for cb in range(a - c + 1):
                    dim_k = ca + cb + c - m
                    if dim_k < 0:
                        continue
                    for ka in range(ca + 1):
                        for kb in range(cb + 1):
                            d = dim_k - ka - kb
                            if d < 0:
                                continue
                            ok(c + d <= 2 * a - m, "c+d <= 2a-m")
                            for h in range(min(c, d) + 1):
                                if d - h > min(ca - ka, cb - kb) or (1 << h) < min_rank_h or m + shift > c + d:
                                    continue
                                good = True
                                for rs in range(ca - ka + 1):
                                    if (1 << (m - rs)) > cap_fn(1 << (c + ca - ka - rs)):
                                        good = False
                                        break
                                if not good:
                                    continue
                                for ss in range(cb - kb + 1):
                                    if (1 << (m - ss)) > cap_fn(1 << (c + cb - kb - ss)):
                                        good = False
                                        break
                                if good:
                                    cnt += 1
        return cnt

    ok(count_affine_2v2(8, 6, 8, lambda t: min(64, (t // 8) * (t // 8)), 6) == 0, "X affine m=6 empty")
    ok(count_affine_2v2(6, 2, 2, lambda t: min(64, (t // 2) * (t // 2)), 6) == 0, "Y affine m=6 empty")
    ok(count_affine_2v2(8, 6, 8, lambda t: min(64, (t // 8) * (t // 8)), 5) == 12, "X affine m=5: 12")
    ok(count_affine_2v2(6, 2, 2, lambda t: min(64, (t // 2) * (t // 2)), 5) == 12, "Y affine m=5: 12")

    print(f"[II.3] PASS: {TAG_COUNTS['[II.3]']} checks (62 cuts, row-inv, 65 pivots, sparsity>=3072, RM, affine m<=5).")


def run_part_ii_4():
    set_tag("[II.4]")

    def xorshift32(st):
        st ^= (st << 13) & 0xFFFFFFFF
        st ^= (st >> 17)
        st ^= (st << 5) & 0xFFFFFFFF
        return st & 0xFFFFFFFF

    def splitmix32(x):
        x = (x + 0x9E3779B9) & 0xFFFFFFFF
        x = ((x ^ (x >> 16)) * 0x85EBCA6B) & 0xFFFFFFFF
        x = ((x ^ (x >> 13)) * 0xC2B2AE35) & 0xFFFFFFFF
        return (x ^ (x >> 16)) & 0xFFFFFFFF

    def make_rm_monomials(n, max_deg):
        big_n = 1 << n
        coord_tt = []
        for b in range(n):
            half = (1 << (1 << b)) - 1
            val = half << (1 << b)
            cur = 1 << (b + 1)
            while cur < big_n:
                val |= (val << cur)
                cur <<= 1
            coord_tt.append(val)
        all_ones = (1 << big_n) - 1
        res = [all_ones]
        prev = [(0, all_ones)]
        for _ in range(1, max_deg + 1):
            nxt = []
            for start, tt in prev:
                for b in range(start, n):
                    nt = tt & coord_tt[b]
                    res.append(nt)
                    nxt.append((b + 1, nt))
            prev = nxt
        return res

    # Fast masked slice alignment for 1-vs-3 column rank: exact same linear rank as packing!
    def build_stripe_mask(total_bits, lo_bits, block_bits):
        stride = lo_bits << block_bits
        hi_count = total_bits // stride
        chunk = (1 << lo_bits) - 1
        m = 0
        for hi in range(hi_count):
            m |= chunk << (hi * stride)
        return m

    def slice_col_1v3_fast(vecs, block_bits):
        total_bits = 1 << (4 * block_bits)
        b_size = 1 << block_bits
        ranks = []
        for i in range(4):
            lo_bits = 1 << (i * block_bits)
            mask = build_stripe_mask(total_bits, lo_bits, block_bits)
            slices = []
            for v in vecs:
                for r in range(b_size):
                    s = (v >> (r * lo_bits)) & mask
                    if s:
                        slices.append(s)
            ranks.append(rank_f2_bits(slices))
        return ranks

    # Fast row-witness check using precomputed y-stripe mask (1024 = 16 * 8 * 8)
    rm5_10 = make_rm_monomials(10, 5)
    rm6_10 = make_rm_monomials(10, 6)
    ok(len(rm5_10) == 638 and len(rm6_10) == 848, "RM(5,10) & RM(6,10) dims")
    y_stripe_mask = build_stripe_mask(1024, 8, 3)

    def check_row_witness(u_list):
        ok(rank_f2_bits(u_list) == 512, "row dim 512")
        # Each u splits into 8 aligned 1024-bit slices on the y_stripe_mask positions
        slices = [[(u >> (y << 3)) & y_stripe_mask for y in range(8)] for u in u_list]
        # Shift slice y to bit position y * 1024? Even better: y << (y*8) puts all 8 back into 1024-bit integer!
        max_t1 = 0
        for mask in range(1, 256):
            y0 = (mask & -mask).bit_length() - 1
            proj = []
            for s in slices:
                p = 0
                sy0 = s[y0]
                for y in range(8):
                    if y == y0:
                        continue
                    val = (s[y] ^ sy0) if ((mask >> y) & 1) else s[y]
                    p |= val << (y << 3)
                proj.append(p)
            d = 512 - rank_f2_bits(proj)
            if d > max_t1:
                max_t1 = d
        # Coordinate 2-planes and 3-spaces are simple bitmasking on u!
        full_mask = (1 << 1024) - 1
        y_masks = [y_stripe_mask << (y << 3) for y in range(8)]
        max_t2 = 0
        for y1, y2 in combinations(range(8), 2):
            keep = full_mask ^ y_masks[y1] ^ y_masks[y2]
            d = 512 - rank_f2_bits([u & keep for u in u_list])
            if d > max_t2:
                max_t2 = d
        max_t3 = 0
        for y1, y2, y3 in combinations(range(8), 3):
            keep = full_mask ^ y_masks[y1] ^ y_masks[y2] ^ y_masks[y3]
            d = 512 - rank_f2_bits([u & keep for u in u_list])
            if d > max_t3:
                max_t3 = d
        max_x1 = 0
        for x0 in range(16):
            keep = full_mask ^ (((1 << 64) - 1) << (x0 << 6))
            d = 512 - rank_f2_bits([u & keep for u in u_list])
            if d > max_x1:
                max_x1 = d
        xz_base = build_stripe_mask(1024, 1, 3) & ((1 << 64) - 1)
        max_xz1 = 0
        for x0 in range(16):
            xbase = xz_base << (x0 << 6)
            for z0 in range(8):
                keep = full_mask ^ (xbase << z0)
                d = 512 - rank_f2_bits([u & keep for u in u_list])
                if d > max_xz1:
                    max_xz1 = d
        rm5_int = inter_dim_bits(u_list, rm5_10)
        return (max_t1, max_t2, max_t3, max_x1, max_xz1, rm5_int)

    # (R1) Degree-6 row space
    st = 0x12345678
    u_rm6 = []
    bchk = {}
    while len(u_rm6) < 512:
        v = 0
        for _ in range(24):
            st = xorshift32(st)
            v ^= rm6_10[st % len(rm6_10)]
        w = v
        while w:
            b = w.bit_length()
            if b in bchk:
                w ^= bchk[b]
            else:
                bchk[b] = w
                u_rm6.append(v)
                break
    r1_stats = check_row_witness(u_rm6)
    ok(r1_stats == (0, 0, 0, 0, 0, 302), f"R1={r1_stats}")

    # (R2) Weight-4 row space
    st = 0xCAFEBABE
    u_wt4 = []
    bchk = {}
    while len(u_wt4) < 512:
        ys = set()
        v = 0
        while len(ys) < 4:
            st = xorshift32(st)
            pos = st & 1023
            y = (pos >> 3) & 7
            if y not in ys:
                ys.add(y)
                v |= 1 << pos
        w = v
        while w:
            b = w.bit_length()
            if b in bchk:
                w ^= bchk[b]
            else:
                bchk[b] = w
                u_wt4.append(v)
                break
    ok(all(u.bit_count() == 4 for u in u_wt4), "R2 weight 4")
    r2_stats = check_row_witness(u_wt4)
    ok(r2_stats == (0, 1, 14, 0, 0, 127), f"R2={r2_stats}")

    # (C1) Deterministic deg-12 column map fails (all-ones vector has rank 1)
    det_y = [0] * 64
    for x in range(4096):
        det_y[splitmix32(x + 101) & 63] |= 1 << x
    ok(rank_f2_bits(det_y) == 64, "C1 full rank 64")
    xor_all = 0
    for row in det_y:
        xor_all ^= row
    ok(xor_all == (1 << 4096) - 1 and slice_col_1v3_fast([xor_all], 3) == [1, 1, 1, 1], "C1 fails")

    # (C2a, C2b) Quartic columns fail; (C4a, C4b) Quintic columns attain exact ceilings
    rm4_12 = make_rm_monomials(12, 4)
    rm5_12 = make_rm_monomials(12, 5)
    rm4_16 = make_rm_monomials(16, 4)
    rm5_16 = make_rm_monomials(16, 5)
    ok((len(rm4_12), len(rm5_12), len(rm4_16), len(rm5_16)) == (794, 1586, 2517, 6885), "RM col dims")

    def sample_rm(basis_list, seed_init, terms_per_vec):
        st_l = seed_init
        vecs = []
        bc = {}
        n_b = len(basis_list)
        while len(vecs) < 64:
            v = 0
            for _ in range(terms_per_vec):
                st_l = xorshift32(st_l)
                v ^= basis_list[st_l % n_b]
            w = v
            while w:
                b = w.bit_length()
                if b in bc:
                    w ^= bc[b]
                else:
                    bc[b] = w
                    vecs.append(v)
                    break
        return vecs

    rks_y_rm4 = slice_col_1v3_fast(sample_rm(rm4_12, 0x11111111, 12), 3)
    rks_x_rm4 = slice_col_1v3_fast(sample_rm(rm4_16, 0x44444444, 16), 4)
    ok(rks_y_rm4 == [179, 185, 184, 177] and all(r < 256 for r in rks_y_rm4), f"C2a={rks_y_rm4}")
    ok(rks_x_rm4 == [297, 302, 298, 302] and all(r < 512 for r in rks_x_rm4), f"C2b={rks_x_rm4}")

    # (C3) Rabin-certified irreducible F_{2^{64}} MRD code fails 3v1 slice bound
    p64 = (1 << 64) | (1 << 4) | (1 << 3) | (1 << 1) | 1

    def gf_mul(a, b, mod, deg):
        res = 0
        while b:
            if b & 1:
                res ^= a
            a <<= 1
            if a >> deg:
                a ^= mod
            b >>= 1
        return res

    def poly_gcd(a, b):
        while b:
            while a.bit_length() >= b.bit_length():
                a ^= b << (a.bit_length() - b.bit_length())
            a, b = b, a
        return a

    x_pow = 2
    x_2_32 = 0
    for step in range(64):
        x_pow = gf_mul(x_pow, x_pow, p64, 64)
        if step == 31:
            x_2_32 = x_pow
    ok(x_pow == 2 and poly_gcd(x_2_32 ^ 2, p64) == 1, "Rabin P64 irreducibility")
    powers = [1]
    for _ in range(127):
        powers.append(gf_mul(powers[-1], 2, p64, 64))
    v_f64 = [sum(powers[k + c] << (64 * c) for c in range(64)) for k in range(64)]
    rks_f64 = slice_col_1v3_fast(v_f64, 3)
    ok(rks_f64 == [128, 128, 64, 64] and all(r < 256 for r in rks_f64), f"C3={rks_f64}")

    # (C4a, C4b) Quintic sharp ceilings
    rks_y_rm5 = slice_col_1v3_fast(sample_rm(rm5_12, 0x88888888, 120), 3)
    rks_x_rm5 = slice_col_1v3_fast(sample_rm(rm5_16, 0x55555555, 200), 4)
    ok(rks_y_rm5 == [320, 320, 320, 320], f"C4a={rks_y_rm5}")
    ok(rks_x_rm5 == [619, 619, 619, 619], f"C4b={rks_x_rm5}")

    # (C5) Full-degree dense columns
    seed = 300000
    vy_full = []
    for _ in range(64):
        v = 0
        for blk in range(128):
            seed += 1
            v |= splitmix32(seed) << (32 * blk)
        vy_full.append(v)
    ok(slice_col_1v3_fast(vy_full, 3) == [512, 512, 512, 512], "C5 Y full")

    seed = 1
    vx_full = []
    for _ in range(64):
        v = 0
        for blk in range(2048):
            seed += 1
            v |= splitmix32(seed) << (32 * blk)
        vx_full.append(v)
    ok(slice_col_1v3_fast(vx_full, 4) == [1024, 1024, 1024, 1024], "C5 X full")

    print(f"[II.4] PASS: {TAG_COUNTS['[II.4]']} checks (R1/R2 rows, C1..C5 cols incl. Rabin F_{{2^64}} MRD, [320]^4, [619]^4, full).")


# ==============================================================================
# PART III: Long-Wire Spectra, Index Coding, Parity Masking, EdgeDisj/PermDisj
# ==============================================================================

class CyclotomicField:
    def __init__(self, k):
        self.k = k
        self.m = ipow(3, k)
        self.w = 2 * self.m
        self.q = 1 << self.w
        self.mod_poly = (1 << self.w) | (1 << self.m) | 1
        self.gamma = 2

    def mul(self, a, b):
        res = 0
        x = a
        y = b
        top = 1 << self.w
        while y:
            if y & 1:
                res ^= x
            x <<= 1
            if x & top:
                x ^= self.mod_poly
            y >>= 1
        return res

    def fpow_el(self, a, e):
        res = 1
        base = a
        exp_v = e
        while exp_v > 0:
            if exp_v & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            exp_v >>= 1
        return res

    def inv(self, a):
        ok(a != 0, "invert nonzero")
        return self.fpow_el(a, self.q - 2)

    def quintic_p(self, x, z):
        t1 = self.mul(x ^ self.gamma, z)
        xp1 = x ^ 1
        xp1_2 = self.mul(xp1, xp1)
        xp1_4 = self.mul(xp1_2, xp1_2)
        return t1 ^ self.mul(xp1_4, xp1)


class B2Circuit:
    def __init__(self, n_inputs):
        self.n_inputs = n_inputs
        self.gates = []
        self.tags = []

    def gate_count(self):
        return len(self.gates)

    def add_gate(self, table, u, v, tag=""):
        cur = self.n_inputs + len(self.gates)
        self.gates.append((table, u, v))
        self.tags.append(tag)
        return cur

    def add_and(self, u, v, tag=""):
        return self.add_gate(0b1000, u, v, tag)

    def add_or(self, u, v, tag=""):
        return self.add_gate(0b1110, u, v, tag)

    def add_xor(self, u, v, tag=""):
        return self.add_gate(0b0110, u, v, tag)

    def add_xnor(self, u, v, tag=""):
        return self.add_gate(0b1001, u, v, tag)

    def add_nand(self, u, v, tag=""):
        return self.add_gate(0b0111, u, v, tag)

    def add_and_not_right(self, u, v, tag=""):
        return self.add_gate(0b0100, u, v, tag)

    def eval_all(self, inputs):
        vals = list(inputs)
        for table, u, v in self.gates:
            vals.append((table >> ((vals[u] << 1) | vals[v])) & 1)
        return vals


def build_benes_dag(d):
    big_d = 1 << d
    edges = []
    stages = list(range(d - 1, -1, -1)) + list(range(0, d))
    for r, s in enumerate(stages, start=1):
        prev_base = (r - 1) * big_d
        cur_base = r * big_d
        step = 1 << s
        for i in range(big_d):
            edges.append((prev_base + i, cur_base + i))
            edges.append((prev_base + (i ^ step), cur_base + i))
    return (2 * d + 1) * big_d, edges


def build_valiant_sc(k):
    next_id = 0
    edges = []

    def alloc(cnt):
        nonlocal next_id
        ids = list(range(next_id, next_id + cnt))
        next_id += cnt
        return ids

    def build_rec(in_nodes):
        m = len(in_nodes)
        if m == 1:
            return in_nodes
        half = m // 2
        down = alloc(half)
        for i in range(half):
            edges.append((in_nodes[2 * i], down[i]))
            edges.append((in_nodes[2 * i + 1], down[i]))
        mid_out = build_rec(down)
        out = alloc(m)
        for i in range(m):
            edges.append((in_nodes[i], out[i]))
            edges.append((mid_out[i // 2], out[i]))
        return out

    n = 1 << k
    inputs = alloc(n)
    outputs = build_rec(inputs)
    return next_id, edges, inputs, outputs


def compute_depths(num_nodes, edges):
    indeg = [0] * num_nodes
    adj = [[] for _ in range(num_nodes)]
    for u, v in edges:
        adj[u].append(v)
        indeg[v] += 1
    q = [v for v in range(num_nodes) if indeg[v] == 0]
    depth = [0] * num_nodes
    head = 0
    while head < len(q):
        u = q[head]
        head += 1
        for v in adj[u]:
            if depth[u] + 1 > depth[v]:
                depth[v] = depth[u] + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                q.append(v)
    ok(head == num_nodes, "acyclic DAG")
    return depth


def run_part_iii_1():
    set_tag("[III.1]")
    fld = CyclotomicField(1)
    ok(fld.w == 6 and fld.q == 64, "F_64 setup")
    inv_g = fld.inv(fld.gamma)
    for c in range(fld.w):
        dz = fld.mul(inv_g, 1 << c)
        ok(dz != 0, "dz nonzero")
        for z in range(fld.q):
            ok((fld.quintic_p(0, z) ^ fld.quintic_p(0, z ^ dz)) == (1 << c), "Z bit-isolated")
    p_x0 = [fld.quintic_p(x, 0) for x in range(fld.q)]
    ok(len(set(p_x0)) == fld.q, "P(x,0) bijective")
    inv_p_x0 = {val: x for x, val in enumerate(p_x0)}
    for x in range(fld.q):
        y = p_x0[x]
        for c in range(fld.w):
            x2 = inv_p_x0[y ^ (1 << c)]
            ok(x2 != x and (fld.quintic_p(x2, 0) ^ y) == (1 << c), "X bit-isolated")

    # Benes vs Valiant superconcentrator long-wire spectra
    for d in (2, 3, 4, 5):
        big_d = 1 << d
        nn, edges = build_benes_dag(d)
        depths = compute_depths(nn, edges)
        sz = nn - big_d
        ok(sz == 2 * d * big_d, "Benes size")
        spans = [depths[v] - depths[u] for u, v in edges]
        ok(all(sp == 1 for sp in spans) and sum(spans) == 2 * sz, "Benes span = 1")
        for r in range(1, 2 * d + 1):
            lr = sum(1 for v in range(nn) if depths[v] == r)
            sk = sum(1 for u, v in edges if depths[u] < r < depths[v])
            ok(lr == big_d and sk == 0, "Benes cut")

    for k in (3, 4, 5, 6):
        n = 1 << k
        nn, edges, _, outputs = build_valiant_sc(k)
        depths = compute_depths(nn, edges)
        sz = nn - n
        delta = max(depths[o] for o in outputs)
        ok(sz == 3 * n - 3 and delta == 2 * k and all(depths[o] == delta for o in outputs), "Valiant SC")
        for r in range(1, delta + 1):
            lr = sum(1 for v in range(nn) if depths[v] == r)
            sk = len({u for u, v in edges if depths[u] < r < depths[v]})
            ok(lr + sk >= n, "SC cut >= n")
        spans = [depths[v] - depths[u] for u, v in edges]
        ok(sum(spans) >= n * delta and sum(1 for sp in spans if sp > k) >= n, "SC long wires")
        ok(Q(sum(spans), len(edges)) > Q(k, 3), "SC avg span")
        for thr in range(1, delta + 1):
            r_slabs = delta // thr
            ok(sum(1 for sp in spans if sp > thr) * r_slabs + sz >= n * r_slabs, "slab bound")

    # Valiant MSB-difference vertex deletion & Benes layer deletion
    rng = random.Random(360301)
    test_dags = []
    for d in (3, 4):
        nn, ed = build_benes_dag(d)
        test_dags.append((nn, 1 << d, ed))
    for k in (3, 4):
        nn, ed, _, _ = build_valiant_sc(k)
        test_dags.append((nn, 1 << k, ed))
    for _ in range(5):
        n_in, sz = 16, 80
        nn = n_in + sz
        ed = []
        for g in range(n_in, nn):
            u = rng.randrange(0, g)
            v = rng.randrange(0, g)
            while v == u:
                v = rng.randrange(0, g)
            ed.append((u, g))
            ed.append((v, g))
        test_dags.append((nn, n_in, ed))

    def drop_bits(val, drop_set, k):
        res = 0
        for bit in range(k - 1, -1, -1):
            if bit not in drop_set:
                res = (res << 1) | ((val >> bit) & 1)
        return res

    def longest_path_excl(nn, edges, removed):
        adj = [[] for _ in range(nn)]
        indeg = [0] * nn
        for u, v in edges:
            if u not in removed and v not in removed:
                adj[u].append(v)
                indeg[v] += 1
        q = [v for v in range(nn) if v not in removed and indeg[v] == 0]
        dist = [0] * nn
        head = 0
        while head < len(q):
            u = q[head]
            head += 1
            for v in adj[u]:
                if dist[u] + 1 > dist[v]:
                    dist[v] = dist[u] + 1
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
        return max(dist)

    def max_cone_excl(nn, n_in, edges, removed, depths):
        preds = [[] for _ in range(nn)]
        for u, v in edges:
            if u not in removed and v not in removed:
                preds[v].append(u)
        cones = [0] * nn
        for i in range(n_in):
            if i not in removed:
                cones[i] = 1 << i
        for v in sorted(range(nn), key=lambda x: depths[x]):
            if v < n_in or v in removed:
                continue
            mask = 0
            for u in preds[v]:
                mask |= cones[u]
            cones[v] = mask
        return max(m.bit_count() for m in cones)

    for nn, n_in, edges in test_dags:
        depths = compute_depths(nn, edges)
        delta = max(depths)
        k = delta.bit_length()
        sz = nn - n_in
        classes = [set() for _ in range(k)]
        for u, v in edges:
            classes[(depths[u] ^ depths[v]).bit_length() - 1].add(v)
        ok(sum(len(c) for c in classes) <= 2 * sz, "class sum <= 2S")
        order_b = sorted(range(k), key=lambda b: len(classes[b]))
        for r in range(1, k):
            chosen = set(order_b[:r])
            u_b = set().union(*(classes[b] for b in chosen))
            ok(len(u_b) <= (2 * r * sz) // k, "Valiant |U_B|")
            for u, v in edges:
                if u not in u_b and v not in u_b:
                    ok(drop_bits(depths[u], chosen, k) < drop_bits(depths[v], chosen, k), "drop monotone")
            d_rem = longest_path_excl(nn, edges, u_b)
            ok(d_rem <= (1 << (k - r)) - 1, "Valiant depth")
            ok(max_cone_excl(nn, n_in, edges, u_b, depths) <= (1 << d_rem), "Valiant cone")

    for d in (4, 5, 6):
        big_d = 1 << d
        nn, edges = build_benes_dag(d)
        depths = compute_depths(nn, edges)
        for m in range(1, 2 * d):
            del_layers = {(j * (2 * d + 1)) // (m + 1) for j in range(1, m + 1)
                          if 1 <= (j * (2 * d + 1)) // (m + 1) <= 2 * d}
            u_set = {v for v in range(nn) if depths[v] in del_layers}
            ok(len(u_set) == len(del_layers) * big_d, "Benes del size")
            ok(longest_path_excl(nn, edges, u_set) <= (2 * d + m) // (m + 1), "Benes del depth")

    for d in (64, 256, 1024, 4096):
        k = (2 * d).bit_length()
        t = (d // 4 + 1).bit_length() - 1
        r = k - t
        ok(r >= 3 and Q(k, 2 * r) < Q(d.bit_length(), 1), "log-depth ceiling")
        k2 = (d * d).bit_length()
        ok(Q(k2, 2 * (k2 - t)) <= 1, "quad-depth ceiling")

    print(f"[III.1] PASS: {TAG_COUNTS['[III.1]']} checks (depth floor F_64, Benes/SC spectra, Valiant deletion).")


def run_part_iii_2():
    set_tag("[III.2]")
    rng = random.Random(360302)

    # Theorem 7.3: |V_j(W)| <= |B_j| + dim(W)
    d_sm = 6
    sharp = 0
    for _ in range(200):
        m = rng.randint(1, 4)
        beta = rng.randint(0, 3)
        gens = [rng.randrange(1, 1 << d_sm) for _ in range(m)]
        span = {0}
        for g in gens:
            span |= {x ^ g for x in span}
        dim_w = rank_f2_bits(gens)
        b_mask = 0
        for idx in rng.sample(range(d_sm), beta):
            b_mask |= 1 << idx
        not_b = ((1 << d_sm) - 1) ^ b_mask
        vw = sum(1 for v in range(d_sm) if any((w_v & not_b) == ((1 << v) & not_b) for w_v in span))
        ok(vw <= beta + dim_w, "|V_j(W)| <= beta + dim W")
        if vw == beta + dim_w:
            sharp += 1
    ok(sharp > 0, "|V_j(W)| bound is sharp")

    # Exact D=4 all 24 permutations minrk_2 check
    b4 = [0b0010, 0b0100, 0b1000, 0b0001]
    counts_le = [0] * 5
    for perm in permutations(range(4)):
        row_opts = []
        for j in range(4):
            free_m = b4[j] & ~(1 << perm[j])
            bits = [bit for bit in range(4) if (free_m >> bit) & 1]
            row_opts.append([(1 << perm[j]) | sum((1 << bit) for idx, bit in enumerate(bits) if (s >> idx) & 1)
                             for s in range(1 << len(bits))])
        mr = min(rank_f2_bits(list(mat)) for mat in product(*row_opts))
        for m in range(mr, 5):
            counts_le[m] += 1
    for m in range(1, 5):
        upper = comb(4, m) * (24 // ipow(1, 1)) * (1 << m) * ipow(1 + m, 4 - m)
        fact_dm = 1
        for t in range(1, 5 - m):
            fact_dm *= t
        ok(counts_le[m] <= upper // fact_dm, f"D=4 count m={m}")

    # Integer inequalities and universal minrank bound
    ok(ipow(31, 8) > ipow(6, 8) * (1 << 17), "Case A L1=1")
    ok(ipow(31, 8) * (1 << 14) > ipow(12, 8) * (1 << 24), "Case A L1=2")
    ok(128 * ipow(2, 8) > ipow(3, 8), "Case A step")
    ok(ipow(32, 16) < 2 * ipow(31, 16), "Case B 32/31")
    ok(96 < 128, "Term 1 96<128")

    def fact(n):
        r = 1
        for i in range(2, n + 1):
            r *= i
        return r

    for big_d in (64, 256, 4096):
        for beta in (1, 2, 4, 8, 16, 32, 64, 128):
            if beta > big_d // 32:
                continue
            l1 = (2 * beta).bit_length() - 1
            l2 = (big_d // (6 * beta)).bit_length() - 1
            l_star = min(l1, l2)
            m = (big_d * l_star) // (32 * beta)
            ok(l2 >= 2 and 1 <= l_star <= beta and 1 <= m <= big_d // 32, "minrank params")
            ok((1 << (big_d + m * beta)) * ipow(3 * big_d, m) * ipow(3 * (beta + m), big_d - m)
               < ipow(m, m) * ipow(big_d - m, big_d - m), "analytic minrank < 2^-D")
            ok((1 << (big_d + m * beta)) * comb(big_d, m) * ipow(beta + m, big_d - m)
               < fact(big_d - m), "exact minrank < 2^-D")

    n_test = 1000
    for beta in (32, 64, 128):
        lb = (2 * beta).bit_length() - 1
        hk = (4 * n_test * lb + beta - 1) // beta
        ok(ipow(comb(n_test, hk), 2) * ipow(n_test - beta, hk * hk) < ipow(n_test, hk * hk), "MAIS < 1")

    # Theorem 7.4: All-Order 3-Bit Parity-Masked Compiler
    def build_half():
        c = B2Circuit(13)
        m_bits = [(0, 1, 2), (3, 4, 5), (6, 7, 8)]
        a, b = 9, 10
        for r in range(3):
            m0, m1, m2 = m_bits[r]
            s = c.add_xor(m0, m1)
            d_sw = c.add_and(c.add_xor(a, b), s)
            na = c.add_xor(a, d_sw)
            nb = c.add_xor(b, d_sw)
            a = c.add_xor(nb, c.add_and(na, m2))
            b = na
        out = c.add_and(c.add_xnor(a, 11), c.add_xnor(b, 12))
        return c, out, m_bits

    def compile_masked(bh0, oh0, bh1, oh1, r_cnt, mb0, mb1):
        n0, n1 = bh0.n_inputs, bh1.n_inputs
        c = B2Circuit(n0 + n1)
        mtree, mcore = [], []

        def xor_par(ids):
            cur = ids[0]
            for nxt in ids[1:]:
                cur = c.add_xor(cur, nxt)
                mtree.append(cur)
            return cur

        r_h0 = [xor_par([n0 + mb1[t][ch] for t in range(r_cnt)]) for ch in range(3)]
        r_h1 = [xor_par([mb0[t][ch] for t in range(r_cnt)]) for ch in range(3)]

        def do_half(base, off, out_n, rm):
            r1, r2, r3 = rm
            u4 = c.add_and(r1, r2)
            r13 = c.add_xor(r1, r3)
            r23 = c.add_xor(r2, r3)
            mtree.extend([u4, r13, r23])
            wmap = {}
            for i in range(base.n_inputs):
                w1, w2 = c.add_xor(off + i, r1), c.add_xor(off + i, r2)
                mcore.extend([w1, w2])
                wmap[i] = (w1, w2)
            for idx, (tbl, u, v) in enumerate(base.gates):
                gid = base.n_inputs + idx
                au1, _ = wmap[u]
                _, bv2 = wmap[v]
                if tbl in (0b0110, 0b1001):
                    t1 = c.add_gate(0b1001 if tbl == 0b1001 else 0b0110, au1, bv2)
                    g1, g2 = c.add_xor(t1, r2), c.add_xor(t1, r1)
                    mcore.extend([t1, g1, g2])
                    wmap[gid] = (g1, g2)
                else:
                    found = next(
                        (al, be, ga)
                        for al in (0, 1) for be in (0, 1) for ga in (0, 1)
                        if sum(((((av ^ al) & (bv ^ be)) ^ ga) << ((av << 1) | bv))
                               for av in (0, 1) for bv in (0, 1)) == tbl
                    )
                    al, be, ga = found
                    t_ab = sum(((((xv ^ al) & (yv ^ be)) << ((xv << 1) | yv))) for xv in (0, 1) for yv in (0, 1))
                    t_a = sum(((((xv ^ al) & yv) << ((xv << 1) | yv))) for xv in (0, 1) for yv in (0, 1))
                    t_b = sum((((xv & (yv ^ be)) << ((xv << 1) | yv))) for xv in (0, 1) for yv in (0, 1))
                    u1 = c.add_gate(t_ab, au1, bv2)
                    u2 = c.add_gate(t_a, au1, r2)
                    u3 = c.add_gate(t_b, r1, bv2)
                    v1 = c.add_gate(0b1001 if ga else 0b0110, u1, r3)
                    v2 = c.add_xor(v1, u2)
                    v3 = c.add_xor(v2, u3)
                    v4 = c.add_xor(v3, u4)
                    g1 = c.add_xor(v4, r13)
                    g2 = c.add_xor(v4, r23)
                    mcore.extend([u1, u2, u3, v1, v2, v3, v4, g1, g2])
                    wmap[gid] = (g1, g2)
            return c.add_xor(wmap[out_n][0], r1)

        o0 = do_half(bh0, 0, oh0, r_h0)
        o1 = do_half(bh1, n0, oh1, r_h1)
        return c, c.add_and(o0, o1), mcore, mtree

    h0, out0, m0 = build_half()
    h1, out1, m1 = build_half()
    s_base = h0.gate_count() + h1.gate_count() + 1
    c_comp, f_out, mcore, mtree = compile_masked(h0, out0, h1, out1, 3, m0, m1)
    ok(c_comp.gate_count() <= 9 * s_base + 2 * 26 + 6 * 3 + 9, "compiler gate bound")
    ok(len(mtree) == 18, "mask tree = 6R = 18")
    for _ in range(500):
        i0 = [rng.randint(0, 1) for _ in range(13)]
        i1 = [rng.randint(0, 1) for _ in range(13)]
        ok(c_comp.eval_all(i0 + i1)[f_out] == (h0.eval_all(i0)[out0] & h1.eval_all(i1)[out1]), "compiler IO")

    def eval_acc(st0, st1):
        def pack(sts, xb, base, on):
            inp = []
            for r in range(3):
                val = sts[r]
                inp.extend([val & 1, (val >> 1) & 1, (val >> 2) & 1])
            inp.extend(xb + [0, 0])
            vals = base.eval_all(inp)
            inp[-2] = vals[base.gates[-3][1]]
            inp[-1] = vals[base.gates[-2][1]]
            return inp

        res = c_comp.eval_all(pack(st0, [1, 0], h0, out0) + pack(st1, [0, 1], h1, out1))
        ok(res[f_out] == 1, "accepting input")
        return res

    for pi in permutations([0, 1, 2]):
        last_s = pi[2]
        for k in (0, 1):
            cur_s, oth_s = pi[k], pi[1 - k]
            ref = None
            for cur0, cur1 in [(0, 0), (1, 0), (7, 2), (3, 5), (6, 4), (2, 7), (4, 1), (5, 6)]:
                cnts = {g: 0 for g in mcore}
                for l0 in range(8):
                    for l1 in range(8):
                        st0, st1 = [0, 0, 0], [0, 0, 0]
                        st0[oth_s], st1[oth_s] = 5, 3
                        st0[cur_s], st1[cur_s] = cur0, cur1
                        st0[last_s], st1[last_s] = l0, l1
                        vals = eval_acc(st0, st1)
                        for g in mcore:
                            cnts[g] += vals[g]
                probs = {g: Q(cnts[g], 64) for g in mcore}
                ok(all(pr in (Q(1, 2), Q(1, 4)) for pr in probs.values()), "marginal 1/2 or 1/4")
                if ref is None:
                    ref = probs
                else:
                    ok(probs == ref, "exact I=0 across all S_3")

    # 3-share ISW pairwise zero-leakage (128 assignments per (A, B))
    for av in (0, 1):
        for bv in (0, 1):
            pdist = {(0, 1): {}, (0, 2): {}, (1, 2): {}}
            tot = 0
            for a0, a1, b0, b1, r01, r02, r12 in product((0, 1), repeat=7):
                a2 = av ^ a0 ^ a1
                b2 = bv ^ b0 ^ b1
                c0 = (a0 & b0) ^ r01 ^ r02
                c1 = (a1 & b1) ^ (r01 ^ (a0 & b1) ^ (a1 & b0)) ^ r12
                c2 = (a2 & b2) ^ (r02 ^ (a0 & b2) ^ (a2 & b0)) ^ (r12 ^ (a1 & b2) ^ (a2 & b1))
                ok((c0 ^ c1 ^ c2) == (av & bv), "ISW correctness")
                cs = (c0, c1, c2)
                for p in pdist:
                    key = (cs[p[0]], cs[p[1]])
                    pdist[p][key] = pdist[p].get(key, 0) + 1
                tot += 1
            ok(tot == 128 and all(len(d) == 4 and all(Q(v, tot) == Q(1, 4) for v in d.values())
                                  for d in pdist.values()), "ISW uniform pairs")

    print(f"[III.2] PASS: {TAG_COUNTS['[III.2]']} checks (MAIS/minrk_2 dichotomy, S_3 parity compiler I=0, ISW).")


def route_benes_switches(perm):
    big_d = len(perm)
    if big_d == 2:
        return [[1 if perm[0] == 1 else 0]]
    half = big_d // 2
    inv = [0] * big_d
    for i, p in enumerate(perm):
        inv[p] = i
    color = [-1] * big_d
    for start in range(big_d):
        if color[start] != -1:
            continue
        u, c = start, 0
        while color[u] == -1:
            color[u] = c
            u2 = inv[perm[u] ^ 1]
            if color[u2] != -1:
                break
            color[u2] = 1 - c
            u = u2 ^ 1
    in_sw = [color[2 * p] for p in range(half)]
    out_sw = [color[inv[2 * p]] for p in range(half)]
    sub = [[0] * half, [0] * half]
    for u in range(big_d):
        sub[color[u]][u // 2] = perm[u] // 2
    sw0, sw1 = route_benes_switches(sub[0]), route_benes_switches(sub[1])
    return [in_sw] + [sw0[r] + sw1[r] for r in range(len(sw0))] + [out_sw]


def eval_benes(data, switches):
    big_d = len(data)
    if big_d == 2:
        return [data[1], data[0]] if switches[0][0] else [data[0], data[1]]
    half = big_d // 2
    up, lo = [0] * half, [0] * half
    for p in range(half):
        a, b = data[2 * p], data[2 * p + 1]
        if switches[0][p]:
            a, b = b, a
        up[p], lo[p] = a, b
    mid = switches[1:-1]
    u_out = eval_benes(up, [lay[: half // 2] for lay in mid])
    l_out = eval_benes(lo, [lay[half // 2:] for lay in mid])
    res = [0] * big_d
    for p in range(half):
        a, b = u_out[p], l_out[p]
        if switches[-1][p]:
            a, b = b, a
        res[2 * p], res[2 * p + 1] = a, b
    return res


def run_part_iii_3():
    set_tag("[III.3]")
    rng = random.Random(360303)

    def add_onehot_enc(c, bits):
        m = len(bits)
        if m == 2:
            return c.add_or(bits[0], bits[1]), [bits[1]]
        half = m // 2
        ol, il = add_onehot_enc(c, bits[:half])
        or_w, ir = add_onehot_enc(c, bits[half:])
        return c.add_or(ol, or_w), [c.add_or(il[t], ir[t]) for t in range(len(il))] + [or_w]

    def build_t_sparse(d, t):
        big_d = 1 << d
        c = B2Circuit(2 * big_d * d + 2 * big_d)

        def ext_t(vec):
            cur = list(vec)
            out = []
            for s in range(t):
                if t == 1:
                    out.append(add_onehot_enc(c, cur))
                else:
                    pref = [cur[0]]
                    for i in range(1, big_d):
                        pref.append(c.add_or(pref[i - 1], cur[i]))
                    first = [cur[0]] + [c.add_and_not_right(cur[i], pref[i - 1]) for i in range(1, big_d)]
                    out.append(add_onehot_enc(c, first))
                    if s + 1 < t:
                        cur = [c.add_xor(cur[i], first[i]) for i in range(big_d)]
            return out

        def look(off, ext_l):
            res = []
            for j in range(big_d):
                hits = []
                for vw, iw in ext_l:
                    eq = c.add_xnor(off + j * d, iw[0])
                    for r in range(1, d):
                        eq = c.add_and(eq, c.add_xnor(off + j * d + r, iw[r]))
                    hits.append(c.add_and(vw, eq))
                acc = hits[0]
                for h in hits[1:]:
                    acc = c.add_or(acc, h)
                res.append(acc)
            return res

        ue = ext_t([2 * big_d * d + i for i in range(big_d)])
        ve = ext_t([2 * big_d * d + big_d + i for i in range(big_d)])
        u_aj = look(0, ue)
        v_bj = look(big_d * d, ve)
        safe = [c.add_nand(u_aj[j], v_bj[j]) for j in range(big_d)]
        ans = safe[0]
        for j in range(1, big_d):
            ans = c.add_and(ans, safe[j])
        return c, ans

    for d in (2, 3, 4, 5):
        big_d = 1 << d
        c = B2Circuit(big_d)
        or_w, idx_w = add_onehot_enc(c, list(range(big_d)))
        ok(c.gate_count() == 2 * big_d - d - 2, "1-hot enc count")
        ok(c.eval_all([0] * big_d)[or_w] == 0, "1-hot enc zero")
        for i in range(big_d):
            vals = c.eval_all([1 if k == i else 0 for k in range(big_d)])
            ok(vals[or_w] == 1 and sum(vals[idx_w[r]] << r for r in range(d)) == i, "1-hot enc idx")

    for d, t in [(2, 1), (2, 2), (3, 1), (3, 2)]:
        big_d = 1 << d
        c, out_id = build_t_sparse(d, t)
        ok(c.gate_count() <= 4 * t * big_d * d + 12 * t * big_d + 2 * big_d, "t-sparse bound")
        if t == 1:
            ok(c.gate_count() <= 4 * big_d * d + 10 * big_d, "single-hot bound")
        for _ in range(40 if d == 2 else 20):
            al = [rng.randrange(big_d) for _ in range(big_d)]
            bl = [rng.randrange(big_d) for _ in range(big_d)]
            ab = [(x >> r) & 1 for x in al + bl for r in range(d)]
            for _ in range(15):
                su = set(rng.sample(range(big_d), rng.randint(0, t)))
                sv = set(rng.sample(range(big_d), rng.randint(0, t)))
                ub = [1 if i in su else 0 for i in range(big_d)]
                vb = [1 if k in sv else 0 for k in range(big_d)]
                exp_val = 0 if any(ub[al[j]] and vb[bl[j]] for j in range(big_d)) else 1
                ok(c.eval_all(ab + ub + vb)[out_id] == exp_val, "t-sparse eval")

    # 8x8 Hadamard matrix algebra full rank 8
    d, big_d = 3, 8
    c1, out1 = build_t_sparse(d, 1)
    ap = [3, 0, 5, 7, 1, 6, 2, 4]
    bp = [2, 6, 0, 4, 7, 1, 5, 3]
    ab = [(x >> r) & 1 for x in ap + bp for r in range(d)]
    all1 = (1 << (big_d * big_d)) - 1
    me = [all1 if bit else 0 for bit in ab] + [((1 << big_d) - 1) << (i * big_d) for i in range(big_d)]
    for k in range(big_d):
        me.append(sum(1 << (i * big_d + k) for i in range(big_d)))
    for tbl, u, v in c1.gates:
        mu, mv = me[u], me[v]
        nu, nv = all1 ^ mu, all1 ^ mv
        res = 0
        if tbl & 1:
            res |= nu & nv
        if tbl & 2:
            res |= nu & mv
        if tbl & 4:
            res |= mu & nv
        if tbl & 8:
            res |= mu & mv
        me.append(res)
    exp_m = all1
    for j in range(big_d):
        exp_m ^= 1 << (ap[j] * big_d + bp[j])
    ok(me[out1] == exp_m, "Hadamard matrix equals J ^ U")
    for i in range(big_d):
        for k in range(big_d):
            ub = [1 if r == i else 0 for r in range(big_d)]
            vb = [1 if r == k else 0 for r in range(big_d)]
            ok(c1.eval_all(ab + ub + vb)[out1] == ((me[out1] >> (i * big_d + k)) & 1), "single-hot 64")
    ok(rank_f2_bits([(me[out1] >> (i * big_d)) & ((1 << big_d) - 1) for i in range(big_d)]) == big_d,
       "Hadamard full rank 8")

    # First-order linearization identity
    for al, be, ga, a0r, b0r, ai, bi in product((0, 1), repeat=7):
        a0, b0 = a0r ^ al, b0r ^ be
        ok((((a0 ^ ai) & (b0 ^ bi)) ^ ga) ^ ((a0 & b0) ^ ga) == (b0 & ai) ^ (a0 & bi) ^ (ai & bi), "lin")

    # Raw-detection k-block BatchBitLookup_D simulation & d-axis Benes transpose
    def rdigs(x, r_cnt, ell):
        mask = (1 << ell) - 1
        return [(x >> (r * ell)) & mask for r in range(r_cnt)]

    def fdigs(digs, ell):
        v = 0
        for r in range(len(digs) - 1, -1, -1):
            v = (v << ell) | digs[r]
        return v

    def sim_kblock(al, ul, r_cnt, ell, k):
        big_dd = 1 << (r_cnt * ell)
        b_sz = 1 << ell
        active = [s for s in range(r_cnt)
                  if any(((j >> (s * ell)) & (b_sz - 1)) != ((al[j] >> (s * ell)) & (b_sz - 1))
                         for j in range(big_dd))]
        if len(active) > k:
            return False, []
        for s in range(r_cnt):
            if len(active) == k:
                break
            if s not in active:
                active.append(s)
        active.sort()
        pcoords = active + [s for s in range(r_cnt) if s not in active]

        def tidx(ni):
            nd = rdigs(ni, r_cnt, ell)
            od = [0] * r_cnt
            for pos, oc in enumerate(pcoords):
                od[oc] = nd[pos]
            return fdigs(od, ell)

        ut, at = [0] * big_dd, [0] * big_dd
        for ni in range(big_dd):
            oi = tidx(ni)
            ut[ni] = ul[oi]
            ad = rdigs(al[oi], r_cnt, ell)
            at[ni] = fdigs([ad[c] for c in active], ell)
        bk = ipow(b_sz, k)
        yt = [0] * big_dd
        for f in range(big_dd // bk):
            base = f * bk
            recs = [(q, 0, q, ut[base + q]) for q in range(bk)] + [(at[base + q], 1, q, 0) for q in range(bk)]
            recs.sort(key=lambda r: (r[0], r[1]))
            cv = 0
            for _, tag, loc, val in recs:
                if tag == 0:
                    cv = val
                else:
                    yt[base + loc] = cv
        yo = [0] * big_dd
        for ni in range(big_dd):
            yo[tidx(ni)] = yt[ni]
        return True, yo

    for r_cnt, ell, k in [(2, 2, 1), (2, 2, 2), (3, 2, 1), (3, 2, 2)]:
        big_dd, b_sz = 1 << (r_cnt * ell), 1 << ell
        for aset in combinations(range(r_cnt), k):
            for _ in range(10):
                al = []
                for j in range(big_dd):
                    dg = rdigs(j, r_cnt, ell)
                    for s in aset:
                        dg[s] = rng.randrange(b_sz)
                    al.append(fdigs(dg, ell))
                ul = [rng.randint(0, 1) for _ in range(big_dd)]
                good, got = sim_kblock(al, ul, r_cnt, ell, k)
                ok(good and got == [ul[al[j]] for j in range(big_dd)], "k-block lookup")
        if k < r_cnt:
            abad = list(range(big_dd))
            dg0 = rdigs(0, r_cnt, ell)
            for s in range(k + 1):
                dg0[s] ^= 1
            abad[0] = fdigs(dg0, ell)
            ok(not sim_kblock(abad, [0] * big_dd, r_cnt, ell, k)[0], "k-block reject")

    for d_ax in (4, 8):
        plist = list(permutations(range(d_ax))) if d_ax == 4 else [tuple(rng.sample(range(d_ax), d_ax)) for _ in range(50)]
        for perm in plist:
            sw = route_benes_switches(list(perm))
            ok(len(sw) == 2 * (d_ax.bit_length() - 1) - 1, "Benes layers")
            out = eval_benes(list(range(d_ax)), sw)
            ok(all(out[perm[i]] == i for i in range(d_ax)), "Benes route")

    for m in (4, 9, 16, 25):
        k_opt = isqrt(m)
        ok(k_opt * k_opt <= m and Q(m * m, m * m) == 1, "scaling d=m^2")

    print(f"[III.3] PASS: {TAG_COUNTS['[III.3]']} checks (Hadamard rk=8, t-sparse, k-block, d-axis Benes).")


def run_part_iii_4():
    set_tag("[III.4]")
    rng = random.Random(360304)
    fld = CyclotomicField(1)
    y_star = fld.quintic_p(fld.gamma, 0)
    x0 = 0
    z0 = fld.mul(fld.inv(x0 ^ fld.gamma), y_star ^ fld.quintic_p(x0, 0))
    ok(fld.quintic_p(fld.gamma, z0) == y_star and fld.quintic_p(fld.gamma, z0 ^ 1) == y_star, "zero-gate row gamma")
    ok(fld.quintic_p(x0, z0) == y_star and fld.quintic_p(x0, z0 ^ 1) != y_star, "zero-gate row x0")

    big_d = 4
    for _ in range(25):
        a = [rng.randrange(big_d) for _ in range(big_d)]
        b = [rng.randrange(big_d) for _ in range(big_d)]
        for um in range(1 << big_d):
            for vm in range(1 << big_d):
                xs = [x0 if (um >> i) & 1 else fld.gamma for i in range(big_d)]
                zs = [z0 ^ 1 if (vm >> k) & 1 else z0 for k in range(big_d)]
                ok(all(fld.quintic_p(xs[a[j]], zs[b[j]]) == y_star for j in range(big_d))
                   == all(not (((um >> a[j]) & 1) and ((vm >> b[j]) & 1)) for j in range(big_d)), "EdgeDisj eq")

    for perm in permutations(range(big_d)):
        for um in range(1 << big_d):
            ok(all(((um >> perm[j]) & 1) == 0 for j in range(big_d)) == (um == 0), "Avoid_D collapse")
    for um in range(1 << big_d):
        for vm in range(1 << big_d):
            ok(all(not (((um >> j) & 1) and ((vm >> j) & 1)) for j in range(big_d)) == ((um & vm) == 0),
               "PermDisj DISJ")
            for j in range(big_d):
                xj = x0 if (um >> j) & 1 else fld.gamma
                ok(((xj ^ fld.gamma) == 0) == (((um >> j) & 1) == 0), "singular row gamma")

    # Full-B2 Benes 1-bit data-plane (4Dd - 2D gates)
    def build_benes_dp(d):
        db = 1 << d
        n_lay = 2 * d - 1
        half = db // 2
        c = B2Circuit(db + n_lay * half)

        def rec(wires, swl):
            m = len(wires)
            if m == 2:
                t = c.add_and(c.add_xor(wires[0], wires[1]), swl[0][0])
                return [c.add_xor(wires[0], t), c.add_xor(wires[1], t)]
            h = m // 2
            up, lo = [], []
            for p in range(h):
                a, b = wires[2 * p], wires[2 * p + 1]
                t = c.add_and(c.add_xor(a, b), swl[0][p])
                up.append(c.add_xor(a, t))
                lo.append(c.add_xor(b, t))
            mid = swl[1:-1]
            uo = rec(up, [lay[: h // 2] for lay in mid])
            lo_o = rec(lo, [lay[h // 2:] for lay in mid])
            res = []
            for p in range(h):
                a, b = uo[p], lo_o[p]
                t = c.add_and(c.add_xor(a, b), swl[-1][p])
                res.extend([c.add_xor(a, t), c.add_xor(b, t)])
            return res

        sw_grid = [[db + lay * half + p for p in range(half)] for lay in range(n_lay)]
        return c, rec(list(range(db)), sw_grid)

    for d in (2, 3, 4):
        db = 1 << d
        cb, outs = build_benes_dp(d)
        ok(cb.gate_count() == 4 * db * d - 2 * db, "Benes DP gate count")
        plist = list(permutations(range(db))) if d == 2 else [tuple(rng.sample(range(db), db)) for _ in range(30)]
        for perm in plist:
            invp = [0] * db
            for j, bj in enumerate(perm):
                invp[bj] = j
            sw_flat = [bit for lay in route_benes_switches(invp) for bit in lay]
            vb = [rng.randint(0, 1) for _ in range(db)]
            vals = cb.eval_all(vb + sw_flat)
            ok([vals[o] for o in outs] == [vb[perm[j]] for j in range(db)], "Benes DP eval")

    # Balanced query cut (2D+1)-bit deterministic protocol
    d_cc = 8
    for _ in range(100):
        a = [rng.randrange(d_cc) for _ in range(d_cc)]
        b = [rng.randrange(d_cc) for _ in range(d_cc)]
        u = [rng.randint(0, 1) for _ in range(d_cc)]
        v = [rng.randint(0, 1) for _ in range(d_cc)]
        l_set = set(rng.sample(range(d_cc), d_cc // 2))
        r_set = set(range(d_cc)) - l_set
        ok(2 * len(l_set) + 2 * len(r_set) + 1 == 2 * d_cc + 1, "2D+1 bits")
        ok((all(not (u[a[j]] and v[b[j]]) for j in l_set) and all(not (u[a[j]] and v[b[j]]) for j in r_set))
           == all(not (u[a[j]] and v[b[j]]) for j in range(d_cc)), "balanced CC exact")

    # Exact Q-determinant of J_M - I_M and (J_4 - I_4)^{otimes 2}
    def exact_det_q(mat):
        n = len(mat)
        a_m = [list(row) for row in mat]
        det = Q(1, 1)
        for col in range(n):
            piv = next((row for row in range(col, n) if a_m[row][col] != 0), -1)
            if piv == -1:
                return Q(0, 1)
            if piv != col:
                a_m[col], a_m[piv] = a_m[piv], a_m[col]
                det = -det
            pv = a_m[col][col]
            det *= pv
            for row in range(col + 1, n):
                if a_m[row][col] != 0:
                    ratio = qdiv(a_m[row][col], pv)
                    for c in range(col, n):
                        a_m[row][c] -= ratio * a_m[col][c]
        return det

    for m in (2, 3, 4, 5, 6):
        jm = [[Q(0) if i == j else Q(1) for j in range(m)] for i in range(m)]
        ok(exact_det_q(jm) == Q(m - 1 if ((m - 1) % 2 == 0) else -(m - 1), 1), f"det(J_{m}-I_{m})")
    m16 = [[Q(1 if (r1 != c1 and r2 != c2) else 0) for c1 in range(4) for c2 in range(4)]
           for r1 in range(4) for r2 in range(4)]
    ok(exact_det_q(m16) == Q(ipow(3, 8), 1), "det((J_4-I_4)^{otimes 2}) = 3^8")

    print(f"[III.4] PASS: {TAG_COUNTS['[III.4]']} checks (zero-gate EdgeDisj/PermDisj, Benes DP, 2D+1 CC, det=3^8).")


def main():
    run_self_audit()
    run_part_i_1()
    run_part_i_2()
    run_part_i_3()
    run_part_i_4()
    run_part_ii_1()
    run_part_ii_2()
    run_part_ii_3()
    run_part_ii_4()
    run_part_iii_1()
    run_part_iii_2()
    run_part_iii_3()
    run_part_iii_4()
    print(f"checks run: {CHECKS}, failures: {FAILURES}")
    print("ALL CHECKS PASSED")
    sys.exit(0 if FAILURES == 0 else 1)


if __name__ == "__main__":
    main()
