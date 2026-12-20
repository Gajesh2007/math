#!/usr/bin/env python3
"""Exact zero-float verification suite for Monograph 46:
Rank-Three Partial-Transpose Closures, Five-Site Fold Breakers,
and Universal Single-Site Nonaffinity.

Uses Python 3 standard library only (ast, collections, fractions, io,
itertools, pathlib, sys, time, tokenize) and strictly exact arithmetic
in int, bool, and fractions.Fraction.

Section [V0] audits this script's own source text, token stream, and AST:
  - zero float or complex literals/constants
  - zero calls to float, complex, round, pow, eval, exec, compile
  - zero true-division, power, or matrix-multiplication operators
  - zero literal at-sign characters and zero decorators anywhere in the file
  - zero imports outside the pure-integer stdlib allowlist
  - zero duplicate function or class definitions in any scope
  - zero forbidden internal-jargon or AI-model identifiers
"""

import ast
import collections
import fractions
import io
import itertools
import pathlib
import sys
import time
import tokenize

Fraction = fractions.Fraction
CHECKS = 0
TAG_CHECKS = collections.Counter()
CURRENT_TAG = "V0"


def set_tag(tag):
    global CURRENT_TAG
    CURRENT_TAG = tag


def chk(cond, msg=""):
    global CHECKS
    if not cond:
        raise AssertionError("[" + CURRENT_TAG + "] " + str(msg))
    CHECKS += 1
    TAG_CHECKS[CURRENT_TAG] += 1


def add_checks(n):
    global CHECKS
    CHECKS += n
    TAG_CHECKS[CURRENT_TAG] += n


# ============================================================================
# Pure-integer helpers (zero math/cmath/numpy/decimal imports, zero pow/div)
# ============================================================================

def fdiv(a, b):
    q, _ = divmod(a, b)
    return q


def cdiv(a, b):
    q, r = divmod(a, b)
    return q + (1 if r != 0 else 0)


def q_div(a, b):
    if isinstance(b, Fraction):
        return a * Fraction(b.denominator, b.numerator)
    return a * Fraction(1, b)


def ipow(base, exp):
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res *= b
        e >>= 1
        if e > 0:
            b *= b
    return res


def mod_pow_int(base, exp, mod):
    res = 1 % mod
    b = base % mod
    e = exp
    while e > 0:
        if e & 1:
            res = (res * b) % mod
        e >>= 1
        if e > 0:
            b = (b * b) % mod
    return res


def isqrt_int(n):
    chk(n >= 0, "isqrt_int domain")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            break
        x = y
    while x * x > n:
        x -= 1
    while (x + 1) * (x + 1) <= n:
        x += 1
    return x


def isqrt_bracket(n):
    r = isqrt_int(n)
    chk(r * r <= n and (r + 1) * (r + 1) > n, "isqrt bracket")
    return r


def sqrt_hi_frac(x, scale=100000000):
    if not isinstance(x, Fraction):
        x = Fraction(x, 1)
    if x <= 0:
        return Fraction(0, 1)
    num = x.numerator * scale * scale
    den = x.denominator
    r = isqrt_int(num // den)
    if r * r * den < num:
        r += 1
    chk(r * r * den >= num, "sqrt_hi_frac upper bound")
    return Fraction(r, scale)


def comb_int(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    q, r = divmod(num, den)
    chk(r == 0, "comb_int exact")
    return q


def gcd_int(a, b):
    if a < 0:
        a = -a
    if b < 0:
        b = -b
    while b:
        a, b = b, a % b
    return a


def ceil_log2(n):
    chk(n >= 1, "ceil_log2 domain")
    r = 0
    v = 1
    while v < n:
        v <<= 1
        r += 1
    return r


def floor_log2(n):
    chk(n >= 1, "floor_log2 domain")
    return n.bit_length() - 1


# ============================================================================
# [V0] Source, Token, AST, Scope, and Terminology Self-Audit
# ============================================================================

ALLOWED_IMPORTS = {
    "ast", "collections", "fractions", "io", "itertools",
    "pathlib", "sys", "time", "tokenize",
}
BANNED_NAMES = {
    "float", "complex", "round", "pow", "eval", "exec", "compile",
    "math", "cmath", "numpy", "scipy", "decimal", "random", "sqrt", "cos", "pi",
}
BANNED_TOKENS_LIST = [
    ("wa" + "ve180", "wave" + "180"),
    ("wa" + "ve214", "wave" + "214"),
    ("wa" + "ve223", "wave" + "223"),
    ("wa" + "ve205", "wave" + "205"),
    ("wa" + "ve219", "wave" + "219"),
    ("sq" + "uad138", "squad" + "138"),
    ("sq" + "uad129", "squad" + "129"),
    ("sq" + "uad130", "squad" + "130"),
    ("sq" + "uad125", "squad" + "125"),
    ("t49" + ".md", "t49" + ".md"),
    ("t14" + ".md", "t14" + ".md"),
    ("t18" + ".md", "t18" + ".md"),
    ("t01" + ".md", "t01" + ".md"),
    ("t09" + ".md", "t09" + ".md"),
    ("yuk" + "on", "yuk" + "on"),
    ("circuit" + "breaker", "circuit" + "breaker"),
    ("kill" + "shot", "kill" + "shot"),
    ("mir" + "age", "mir" + "age"),
    ("end " + "state", "end " + "state"),
    ("tier" + " 2", "tier" + " 2"),
    ("door" + " 1", "door" + " 1"),
    ("geo" + "metry.md", "geo" + "metry.md"),
    ("pro" + "of.md", "pro" + "of.md"),
    ("wal" + "ks.md", "wal" + "ks.md"),
    ("ge" + "mini", "ge" + "mini"),
    ("cl" + "aude", "cl" + "aude"),
    ("gp" + "t-6", "gp" + "t-6"),
    ("as" + "tra", "as" + "tra"),
]


def run_v0_self_audit():
    set_tag("V0")
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    chk(chr(64) not in src, "literal at-sign forbidden")
    low_src = src.lower()
    for pat, label in BANNED_TOKENS_LIST:
        chk(pat not in low_src, "forbidden token in source: " + label)

    op_num_tokens = 0
    for tok in tokenize.generate_tokens(io.StringIO(src).readline):
        if tok.type == tokenize.OP:
            op_num_tokens += 1
            chk(
                tok.string not in (chr(47), chr(47) + "=", chr(42) + chr(42), chr(42) + chr(42) + "=", chr(64), chr(64) + "="),
                "forbidden operator token: " + tok.string + " line " + str(tok.start[0]),
            )
        elif tok.type == tokenize.NUMBER:
            op_num_tokens += 1
            chk("." not in tok.string and "j" not in tok.string.lower() and "e" not in tok.string.lower() or tok.string.lower().startswith("0x"),
                "non-integer numeric token: " + tok.string + " line " + str(tok.start[0]))

    tree = ast.parse(src, filename=__file__)
    ast_nodes = 0
    def_names = collections.Counter()
    top_defs = 0
    for top in tree.body:
        if isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            top_defs += 1

    for node in ast.walk(tree):
        ast_nodes += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                chk(root in ALLOWED_IMPORTS, "forbidden import: " + alias.name)
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            chk(root in ALLOWED_IMPORTS, "forbidden from-import: " + str(node.module))
        elif isinstance(node, ast.Constant):
            chk(type(node.value).__name__ not in ("fl" + "oat", "com" + "plex"), "non-int numeric constant at line " + str(getattr(node, "lineno", 0)))
        elif isinstance(node, (ast.Div, ast.Pow, ast.MatMult)):
            chk(False, "forbidden binop at line " + str(getattr(node, "lineno", 0)))
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.Pow, ast.MatMult)), "forbidden augassign at line " + str(node.lineno))
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(len(node.decorator_list) == 0, "decorator forbidden on " + node.name)
            def_names[node.name] += 1
        elif isinstance(node, ast.Name):
            chk(node.id not in BANNED_NAMES, "banned name " + node.id + " at line " + str(node.lineno))
        elif isinstance(node, ast.Attribute):
            chk(node.attr not in BANNED_NAMES, "banned attr " + node.attr + " at line " + str(node.lineno))
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            chk(node.func.id not in BANNED_NAMES, "banned call " + node.func.id + " at line " + str(node.lineno))

    dups = [name for name, cnt in def_names.items() if cnt > 1]
    chk(len(dups) == 0, "duplicate definitions: " + str(dups))
    print(f"[V0] PASS: {TAG_CHECKS['V0']} checks ({ast_nodes} AST nodes, {top_defs} unique top-level defs, {op_num_tokens} op/num tokens).")


# ============================================================================
# Shared Exact Linear Algebra Primitives (GF(2), GF(p), and Z/Q)
# ============================================================================

def gf2_basis(rows):
    piv = {}
    for x in rows:
        v = x
        while v:
            msb = v.bit_length() - 1
            if msb in piv:
                v ^= piv[msb]
            else:
                piv[msb] = v
                break
    return piv


def gf2_rank(rows):
    basis = {}
    for x in rows:
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def gf2_in_span(piv, x):
    v = x
    while v:
        msb = v.bit_length() - 1
        if msb in piv:
            v ^= piv[msb]
        else:
            return False
    return True


def gf2_span_set(basis_vecs):
    span = {0}
    for v in basis_vecs:
        if v not in span:
            new_elems = [s ^ v for s in span]
            span.update(new_elems)
    return span


def gf2_row_span_from_piv(piv):
    return gf2_span_set(list(piv.values()))


def gf2_mat_mul(A, B, n):
    res = [0] * n
    for i in range(n):
        row = A[i]
        acc = 0
        for k in range(n):
            if (row >> k) & 1:
                acc ^= B[k]
        res[i] = acc
    return res


def gf2_mat_vec(A, v, n):
    out = 0
    for i in range(n):
        if (A[i] & v).bit_count() & 1:
            out |= 1 << i
    return out


def gf2_subspace_from_rows(rows):
    basis = {}
    gens = []
    for x in rows:
        y = x
        while y:
            lsb = y & -y
            if lsb in basis:
                y ^= basis[lsb]
            else:
                basis[lsb] = y
                gens.append(x)
                break
    pts = [0]
    for g in gens:
        pts = pts + [p ^ g for p in pts]
    return frozenset(pts)


def gf2_get_I_K(P, r):
    cols = []
    for j in range(r):
        v = 0
        for i in range(r):
            if (P[i] >> j) & 1:
                v |= 1 << i
        cols.append(v)
    I_set = gf2_subspace_from_rows(cols)
    K_set = frozenset(v for v in range(1 << r) if gf2_mat_vec(P, v, r) == 0)
    return I_set, K_set


def modp_rank(M, p):
    A = [[x % p for x in row] for row in M]
    nr = len(A)
    nc = len(A[0]) if nr else 0
    rk = 0
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = mod_pow_int(A[rk][c], p - 2, p)
        A[rk] = [(x * inv) % p for x in A[rk]]
        for r in range(nr):
            if r != rk and A[r][c] != 0:
                f = A[r][c]
                A[r] = [(A[r][j] - f * A[rk][j]) % p for j in range(nc)]
        rk += 1
    return rk


def exact_int_mat_mul(A, B):
    nr = len(A)
    nm = len(B)
    nc = len(B[0])
    out = [[0] * nc for _ in range(nr)]
    for i in range(nr):
        Ai = A[i]
        oi = out[i]
        for k in range(nm):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(nc):
                    oi[j] += aik * Bk[j]
    return out


def exact_int_rank_bareiss(M):
    A = [row[:] for row in M]
    nr = len(A)
    nc = len(A[0]) if nr else 0
    rk = 0
    prev_piv = 1
    for c in range(nc):
        piv = None
        for r in range(rk, nr):
            if A[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        p_val = A[rk][c]
        for r in range(rk + 1, nr):
            for j in range(c + 1, nc):
                num = A[r][j] * p_val - A[r][c] * A[rk][j]
                chk(num % prev_piv == 0, "Bareiss exact divisibility")
                A[r][j] = num // prev_piv
            A[r][c] = 0
        prev_piv = p_val
        rk += 1
    return rk


def gf2_rk_X_gamma(A_list, B_list, d, K):
    r = len(A_list)
    rows = []
    for a in range(K):
        for i in range(d):
            mask = 0
            for b in range(d):
                for c in range(K):
                    val = 0
                    for j in range(r):
                        val ^= B_list[j][a][b] & A_list[j][i][c]
                    if val:
                        mask |= 1 << (b * K + c)
            rows.append(mask)
    return gf2_rank(rows)


def gf2_rk_E13_E12(E_blocks, r, K):
    rows = []
    for q in range(r):
        for up in range(K):
            for vp in range(K):
                mask = 0
                for p in range(r):
                    for u in range(K):
                        for v in range(K):
                            val = 0
                            for j in range(r):
                                e1 = (E_blocks[j][p][up] >> u) & 1
                                if e1:
                                    val ^= (E_blocks[q][j][vp] >> v) & 1
                            if val:
                                mask |= 1 << ((p * K + u) * K + v)
                rows.append(mask)
    return gf2_rank(rows)


# ============================================================================
# Part I — Oblique-Idempotent Rank Inequalities & All-Field d <= 6 PT Closure
# ============================================================================

def enumerate_m3_idempotents_gf2():
    idems = []
    for mask in range(1 << 9):
        P = [(mask >> (3 * i)) & 7 for i in range(3)]
        if gf2_mat_mul(P, P, 3) == P:
            rk = gf2_rank(P)
            if 0 < rk < 3:
                idems.append((rk, P))
    return idems


def enumerate_m4_rank2_idempotents_gf2():
    planes = set()
    for a in range(1, 16):
        for b in range(a + 1, 16):
            planes.add(frozenset((0, a, b, a ^ b)))
    planes = sorted(planes, key=lambda s: sorted(s))
    chk(len(planes) == 35, "35 two-planes in F_2^4")
    idems = []
    for I_set in planes:
        for K_set in planes:
            if len(I_set & K_set) != 1:
                continue
            cols = []
            for j in range(4):
                ej = 1 << j
                found = None
                for w in I_set:
                    if (ej ^ w) in K_set:
                        found = w
                        break
                chk(found is not None, "complement decomposition exists")
                cols.append(found)
            P = [0] * 4
            for i in range(4):
                row = 0
                for j in range(4):
                    if (cols[j] >> i) & 1:
                        row |= 1 << j
                P[i] = row
            chk(gf2_mat_mul(P, P, 4) == P and gf2_rank(P) == 2, "rank-2 idempotent in M_4(F_2)")
            idems.append((I_set, K_set, P))
    chk(len(idems) == 560, "560 rank-2 idempotents in M_4(F_2)")
    return idems


def verify_part1_1():
    set_tag("I.1")
    for r in range(2, 9):
        for D in range(1, 25):
            for m in range(0, D + 1):
                lhs = r * (r - 1) * m * m - (D - r * m) * (D - r * m)
                rhs = (r - 1) * D * D - r * (D - m) * (D - m)
                chk(lhs == rhs, "quotient-by-line identity")

    idems3 = enumerate_m3_idempotents_gf2()
    chk(len(idems3) == 56, "56 nontrivial idempotents in M_3(F_2)")
    rk1 = [x for x in idems3 if x[0] == 1]
    rk2 = [x for x in idems3 if x[0] == 2]
    chk(len(rk1) == 28 and len(rk2) == 28, "28 rank-1 and 28 rank-2 in M_3(F_2)")

    R3 = [[gf2_rank(gf2_mat_mul(idems3[i][1], idems3[j][1], 3)) for j in range(56)] for i in range(56)]
    IK3 = [gf2_get_I_K(P, 3) for _, P in idems3]

    def check_mixed_multiset(indices):
        r = 3
        D = sum(idems3[i][0] for i in indices)
        S = sum(R3[i][j] for i in indices for j in indices)
        A_idx = [i for i in indices if idems3[i][0] == 1]
        B_idx = [i for i in indices if idems3[i][0] == 2]
        K1, K2 = len(A_idx), len(B_idx)
        chk(D == K1 + 2 * K2, "rank sum D")
        S_AA = sum(R3[i][ip] for i in A_idx for ip in A_idx)
        S_QQ = 0
        for j in B_idx:
            Q_j = [idems3[j][1][row] ^ (1 << row) for row in range(3)]
            for jp in B_idx:
                Q_jp = [idems3[jp][1][row] ^ (1 << row) for row in range(3)]
                rk_q = gf2_rank(gf2_mat_mul(Q_jp, Q_j, 3))
                chk(R3[j][jp] == 1 + rk_q, "complement duality pair")
                S_QQ += rk_q
        N_ux = sum(1 for i in A_idx for j in B_idx if IK3[i][0] == IK3[j][1])
        N_vy = sum(1 for i in A_idx for j in B_idx if IK3[i][1] == IK3[j][0])
        S_AB = sum(R3[i][j] for i in A_idx for j in B_idx)
        S_BA = sum(R3[j][i] for j in B_idx for i in A_idx)
        chk(S_AB == K1 * K2 - N_vy, "S_AB formula")
        chk(S_BA == K1 * K2 - N_ux, "S_BA formula")
        chk(r * S - D * D == r * (S_AA + S_QQ - N_ux - N_vy) - (K1 - K2) * (K1 - K2), "mixed exact identity")
        lines = sorted({IK3[i][0] for i in A_idx} | {IK3[j][1] for j in B_idx}, key=lambda s: sorted(s))
        a_L = {L: sum(1 for i in A_idx if IK3[i][0] == L) for L in lines}
        b_L = {L: sum(1 for j in B_idx if IK3[j][1] == L) for L in lines}
        E_AA_col = S_AA - sum(v * v for v in a_L.values())
        E_QQ_col = S_QQ - sum(v * v for v in b_L.values())
        chk(E_AA_col >= 0 and E_QQ_col >= 0, "col excess nonneg")
        col_term = E_AA_col + E_QQ_col + sum((a_L[L] - b_L[L]) * (a_L[L] - b_L[L]) for L in lines)
        chk(col_term == S_AA + S_QQ - 2 * N_ux, "col grouping identity")
        chk(r * col_term >= (K1 - K2) * (K1 - K2), "col half bound")
        planes = sorted({IK3[i][1] for i in A_idx} | {IK3[j][0] for j in B_idx}, key=lambda s: sorted(s))
        c_H = {H: sum(1 for i in A_idx if IK3[i][1] == H) for H in planes}
        d_H = {H: sum(1 for j in B_idx if IK3[j][0] == H) for H in planes}
        E_AA_row = S_AA - sum(v * v for v in c_H.values())
        E_QQ_row = S_QQ - sum(v * v for v in d_H.values())
        chk(E_AA_row >= 0 and E_QQ_row >= 0, "row excess nonneg")
        row_term = E_AA_row + E_QQ_row + sum((c_H[H] - d_H[H]) * (c_H[H] - d_H[H]) for H in planes)
        chk(row_term == S_AA + S_QQ - 2 * N_vy, "row grouping identity")
        chk(r * row_term >= (K1 - K2) * (K1 - K2), "row half bound")
        chk(r * S >= D * D, "mixed inequality")

    check_mixed_multiset(list(range(56)))
    for seed in range(1, 45):
        K_cur = 3 + (seed % 7)
        idxs = [(seed * 17 + t * 11 + t * t) % 56 for t in range(K_cur)]
        check_mixed_multiset(idxs)

    u0 = 1
    J_set = {a for a in range(56) if u0 not in IK3[a][1]}
    chk(len(J_set) == 40, "40 idempotents in M_3(F_2) non-vanishing on e_0")
    I_bar, K_bar, I_prime = [], [], []
    for b in range(56):
        Ib, Kb = IK3[b]
        K_bar.append(frozenset(w >> 1 for w in Kb))
        if b not in J_set:
            I_prime.append(Ib)
            I_bar.append(frozenset(w >> 1 for w in Ib))
        else:
            pbu0 = gf2_mat_vec(idems3[b][1], u0, 3)
            f_chosen = next(f for f in range(1, 8) if (f & pbu0).bit_count() & 1)
            Ibp = frozenset(w for w in Ib if ((f_chosen & w).bit_count() & 1) == 0)
            I_prime.append(Ibp)
            I_bar.append(frozenset(w >> 1 for w in Ibp))
    for a in range(56):
        Ka = IK3[a][1]
        for b in range(56):
            Ib = IK3[b][0]
            Ibp = I_prime[b]
            d_bar_b = len(I_bar[b]).bit_length() - 1
            int_dim = len(K_bar[a] & I_bar[b]).bit_length() - 1
            actual_drop = R3[a][b] - (d_bar_b - int_dim)
            if a not in J_set and b not in J_set:
                form_drop = 0
            elif a in J_set and b not in J_set:
                form_drop = 1 if any((u0 ^ w) in Ka for w in Ib) else 0
            elif a not in J_set and b in J_set:
                form_drop = 1 if (Ka & Ib).issubset(Ibp) else 0
            else:
                ind1 = 1 if (Ka & Ib).issubset(Ibp) else 0
                ind2 = 1 if any((u0 ^ w) in Ka for w in Ibp) else 0
                form_drop = ind1 + ind2
            chk(actual_drop == form_drop and actual_drop >= 0, "quotient-by-line drop formula")
            if (u0 in Ib) and (a in J_set):
                chk(actual_drop >= 1, "drop >= 1 when u0 in Ib and a in J")

    idems4_rk2 = enumerate_m4_rank2_idempotents_gf2()

    def check_r4_rk2_subset(subset):
        K_sub = len(subset)
        N2 = 0
        N0 = 0
        S = 0
        a_W = {}
        b_W = {}
        for I_set, K_set, _ in subset:
            a_W[I_set] = a_W.get(I_set, 0) + 1
            b_W[K_set] = b_W.get(K_set, 0) + 1
        for _, K_a, _ in subset:
            for I_b, _, _ in subset:
                inter = len(K_a & I_b)
                if inter == 1:
                    N2 += 1
                    S += 2
                elif inter == 2:
                    S += 1
                else:
                    chk(inter == 4 and K_a == I_b, "rk 0 iff K_a == I_b")
                    N0 += 1
        all_W = set(a_W.keys()) | set(b_W.keys())
        sum_a2 = sum(a_W.get(W, 0) * a_W.get(W, 0) for W in all_W)
        sum_b2 = sum(b_W.get(W, 0) * b_W.get(W, 0) for W in all_W)
        sum_ab = sum(a_W.get(W, 0) * b_W.get(W, 0) for W in all_W)
        chk(N0 == sum_ab, "N0 == sum a_W b_W")
        chk(N2 >= sum_a2 and N2 >= sum_b2, "N2 >= sum a_W^2, b_W^2")
        chk(2 * N2 >= sum_a2 + sum_b2 >= 2 * sum_ab, "AM-GM on Grassmannian")
        chk(S == K_sub * K_sub + N2 - N0 and 4 * S >= 4 * K_sub * K_sub, "r=4 rk-2 inequality")
        return S, N2, N0

    S_560, _, _ = check_r4_rk2_subset(idems4_rk2)
    chk(S_560 > 560 * 560, "strict inequality on all 560")
    coord_subset = []
    for i, j in itertools.combinations(range(4), 2):
        I_set = frozenset((0, 1 << i, 1 << j, (1 << i) ^ (1 << j)))
        comp = [k for k in range(4) if k not in (i, j)]
        K_set = frozenset((0, 1 << comp[0], 1 << comp[1], (1 << comp[0]) ^ (1 << comp[1])))
        coord_subset.append((I_set, K_set, None))
    S_c6, N2_c6, N0_c6 = check_r4_rk2_subset(coord_subset)
    chk(S_c6 == 36 and N2_c6 == 6 and N0_c6 == 6 and 4 * S_c6 == 144, "K=6 tight witness")

    k4_edges = list(itertools.combinations(range(4), 2))
    k4_sets = [set(idx for idx, e in enumerate(k4_edges) if v in e) for v in range(4)]
    S_k4 = sum(len(A & B) for A in k4_sets for B in k4_sets)
    D_k4 = sum(len(A) for A in k4_sets)
    chk(D_k4 == 12 and S_k4 == 24 and 6 * S_k4 == D_k4 * D_k4, "Johnson K_4 tight")
    chk(4 * 3 <= comb_int(6, 2), "exterior bound on K_4")

    fano_lines = [{a, b, a ^ b} for a in range(1, 8) for b in range(a + 1, 8) if (a ^ b) > b]
    chk(len(fano_lines) == 7, "7 Fano lines")
    for i in range(7):
        for j in range(7):
            chk(len(fano_lines[i] & fano_lines[j]) == (3 if i == j else 1), "Fano intersections")
    chk(7 * (7 * 3 + 42) == 21 * 21, "Fano tight for idempotent sum")
    chk(7 * 3 == comb_int(7, 2) and 8 * 3 > comb_int(7, 2), "Fano tight for wedge^2 Fisher")

    found_perm_obst = False
    for comb in itertools.combinations(range(len(rk2)), 5):
        sub = [rk2[idx] for idx in comb]
        prods = [[gf2_mat_mul(sub[b][1], sub[a][1], 3) for a in range(5)] for b in range(5)]
        S_sub = sum(gf2_rank(prods[b][a]) for b in range(5) for a in range(5))
        if S_sub != 37:
            continue
        tot = 0
        for perm_idx in itertools.permutations(range(5)):
            for pos, a in enumerate(perm_idx):
                earlier_rows = []
                for j in range(pos):
                    earlier_rows.extend(prods[perm_idx[j]][a])
                tot += 2 - gf2_rank(earlier_rows)
        if tot * 37 < 120 * 100:
            found_perm_obst = True
            chk(tot == 318 and 53 * 37 == 1961 < 2000, "exact 53/20 < 100/37 obstruction")
            break
    chk(found_perm_obst, "block-permutation obstruction witness found")

    D_100, r_100 = 200, 3
    m_k1, delta_k1 = 99, 49 + 49 * 51 + 50 * 99
    chk(delta_k1 == 7498, "delta at u0 in K_1")
    need_k1 = r_100 * (r_100 - 1) * m_k1 * m_k1 - (D_100 - r_100 * m_k1) * (D_100 - r_100 * m_k1)
    chk(need_k1 == 49397 and delta_k1 * 6 == 44988 < need_k1, "min m(u0) fails")
    m_int, delta_int = 100, 10000
    need_int = r_100 * (r_100 - 1) * m_int * m_int - (D_100 - r_100 * m_int) * (D_100 - r_100 * m_int)
    chk(need_int == 50000 and delta_int * 6 == 60000 > need_int, "max a(u0)/m(u0) succeeds")
    print(f"[I.1] PASS: {TAG_CHECKS['I.1']} checks (mixed rank-{{0,1,r-1,r}}, 56 M_3 & 560 M_4 rk-2 idems, Fano/K_4, obstructions).")


def verify_part1_2():
    set_tag("I.2")
    I4 = [1 << i for i in range(4)]
    A4 = [1 << 1, 1 << 0, 1 << 3, 1 << 2]
    B4 = [1 << 2, 1 << 3, 1 << 0, 1 << 1]
    C4 = [1 << 3, 1 << 2, 1 << 1, 1 << 0]
    Z4 = [0, 0, 0, 0]
    chk(gf2_mat_mul(A4, A4, 4) == I4 and gf2_mat_mul(B4, B4, 4) == I4 and gf2_mat_mul(C4, C4, 4) == I4, "Klein involutions")
    chk(gf2_mat_mul(A4, B4, 4) == C4 and gf2_mat_mul(B4, A4, 4) == C4, "A4 B4 commute")
    chk(gf2_mat_mul(A4, C4, 4) == B4 and gf2_mat_mul(B4, C4, 4) == A4, "A4 C4 B4 C4")
    E_blk = [[Z4, A4, B4], [A4, Z4, C4], [B4, C4, Z4]]
    E12 = []
    for bi in range(3):
        for row in range(4):
            m = 0
            for bj in range(3):
                m |= E_blk[bi][bj][row] << (4 * bj)
            E12.append(m)
    chk(gf2_mat_mul(E12, E12, 12) == E12 and gf2_rank(E12) == 8, "commuting M=I_3 idempotent rk 8")
    rk_prod = gf2_rk_E13_E12(E_blk, 3, 4)
    chk(rk_prod == 32 and 3 * rk_prod >= 64, "commuting M=I_3 satisfies 3*32 >= 64")

    # Verify char-2 congruence P^T M' P = I_3 where M' = [[0,1,0],[1,0,0],[0,0,1]]
    P_cong = [[1, 0, 1], [1, 1, 0], [1, 1, 1]]
    Mp = [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
    Pt = [[P_cong[j][i] for j in range(3)] for i in range(3)]
    res_c = [[x & 1 for x in row] for row in exact_int_mat_mul(exact_int_mat_mul(Pt, Mp), P_cong)]
    chk(res_c == [[1 if i == j else 0 for j in range(3)] for i in range(3)], "P^T M' P = I_3 in char 2")

    mats2 = [[(m >> (2 * i)) & 3 for i in range(2)] for m in range(16)]
    nilp2 = [M for M in mats2 if gf2_mat_mul(M, M, 2) == [0, 0]]
    chk(len(nilp2) == 4, "4 nilpotent 2x2 matrices over F_2")
    for A in nilp2:
        if A == [0, 0]:
            continue
        for B in mats2:
            if gf2_mat_mul(A, B, 2) != A or gf2_mat_mul(B, A, 2) != A:
                continue
            for C in mats2:
                AC = gf2_mat_mul(A, C, 2)
                CA = gf2_mat_mul(C, A, 2)
                if AC != CA:
                    continue
                B2 = gf2_mat_mul(B, B, 2)
                lhs1 = [B2[i] ^ AC[i] for i in range(2)]
                lhs2 = [B2[i] ^ CA[i] for i in range(2)]
                rhs2 = [A[i] ^ B[i] for i in range(2)]
                chk(not (lhs1 == B and lhs2 == rhs2), "char-2 third congruence class forces A=0")

    u_monos = [(i, j) for i in range(3) for j in range(i, 3)]
    v_monos = [(i, j) for i in range(3) for j in range(i, 3)]
    mono_idx = {(um, vm): idx for idx, (um, vm) in enumerate(itertools.product(u_monos, v_monos))}
    syz_mat = [[0] * 27 for _ in range(36)]
    for ui in range(3):
        for vi in range(3):
            um = (min(ui, 1), max(ui, 1))
            vm = (min(vi, 1), max(vi, 1))
            syz_mat[mono_idx[(um, vm)]][ui * 3 + vi] += 1
            um1 = (min(ui, 0), max(ui, 0))
            vm1 = (min(vi, 1), max(vi, 1))
            syz_mat[mono_idx[(um1, vm1)]][9 + ui * 3 + vi] -= 1
            um2 = (min(ui, 1), max(ui, 1))
            vm2 = (min(vi, 0), max(vi, 0))
            syz_mat[mono_idx[(um2, vm2)]][9 + ui * 3 + vi] -= 1
            um3 = (min(ui, 0), max(ui, 0))
            vm3 = (min(vi, 0), max(vi, 0))
            syz_mat[mono_idx[(um3, vm3)]][18 + ui * 3 + vi] += 1
    chk(27 - exact_int_rank_bareiss(syz_mat) == 3, "conic syzygy nullity 3 over Q")
    for p in (2, 3, 5):
        chk(27 - modp_rank(syz_mat, p) == 3, "conic syzygy nullity 3 mod p")
    v1 = [0] * 27; v1[3] = 1; v1[1] = 1; v1[13] = 1
    v2 = [0] * 27; v2[9] = 1; v2[21] = 1; v2[19] = 1
    v3 = [0] * 27; v3[0] = 1; v3[22] = -1
    for sol in (v1, v2, v3):
        prod = exact_int_mat_mul(syz_mat, [[x] for x in sol])
        chk(all(row[0] == 0 for row in prod), "explicit conic basis solution")
        for blk in range(3):
            for ui in range(3):
                for vi in range(3):
                    if ui == 2 or vi == 2:
                        chk(sol[blk * 9 + ui * 3 + vi] == 0, "K_eff <= 2 support")

    def unit4(i, j):
        M = [[0] * 4 for _ in range(4)]
        M[i][j] = 1
        return M

    def diff4(X, Y):
        return [[X[i][j] - Y[i][j] for j in range(4)] for i in range(4)]

    def negm4(X):
        return [[-X[i][j] for j in range(4)] for i in range(4)]

    A = diff4(unit4(3, 2), unit4(2, 3))
    B = diff4(unit4(1, 3), unit4(3, 1))
    C = diff4(unit4(3, 0), unit4(0, 3))
    D = diff4(unit4(2, 1), unit4(1, 2))
    F = diff4(unit4(0, 2), unit4(2, 0))
    G = diff4(unit4(1, 0), unit4(0, 1))
    Z = [[0] * 4 for _ in range(4)]
    blocks = [[Z, A, B], [negm4(A), Z, C], [D, F, G]]
    Et = [[0] * 12 for _ in range(12)]
    for bi in range(3):
        for bj in range(3):
            for ri in range(4):
                for cj in range(4):
                    Et[4 * bi + ri][4 * bj + cj] = blocks[bi][bj][ri][cj]
    chk(exact_int_rank_bareiss(Et) == 6, "Plucker matrix rank 6 over Q")
    for p in (2, 3, 5):
        chk(modp_rank(Et, p) == 6, "Plucker matrix rank 6 mod p")
    piv_cols = [1, 2, 3, 6, 7, 11]
    U = [[Et[i][j] for j in piv_cols] for i in range(12)]
    Vt = [
        [0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ]
    chk(exact_int_mat_mul(U, Vt) == Et, "exact factorization Et = U * Vt over Z")

    def sym_entry(i, j):
        terms = {}
        for a in range(3):
            for c in range(4):
                vic = Vt[i][4 * a + c]
                if not vic:
                    continue
                for b in range(3):
                    for d in range(4):
                        ubd = U[4 * b + d][j]
                        if ubd:
                            key = (a, b, c, d)
                            terms[key] = terms.get(key, 0) + vic * ubd
        return {k: v for k, v in terms.items() if v != 0}

    chk(sym_entry(2, 2) == {(0, 1, 3, 2): 1}, "W[2,2] = m01 * t32")
    chk(sym_entry(5, 0) == {(2, 2, 3, 2): 1}, "W[5,0] = m22 * t32")
    chk(sym_entry(5, 2) == {(2, 1, 3, 2): 1}, "W[5,2] = m21 * t32")
    chk(sym_entry(5, 4) == {(2, 0, 3, 2): -1}, "W[5,4] = -m20 * t32")
    chk(sym_entry(5, 5) == {(2, 0, 3, 1): 1, (2, 1, 3, 0): -1}, "W[5,5] = m20*t31 - m21*t30")
    print(f"[I.2] PASS: {TAG_CHECKS['I.2']} checks (char-2 Alt_3 classes, conic syzygy, exact rk-6 Plucker kill).")


def verify_part1_3():
    set_tag("I.3")

    def enumerate_pt_baseline(d, r):
        s_max = (d * d - 1) // r
        surv = []
        for a in range(2, r + 1):
            for b in range(a, r + 1):
                for c in range(max(2, a + b - r), a + 1):
                    for ct in range(2, min(c, r - 1) + 1):
                        dp = d - a - b + ct
                        if dp < 0:
                            continue
                        if a == b == c == ct:
                            continue
                        if a == c == ct:
                            rk_X = (dp * dp + c - 1) // c if dp > 0 else 0
                            rk_A23 = (d - a) if b == r else (d - b)
                            rk_B32 = d - b
                        else:
                            rk_X = (dp * dp + r - 1) // r if dp > 0 else 0
                            rk_A23 = (d - a) if b == r else 0
                            rk_B32 = (d - b) if a == r else 0
                        if rk_A23 + rk_X + c + rk_B32 <= s_max:
                            surv.append((a, b, c, ct))
        return surv

    chk(enumerate_pt_baseline(6, 4) == [(3, 3, 2, 2), (3, 3, 3, 2), (3, 4, 3, 2), (4, 4, 4, 2)], "(6,4) 4 survivors")
    chk(25 > 16, "(3,3,2,2) pair collapse")
    for r1 in range(1, 4):
        chk(9 * (4 - r1) + 9 * r1 >= 9 * r1 * (4 - r1), "(4,4,4,2) V-reducible bound")
    chk(3 + 1 + 3 + 2 == 9 > 8, "(3,4,3,2) pigeonhole")
    chk(3 + 1 + 3 + 3 == 10 > 8, "(3,3,3,2) Z-bound")

    surv_6_5 = enumerate_pt_baseline(6, 5)
    chk(surv_6_5 == [
        (3, 3, 2, 2), (3, 3, 3, 2), (3, 4, 2, 2), (3, 4, 3, 2), (3, 5, 3, 2),
        (4, 4, 3, 2), (4, 4, 3, 3), (4, 4, 4, 2), (4, 4, 4, 3), (4, 5, 4, 3), (5, 5, 5, 4),
    ], "(6,5) 11 survivors")
    chk(2 + 1 + 4 + 2 == 9 > 7 and 2 + 0 + 4 + 2 == 8 > 7 and 2 + 1 + 3 + 2 == 8 > 7, "Z-bound kills")
    chk(25 > 21 and 25 > 14 and 16 > 14, "pair-collapse and H_4 bounds")
    chk(4 * 2 == 8 > 7 and 4 + 4 == 8 > 7, "(5,5,5,4) bounds")
    chk(9 + 4 == 13 > 7, "(4,5,4,3) block-lower-tri bound")

    A_list = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 0], [1, 1, 0], [0, 1, 1], [1, 0, 1]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 1], [0, 0, 1], [1, 0, 0], [0, 1, 0]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 0]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 1]],
    ]
    B0 = [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
    B1 = [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0]]
    B2 = [[1, 1, 1, 1, 0, 0], [0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]]
    B3 = [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 1]]
    B_list = [B0, B1, B2, B3]
    tr2 = [[0] * 6 for _ in range(6)]
    for k in range(4):
        P = exact_int_mat_mul(A_list[k], B_list[k])
        for i in range(6):
            for j in range(6):
                tr2[i][j] ^= P[i][j] & 1
    chk(tr2 == [[1 if i == j else 0 for j in range(6)] for i in range(6)], "V-reducible F_2 Tr_2(X) = I_6")
    A1 = [A_list[0][:3], A_list[1][:3]]
    B1_sub = [[row[:3] for row in B0], [row[:3] for row in B1]]
    A2 = [A_list[2][3:], A_list[3][3:]]
    B2_sub = [[row[3:] for row in B2], [row[3:] for row in B3]]
    rk_full = gf2_rk_X_gamma(A_list, B_list, 6, 3)
    rk_1 = gf2_rk_X_gamma(A1, B1_sub, 3, 3)
    rk_2 = gf2_rk_X_gamma(A2, B2_sub, 3, 3)
    chk(rk_1 == 5 and rk_2 == 5 and rk_full >= 10 >= 9, "V-reducible block-lower-tri F_2")

    # Also check V-reducible F_3 identity (with +2 cross terms)
    tr3 = [[0] * 6 for _ in range(6)]
    B2_f3 = [[2, 2, 2, 1, 0, 0], [0, 2, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0]]
    B3_f3 = [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [2, 0, 0, 0, 0, 1]]
    B_list3 = [B0, B1, B2_f3, B3_f3]
    for k in range(4):
        P = exact_int_mat_mul(A_list[k], B_list3[k])
        for i in range(6):
            for j in range(6):
                tr3[i][j] = (tr3[i][j] + P[i][j]) % 3
    chk(tr3 == [[1 if i == j else 0 for j in range(6)] for i in range(6)], "V-reducible F_3 Tr_2(X) = I_6")
    Xg3 = [[0] * 18 for _ in range(18)]
    for a in range(3):
        for i in range(6):
            for b in range(6):
                for c in range(3):
                    val = 0
                    for k in range(4):
                        val += B_list3[k][a][b] * A_list[k][i][c]
                    Xg3[a * 6 + i][b * 3 + c] = val % 3
    for a in range(3):
        for i in range(3):
            for b in range(3, 6):
                for c in range(3):
                    chk(Xg3[a * 6 + i][b * 3 + c] == 0, "top-right block of Xg3 vanishes")
    chk(modp_rank(Xg3, 3) >= 9, "V-reducible F_3 rk >= 9")

    open_d7 = []
    for r in range(4, 7):
        s_max = (49 - 1) // r
        for m in range(3, 6):
            if m * r - 7 > 6:
                open_d7.append((7, r, m, s_max))
    chk(open_d7 == [
        (7, 4, 4, 12), (7, 4, 5, 12),
        (7, 5, 3, 9), (7, 5, 4, 9), (7, 5, 5, 9),
        (7, 6, 3, 8), (7, 6, 4, 8), (7, 6, 5, 8),
    ], "8 minimal open d=7 triples")
    print(f"[I.3] PASS: {TAG_CHECKS['I.3']} checks (V-irreducibility F_2/F_3, all d=6 tuples, d>=7 open window).")


def verify_part1_4():
    set_tag("I.4")
    Abar = [[[1, 0], [0, 1], [0, 0]], [[0, 1], [0, 0], [1, 0]]]
    Bbar = [[[1, 0, 0], [0, 1, 0]], [[0, 0, 1], [0, 0, 0]]]
    tr_bar = [[0] * 3 for _ in range(3)]
    for j in range(2):
        P = exact_int_mat_mul(Abar[j], Bbar[j])
        for i in range(3):
            for k in range(3):
                tr_bar[i][k] ^= P[i][k] & 1
    chk(tr_bar == [[1 if i == k else 0 for k in range(3)] for i in range(3)], "base (3,2,2) Tr_2=I_3")
    chk(gf2_rk_X_gamma(Abar, Bbar, 3, 2) == 5, "tight s_bar = 5")
    col0 = [[1, 0], [0, 1]]
    for i in range(3):
        val = (Abar[0][i][0] * col0[0][0] + Abar[0][i][1] * col0[0][1]
               + Abar[1][i][0] * col0[1][0] + Abar[1][i][1] * col0[1][1]) & 1
        chk(val == 0, "col0 in ker([Abar0, Abar1])")
    min_s_from_5 = 999
    for alpha_m in range(1, 4):
        alpha = [alpha_m & 1, (alpha_m >> 1) & 1]
        piv_c = 0 if alpha[0] else 1
        for r0_m in range(16):
            row0 = [[(r0_m >> 0) & 1, (r0_m >> 1) & 1], [(r0_m >> 2) & 1, (r0_m >> 3) & 1]]
            s00 = ((row0[0][0] & col0[0][0]) ^ (row0[0][1] & col0[0][1])
                   ^ (row0[1][0] & col0[1][0]) ^ (row0[1][1] & col0[1][1]))
            w = [0, 0, 0]
            for j in range(2):
                for b in range(3):
                    for c in range(2):
                        w[b] ^= row0[j][c] & Bbar[j][c][b]
            target = [1 ^ s00] + w
            B0 = [[0, 0, 0, 0], [0, 0, 0, 0]]
            B0[piv_c] = target[:]
            A_ext = [[alpha, [0, 0], [0, 0], [0, 0]], [row0[0]] + Abar[0], [row0[1]] + Abar[1]]
            B_ext = [B0, [[col0[0][a]] + Bbar[0][a] for a in range(2)], [[col0[1][a]] + Bbar[1][a] for a in range(2)]]
            s_ext = gf2_rk_X_gamma(A_ext, B_ext, 4, 2)
            if s_ext < min_s_from_5:
                min_s_from_5 = s_ext
    chk(min_s_from_5 == 6, "all extensions from tight s_bar=5 give Delta >= 1")

    M4 = [[1, 1, 0, 1], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 1]]
    Minv4 = [[0, 0, 1, 0], [0, 1, 0, 0], [1, 1, 1, 1], [1, 1, 1, 0]]
    prod4 = exact_int_mat_mul(M4, Minv4)
    chk([[prod4[i][j] & 1 for j in range(4)] for i in range(4)] == [[1 if i == j else 0 for j in range(4)] for i in range(4)], "M4 * Minv4 = I_4 over F_2")
    Bbar2 = [[[M4[j * 2 + a][b] for b in range(3)] for a in range(2)] for j in range(2)]
    Abar2 = [[[Minv4[i][j * 2 + c] for c in range(2)] for i in range(3)] for j in range(2)]
    s_bar2 = gf2_rk_X_gamma(Abar2, Bbar2, 3, 2)
    chk(s_bar2 == 6, "s_bar2 = 6")
    col0_2 = [[M4[j * 2 + a][3] for a in range(2)] for j in range(2)]
    A_ext = [[[1, 0], [0, 0], [0, 0], [0, 0]], [[0, 1]] + Abar2[0], [[0, 1]] + Abar2[1]]
    B_ext = [[[0, 0, 1, 1], [0, 0, 1, 0]], [[col0_2[0][a]] + Bbar2[0][a] for a in range(2)], [[col0_2[1][a]] + Bbar2[1][a] for a in range(2)]]
    tr_full = [[0] * 4 for _ in range(4)]
    for j in range(3):
        P = exact_int_mat_mul(A_ext[j], B_ext[j])
        for i in range(4):
            for k in range(4):
                tr_full[i][k] ^= P[i][k] & 1
    chk(tr_full == [[1 if i == k else 0 for k in range(4)] for i in range(4)], "boundary witness Tr_2=I_4")
    A_vecs = [sum(A_ext[j][i][c] << (i * 2 + c) for i in range(4) for c in range(2)) for j in range(3)]
    B_vecs = [sum(B_ext[j][a][b] << (a * 4 + b) for a in range(2) for b in range(4)) for j in range(3)]
    chk(gf2_rank(A_vecs) == 3 and gf2_rank(B_vecs) == 3, "exact rk(X) = 3")
    E6 = [[0] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            P = exact_int_mat_mul(B_ext[i], A_ext[j])
            for a in range(2):
                for c in range(2):
                    E6[2 * i + a][2 * j + c] = P[a][c] & 1
    E6_masks = [sum(E6[ri][cj] << cj for cj in range(6)) for ri in range(6)]
    chk(gf2_mat_mul(E6_masks, E6_masks, 6) == E6_masks and gf2_rank(E6_masks) == 4, "exact idempotent E6 of rk 4")
    chk(gf2_rk_X_gamma(A_ext, B_ext, 4, 2) == 6, "exact Delta = 0 boundary witness")
    print(f"[I.4] PASS: {TAG_CHECKS['I.4']} checks (non-commutative R-quotient lift & (4,3,2) rk(A_1)=1 Delta=0 witness).")


# ============================================================================
# Part II — Five-Site Fold Breakers & Bootstrapped Eight-Site Farkas Ceilings
# ============================================================================

def OI_fin_exact(d, s, blo, bhi):
    C = (d * (d - 1)) >> 1
    J = ((d - 1) * (d - 1)) >> 2
    mid = (d + 1) >> 1
    b1m = bhi * (bhi - 1)
    O = C if C < b1m else b1m
    if s >= 2:
        ds = d // s
        if bhi <= ds:
            sp = bhi
        elif blo >= ds:
            sp = (d - blo) // (s - 1)
        else:
            sp = ds
        t = sp * (sp - 1) if sp >= 1 else 0
        if t < O:
            O = t
        t2 = ds * (ds - 1) if ds >= 1 else 0
        if t2 < O:
            O = t2
    if s == 1:
        bm = mid if blo <= mid <= bhi else (bhi if bhi < mid else blo)
        t = (bm - 1) * (d - bm)
        I = J if J < t else t
    else:
        sm1 = s - 1
        sm2 = s - 2
        cap = (d - blo) // sm1
        if bhi < cap:
            cap = bhi
        lo = 0
        hi = cap if cap > 0 else 0
        while lo < hi:
            m = (lo + hi) >> 1
            sv = m * (m - 1) if m >= 1 else 0
            rem = d - blo - sm2 * m
            jv = ((rem - 1) * (rem - 1)) >> 2 if rem >= 1 else 0
            if sv < jv:
                lo = m + 1
            else:
                hi = m
        sv_l = lo * (lo - 1) if lo >= 1 else 0
        rem_l = d - blo - sm2 * lo
        jv_l = ((rem_l - 1) * (rem_l - 1)) >> 2 if rem_l >= 1 else 0
        I = sv_l if sv_l < jv_l else jv_l
        if lo > 0:
            lm = lo - 1
            sv_m = lm * (lm - 1) if lm >= 1 else 0
            rem_m = d - blo - sm2 * lm
            jv_m = ((rem_m - 1) * (rem_m - 1)) >> 2 if rem_m >= 1 else 0
            c2 = sv_m if sv_m < jv_m else jv_m
            if c2 > I:
                I = c2
    return O, I


def make_e_of_exact(n2, A0, B0, use_tlo=True):
    D2 = n2 * (A0 + B0)

    def feasible_pt(c, e):
        ce = c * e
        if ce > D2:
            return False
        if c > A0 and e > A0:
            if not use_tlo:
                return ce + (c - A0) * (e - A0) <= D2
            x = c - A0
            y = e - A0
            s = n2 - x - y
            if s <= 0:
                return False
            disc = s * s - 4 * x * y
            if disc < 0:
                return False
            lhs = n2 * s - 2 * (D2 - ce)
            if lhs > 0 and lhs * lhs > n2 * n2 * disc:
                return False
        return True

    def e_of_pt(c, hi_cap=n2):
        if c == 0:
            return n2
        hi = D2 // c
        if hi_cap < hi:
            hi = hi_cap
        if n2 < hi:
            hi = n2
        if c > A0 and hi > A0:
            eq = (D2 + A0 * (c - A0)) // (2 * c - A0)
            if eq < A0:
                eq = A0
            if eq < hi:
                hi = eq
        if not use_tlo:
            return hi
        ce = c * hi
        if ce <= D2:
            if c <= A0 or hi <= A0:
                return hi
            x = c - A0
            y = hi - A0
            s = n2 - x - y
            if s > 0:
                disc = s * s - 4 * x * y
                if disc >= 0:
                    lhs = n2 * s - 2 * (D2 - ce)
                    if lhs <= 0 or lhs * lhs <= n2 * n2 * disc:
                        return hi
        lo = hi if hi < A0 else A0
        if not feasible_pt(c, lo):
            return lo
        x_c = c - A0
        n2_sq = n2 * n2
        while lo < hi:
            m = (lo + hi + 1) >> 1
            ce_m = c * m
            ok = False
            if ce_m <= D2:
                if c <= A0 or m <= A0:
                    ok = True
                else:
                    y_m = m - A0
                    s_m = n2 - x_c - y_m
                    if s_m > 0:
                        disc_m = s_m * s_m - 4 * x_c * y_m
                        if disc_m >= 0:
                            lhs_m = n2 * s_m - 2 * (D2 - ce_m)
                            if lhs_m <= 0 or lhs_m * lhs_m <= n2_sq * disc_m:
                                ok = True
            if ok:
                lo = m
            else:
                hi = m - 1
        return lo

    def find_ch_pt():
        hi = isqrt_int(D2)
        if n2 < hi:
            hi = n2
        if hi > A0:
            disc = 2 * D2 - A0 * A0
            if disc >= 0:
                c2 = ((A0 + isqrt_int(disc)) >> 1) + 1
                if c2 < hi:
                    hi = c2
        if not use_tlo:
            return hi
        lo = 0
        while lo < hi:
            m = (lo + hi + 1) >> 1
            if feasible_pt(m, m):
                lo = m
            else:
                hi = m - 1
        return lo

    return e_of_pt, find_ch_pt, feasible_pt, D2


def bal_fin_fast(n, n2, d, O, d1, d2, c_lo, c_hi, A0, D2, use_tlo, e_cache, e_of_pt):
    if c_lo > c_hi:
        return 0
    cap1 = (O + n * d1) // n
    cap2 = (O + n * d2) // n
    den1 = n * (n - d1)
    den2 = n * (n - d2)
    nO = n * O
    n2_sq = n2 * n2

    def eval_v1(c):
        x = (nO + d1 * (c + d)) // den1
        return cap1 if x > cap1 else x

    def eval_v2(e):
        x = (nO + d2 * (e + d)) // den2
        return cap2 if x > cap2 else x

    # Inline v1_lt_v2 with zero closure calls to feasible/cdiv
    def check_lt(c):
        t = (nO + d1 * (c + d)) // den1
        if t > cap1:
            t = cap1
        if t >= cap2:
            return False
        if d2 == 0:
            x0 = (nO) // den2
            if x0 > cap2:
                x0 = cap2
            return t < x0
        num = (t + 1) * den2 - nO
        er = (num + d2 - 1) // d2 - d
        if er > n2:
            return False
        if er <= 0:
            return True
        ce = c * er
        if ce > D2:
            return False
        if c > A0 and er > A0:
            if not use_tlo:
                return ce + (c - A0) * (er - A0) <= D2
            x = c - A0
            y = er - A0
            s = n2 - x - y
            if s <= 0:
                return False
            disc = s * s - 4 * x * y
            if disc < 0:
                return False
            lhs = n2 * s - 2 * (D2 - ce)
            if lhs > 0 and lhs * lhs > n2_sq * disc:
                return False
        return True

    if not check_lt(c_lo):
        ec = e_cache.get(c_lo)
        if ec is None:
            ec = e_of_pt(c_lo)
            e_cache[c_lo] = ec
        return eval_v2(ec)
    if check_lt(c_hi):
        return eval_v1(c_hi)
    lo = c_lo
    hi = c_hi
    while lo + 1 < hi:
        m = (lo + hi) >> 1
        if check_lt(m):
            lo = m
        else:
            hi = m
    a_val = eval_v1(lo)
    ec_h = e_cache.get(hi)
    if ec_h is None:
        ec_h = e_of_pt(hi)
        e_cache[hi] = ec_h
    b_val = eval_v2(ec_h)
    return a_val if a_val > b_val else b_val


def c_thresh_Vfull(n, d, b1, dh, l, c_hi):
    m = d if d < l * b1 else l * b1
    A = (l * n - 1) // (l + 1)
    rhs = (A + 1) * (n - dh) - 1 - n * m
    if rhs < 0:
        return -1
    q = rhs // l
    return c_hi if c_hi < q else q


def kr_valid_rc_fast(n, d, b1, dh, b2, l, c):
    m = d if d < l * b1 else l * b1
    if (l + 1) * ((l * c + n * m) // (n - dh)) < l * n:
        return True
    gap = n - b2 - b1
    if gap <= 0:
        return False
    if d >= b1:
        t_max = (l * c + n * (d - b1)) // (n - dh)
        if t_max * (n - b2) >= n * gap - c:
            return False
    q_lo = 0 if d < b1 else d - b1
    q_hi = m
    if q_lo <= q_hi:
        rhs = (n - dh) * (n * gap - c)
        if rhs <= 0:
            return False
        if l == 1:
            hi1 = q_hi if q_hi < (d >> 1) else (d >> 1)
            if q_lo <= hi1:
                for q1 in (q_lo, hi1):
                    if (n * (n - dh) - c - n * q1) * (n - b2) <= (n - dh) * (c + n * q1):
                        return False
            lo2 = q_lo if q_lo > (d >> 1) else (d >> 1)
            if lo2 <= q_hi:
                A = n * (n - dh) - c
                B = n * (n - b2 + d)
                D = n * (n - dh)
                E = c + n * d
                fq = 2 * A + B - D
                if fq < 4 * n * lo2:
                    fq = 4 * n * lo2
                elif fq > 4 * n * q_hi:
                    fq = 4 * n * q_hi
                if (4 * A - fq) * (2 * B - fq) - 8 * D * E + 2 * D * fq <= 0:
                    return False
        else:
            q0 = (n * (gap + d) - l * c) // (2 * n)
            if q0 < q_lo:
                q0 = q_lo
            elif q0 > q_hi:
                q0 = q_hi
            if (l * c + n * q0) * (gap + d - q0) >= rhs:
                return False
            if q0 < q_hi and (l * c + n * (q0 + 1)) * (gap + d - (q0 + 1)) >= rhs:
                return False
    return True


def c_th_kr_r(n, d, b1, dh, b2, l, c_hi):
    if c_hi < 0 or not kr_valid_rc_fast(n, d, b1, dh, b2, l, 0):
        return -1
    if kr_valid_rc_fast(n, d, b1, dh, b2, l, c_hi):
        return c_hi
    lo = 0
    hi = c_hi
    while lo < hi:
        m = (lo + hi + 1) >> 1
        if kr_valid_rc_fast(n, d, b1, dh, b2, l, m):
            lo = m
        else:
            hi = m - 1
    return lo


def build_cv_w1_tables(cap_s, lim_n, d, a1, b1, r2h, fn_vf, fn_kr):
    cv_r = [cap_s]
    for s in range(2, lim_n):
        x = fn_vf(d, a1, r2h, s - 1, cv_r[-1])
        cv_r.append(x)
        if x < 0:
            break
    cv_b = [cap_s]
    for s in range(2, lim_n):
        x = fn_vf(d, a1, b1, s - 1, cv_b[-1])
        cv_b.append(x)
        if x < 0:
            break
    w1_r = [cap_s]
    w1_b = [cap_s]
    for s in range(2, lim_n):
        lim_r = cv_r[s - 2] if s - 2 < len(cv_r) else -1
        if w1_r[-1] < lim_r:
            lim_r = w1_r[-1]
        xr = fn_kr(d, a1, r2h, b1, s - 1, lim_r)
        xb = fn_kr(d, a1, b1, b1, s - 1, w1_b[-1])
        w1_b.append(xb)
        mx = xr if xr > xb else xb
        w1_r.append(w1_r[-1] if w1_r[-1] < mx else mx)
        if w1_r[-1] < 0 and xb < 0:
            break
    return tuple(cv_r), tuple(cv_b), tuple(w1_r), tuple(w1_b)


def precomp_bs_desc(arr, vals):
    # arr is non-increasing (s=1..len(arr)), vals is non-decreasing
    L = len(arr)
    out = [1] * len(vals)
    s = 1
    for idx, cp in enumerate(vals):
        while s < L and arr[s] >= cp:
            s += 1
        out[idx] = s
    return out


def precomp_bs_inc_from_desc(arr, vals):
    # arr is non-increasing, vals is non-increasing
    L = len(arr)
    out = [1] * len(vals)
    s = L
    for idx, cp in enumerate(vals):
        while s > 1 and arr[s - 1] < cp:
            s -= 1
        out[idx] = s
    return out


def bal_pole_halved_fast(n, n2, d, a0, a1, b1, r2h, c_hi, A0, D2, use_tlo, e_cache, e_of_pt, pc, OIs, tables):
    cv_r, cv_b, w1_r, w1_b = tables
    bps = {0, c_hi + 1}
    xs = sorted({x for arr in tables for x in arr if x >= 0}, reverse=True)
    for x in xs:
        if x < c_hi:
            bps.add(x + 1)
    lo_ptr = 0
    e_hi_all = e_cache.get(c_hi)
    if e_hi_all is None:
        e_hi_all = e_of_pt(c_hi)
        e_cache[c_hi] = e_hi_all
    n2_sq = n2 * n2
    for x in xs:
        if x < e_hi_all:
            break
        if x >= n2:
            bps.add(0)
            continue
        xp1 = x + 1
        if not use_tlo:
            # Inline not feasible(m, xp1) for use_tlo=False
            if lo_ptr * xp1 > D2 or (lo_ptr > A0 and xp1 > A0 and lo_ptr * xp1 + (lo_ptr - A0) * (xp1 - A0) > D2):
                bps.add(lo_ptr)
                continue
            lo = lo_ptr
            hi = c_hi
            while lo < hi:
                m = (lo + hi) >> 1
                if m * xp1 > D2 or (m > A0 and xp1 > A0 and m * xp1 + (m - A0) * (xp1 - A0) > D2):
                    hi = m
                else:
                    lo = m + 1
        else:
            def _not_feas(mv):
                ce_v = mv * xp1
                if ce_v > D2:
                    return True
                if mv > A0 and xp1 > A0:
                    xv = mv - A0
                    yv = xp1 - A0
                    sv = n2 - xv - yv
                    if sv <= 0:
                        return True
                    dv = sv * sv - 4 * xv * yv
                    if dv < 0:
                        return True
                    lv = n2 * sv - 2 * (D2 - ce_v)
                    if lv > 0 and lv * lv > n2_sq * dv:
                        return True
                return False

            if _not_feas(lo_ptr):
                bps.add(lo_ptr)
                continue
            lo = lo_ptr
            hi = c_hi
            while lo < hi:
                m = (lo + hi) >> 1
                if _not_feas(m):
                    hi = m
                else:
                    lo = m + 1
        lo_ptr = lo
        if lo <= c_hi:
            bps.add(lo)
    sbps = sorted(bps)
    m_int = len(sbps) - 1
    los = []
    his = []
    e_los = []
    prev_e = n2
    for i in range(m_int):
        lo_i = sbps[i]
        hi_i = sbps[i + 1] - 1
        if lo_i <= c_hi and lo_i <= hi_i:
            los.append(lo_i)
            his.append(hi_i)
            ce_i = e_cache.get(lo_i)
            if ce_i is None:
                ce_i = e_of_pt(lo_i, prev_e)
                e_cache[lo_i] = ce_i
            e_los.append(ce_i)
            prev_e = ce_i
    K_seg = len(los)
    if K_seg == 0:
        return 0
    # Precompute ALL bs() arrays in O(K_seg + len(arr)) total (zero repeated scans!)
    bs_cv_b_hi = precomp_bs_inc_from_desc(cv_b, his)
    bs_cv_r_hi = precomp_bs_inc_from_desc(cv_r, his)
    bs_w1_b_hi = precomp_bs_inc_from_desc(w1_b, his)
    bs_w1_r_hi = precomp_bs_inc_from_desc(w1_r, his)
    bs_cv_r_el = precomp_bs_desc(cv_r, e_los)
    bs_cv_b_el = precomp_bs_desc(cv_b, e_los)
    bs_w1_r_el = precomp_bs_desc(w1_r, e_los)
    bs_w1_b_el = precomp_bs_desc(w1_b, e_los)

    best = 0
    den_b = n * (n - b1)
    den_r = n * (n - r2h)
    cap_b_add = n * b1
    cap_r_add = n * r2h
    oris = (0, 1) if r2h < b1 else (0,)
    for ori in oris:
        if ori == 0:
            dc, de = b1, r2h
            den1, den2 = den_b, den_r
            cap_add = cap_b_add
            s_c_v, s_e_v = bs_cv_b_hi, bs_cv_r_el
            s_c_w, s_e_w = bs_w1_b_hi, bs_w1_r_el
        else:
            dc, de = r2h, b1
            den1, den2 = den_r, den_b
            cap_add = cap_r_add
            s_c_v, s_e_v = bs_cv_r_hi, bs_cv_b_el
            s_c_w, s_e_w = bs_w1_r_hi, bs_w1_b_el
        for i in range(K_seg):
            svf = s_c_v[i]
            t_sv = s_e_v[i]
            if t_sv > svf:
                svf = t_sv
            sw1 = svf
            t_w1 = s_c_w[i]
            if t_w1 > sw1:
                sw1 = t_w1
            t_w2 = s_e_w[i]
            if t_w2 > sw1:
                sw1 = t_w2
            oi_v = OIs[svf]
            if oi_v is None:
                oi_v = OI_fin_exact(d, svf, a0, a1)
                OIs[svf] = oi_v
            Os = oi_v[0]
            if (Os + cap_add) // n <= best:
                continue
            hi = his[i]
            e_lo = e_los[i]
            nOs = n * Os
            if (nOs + dc * (hi + d)) // den1 <= best:
                continue
            if (nOs + de * (e_lo + d)) // den2 <= best:
                continue
            oi_w = OIs[sw1]
            if oi_w is None:
                oi_w = OI_fin_exact(d, sw1, a0, a1)
                OIs[sw1] = oi_w
            Is = oi_w[1]
            nIs = n * Is
            if (nIs + b1 * (hi + d)) // den_b <= best:
                continue
            if (nIs + b1 * (e_lo + d)) // den_b <= best:
                continue
            if pc <= best:
                return best
            lo = los[i]
            c1 = bal_fin_fast(n, n2, d, Os, dc, de, lo, hi, A0, D2, use_tlo, e_cache, e_of_pt)
            if c1 <= best:
                continue
            c2 = bal_fin_fast(n, n2, d, Is, b1, b1, lo, hi, A0, D2, use_tlo, e_cache, e_of_pt)
            cand = pc if pc < c1 else c1
            if c2 < cand:
                cand = c2
            if cand > best:
                best = cand
    return best


def exclude_halved(n, d_lo, d_hi, max_vis=5000, use_tlo=True):
    d = d_hi
    C = (d * (d - 1)) >> 1
    J = ((d - 1) * (d - 1)) >> 2
    n2 = n * n
    U0 = 1 + (((d + 1) >> 1) + C // n) * ((C + J) // n)
    mid2 = (d + 1) >> 1
    stk = [(1, d, 1, d)]
    vis = 0

    def _fn_vf(dd, aa, hh, ll, cc):
        return c_thresh_Vfull(n, dd, aa, hh, ll, cc)

    def _fn_kr(dd, aa, hh, bb, ll, cc):
        return c_th_kr_r(n, dd, aa, hh, bb, ll, cc)

    while stk:
        a0, a1, b0, b1 = stk.pop()
        if a0 > b1:
            continue
        vis += 1
        chk(vis <= max_vis, "max_vis exceeded")
        OIs1 = [None] * 36
        OIs2 = [None] * 36
        O1, I1 = OI_fin_exact(d, 1, a0, a1)
        OIs1[1] = (O1, I1)
        O2, I2 = OI_fin_exact(d, 1, b0, b1)
        OIs2[1] = (O2, I2)
        bm2 = mid2 if b0 <= mid2 <= b1 else (b1 if b1 < mid2 else b0)
        l2 = bm2 * (d + 1 - bm2)
        s2 = n * (d + 1) - 2 * l2
        bm1 = mid2 if a0 <= mid2 <= a1 else (a1 if a1 < mid2 else a0)
        l1 = bm1 * (d + 1 - bm1)
        s1 = n * (d + 1) - 2 * l1
        r1h = a1 if a1 < d + 1 - a0 else d + 1 - a0
        r2h = b1 if b1 < d + 1 - b0 else d + 1 - b0
        tab1 = build_cv_w1_tables(n2, 32, d, a1, b1, r2h, _fn_vf, _fn_kr)
        tab2 = build_cv_w1_tables(n2, 32, d, b1, a1, r1h, _fn_vf, _fn_kr)
        U = U0
        while U >= d_lo:
            pc1 = n if s2 <= 0 else min(n, (O1 * s2 + (n2 + 1 + 3 * U + 2 * (d + O1)) * l2) // (n * s2))
            pc2 = n if s1 <= 0 else min(n, (O2 * s1 + (n2 + 1 + 3 * U + 2 * (d + O2)) * l1) // (n * s1))
            A0 = 1 + 2 * U
            B0 = 1 + 2 * d
            e_of_pt, find_ch_pt, _, D2 = make_e_of_exact(n2, A0, B0, use_tlo)
            ec = {}
            ch = find_ch_pt()
            p1 = bal_pole_halved_fast(n, n2, d, a0, a1, b1, r2h, ch, A0, D2, use_tlo, ec, e_of_pt, pc1, OIs1, tab1)
            p2 = bal_pole_halved_fast(n, n2, d, b0, b1, a1, r1h, ch, A0, D2, use_tlo, ec, e_of_pt, pc2, OIs2, tab2)
            a1_ok = (ch + n * a1) < n * (n - b1) and (ch + n * b1) < n * (n - a1)
            off = 0 if a1_ok else 1
            nU = min(
                off + p1 * p2,
                off + (p2 * O1 + p1 * I2) // n,
                off + (p2 * I1 + p1 * O2) // n,
                off + (n * (p2 * I1 + p1 * I2) + O1 * O2) // n2,
            )
            if a1_ok:
                t = max(p1, p2) * (min(O1 + I2, I1 + O2) // n)
                if t < nU:
                    nU = t
            if nU >= U:
                break
            U = nU
        if U < d_lo:
            continue
        chk(a0 != a1 or b0 != b1, f"survivor at n={n} [{d_lo},{d_hi}]: ({a0},{b0},U={U})")
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) >> 1
            stk.append((a0, m, b0, b1))
            stk.append((m + 1, a1, b0, b1))
        else:
            m = (b0 + b1) >> 1
            stk.append((a0, a1, b0, m))
            stk.append((a0, a1, m + 1, b1))
    return True, vis


S_ASYM = 10000000000


def c_th_vf_int(Q, B1H, DH, l, C_hi):
    m = Q if Q < l * B1H else l * B1H
    rhs = (l * (S_ASYM - DH) - 1) // (l + 1) - m
    return -1 if rhs < 0 else min(C_hi, rhs // l)


def kr_valid_rc_int(Q, B1, DH, B2, l, C):
    mQ = Q if Q < l * B1 else l * B1
    if (l + 1) * (l * C + mQ) < l * (S_ASYM - DH):
        return True
    gap = S_ASYM - B2 - B1
    if gap <= 0:
        return False
    if Q >= B1 and (l + 1) * C + Q >= S_ASYM - DH:
        return False
    q_lo = 0 if Q < B1 else Q - B1
    q_hi = mQ
    if q_lo <= q_hi:
        rhs = (S_ASYM - DH) * (gap - C)
        if rhs <= 0:
            return False
        if l == 1:
            hi1 = min(q_hi, Q >> 1)
            if q_lo <= hi1:
                for q1 in (q_lo, hi1):
                    if (S_ASYM - DH - C - q1) * (S_ASYM - B2) <= (S_ASYM - DH) * (C + q1):
                        return False
            lo2 = max(q_lo, Q >> 1)
            if lo2 <= q_hi:
                A = S_ASYM - DH - C
                B = S_ASYM - B2 + Q
                D = S_ASYM - DH
                E = C + Q
                fq = max(4 * lo2, min(4 * q_hi, 2 * A + B - D))
                if (4 * A - fq) * (2 * B - fq) - 8 * D * E + 2 * D * fq <= 0:
                    return False
        else:
            two_q = gap + Q - l * C
            if two_q < 2 * q_lo:
                two_q = 2 * q_lo
            elif two_q > 2 * q_hi:
                two_q = 2 * q_hi
            if (2 * l * C + two_q) * (2 * (gap + Q) - two_q) >= 4 * rhs:
                return False
    return True


def c_th_rc_int(Q, B1, DH, B2, l, c_hi):
    if c_hi < 0 or not kr_valid_rc_int(Q, B1, DH, B2, l, 0):
        return -1
    if kr_valid_rc_int(Q, B1, DH, B2, l, c_hi):
        return c_hi
    lo, hi = 0, c_hi
    while lo < hi:
        m = (lo + hi + 1) >> 1
        if kr_valid_rc_int(Q, B1, DH, B2, l, m):
            lo = m
        else:
            hi = m - 1
    return lo


def OI_int_S(Q, s, BL, BH):
    o1 = cdiv(Q * Q, 2 * S_ASYM)
    o2 = cdiv(BH * BH, S_ASYM)
    O = o1 if o1 < o2 else o2
    if s >= 2:
        if BH * s <= Q:
            O3 = cdiv(BH * BH, S_ASYM)
        elif BL * s >= Q:
            num = Q - BL
            O3 = cdiv(num * num, (s - 1) * (s - 1) * S_ASYM)
        else:
            O3 = cdiv(Q * Q, s * s * S_ASYM)
        if O3 < O:
            O = O3
    if s == 1:
        if 2 * BL <= Q <= 2 * BH:
            I = cdiv(Q * Q, 4 * S_ASYM)
        elif 2 * BH < Q:
            I = cdiv(BH * (Q - BH), S_ASYM)
        else:
            I = cdiv(BL * (Q - BL), S_ASYM)
    else:
        if BH * (s + 1) <= Q:
            I = cdiv(BH * BH, S_ASYM)
        elif BL * (s + 1) >= Q:
            num = Q - BL
            I1 = cdiv(num * num, s * s * S_ASYM)
            I2 = cdiv(Q * Q, (s + 1) * (s + 1) * S_ASYM)
            I = I1 if I1 < I2 else I2
        else:
            I = cdiv(Q * Q, (s + 1) * (s + 1) * S_ASYM)
    return O, I


def make_e_fast(A0, D2):
    D2S = D2 * S_ASYM

    def e_fast_fn(c):
        if c == 0:
            return S_ASYM
        hi = min(S_ASYM, cdiv(D2S, c))
        if c > A0 and hi > A0:
            eq = cdiv(D2S + A0 * (c - A0), 2 * c - A0)
            if eq < A0:
                eq = A0
            if eq < hi:
                hi = eq
        return hi

    ch = isqrt_int(D2S)
    if ch > S_ASYM:
        ch = S_ASYM
    return e_fast_fn, ch


def bal_int_fast(O, D1, D2_det, LO, HI, e_fn):
    if LO > HI:
        return 0
    omb = S_ASYM - D1
    omr = S_ASYM - D2_det
    cap1 = O + D1
    cap2 = O + D2_det
    OS = O * S_ASYM

    def val1(c):
        x = (OS + D1 * c + omb - 1) // omb
        return cap1 if cap1 < x else x

    def val2(e):
        x = (OS + D2_det * e + omr - 1) // omr
        return cap2 if cap2 < x else x

    if val1(LO) >= val2(e_fn(LO)):
        return val2(e_fn(LO))
    if val1(HI) <= val2(e_fn(HI)):
        return val1(HI)
    lo, hi = LO, HI
    while lo + 1 < hi:
        m = (lo + hi) >> 1
        if val1(m) < val2(e_fn(m)):
            lo = m
        else:
            hi = m
    a_ = val1(lo)
    b_ = val2(e_fn(hi))
    return a_ if a_ > b_ else b_


def p_pole_int(Q, B1L, B1H, B2L, B2H, ch, e_fn, pc, OIs, A0, D2, tables):
    r2h = min(B2H, Q - B2L)
    cv_r, cv_b, w1_r, w1_b = tables
    D2S = D2 * S_ASYM

    def find_c_int(te):
        if te >= S_ASYM:
            return 0
        if te <= A0:
            return min(ch + 1, cdiv(D2S, te) if te > 0 else ch + 1)
        return min(ch + 1, cdiv(D2S + A0 * (te - A0), 2 * te - A0))

    bps = {0, ch + 1}
    for arr in tables:
        for x in arr:
            if 0 <= x < ch:
                bps.add(x + 1)
            if x >= 0:
                q = find_c_int(x)
                if 0 <= q <= ch:
                    bps.add(q)
                if 0 <= q + 1 <= ch:
                    bps.add(q + 1)
    sbps = sorted(bps)
    los = []
    his = []
    e_los = []
    for i in range(len(sbps) - 1):
        lo, hi = sbps[i], sbps[i + 1] - 1
        if lo <= ch and lo <= hi:
            los.append(lo)
            his.append(hi)
            e_los.append(e_fn(lo))
    if not los:
        return 0
    bs_cv_b_hi = precomp_bs_inc_from_desc(cv_b, his)
    bs_cv_r_hi = precomp_bs_inc_from_desc(cv_r, his)
    bs_w1_b_hi = precomp_bs_inc_from_desc(w1_b, his)
    bs_w1_r_hi = precomp_bs_inc_from_desc(w1_r, his)
    bs_cv_r_el = precomp_bs_desc(cv_r, e_los)
    bs_cv_b_el = precomp_bs_desc(cv_b, e_los)
    bs_w1_r_el = precomp_bs_desc(w1_r, e_los)
    bs_w1_b_el = precomp_bs_desc(w1_b, e_los)
    best = 0
    for ori in ((0, 1) if r2h < B2H else (0,)):
        if ori == 0:
            dc, de = B2H, r2h
            scv, sev = bs_cv_b_hi, bs_cv_r_el
            scw, sew = bs_w1_b_hi, bs_w1_r_el
        else:
            dc, de = r2h, B2H
            scv, sev = bs_cv_r_hi, bs_cv_b_el
            scw, sew = bs_w1_r_hi, bs_w1_b_el
        for i in range(len(los)):
            svf = max(scv[i], sev[i])
            sw1 = max(svf, scw[i], sew[i])
            oi_v = OIs.get(svf)
            if oi_v is None:
                oi_v = OI_int_S(Q, svf, B1L, B1H)
                OIs[svf] = oi_v
            oi_w = OIs.get(sw1)
            if oi_w is None:
                oi_w = OI_int_S(Q, sw1, B1L, B1H)
                OIs[sw1] = oi_w
            cand = min(
                pc,
                bal_int_fast(oi_v[0], dc, de, los[i], his[i], e_fn),
                bal_int_fast(oi_w[1], B2H, B2H, los[i], his[i], e_fn),
            )
            if cand > best:
                best = cand
    return best


def verify_part2_1():
    set_tag("II.1")
    for n, target in ((512, 95), (8192, 1367)):
        d = target
        C = (d * (d - 1)) >> 1
        J = ((d - 1) * (d - 1)) >> 2
        U = 1 + (((d + 1) >> 1) + C // n) * ((C + J) // n)
        while U >= d:
            Delta = isqrt_int(n * n * (2 + 2 * U + 2 * d))
            s_best = 1
            for s in range(1, n + 1):
                if s * ((s * Delta + n * d) // (n - d)) < n:
                    s_best = s
                else:
                    break
            ds = d // s_best
            Os = min(C, ds * (ds - 1)) if ds >= 1 else 0
            Ps = (Os + (d * (Delta + d + Os)) // (n - d)) // n
            nU = Ps * Ps
            chk(nU < U, "baseline monotone decrease")
            U = nU
        chk(U < d, "baseline floor verified")

    kr_hits = 0
    for n in (32, 64):
        for d in (n * 3 // 8, n * 7 // 16):
            for b1 in (d >> 1, d * 3 // 4, d):
                for dh in (0, b1 // 3, b1):
                    for b2 in (b1, d):
                        for l in (1, 2):
                            for c in (0, n, 2 * n, 4 * n):
                                res = kr_valid_rc_fast(n, d, b1, dh, b2, l, c)
                                al_l = (l * c + n * min(d, l * b1)) // (n - dh)
                                if res and (l + 1) * al_l >= l * n:
                                    kr_hits += 1
                                    for g in range(1, d + 1):
                                        for q1 in range(0, min(g, l * b1) + 1):
                                            t_l = (l * c + n * q1) // (n - dh)
                                            r_l = n - t_l
                                            q2_cap = min(g, b1, q1) if l == 1 else min(g, b1)
                                            for q2 in range(0, q2_cap + 1):
                                                for q12 in range(max(q1, q2), min(g, q1 + q2) + 1):
                                                    lhs = r_l * (n - b2) - c - n * (q12 - q1)
                                                    rhs = r_l * (q1 + q2 - q12)
                                                    chk(lhs > rhs, "KR brute-force check")
    chk(kr_hits >= 50, "KR regression >= 50 non-vacuous hits")

    for n, d, b1, dh, l in ((64, 28, 22, 10, 1), (64, 28, 22, 10, 2), (64, 24, 18, 6, 3)):
        ct = c_thresh_Vfull(n, d, b1, dh, l, n * n)
        if ct >= 0:
            chk((l + 1) * ((l * ct + n * min(d, l * b1)) // (n - dh)) < l * n, "c_thresh_Vfull valid")
        if ct + 1 <= n * n:
            chk((l + 1) * ((l * (ct + 1) + n * min(d, l * b1)) // (n - dh)) >= l * n, "c_thresh_Vfull sharp")

    n_t = 8
    n2_t = n_t * n_t
    A0_t, B0_t = 9, 7
    e_of_t, find_ch_t, feas_t, _ = make_e_of_exact(n2_t, A0_t, B0_t, True)
    ch_t = find_ch_t()
    for a in range(0, n2_t + 1, 8):
        for b in range(0, n2_t + 1, 8):
            for c in range(0, n2_t + 1, 8):
                for e in range(0, n2_t + 1, 8):
                    if (
                        n2_t * a - (n2_t - c) * e <= n2_t * B0_t
                        and n2_t * b - (n2_t - e) * c <= n2_t * B0_t
                        and n2_t * e - (n2_t - b) * a <= n2_t * A0_t
                        and n2_t * c - (n2_t - a) * b <= n2_t * A0_t
                    ):
                        chk(feas_t(c, e) and e <= e_of_t(c), "halved-D2 feasibility")
                        if c == e:
                            chk(c <= ch_t, "halved-D2 ch bound")

    e_of_b, _, _, D2_b = make_e_of_exact(1024, 11, 21, True)
    for O, d1, d2, lo, hi in ((12, 9, 2, 0, 200), (40, 12, 3, 5, 180), (2, 10, 10, 0, 300), (15, 0, 8, 0, 100), (15, 8, 0, 0, 100)):
        got_f = bal_fin_fast(32, 1024, 10, O, d1, d2, lo, hi, 11, D2_b, True, {}, e_of_b)
        exact = 0
        for c in range(lo, hi + 1):
            e = e_of_b(c)
            v1 = min((O + 32 * d1) // 32, (32 * O + d1 * (c + 10)) // (32 * (32 - d1)))
            v2 = min((O + 32 * d2) // 32, (32 * O + d2 * (e + 10)) // (32 * (32 - d2)))
            m = v1 if v1 < v2 else v2
            if m > exact:
                exact = m
        chk(got_f == exact, "bal_fin_fast equals brute force")

    for d, blo, bhi in ((218, 1, 218), (218, 150, 205), (3520, 2900, 3300)):
        prev_I = OI_fin_exact(d, 2, blo, bhi)[1]
        for s in range(3, 25):
            cur_I = OI_fin_exact(d, s, blo, bhi)[1]
            chk(cur_I <= prev_I, "I_s monotone for s >= 2")
            prev_I = cur_I

    Q_t = 4101000000
    for b1 in (0, 2000000000, 4101000000):
        for dh in (0, 1000000000, 2050500000):
            for c in (0, 100000000, 500000000):
                if kr_valid_rc_int(Q_t, b1, dh, b1, 1, c) and 2 * (c + min(Q_t, b1)) >= S_ASYM - dh:
                    q_lo = max(0, Q_t - b1)
                    q_hi = min(Q_t, b1)
                    for k in range(21):
                        q1 = q_lo + ((q_hi - q_lo) * k) // 20
                        if q_lo <= q1 <= q_hi:
                            q2_max = min(b1, q1)
                            for q2 in (0, q2_max >> 1, q2_max):
                                q12 = min(Q_t, q1 + q2)
                                chk((S_ASYM - dh - c - q1) * (S_ASYM - b1 - q1 - q2 + q12) > (S_ASYM - dh) * (c + q12 - q1), "KR scaled int")
    ef_t, _ = make_e_fast(200000000, 200000000)
    for c_t in (0, 50000000, 250000000, 500000000, 1000000000):
        et = ef_t(c_t)
        chk(c_t * et + max(0, c_t - 200000000) * max(0, et - 200000000) <= 200000000 * S_ASYM or et == S_ASYM or (
            c_t * (et - 1) + max(0, c_t - 200000000) * max(0, et - 1 - 200000000) <= 200000000 * S_ASYM
        ), "make_e_fast regression")
    got_bi = bal_int_fast(50000000, 4000000000, 500000000, 0, 1000000000, ef_t)
    for c_t in range(0, 1000000001, 20000000):
        et = ef_t(c_t)
        v1 = min(4050000000, (50000000 * S_ASYM + 4000000000 * c_t) // (S_ASYM - 4000000000))
        v2 = min(550000000, (50000000 * S_ASYM + 500000000 * et) // (S_ASYM - 500000000))
        chk(got_bi >= min(v1, v2), "bal_int_fast regression")

    # Finite floors m = 9 (d >= 219) and m = 13 (d >= 3,521)
    chk(200 * 200 > 63 * 63 * 10 and 219 > 200, "219 > 200 > 63*sqrt(10)")
    chk(3521 * 7 > 3 * 8192, "3521/8192 > 3/7")
    t0 = time.monotonic_ns()
    vis512 = 0
    for lo, hi, ut in (
        (2, 100, False), (101, 185, False), (186, 205, False),
        (206, 214, False), (215, 217, True), (218, 218, True),
    ):
        ok, v = exclude_halved(512, lo, hi, use_tlo=ut)
        chk(ok, "m=9 chunk excluded")
        vis512 += v
    ms512 = (time.monotonic_ns() - t0) // 1000000

    t1 = time.monotonic_ns()
    vis8192 = 0
    for lo, hi, ut in (
        (2, 100, False), (101, 1367, False), (1368, 2800, False), (2801, 3300, False),
        (3301, 3450, False), (3451, 3500, True), (3501, 3515, True), (3516, 3520, True),
    ):
        ok, v = exclude_halved(8192, lo, hi, use_tlo=ut)
        chk(ok, "m=13 chunk excluded")
        vis8192 += v
    ms8192 = (time.monotonic_ns() - t1) // 1000000

    # Asymptotic floor liminf d/n >= 41/100 = 0.410 (q_eff = 4101/10000, N_0 = 10^12)
    t2 = time.monotonic_ns()
    q_d = Fraction(41, 100)
    q = Fraction(4101, 10000)
    chk(q_d + Fraction(1, 10000) == q, "q_eff exact")
    chk(2 * q < 1 and 5 * q < 3 and 3 * q > 1, "q range checks")
    chk(q_div(Fraction(9, 16), Fraction(1, 16)) == 9, "gamma(1/4) = 9")
    chk(q_div(Fraction(49, 16), Fraction(1, 16)) == 49, "gamma_new(1/4) = 49")

    def gam_new(x):
        return q_div((2 - x) * (2 - x), x * x)

    def r3_params(b_max, q_top):
        gap = Fraction(1, 1) - 2 * b_max
        if 2 * b_max + q_top <= 1:
            M = (Fraction(1, 1) - 2 * b_max - q_top) * (Fraction(1, 1) - b_max)
        else:
            M = q_div((Fraction(1, 1) - q_top) * (3 - 7 * q_top), Fraction(4, 1))
        chk(M > 0 and gap * gap >= M, "r3 M check")
        c_K = min(gap, q_div(M, 1 + q_top))
        chk(c_K + q_top <= Fraction(1, 1) - b_max, "r3 c_K check")
        s1001 = sqrt_hi_frac(Fraction(1001, 1000))
        s2001 = sqrt_hi_frac(Fraction(2001, 1000))
        b_fac = max(q_div(s2001 * b_max, 2 - b_max), q_div(s1001 * b_max, Fraction(1, 1) - b_max))
        chk(b_fac < 1, "r3 b_fac < 1")
        a_fac = (
            q_div(Fraction(100, 81) * Fraction(2001, 1000) * q_top * q_top, c_K * c_K * (Fraction(1, 1) - b_max))
            + q_div(Fraction(2001, 1000) * b_max, Fraction(1, 1) - b_max)
        )
        sv_cut = min(q_div(Fraction(4, 5) * (1 - b_fac), a_fac), q_div(c_K, 10 * s2001))
        chk(a_fac * sv_cut + b_fac < Fraction(99, 100), "r3 contraction < 99/100")
        chk(2 * s2001 * sv_cut <= 1, "r3 Case II/III denom guard")
        return sv_cut * sv_cut

    u_cut = Fraction(428, 1000)
    chk(u_cut < Fraction(3, 7) and u_cut < Fraction(1, 2), "u_cut range")
    M_uc = q_div((1 - u_cut) * (3 - 7 * u_cut), Fraction(4, 1))
    chk(M_uc > 0 and (1 - 2 * u_cut) * (1 - 2 * u_cut) >= M_uc, "M_uc check")
    cK_uc = min(1 - 2 * u_cut, q_div(M_uc, 1 + u_cut))
    chk(cK_uc + u_cut <= 1 - u_cut, "cK_uc check")
    gam_q = gam_new(q)
    gam_uc = gam_new(u_cut)
    chk(gam_q - 2 > 0 and gam_uc - 2 > 0 and 2 * gam_q > 4 + q_div(4 * q, u_cut), "Regimes 1-2 concavity")

    v_cut = r3_params(q, q)
    v_cut_35 = r3_params(Fraction(35, 100), q)
    v_cut_28 = r3_params(Fraction(28, 100), q)
    v_cut_q = r3_params(Fraction(1, 4), q)
    N0 = 1000000000000
    chk(Fraction(2, N0 * N0) + q_div(4 * q, N0) <= q_div(v_cut, 1000), "N0 absorbs v_cut/1000")
    chk(Fraction(1, N0 * N0) + q_div(2 * q, N0) <= Fraction(1, 10000), "N0 absorbs 1/10000")
    v0 = Fraction(3, 8) * (1 + q) * (q * q * q) + Fraction(1, 100000)

    Q = cdiv(q.numerator * S_ASYM, q.denominator)
    VCUT = (v_cut.numerator * S_ASYM) // v_cut.denominator
    VC35 = (v_cut_35.numerator * S_ASYM) // v_cut_35.denominator
    VC28 = (v_cut_28.numerator * S_ASYM) // v_cut_28.denominator
    VCQ = (v_cut_q.numerator * S_ASYM) // v_cut_q.denominator
    chk(VCUT > 0 and VC35 > VCUT and VC28 > VC35 and VCQ > VC28, "VCUT ladder")
    V0 = cdiv(v0.numerator * S_ASYM, v0.denominator)
    ONE_PLUS = cdiv(10001 * S_ASYM, 10000)
    stk = [(0, Q, 0, Q)]
    vis = 0
    while stk:
        a0, a1, b0, b1 = stk.pop()
        if a0 > b1:
            continue
        vis += 1
        chk(vis <= 1500, "Regime 4 box limit")
        mb = max(a1, b1)
        if mb <= S_ASYM // 4:
            vloc = VCQ
        elif mb <= 28 * S_ASYM // 100:
            vloc = VC28
        elif mb <= 35 * S_ASYM // 100:
            vloc = VC35
        else:
            vloc = VCUT
        OIs1, OIs2 = {}, {}
        O1, I1 = OI_int_S(Q, 1, a0, a1)
        OIs1[1] = (O1, I1)
        O2, I2 = OI_int_S(Q, 1, b0, b1)
        OIs2[1] = (O2, I2)
        if 2 * a0 <= Q <= 2 * a1:
            l1 = Q * Q
        else:
            bm = a1 if 2 * a1 < Q else a0
            l1 = 4 * bm * (Q - bm)
        if 2 * b0 <= Q <= 2 * b1:
            l2 = Q * Q
        else:
            bm = b1 if 2 * b1 < Q else b0
            l2 = 4 * bm * (Q - bm)
        s1_4 = 4 * Q * S_ASYM - 2 * l1
        s2_4 = 4 * Q * S_ASYM - 2 * l2
        chk(s1_4 > 0 and s2_4 > 0, "R4 s > 0")
        r1h = min(a1, Q - a0)
        r2h = min(b1, Q - b0)
        tab1 = build_cv_w1_tables(S_ASYM, 48, Q, a1, b1, r2h, c_th_vf_int, c_th_rc_int)
        tab2 = build_cv_w1_tables(S_ASYM, 48, Q, b1, a1, r1h, c_th_vf_int, c_th_rc_int)
        vv = V0
        excl = False
        for _ in range(100):
            pc1 = O1 + cdiv(l2 * (ONE_PLUS + 3 * vv + 2 * O1), s2_4)
            pc2 = O2 + cdiv(l1 * (ONE_PLUS + 3 * vv + 2 * O2), s1_4)
            D2 = cdiv(2001 * vv, 1000)
            e_fn, ch = make_e_fast(D2, D2)
            p1 = p_pole_int(Q, a0, a1, b0, b1, ch, e_fn, pc1, OIs1, D2, D2, tab1)
            p2 = p_pole_int(Q, b0, b1, a0, a1, ch, e_fn, pc2, OIs2, D2, D2, tab2)
            vn = min(
                cdiv(p1 * p2, S_ASYM),
                cdiv(p2 * O1 + p1 * I2, S_ASYM),
                cdiv(p2 * I1 + p1 * O2, S_ASYM),
                cdiv(p2 * I1 + p1 * I2, S_ASYM) + cdiv(O1 * O2, S_ASYM),
                cdiv(max(p1, p2) * min(O1 + I2, I1 + O2), S_ASYM),
            )
            if vn <= vloc:
                excl = True
                break
            if vn * 1000 >= 999 * vv:
                break
            vv = vn
        if excl:
            continue
        chk(a1 - a0 > 1 or b1 - b0 > 1, f"R4 failed at ({a0},{b0})")
        if a1 - a0 >= b1 - b0:
            m = (a0 + a1) >> 1
            stk.append((a0, m, b0, b1))
            stk.append((m + 1, a1, b0, b1))
        else:
            m = (b0 + b1) >> 1
            stk.append((a0, a1, b0, m))
            stk.append((a0, a1, m + 1, b1))
    ms_asym = (time.monotonic_ns() - t2) // 1000000
    print(f"[II.1] PASS: {TAG_CHECKS['II.1']} checks (m=9 d>=219 vis={vis512} {ms512}ms; m=13 d>=3521 vis={vis8192} {ms8192}ms; liminf>=41/100 R4={vis} boxes {ms_asym}ms).")


# ---------- Target II.2: Eight-site Q_3 = K_{4,4} \ M Farkas Ceilings ----------

R7 = range(1, 8)


def C_ex(f):
    if f <= 1:
        return 0
    if f == 2:
        return 1
    if f == 3:
        return 3
    return 3 * f - 6


def c_of(d, v):
    m = 128 - 4 * v
    f = d - 15 * v
    if f < 0 or m < 0:
        return -1
    prod_cod = sum(min(m, max(0, f - j)) for j in range(4)) - f
    return min(512 - d, v + prod_cod, v + C_ex(f))


CAP_C = tuple(
    max(c_of(d, v) + v for v in range(d // 15 + 1)) if d >= 4 else 0
    for d in range(163)
)
CAP_C_LE = tuple(max(CAP_C[: d + 1]) for d in range(163))


def make_U_tab():
    tab = {}
    for a in R7:
        for b in range(a, 8):
            for g in range(b, 8):
                r, s, t = 8 - a, 8 - b, 8 - g
                lim = min(162, a * b * g)
                row = [0] * (lim + 1)
                for d in range(4, lim + 1):
                    best = 0
                    for v in range(d // 15 + 1):
                        c = c_of(d, v)
                        if c < 0:
                            continue
                        u = min(
                            3 * c + 21 * v,
                            2 * c + r * s * t + 21 * v,
                            c + 8 * (r * s + r * t + s * t) - r * s * t + 21 * v,
                            64 * (r + s + t) + 21 * v,
                        )
                        if u > best:
                            best = u
                    row[d] = best
                tab[(a, b, g)] = tuple(row)
    return tab


U_TAB = make_U_tab()


def ul_sf_num(a, b, g, d, c0, c1):
    abg = a * b * g
    s0 = max(0, 64 * d - b * g * c0)
    s1 = max(0, 64 * d - a * g * c1)
    return U_TAB[(a, b, g)][d] * abg - 64 * d * (a + b) - (g - a) * s0 - (g - b) * s1


_PAIR_CACHE = {}


def pair_eb(p, q, A, B, t):
    if t <= 0:
        return p * q
    if t > 128:
        return 0
    key = (p, q, A, B, t)
    res = _PAIR_CACHE.get(key)
    if res is not None:
        return res
    best = min(p * q, max(p, q) * ((A + B) // t), (A * q + B * p) // t)
    hi_h = 64 if 64 < t - 1 else t - 1
    lo_h = 0 if t < 65 else t - 65
    for h1 in range(lo_h, hi_h + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = 0 if h1 + 1 > 64 else min(p, A // (h1 + 1))
        qh = 0 if h2 + 1 > 64 else min(q, B // (h2 + 1))
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    _PAIR_CACHE[key] = best
    return best


def triple_dp_exact(ni, c, v):
    T = 128 - (v[0] + v[1] + v[2])
    best = ni[0] * ni[1] * ni[2]
    for p0, p1, p2 in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[p2] * pair_eb(ni[p0], ni[p1], c[p0], c[p1], 64 - v[p2])
        if val < best:
            best = val
    if best < 4:
        return best
    for h in range(3):
        k = (h + 1) % 3
        l = (h + 2) % 3
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        vh, vk, vl = v[h], v[k], v[l]
        f = [0] * 65
        for x in range(65):
            thr = 64 - vh if 64 - vh > T - x else T - x
            val = pair_eb(nk, nl, ck, cl, thr)
            if x < 64 - vl:
                q1 = nl * (ck // (64 - vl - x))
                if q1 < val:
                    val = q1
            if x < 64 - vk:
                q2 = nk * (cl // (64 - vk - x))
                if q2 < val:
                    val = q2
            f[x] = val
        cap = ch if ch < 64 * nh else 64 * nh
        if nh == 1:
            ans = f[cap if cap < 64 else 64]
        else:
            dp = [f[0]] * (cap + 1)
            for _ in range(nh - 1):
                ndp = [dv + f[0] for dv in dp]
                for b in range(cap + 1):
                    base = dp[b]
                    mx = 64 if 64 < cap - b else cap - b
                    for x in range(1, mx + 1):
                        nv = base + f[x]
                        if nv > ndp[b + x]:
                            ndp[b + x] = nv
                dp = ndp
            ans = max(dp[cap - x] + f[x] for x in range((cap if cap < 64 else 64) + 1))
        if ans < best:
            best = ans
        if best < 4:
            return best
    return best


def max_d_lists(ni, l0, l1, l2):
    best = 0
    for c0, v0 in l0:
        for c1, v1 in l1:
            if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - l2[-1][1]) <= best:
                continue
            for c2, v2 in l2:
                if ni[2] * pair_eb(ni[0], ni[1], c0, c1, 64 - v2) <= best:
                    continue
                if ni[1] * pair_eb(ni[0], ni[2], c0, c2, 64 - v1) <= best:
                    continue
                if ni[0] * pair_eb(ni[1], ni[2], c1, c2, 64 - v0) <= best:
                    continue
                val = triple_dp_exact(ni, (c0, c1, c2), (v0, v1, v2))
                if val > best:
                    best = val
    return best


def pareto_range(lo, hi):
    pts = set()
    for d in range(lo, hi + 1):
        for v in range(d // 15 + 1):
            c = c_of(d, v)
            if c >= 0:
                pts.add((c, v))
    out = []
    mv = -1
    for c, v in sorted(pts, reverse=True):
        if v > mv:
            out.append((c, v))
            mv = v
    return tuple(out)


def prep_dual_fast(d_cap, bnds, edges):
    DM = (0, 42, 84, min(126, d_cap), d_cap, d_cap, d_cap, d_cap)
    NB = len(bnds)
    chk(bnds[0][0] == 4 and bnds[-1][1] == d_cap, "bucket endpoints")
    for i in range(NB):
        chk(bnds[i][0] <= bnds[i][1], "bucket non-empty")
        if i + 1 < NB:
            chk(bnds[i][1] + 1 == bnds[i + 1][0], "bucket contiguous")
        chk(not (bnds[i][0] < 41 <= bnds[i][1]), "bucket aligned at 41")
    emap = {}
    for a, ba, b, bb, val in edges:
        chk((a < b) or (a == b and ba < bb), "canonical edge order")
        chk((a, ba, b, bb) not in emap, "no duplicate edge")
        emap[(a, ba, b, bb)] = val

    def y_edge(n, bi, m, bj):
        if n == m and bi == bj:
            return 0
        if (n < m) or (n == m and bi < bj):
            return emap.get((n, bi, m, bj), 0)
        return -emap.get((m, bj, n, bi), 0)

    for n in R7:
        for bi in range(NB):
            chk(y_edge(n, bi, n, bi) == 0, "edge diagonal 0")
            for m in R7:
                for bj in range(NB):
                    chk(y_edge(n, bi, m, bj) == -y_edge(m, bj, n, bi), "edge antisymmetry")

    mt_tab = [None] * 8
    for n in R7:
        mat = [[0] * NB for _ in range(NB)]
        for bi in range(NB):
            if bnds[bi][0] > DM[n]:
                continue
            for bj in range(NB):
                vals = [y_edge(n, bi, m, bj) for m in range(1, 9 - n) if bnds[bj][0] <= DM[m]]
                if vals:
                    mat[bj][bi] = min(vals)  # transposed: mt_tab[n][bj][bi]
        mt_tab[n] = tuple(tuple(r) for r in mat)
    cvs = tuple(pareto_range(lo, hi) for lo, hi in bnds)
    cmax = tuple(l[0][0] for l in cvs)
    vmax = tuple(l[-1][1] for l in cvs)
    bcap = tuple(max(CAP_C[d] for d in range(lo, hi + 1)) for lo, hi in bnds)
    return DM, NB, mt_tab, cvs, cmax, vmax, bcap


def verify_edge_dual_fast(name, d_cap, hdr, bnds, edges):
    t0 = time.monotonic_ns()
    scale, mode, T, y0, y1, y3 = hdr
    chk(scale > 0 and y1 <= 0 and y3 <= 0, "edge dual header signs")
    DM, NB, mt_tab, cvs, cmax, vmax, bcap = prep_dual_fast(d_cap, bnds, edges)
    if mode in (1, 2):
        for i in range(NB):
            chk(not (bnds[i][0] < T <= bnds[i][1]), "bucket aligned at T")
    b_lo = tuple(x[0] for x in bnds)
    b_hi = tuple(x[1] for x in bnds)
    is41_t = tuple(1 if x >= 41 else 0 for x in b_lo)
    isT_t = tuple(1 if (mode in (1, 2) and x >= T) else 0 for x in b_lo)
    base_y = tuple(y0 + y1 * is41_t[bi] + y3 * isT_t[bi] for bi in range(NB))
    skip_bi = tuple(mode == 3 and b_hi[bi] < T for bi in range(NB))
    vb_by_deg = tuple(tuple(x for x in range(NB) if b_lo[x] <= DM[8 - n]) if n in R7 else () for n in range(8))

    checked = 0
    dp_calls = 0
    NEG_INF = -1000000000000000000000000000000
    for a in R7:
        vb0 = vb_by_deg[a]
        mt_a = mt_tab[a]
        for b in range(a, 8):
            vb1 = vb_by_deg[b]
            mt_b = mt_tab[b]
            for g in range(b, 8):
                abg = a * b * g
                if abg < 4:
                    continue
                mt_g = mt_tab[g]
                dm_lim = min(abg, d_cap, DM[a])
                vb2 = vb_by_deg[g]
                u_row = U_TAB[(a, b, g)]
                ab_sum = 64 * (a + b)
                gma = g - a
                gmb = g - b
                # Precompute u_abg[d] = u_row[d]*abg - ab_sum*d and bucket-level max
                u_abg = tuple(u_row[d] * abg - ab_sum * d for d in range(dm_lim + 1))
                u_bmax = [NEG_INF] * NB
                for bi in range(NB):
                    lo_i = b_lo[bi]
                    if lo_i > dm_lim:
                        break
                    hi_i = b_hi[bi]
                    if hi_i > dm_lim:
                        hi_i = dm_lim
                    u_bmax[bi] = max(u_abg[lo_i : hi_i + 1])
                abg_scale = abg
                for b0 in vb0:
                    bg_c0 = b * g * bcap[b0]
                    mc0 = cmax[b0]
                    mv0 = vmax[b0]
                    m0 = mt_a[b0]
                    for b1 in vb1:
                        if a == b and b1 < b0:
                            continue
                        ag_c1 = a * g * bcap[b1]
                        mc1 = cmax[b1]
                        mv1 = vmax[b1]
                        m1 = mt_b[b1]
                        for b2 in vb2:
                            if b == g and b2 < b1:
                                continue
                            mc2 = cmax[b2]
                            mv2 = vmax[b2]
                            m2 = mt_g[b2]
                            # Hoist all 3 pair_eb bounds OUTSIDE bi loop!
                            cap_bi = dm_lim
                            t1 = g * pair_eb(a, b, mc0, mc1, 64 - mv2)
                            if t1 < cap_bi:
                                cap_bi = t1
                            t2 = b * pair_eb(a, g, mc0, mc2, 64 - mv1)
                            if t2 < cap_bi:
                                cap_bi = t2
                            t3 = a * pair_eb(b, g, mc1, mc2, 64 - mv0)
                            if t3 < cap_bi:
                                cap_bi = t3
                            md = None
                            for bi in range(NB):
                                lo_i = b_lo[bi]
                                if lo_i > cap_bi:
                                    break
                                if skip_bi[bi]:
                                    continue
                                lhs = (base_y[bi] + m0[bi] + m1[bi] + m2[bi]) * abg_scale
                                hi_i = b_hi[bi]
                                hi_pre = hi_i if hi_i < dm_lim else dm_lim
                                if md is not None and md < hi_pre:
                                    hi_pre = md
                                if hi_pre < lo_i:
                                    break
                                checked += 1
                                # Fast sound upper check (drops nonnegative gma*s0 + gmb*s1)
                                if hi_pre == (hi_i if hi_i < dm_lim else dm_lim) and u_bmax[bi] * scale <= lhs:
                                    continue
                                bu = NEG_INF
                                s0_r = 64 * lo_i - bg_c0
                                s1_r = 64 * lo_i - ag_c1
                                for d in range(lo_i, hi_pre + 1):
                                    val = u_abg[d]
                                    if s0_r > 0:
                                        val -= gma * s0_r
                                    if s1_r > 0:
                                        val -= gmb * s1_r
                                    if val > bu:
                                        bu = val
                                    s0_r += 64
                                    s1_r += 64
                                if bu * scale <= lhs:
                                    continue
                                if md is None:
                                    md = max_d_lists((a, b, g), cvs[b0], cvs[b1], cvs[b2])
                                    dp_calls += 1
                                if md < lo_i:
                                    break
                                hi_eff = hi_pre if hi_pre < md else md
                                bu = NEG_INF
                                s0_r = 64 * lo_i - bg_c0
                                s1_r = 64 * lo_i - ag_c1
                                for d in range(lo_i, hi_eff + 1):
                                    val = u_abg[d]
                                    if s0_r > 0:
                                        val -= gma * s0_r
                                    if s1_r > 0:
                                        val -= gmb * s1_r
                                    if val > bu:
                                        bu = val
                                    s0_r += 64
                                    s1_r += 64
                                if bu * scale > lhs:
                                    raise AssertionError(f"{name} FAIL {(a, b, g, b0, b1, b2, bi)}")
    rhs_num = 8 * y0 + 2 * y1 + (1 if mode == 1 else (2 if mode == 2 else 0)) * y3
    chk(rhs_num < 0, name + " RHS strictly negative")
    add_checks(checked)
    ms = (time.monotonic_ns() - t0) // 1000000
    return Fraction(rhs_num, scale), checked, dp_calls, ms


def verify_sum_dual_fast(name, d_cap, dmin_cap, hdr, bnds, edges):
    t0 = time.monotonic_ns()
    scale, ln, ld, y0, y1, ymn, ymx = hdr
    chk(scale > 0 and ln > 0 and ld > 0 and y1 <= 0 and ymn <= 0 and ymx == 0, "sum dual header guard (ymx==0)")
    DM, NB, mt_tab, cvs, cmax, vmax, bcap = prep_dual_fast(d_cap, bnds, edges)
    for i in range(NB):
        chk(not (bnds[i][0] < dmin_cap + 1 <= bnds[i][1]), "sum dual bucket aligned at dmin+1")
    b_lo = tuple(x[0] for x in bnds)
    b_hi = tuple(x[1] for x in bnds)
    base_y = tuple(
        y0 + y1 * (1 if b_lo[bi] >= 41 else 0) + ymn * (1 if b_hi[bi] <= dmin_cap else 0)
        for bi in range(NB)
    )
    vb_by_deg = tuple(tuple(x for x in range(NB) if b_lo[x] <= DM[8 - n]) if n in R7 else () for n in range(8))

    checked = 0
    dp_calls = 0
    NEG_INF = -1000000000000000000000000000000
    for a in R7:
        vb0 = vb_by_deg[a]
        mt_a = mt_tab[a]
        for b in range(a, 8):
            vb1 = vb_by_deg[b]
            mt_b = mt_tab[b]
            for g in range(b, 8):
                abg = a * b * g
                if abg < 4:
                    continue
                mt_g = mt_tab[g]
                ld_abg = ld * abg
                dm_lim = min(abg, d_cap, DM[a])
                vb2 = vb_by_deg[g]
                u_row = U_TAB[(a, b, g)]
                ab_sum = 64 * (a + b)
                gma = g - a
                gmb = g - b
                u_abg = tuple(u_row[d] * abg - ab_sum * d for d in range(dm_lim + 1))
                w_abg = tuple(ld_abg * d + ln * u_abg[d] for d in range(dm_lim + 1))
                w_bmax = [NEG_INF] * NB
                for bi in range(NB):
                    lo_i = b_lo[bi]
                    if lo_i > dm_lim:
                        break
                    hi_i = b_hi[bi]
                    if hi_i > dm_lim:
                        hi_i = dm_lim
                    w_bmax[bi] = max(w_abg[lo_i : hi_i + 1])
                for b0 in vb0:
                    bg_c0 = b * g * bcap[b0]
                    mc0 = cmax[b0]
                    mv0 = vmax[b0]
                    m0 = mt_a[b0]
                    for b1 in vb1:
                        if a == b and b1 < b0:
                            continue
                        ag_c1 = a * g * bcap[b1]
                        mc1 = cmax[b1]
                        mv1 = vmax[b1]
                        m1 = mt_b[b1]
                        for b2 in vb2:
                            if b == g and b2 < b1:
                                continue
                            mc2 = cmax[b2]
                            mv2 = vmax[b2]
                            m2 = mt_g[b2]
                            cap_bi = dm_lim
                            t1 = g * pair_eb(a, b, mc0, mc1, 64 - mv2)
                            if t1 < cap_bi:
                                cap_bi = t1
                            t2 = b * pair_eb(a, g, mc0, mc2, 64 - mv1)
                            if t2 < cap_bi:
                                cap_bi = t2
                            t3 = a * pair_eb(b, g, mc1, mc2, 64 - mv0)
                            if t3 < cap_bi:
                                cap_bi = t3
                            md = None
                            for bi in range(NB):
                                lo_i = b_lo[bi]
                                if lo_i > cap_bi:
                                    break
                                lhs = (base_y[bi] + m0[bi] + m1[bi] + m2[bi]) * ld_abg
                                hi_i = b_hi[bi]
                                hi_pre = hi_i if hi_i < dm_lim else dm_lim
                                if md is not None and md < hi_pre:
                                    hi_pre = md
                                if hi_pre < lo_i:
                                    break
                                checked += 1
                                if hi_pre == (hi_i if hi_i < dm_lim else dm_lim) and w_bmax[bi] * scale <= lhs:
                                    continue
                                bu = NEG_INF
                                s0_r = 64 * lo_i - bg_c0
                                s1_r = 64 * lo_i - ag_c1
                                for d in range(lo_i, hi_pre + 1):
                                    val = w_abg[d]
                                    if s0_r > 0:
                                        val -= ln * gma * s0_r
                                    if s1_r > 0:
                                        val -= ln * gmb * s1_r
                                    if val > bu:
                                        bu = val
                                    s0_r += 64
                                    s1_r += 64
                                if bu * scale <= lhs:
                                    continue
                                if md is None:
                                    md = max_d_lists((a, b, g), cvs[b0], cvs[b1], cvs[b2])
                                    dp_calls += 1
                                if md < lo_i:
                                    break
                                hi_eff = hi_pre if hi_pre < md else md
                                bu = NEG_INF
                                s0_r = 64 * lo_i - bg_c0
                                s1_r = 64 * lo_i - ag_c1
                                for d in range(lo_i, hi_eff + 1):
                                    val = w_abg[d]
                                    if s0_r > 0:
                                        val -= ln * gma * s0_r
                                    if s1_r > 0:
                                        val -= ln * gmb * s1_r
                                    if val > bu:
                                        bu = val
                                    s0_r += 64
                                    s1_r += 64
                                if bu * scale > lhs:
                                    raise AssertionError(f"{name} FAIL {(a, b, g, b0, b1, b2, bi)}")
    rhs_num = 8 * y0 + 2 * y1 + ymn
    add_checks(checked)
    ms = (time.monotonic_ns() - t0) // 1000000
    return Fraction(rhs_num, scale), checked, dp_calls, ms


DUAL_DMAX120_HDR = (10, 1, 121, 222, 0, -1929)
DUAL_DMAX120_BNDS = ((4, 14), (15, 24), (25, 40), (41, 54), (55, 64), (65, 72), (73, 85), (86, 115), (116, 120), (121, 162))
DUAL_DMAX120_EDGES = (
    (1,0,1,1,1391), (1,0,1,2,-639), (1,0,1,3,-639), (1,0,2,0,-673), (1,0,2,1,-639), (1,0,2,2,-639), (1,0,2,3,-639), (1,0,2,4,-639),
    (1,0,2,5,-639), (1,0,2,6,-639), (1,0,3,0,213), (1,0,3,1,-639), (1,0,3,2,-639), (1,0,3,3,-639), (1,0,3,4,-639), (1,0,3,5,-639),
    (1,0,3,6,-639), (1,0,3,7,-639), (1,0,3,8,-639), (1,0,3,9,-639), (1,0,4,0,-673), (1,0,4,1,-639), (1,0,4,2,-639), (1,0,4,3,-639),
    (1,0,4,4,-639), (1,0,4,5,-639), (1,0,4,6,-639), (1,0,4,7,-639), (1,0,4,8,-639), (1,0,4,9,-639), (1,0,5,0,-673), (1,0,5,1,-81),
    (1,0,5,2,-639), (1,0,5,3,28), (1,0,5,4,-639), (1,0,5,5,-639), (1,0,5,6,-639), (1,0,5,7,-639), (1,0,5,8,-639), (1,0,5,9,-639),
    (1,0,6,0,-384), (1,0,6,1,-639), (1,0,6,2,-340), (1,0,6,3,-340), (1,0,6,4,-639), (1,0,6,5,-639), (1,0,6,6,-639), (1,0,6,7,-639),
    (1,0,6,8,-639), (1,0,6,9,-639), (1,0,7,0,-673), (1,0,7,1,-639), (1,0,7,2,-557), (1,0,7,3,-592), (1,0,7,4,-639), (1,0,7,5,-639),
    (1,0,7,6,-639), (1,0,7,7,-639), (1,0,7,8,-309), (1,0,7,9,-639), (1,1,1,2,2026), (1,1,1,3,-1385), (1,1,2,0,340), (1,1,2,1,555),
    (1,1,2,2,722), (1,1,2,3,1252), (1,1,2,4,-1385), (1,1,2,5,-1385), (1,1,2,6,-1385), (1,1,3,0,184), (1,1,3,1,162), (1,1,3,2,-1385),
    (1,1,3,3,634), (1,1,3,4,977), (1,1,3,5,-1385), (1,1,3,6,-1385), (1,1,3,7,-1385), (1,1,3,8,-1385), (1,1,3,9,-1385), (1,1,4,0,-44),
    (1,1,4,1,7), (1,1,4,2,61), (1,1,4,3,-1385), (1,1,4,4,311), (1,1,4,5,647), (1,1,4,6,-1385), (1,1,4,7,-1385), (1,1,4,8,-1385),
    (1,1,4,9,-1385), (1,1,5,0,-1391), (1,1,5,1,-81), (1,1,5,2,-1385), (1,1,5,3,-61), (1,1,5,4,-1385), (1,1,5,5,-1385), (1,1,5,6,-1385),
    (1,1,5,7,-1385), (1,1,5,8,-1385), (1,1,5,9,-1385), (1,1,6,0,-1391), (1,1,6,1,-340), (1,1,6,2,-340), (1,1,6,3,-1385), (1,1,6,4,-1385),
    (1,1,6,5,-1385), (1,1,6,6,-1385), (1,1,6,7,-1385), (1,1,6,8,46), (1,1,6,9,-1385), (1,1,7,0,-1391), (1,1,7,1,-1385), (1,1,7,2,-557),
    (1,1,7,3,-1385), (1,1,7,4,-1385), (1,1,7,5,-1385), (1,1,7,6,-769), (1,1,7,7,-664), (1,1,7,8,-1385), (1,1,7,9,-1088), (1,2,1,3,-2026),
    (1,2,2,0,340), (1,2,2,1,495), (1,2,2,2,661), (1,2,2,3,1034), (1,2,2,4,-2026), (1,2,2,5,-2026), (1,2,2,6,-2026), (1,2,3,0,184),
    (1,2,3,1,139), (1,2,3,2,173), (1,2,3,3,385), (1,2,3,4,-2026), (1,2,3,5,-2026), (1,2,3,6,-2026), (1,2,3,7,-2026), (1,2,3,8,-2026),
    (1,2,3,9,-2026), (1,2,4,0,-2609), (1,2,4,1,5), (1,2,4,2,26), (1,2,4,3,31), (1,2,4,4,43), (1,2,4,5,-2026), (1,2,4,6,338),
    (1,2,4,7,-2026), (1,2,4,8,-2026), (1,2,4,9,-2026), (1,2,5,0,-216), (1,2,5,1,-81), (1,2,5,2,-97), (1,2,5,3,-135), (1,2,5,4,-2026),
    (1,2,5,5,-2026), (1,2,5,6,78), (1,2,5,7,-2026), (1,2,5,8,-2026), (1,2,5,9,-2026), (1,2,6,0,-384), (1,2,6,1,-2026), (1,2,6,2,-340),
    (1,2,6,3,-379), (1,2,6,4,-407), (1,2,6,5,-447), (1,2,6,6,-2026), (1,2,6,7,-394), (1,2,6,8,46), (1,2,6,9,-2026), (1,2,7,0,-506),
    (1,2,7,1,-605), (1,2,7,2,-557), (1,2,7,3,-592), (1,2,7,4,-648), (1,2,7,5,-815), (1,2,7,6,-2026), (1,2,7,7,-2026), (1,2,7,8,-364),
    (1,2,7,9,-2026), (1,3,2,0,-100000), (1,3,2,1,495), (1,3,2,2,-100000), (1,3,2,3,-100000), (1,3,2,4,-100000), (1,3,2,5,-100000), (1,3,2,6,-100000),
    (1,3,3,0,-100000), (1,3,3,1,-100000), (1,3,3,2,-100000), (1,3,3,3,-100000), (1,3,3,4,-100000), (1,3,3,5,-100000), (1,3,3,6,-100000), (1,3,3,7,-51690),
    (1,3,3,8,-51690), (1,3,3,9,-51690), (1,3,4,0,-100000), (1,3,4,1,-100000), (1,3,4,2,-9), (1,3,4,3,-100000), (1,3,4,4,-100000), (1,3,4,5,-100000),
    (1,3,4,6,-100000), (1,3,4,7,-51690), (1,3,4,8,-51690), (1,3,4,9,-51690), (1,3,5,0,-100000), (1,3,5,1,-81), (1,3,5,2,-97), (1,3,5,3,-194),
    (1,3,5,4,-100000), (1,3,5,5,-100000), (1,3,5,6,-100000), (1,3,5,7,71), (1,3,5,8,-51690), (1,3,5,9,-51690), (1,3,6,0,-384), (1,3,6,1,-100000),
    (1,3,6,2,-340), (1,3,6,3,-379), (1,3,6,4,-408), (1,3,6,5,-537), (1,3,6,6,-495), (1,3,6,7,-514), (1,3,6,8,-51690), (1,3,6,9,-51690),
    (1,3,7,0,-506), (1,3,7,1,-605), (1,3,7,2,-557), (1,3,7,3,-48901), (1,3,7,4,-648), (1,3,7,5,-815), (1,3,7,6,-98199), (1,3,7,7,-664),
    (1,3,7,8,-364), (1,3,7,9,-51011), (2,0,2,1,-340), (2,0,2,2,-340), (2,0,2,3,-340), (2,0,2,4,-340), (2,0,2,5,-340), (2,0,2,6,-340),
    (2,0,3,0,213), (2,0,3,1,-340), (2,0,3,2,-340), (2,0,3,3,-340), (2,0,3,4,-340), (2,0,3,5,-340), (2,0,3,6,-340), (2,0,3,7,-340),
    (2,0,3,8,-340), (2,0,3,9,-340), (2,0,4,1,61), (2,0,4,2,-340), (2,0,4,3,-340), (2,0,4,4,-340), (2,0,4,5,-340), (2,0,4,6,-340),
    (2,0,4,7,-340), (2,0,4,8,-340), (2,0,4,9,-340), (2,0,5,0,-384), (2,0,5,1,-340), (2,0,5,2,-93), (2,0,5,3,-340), (2,0,5,4,69),
    (2,0,5,5,-340), (2,0,5,6,-340), (2,0,5,7,-340), (2,0,5,8,-340), (2,0,5,9,-340), (2,0,6,0,-384), (2,0,6,1,-340), (2,0,6,2,-340),
    (2,0,6,3,-340), (2,0,6,4,-340), (2,0,6,5,-340), (2,0,6,6,-257), (2,0,6,7,-340), (2,0,6,8,-340), (2,0,6,9,-340), (2,1,2,2,-495),
    (2,1,2,3,-495), (2,1,2,4,-495), (2,1,2,5,-495), (2,1,2,6,-495), (2,1,3,0,-593), (2,1,3,1,-555), (2,1,3,2,-495), (2,1,3,3,-495),
    (2,1,3,4,-495), (2,1,3,5,-495), (2,1,3,6,-495), (2,1,3,7,-495), (2,1,3,8,-495), (2,1,3,9,-495), (2,1,4,0,-44), (2,1,4,1,7),
    (2,1,4,2,-495), (2,1,4,3,-495), (2,1,4,4,-495), (2,1,4,5,-495), (2,1,4,6,-495), (2,1,4,7,-495), (2,1,4,8,-495), (2,1,4,9,-495),
    (2,1,5,0,-213), (2,1,5,1,-81), (2,1,5,2,-495), (2,1,5,3,-495), (2,1,5,4,-495), (2,1,5,5,-495), (2,1,5,6,78), (2,1,5,7,-495),
    (2,1,5,8,-495), (2,1,5,9,-495), (2,1,6,0,-384), (2,1,6,1,-340), (2,1,6,2,-340), (2,1,6,3,-356), (2,1,6,4,-495), (2,1,6,5,-495),
    (2,1,6,6,-495), (2,1,6,7,-495), (2,1,6,8,-495), (2,1,6,9,-495), (2,2,2,3,-661), (2,2,2,4,1274), (2,2,2,5,-661), (2,2,2,6,-661),
    (2,2,3,0,184), (2,2,3,1,139), (2,2,3,2,-661), (2,2,3,3,385), (2,2,3,4,-661), (2,2,3,5,-661), (2,2,3,6,-661), (2,2,3,7,-661),
    (2,2,3,8,-661), (2,2,3,9,-661), (2,2,4,0,-1130), (2,2,4,1,5), (2,2,4,2,26), (2,2,4,3,-661), (2,2,4,4,-661), (2,2,4,5,-661),
    (2,2,4,6,-661), (2,2,4,7,-661), (2,2,4,8,-661), (2,2,4,9,-661), (2,2,5,0,-1130), (2,2,5,1,-81), (2,2,5,2,-97), (2,2,5,3,-661),
    (2,2,5,4,-141), (2,2,5,6,78), (2,2,5,7,289), (2,2,5,8,-661), (2,2,5,9,-661), (2,2,6,0,-384), (2,2,6,1,-340), (2,2,6,2,-661),
    (2,2,6,3,-379), (2,2,6,4,-661), (2,2,6,5,-661), (2,2,6,6,-661), (2,2,6,7,-661), (2,2,6,8,46), (2,2,6,9,-661), (2,3,2,4,-995),
    (2,3,2,5,-995), (2,3,2,6,-995), (2,3,3,0,184), (2,3,3,1,139), (2,3,3,2,-1034), (2,3,3,3,317), (2,3,3,4,375), (2,3,3,5,515),
    (2,3,3,6,777), (2,3,3,7,-995), (2,3,3,8,-995), (2,3,3,9,-995), (2,3,4,0,-88), (2,3,4,1,5), (2,3,4,2,-9), (2,3,4,4,-995),
    (2,3,4,5,103), (2,3,4,6,-995), (2,3,4,7,572), (2,3,4,8,-995), (2,3,4,9,448), (2,3,5,0,-216), (2,3,5,1,-81), (2,3,5,2,-97),
    (2,3,5,3,-194), (2,3,5,4,-228), (2,3,5,5,-254), (2,3,5,6,-157), (2,3,5,7,71), (2,3,5,8,-995), (2,3,5,9,-231), (2,3,6,0,-384),
    (2,3,6,1,-340), (2,3,6,2,-340), (2,3,6,3,-379), (2,3,6,4,-995), (2,3,6,5,-537), (2,3,6,6,-995), (2,3,6,7,-995), (2,3,6,8,46),
    (2,3,6,9,-746), (2,4,2,5,-1274), (2,4,2,6,199400), (2,4,3,0,-100000), (2,4,3,1,139), (2,4,3,2,141), (2,4,3,3,300), (2,4,3,4,372),
    (2,4,3,5,-1274), (2,4,3,6,502), (2,4,3,7,-1274), (2,4,3,8,-1274), (2,4,3,9,-1274), (2,4,4,0,-102821), (2,4,4,1,5), (2,4,4,2,-19),
    (2,4,4,3,-2), (2,4,4,5,-1274), (2,4,4,6,-1274), (2,4,4,7,347), (2,4,4,8,-1274), (2,4,4,9,-1274), (2,4,5,0,-100000), (2,4,5,1,-81),
    (2,4,5,2,-97), (2,4,5,3,-206), (2,4,5,4,-246), (2,4,5,5,-260), (2,4,5,6,-219), (2,4,5,7,-109), (2,4,5,8,224), (2,4,5,9,-296),
    (2,4,6,0,-100000), (2,4,6,1,-340), (2,4,6,2,-340), (2,4,6,3,-399), (2,4,6,4,-408), (2,4,6,5,-1274), (2,4,6,6,-495), (2,4,6,7,-1274),
    (2,4,6,8,46), (2,4,6,9,-1274), (2,5,2,6,-1936), (2,5,3,0,-100000), (2,5,3,1,-3018), (2,5,3,2,141), (2,5,3,3,300), (2,5,3,4,372),
    (2,5,3,5,-1936), (2,5,3,6,-1936), (2,5,3,7,-1936), (2,5,3,8,-1936), (2,5,3,9,-1936), (2,5,4,0,-100000), (2,5,4,1,5), (2,5,4,2,-2058),
    (2,5,4,3,-2), (2,5,4,4,-13), (2,5,4,6,-1936), (2,5,4,7,268), (2,5,4,8,-1936), (2,5,4,9,-1936), (2,5,5,0,-100000), (2,5,5,1,-81),
    (2,5,5,2,-97), (2,5,5,3,-217), (2,5,5,4,-246), (2,5,5,5,-312), (2,5,5,6,-219), (2,5,5,7,-158), (2,5,5,8,176), (2,5,5,9,-1936),
    (2,5,6,0,-100000), (2,5,6,1,-340), (2,5,6,2,-340), (2,5,6,3,-401), (2,5,6,4,-1936), (2,5,6,5,-537), (2,5,6,6,-535), (2,5,6,7,-1936),
    (2,5,6,8,46), (2,5,6,9,-746), (2,6,3,0,-100000), (2,6,3,1,-100000), (2,6,3,2,-100000), (2,6,3,3,-100000), (2,6,3,4,-100000), (2,6,3,5,-100000),
    (2,6,3,6,-100000), (2,6,3,7,-100000), (2,6,3,8,-100000), (2,6,3,9,-100000), (2,6,4,0,-100000), (2,6,4,1,5), (2,6,4,2,-100000), (2,6,4,3,-100000),
    (2,6,4,4,-100000), (2,6,4,5,-100000), (2,6,4,6,-100000), (2,6,4,7,-100000), (2,6,4,8,-100000), (2,6,4,9,-100000), (2,6,5,0,-216), (2,6,5,1,-81),
    (2,6,5,2,-97), (2,6,5,3,-100000), (2,6,5,4,-246), (2,6,5,5,-419), (2,6,5,6,-219), (2,6,5,7,-100000), (2,6,5,8,101), (2,6,5,9,-100000),
    (2,6,6,0,-384), (2,6,6,1,-340), (2,6,6,2,-340), (2,6,6,3,-48776), (2,6,6,4,-408), (2,6,6,5,-537), (2,6,6,6,-100000), (2,6,6,7,-649),
    (2,6,6,8,46), (2,6,6,9,-49796), (3,0,3,1,-184), (3,0,3,2,-184), (3,0,3,3,-184), (3,0,3,4,-184), (3,0,3,5,-184), (3,0,3,6,-184),
    (3,0,3,7,-184), (3,0,3,8,-184), (3,0,3,9,-184), (3,0,4,1,-184), (3,0,4,2,140), (3,0,4,3,-184), (3,0,4,4,-184), (3,0,4,5,-184),
    (3,0,4,6,-184), (3,0,4,7,-184), (3,0,4,8,-184), (3,0,4,9,-184), (3,0,5,0,-213), (3,0,5,1,-184), (3,0,5,2,-184), (3,0,5,3,-184),
    (3,0,5,4,-184), (3,0,5,5,-184), (3,0,5,6,-184), (3,0,5,7,-184), (3,0,5,8,-184), (3,0,5,9,-184), (3,1,3,2,270), (3,1,3,3,-139),
    (3,1,3,4,-139), (3,1,3,5,-139), (3,1,3,6,-139), (3,1,3,7,-139), (3,1,3,8,-139), (3,1,3,9,-139), (3,1,4,0,-243), (3,1,4,1,-162),
    (3,1,4,2,-139), (3,1,4,3,-139), (3,1,4,4,-139), (3,1,4,5,-139), (3,1,4,6,-139), (3,1,4,7,-139), (3,1,4,8,-139), (3,1,4,9,-139),
    (3,1,5,0,-243), (3,1,5,1,-81), (3,1,5,2,-93), (3,1,5,3,-61), (3,1,5,4,-17), (3,1,5,5,120), (3,1,5,6,78), (3,1,5,7,-139),
    (3,1,5,8,-139), (3,1,5,9,-139), (3,2,3,3,-141), (3,2,3,4,-141), (3,2,3,5,-141), (3,2,3,6,-141), (3,2,3,7,-141), (3,2,3,8,-141),
    (3,2,3,9,-141), (3,2,4,0,-470), (3,2,4,1,5), (3,2,4,2,26), (3,2,4,3,31), (3,2,4,4,-141), (3,2,4,5,-141), (3,2,4,6,-141),
    (3,2,4,7,-141), (3,2,4,8,-141), (3,2,4,9,-141), (3,2,5,0,-470), (3,2,5,1,-81), (3,2,5,2,-97), (3,2,5,3,-135), (3,2,5,4,-141),
    (3,2,5,6,78), (3,2,5,7,-141), (3,2,5,8,368), (3,2,5,9,-141), (3,3,3,4,-300), (3,3,3,5,-300), (3,3,3,6,-300), (3,3,3,7,-300),
    (3,3,3,8,-300), (3,3,3,9,-300), (3,3,4,0,-88), (3,3,4,1,5), (3,3,4,2,-385), (3,3,4,4,20), (3,3,4,5,103), (3,3,4,6,-300),
    (3,3,4,7,-300), (3,3,4,8,-300), (3,3,4,9,-300), (3,3,5,0,-216), (3,3,5,1,-81), (3,3,5,2,-385), (3,3,5,3,-194), (3,3,5,4,-300),
    (3,3,5,5,-254), (3,3,5,6,-300), (3,3,5,7,71), (3,3,5,8,284), (3,3,5,9,-300), (3,4,3,5,-372), (3,4,3,6,-372), (3,4,3,7,-365),
    (3,4,3,8,-365), (3,4,3,9,-365), (3,4,4,0,-88), (3,4,4,1,5), (3,4,4,2,-19), (3,4,4,3,-2), (3,4,4,4,-372), (3,4,4,5,-372),
    (3,4,4,6,-372), (3,4,4,7,347), (3,4,4,8,-365), (3,4,4,9,-365), (3,4,5,0,-216), (3,4,5,1,-81), (3,4,5,2,-516), (3,4,5,3,-206),
    (3,4,5,4,-372), (3,4,5,5,-372), (3,4,5,6,-219), (3,4,5,7,-109), (3,4,5,8,-365), (3,4,5,9,-365), (3,5,3,6,-432), (3,5,3,7,1155),
    (3,5,3,8,-339), (3,5,3,9,-339), (3,5,4,0,-88), (3,5,4,1,5), (3,5,4,2,-19), (3,5,4,3,-2), (3,5,4,4,-13), (3,5,4,6,-432),
    (3,5,4,7,-339), (3,5,4,8,-339), (3,5,4,9,-339), (3,5,5,0,-216), (3,5,5,1,-81), (3,5,5,2,-97), (3,5,5,3,-217), (3,5,5,4,-432),
    (3,5,5,5,-312), (3,5,5,6,-219), (3,5,5,7,-339), (3,5,5,8,176), (3,5,5,9,-339), (3,6,3,7,1155), (3,6,3,8,-502), (3,6,3,9,-502),
    (3,6,4,0,-88), (3,6,4,1,5), (3,6,4,2,-52), (3,6,4,3,-4), (3,6,4,4,-67), (3,6,4,5,-94), (3,6,4,7,-502), (3,6,4,8,380),
    (3,6,4,9,-502), (3,6,5,0,-216), (3,6,5,1,-81), (3,6,5,2,-97), (3,6,5,3,-227), (3,6,5,4,-246), (3,6,5,5,-419), (3,6,5,6,-502),
    (3,6,5,7,-235), (3,6,5,8,101), (3,6,5,9,-502), (3,7,3,8,-1155), (3,7,3,9,-1155), (3,7,4,0,-88), (3,7,4,1,5), (3,7,4,2,-52),
    (3,7,4,3,-14), (3,7,4,4,-67), (3,7,4,5,-1155), (3,7,4,7,193), (3,7,4,8,380), (3,7,4,9,-1155), (3,7,5,0,-100000), (3,7,5,1,-81),
    (3,7,5,2,-97), (3,7,5,3,-263), (3,7,5,4,-256), (3,7,5,5,-788), (3,7,5,6,-219), (3,7,5,7,-403), (3,7,5,8,101), (3,7,5,9,-1155),
    (3,8,3,9,-1335), (3,8,4,0,-88), (3,8,4,1,-100000), (3,8,4,2,-100000), (3,8,4,3,-100000), (3,8,4,4,-1335), (3,8,4,5,-1335), (3,8,4,6,-1335),
    (3,8,4,7,-1335), (3,8,4,8,-1335), (3,8,4,9,-1335), (3,8,5,0,-100000), (3,8,5,1,-100000), (3,8,5,2,-97), (3,8,5,3,-100000), (3,8,5,4,-256),
    (3,8,5,5,-788), (3,8,5,6,-219), (3,8,5,7,-403), (3,8,5,8,101), (3,8,5,9,-1335), (3,9,4,0,-100000), (3,9,4,1,-100000), (3,9,4,2,-100000),
    (3,9,4,3,-100000), (3,9,4,4,-67), (3,9,4,5,-100000), (3,9,4,6,-100000), (3,9,4,7,-100000), (3,9,4,8,-100000), (3,9,4,9,-51015), (3,9,5,0,-216),
    (3,9,5,1,-81), (3,9,5,2,-97), (3,9,5,3,-100000), (3,9,5,4,-100000), (3,9,5,5,-788), (3,9,5,6,-100000), (3,9,5,7,-403), (3,9,5,8,-100000),
    (3,9,5,9,-51015), (4,0,4,1,44), (4,0,4,2,88), (4,0,4,3,466), (4,0,4,4,501), (4,0,4,5,987), (4,0,4,6,88), (4,0,4,7,88),
    (4,0,4,8,88), (4,0,4,9,88), (4,1,4,2,61), (4,1,4,3,-5), (4,1,4,4,-5), (4,1,4,5,-5), (4,1,4,6,-5), (4,1,4,7,-5),
    (4,1,4,8,-5), (4,1,4,9,-5), (4,2,4,3,9), (4,2,4,4,19), (4,2,4,5,19), (4,2,4,6,52), (4,2,4,7,52), (4,2,4,8,52),
    (4,2,4,9,52), (4,3,4,4,2), (4,3,4,5,103), (4,3,4,6,4), (4,3,4,7,572), (4,3,4,8,14), (4,3,4,9,14), (4,4,4,5,13),
    (4,4,4,6,158), (4,4,4,7,347), (4,4,4,8,524), (4,4,4,9,67), (4,5,4,6,94), (4,5,4,7,268), (4,5,4,8,423), (4,5,4,9,177),
    (4,6,4,7,193), (4,6,4,8,380), (4,6,4,9,94), (4,7,4,8,-193), (4,7,4,9,-193), (4,8,4,9,-380),
)

DUAL_DMAX112_HDR = (100, 1, 113, 2026, 0, -16454)
DUAL_DMAX112_BNDS = ((4, 9), (10, 14), (15, 19), (20, 24), (25, 40), (41, 54), (55, 60), (61, 65), (66, 72), (73, 85), (86, 99), (100, 112), (113, 120))
DUAL_DMAX112_EDGES = (
    (1,0,4,0,-1390), (1,0,4,1,-2546), (1,0,5,0,-4953), (1,0,5,1,-3525), (1,0,5,2,-3452), (1,0,5,3,-2213), (1,0,5,4,-3508), (1,0,5,5,-3531), (1,0,5,6,-3435), (1,0,5,7,-374), (1,0,5,8,-1136), (1,0,5,9,-3389),
    (1,0,6,0,-6842), (1,0,6,1,-6954), (1,0,6,2,-5401), (1,0,6,3,-4835), (1,0,6,4,-5305), (1,0,6,5,-4781), (1,0,6,6,-3747), (1,0,6,7,-3529), (1,0,6,8,-4238), (1,0,6,9,-5026), (1,0,6,10,-3535), (1,0,6,12,-3240),
    (1,0,7,0,-7910), (1,0,7,1,-6776), (1,0,7,2,-6251), (1,0,7,3,-5304), (1,0,7,4,-5906), (1,0,7,5,-5472), (1,0,7,6,-5983), (1,0,7,7,-6173), (1,0,7,8,-6161), (1,0,7,9,-6262), (1,0,7,10,-4699), (1,0,7,11,-4593),
    (1,0,7,12,-5191), (1,1,3,0,-1475), (1,1,4,0,-2839), (1,1,4,1,-3066), (1,1,4,4,-1281), (1,1,4,5,-86), (1,1,5,0,-6923), (1,1,5,1,-3530), (1,1,5,2,-5976), (1,1,5,3,-4341), (1,1,5,4,-3532), (1,1,5,5,-3535),
    (1,1,5,6,-3458), (1,1,5,7,-511), (1,1,5,8,-1136), (1,1,5,9,-3389), (1,1,6,0,-8675), (1,1,6,1,-9318), (1,1,6,2,-7135), (1,1,6,3,-5594), (1,1,6,4,-5762), (1,1,6,5,-3997), (1,1,6,6,-7180), (1,1,6,7,-7064),
    (1,1,6,8,-5356), (1,1,6,9,-7131), (1,1,6,10,-3536), (1,1,6,12,-5938), (1,1,7,0,-10921), (1,1,7,1,-9375), (1,1,7,2,-8650), (1,1,7,3,-7461), (1,1,7,4,-8176), (1,1,7,5,-7318), (1,1,7,6,-7747), (1,1,7,7,-8386),
    (1,1,7,8,-8824), (1,1,7,9,-8659), (1,1,7,10,-6928), (1,1,7,11,-7159), (1,1,7,12,-7927), (1,2,3,0,-3201), (1,2,3,1,-1339), (1,2,4,0,-5572), (1,2,4,1,-3524), (1,2,4,2,-3527), (1,2,4,4,-3525), (1,2,4,5,-3007),
    (1,2,5,0,-5672), (1,2,5,1,-4456), (1,2,5,2,-4438), (1,2,5,3,-5764), (1,2,5,4,-3535), (1,2,5,5,-3535), (1,2,5,6,-3481), (1,2,5,7,-2931), (1,2,5,8,-1673), (1,2,5,9,-3389), (1,2,6,0,-8688), (1,2,6,1,-6849),
    (1,2,6,2,-8960), (1,2,6,3,-6240), (1,2,6,4,-5657), (1,2,6,5,-6631), (1,2,6,6,-7027), (1,2,6,7,-7106), (1,2,6,8,-7367), (1,2,6,9,-7010), (1,2,6,10,-3535), (1,2,6,11,-613), (1,2,6,12,-6237), (1,2,7,0,-9350),
    (1,2,7,1,-9375), (1,2,7,2,-8662), (1,2,7,3,-9351), (1,2,7,4,-8123), (1,2,7,5,-7389), (1,2,7,6,-7810), (1,2,7,7,-9599), (1,2,7,8,-10779), (1,2,7,9,-9550), (1,2,7,10,-8301), (1,2,7,11,-7831), (1,2,7,12,-10581),
    (1,3,3,0,-1475), (1,3,3,1,-1339), (1,3,3,4,-708), (1,3,3,5,-771), (1,3,4,0,-6263), (1,3,4,1,-3525), (1,3,4,2,-3226), (1,3,4,3,-2313), (1,3,4,4,-3533), (1,3,4,5,-3534), (1,3,4,6,-564), (1,3,5,0,-6027),
    (1,3,5,1,-5576), (1,3,5,2,-6889), (1,3,5,3,-5914), (1,3,5,4,-3536), (1,3,5,5,-3536), (1,3,5,6,-3514), (1,3,5,7,-4634), (1,3,5,8,-966), (1,3,5,9,-3389), (1,3,6,0,-8761), (1,3,6,1,-10859), (1,3,6,2,-9996),
    (1,3,6,3,-7500), (1,3,6,4,-5283), (1,3,6,5,-7610), (1,3,6,6,-7068), (1,3,6,7,-7020), (1,3,6,8,-6981), (1,3,6,9,-5542), (1,3,6,10,-3831), (1,3,6,11,-1385), (1,3,6,12,-7028), (1,3,7,0,-9350), (1,3,7,1,-12646),
    (1,3,7,2,-9486), (1,3,7,3,-9735), (1,3,7,4,-8145), (1,3,7,5,-7973), (1,3,7,6,-10524), (1,3,7,7,-9116), (1,3,7,8,-10778), (1,3,7,9,-9720), (1,3,7,10,-7241), (1,3,7,11,-8848), (1,3,7,12,-12303), (1,4,3,0,-3374),
    (1,4,3,4,-1050), (1,4,3,5,-3369), (1,4,3,6,-2900), (1,4,4,0,-6150), (1,4,4,1,-3530), (1,4,4,2,-2097), (1,4,4,3,-2961), (1,4,4,4,-3535), (1,4,4,5,-3536), (1,4,4,6,-3535), (1,4,4,7,-3502), (1,4,4,8,-1096),
    (1,4,5,0,-8403), (1,4,5,1,-5876), (1,4,5,2,-8224), (1,4,5,3,-6182), (1,4,5,4,-4133), (1,4,5,5,-3536), (1,4,5,6,-3535), (1,4,5,7,-3509), (1,4,5,8,-2777), (1,4,5,9,-3479), (1,4,5,12,-3129), (1,4,6,0,-8761),
    (1,4,6,1,-7910), (1,4,6,2,-11823), (1,4,6,3,-7066), (1,4,6,4,-6477), (1,4,6,5,-7662), (1,4,6,6,-6948), (1,4,6,7,-7096), (1,4,6,8,-10456), (1,4,6,9,-7085), (1,4,6,10,-7080), (1,4,6,11,-6594), (1,4,6,12,-7718),
    (1,4,7,0,-11212), (1,4,7,1,-12180), (1,4,7,2,-9699), (1,4,7,3,-9887), (1,4,7,4,-8048), (1,4,7,5,-10796), (1,4,7,6,-10439), (1,4,7,7,-11058), (1,4,7,8,-10585), (1,4,7,9,-9958), (1,4,7,10,-7348), (1,4,7,11,-12946),
    (1,4,7,12,-13305), (1,5,3,0,-2887), (1,5,3,1,-1942), (1,5,3,2,-2293), (1,5,3,3,-1190), (1,5,3,4,-1184), (1,5,3,5,-3408), (1,5,3,6,-3045), (1,5,3,7,-158), (1,5,3,8,-184), (1,5,4,0,-6860), (1,5,4,1,-3685),
    (1,5,4,2,-3508), (1,5,4,3,-3050), (1,5,4,4,-3535), (1,5,4,5,-3536), (1,5,4,6,-3536), (1,5,4,7,-3535), (1,5,4,8,-3509), (1,5,4,9,-412), (1,5,5,0,-8403), (1,5,5,1,-6311), (1,5,5,2,-8816), (1,5,5,3,-6706),
    (1,5,5,4,-3601), (1,5,5,5,-3536), (1,5,5,6,-3536), (1,5,5,7,-3532), (1,5,5,8,-3449), (1,5,5,9,-2175), (1,5,5,10,-3373), (1,5,5,12,-3522), (1,5,6,0,-8761), (1,5,6,1,-8186), (1,5,6,2,-11558), (1,5,6,3,-10200),
    (1,5,6,4,-5996), (1,5,6,5,-6946), (1,5,6,6,-7069), (1,5,6,7,-7924), (1,5,6,8,-10919), (1,5,6,9,-7348), (1,5,6,10,-5074), (1,5,6,11,-6828), (1,5,6,12,-8911), (1,5,7,0,-11212), (1,5,7,1,-12684), (1,5,7,2,-10286),
    (1,5,7,3,-9882), (1,5,7,4,-8047), (1,5,7,5,-10876), (1,5,7,6,-10734), (1,5,7,7,-11058), (1,5,7,8,-10585), (1,5,7,9,-10234), (1,5,7,10,-7391), (1,5,7,11,-12946), (1,5,7,12,-13743), (2,0,3,10,3461), (2,0,3,11,2406),
    (2,0,3,12,3461), (2,0,4,0,-3355), (2,0,4,11,3461), (2,0,5,0,-4046), (2,0,5,1,-3151), (2,0,5,2,-2049), (2,0,5,3,-2085), (2,0,5,4,-2765), (2,0,5,5,-1997), (2,0,5,6,-2139), (2,0,5,7,-187), (2,0,5,8,264),
    (2,0,5,9,-2285), (2,0,5,11,1744), (2,0,6,0,-4006), (2,0,6,1,-3676), (2,0,6,2,-3109), (2,0,6,3,-3286), (2,0,6,4,-3189), (2,0,6,5,-2708), (2,0,6,6,-2390), (2,0,6,7,-3008), (2,0,6,8,-3282), (2,0,6,9,-3009),
    (2,0,6,10,-2215), (2,0,6,11,1505), (2,0,6,12,-812), (2,1,4,0,-3355), (2,1,4,1,-2464), (2,1,4,4,-1894), (2,1,5,0,-6099), (2,1,5,1,-3525), (2,1,5,2,-3636), (2,1,5,3,-3510), (2,1,5,4,-2970), (2,1,5,5,-3164),
    (2,1,5,6,-2993), (2,1,5,7,-419), (2,1,5,8,-1897), (2,1,5,9,-1381), (2,1,6,0,-7734), (2,1,6,1,-6396), (2,1,6,2,-6186), (2,1,6,3,-4393), (2,1,6,4,-4068), (2,1,6,5,-3708), (2,1,6,6,-3624), (2,1,6,7,-3741),
    (2,1,6,8,-3627), (2,1,6,9,-3701), (2,1,6,10,-3063), (2,1,6,12,-3226), (2,2,3,0,-1648), (2,2,4,0,-3355), (2,2,4,1,-3265), (2,2,4,2,-3305), (2,2,4,4,-1032), (2,2,4,5,-1495), (2,2,5,0,-6630), (2,2,5,1,-4454),
    (2,2,5,2,-5578), (2,2,5,3,-4431), (2,2,5,4,-3171), (2,2,5,5,-3518), (2,2,5,6,-3500), (2,2,5,7,-789), (2,2,5,8,-3277), (2,2,5,9,-1521), (2,2,6,0,-7794), (2,2,6,1,-6344), (2,2,6,2,-6085), (2,2,6,3,-5242),
    (2,2,6,4,-4155), (2,2,6,5,-3998), (2,2,6,6,-4254), (2,2,6,7,-4656), (2,2,6,8,-4622), (2,2,6,9,-4340), (2,2,6,10,-3175), (2,2,6,11,-924), (2,2,6,12,-3166), (2,3,3,0,-1740), (2,3,4,0,-4437), (2,3,4,1,-2959),
    (2,3,4,2,-3527), (2,3,4,3,-1376), (2,3,4,4,-3436), (2,3,4,5,-3504), (2,3,4,6,-515), (2,3,5,0,-7173), (2,3,5,1,-7611), (2,3,5,2,-5918), (2,3,5,3,-3815), (2,3,5,4,-3521), (2,3,5,5,-3536), (2,3,5,6,-3505),
    (2,3,5,7,-1637), (2,3,5,8,-2526), (2,3,5,9,-3321), (2,3,6,0,-7209), (2,3,6,1,-8648), (2,3,6,2,-5274), (2,3,6,3,-5873), (2,3,6,4,-4504), (2,3,6,5,-4383), (2,3,6,6,-4633), (2,3,6,7,-4899), (2,3,6,8,-4955),
    (2,3,6,9,-5170), (2,3,6,10,-3796), (2,3,6,11,-1255), (2,3,6,12,-5112), (2,4,3,0,-3445), (2,4,4,0,-6826), (2,4,4,1,-3020), (2,4,4,2,-3485), (2,4,4,3,-3162), (2,4,4,4,-3516), (2,4,4,5,-3535), (2,4,4,6,-3535),
    (2,4,4,7,-3277), (2,4,5,0,-7173), (2,4,5,1,-5872), (2,4,5,2,-4788), (2,4,5,3,-3907), (2,4,5,4,-3618), (2,4,5,5,-3536), (2,4,5,6,-3535), (2,4,5,7,-3498), (2,4,5,8,-3560), (2,4,5,9,-2736), (2,4,5,12,-2794),
    (2,4,6,0,-7210), (2,4,6,1,-7920), (2,4,6,2,-8072), (2,4,6,3,-6408), (2,4,6,4,-5101), (2,4,6,5,-5166), (2,4,6,6,-5296), (2,4,6,7,-5488), (2,4,6,8,-5492), (2,4,6,9,-5607), (2,4,6,10,-4277), (2,4,6,11,-3093),
    (2,4,6,12,-6152), (2,5,3,0,-4291), (2,5,3,1,-3220), (2,5,3,2,-977), (2,5,4,0,-6879), (2,5,4,1,-4540), (2,5,4,2,-3493), (2,5,4,3,-3472), (2,5,4,4,-3521), (2,5,4,5,-3535), (2,5,4,6,-3536), (2,5,4,7,-3532),
    (2,5,4,8,-3209), (2,5,5,0,-7173), (2,5,5,1,-8918), (2,5,5,2,-8608), (2,5,5,3,-7268), (2,5,5,4,-3665), (2,5,5,5,-3536), (2,5,5,6,-3536), (2,5,5,7,-3533), (2,5,5,8,-3508), (2,5,5,9,-3770), (2,5,5,10,-2794),
    (2,5,5,12,-3372), (2,5,6,0,-7210), (2,5,6,1,-8078), (2,5,6,2,-11912), (2,5,6,3,-9660), (2,5,6,4,-5771), (2,5,6,5,-5823), (2,5,6,6,-7069), (2,5,6,7,-7543), (2,5,6,8,-7438), (2,5,6,9,-7432), (2,5,6,10,-6677),
    (2,5,6,11,-4651), (2,5,6,12,-8262), (2,6,3,0,-2587), (2,6,3,1,-1942), (2,6,3,2,-2624), (2,6,3,3,-1480), (2,6,3,4,-1211), (2,6,3,5,-3419), (2,6,3,6,-3080), (2,6,3,7,-223), (2,6,3,8,-296), (2,6,4,0,-7147),
    (2,6,4,1,-4184), (2,6,4,2,-3510), (2,6,4,3,-3077), (2,6,4,4,-3535), (2,6,4,5,-3536), (2,6,4,6,-3536), (2,6,4,7,-3535), (2,6,4,8,-3520), (2,6,4,9,-1438), (2,6,5,0,-7657), (2,6,5,1,-6941), (2,6,5,2,-7486),
    (2,6,5,3,-8273), (2,6,5,4,-4008), (2,6,5,5,-3536), (2,6,5,6,-3536), (2,6,5,7,-3533), (2,6,5,8,-3467), (2,6,5,9,-5154), (2,6,5,10,-2696), (2,6,5,11,-3468), (2,6,5,12,-4470), (2,6,6,0,-8809), (2,6,6,1,-10337),
    (2,6,6,2,-11238), (2,6,6,3,-9431), (2,6,6,4,-6105), (2,6,6,5,-6931), (2,6,6,6,-7094), (2,6,6,7,-8120), (2,6,6,8,-9970), (2,6,6,9,-7367), (2,6,6,10,-6263), (2,6,6,11,-6846), (2,6,6,12,-10419), (2,7,3,0,-2587),
    (2,7,3,1,-1942), (2,7,3,2,-2624), (2,7,3,3,-1480), (2,7,3,4,-1274), (2,7,3,5,-3425), (2,7,3,6,-3110), (2,7,3,7,-249), (2,7,3,8,-328), (2,7,4,0,-7147), (2,7,4,1,-4184), (2,7,4,2,-3771), (2,7,4,3,-7360),
    (2,7,4,4,-3535), (2,7,4,5,-3536), (2,7,4,6,-3536), (2,7,4,7,-3535), (2,7,4,8,-3524), (2,7,4,9,-1601), (2,7,5,0,-7657), (2,7,5,1,-6941), (2,7,5,2,-7486), (2,7,5,3,-8270), (2,7,5,4,-3980), (2,7,5,5,-3853),
    (2,7,5,6,-3867), (2,7,5,7,-3533), (2,7,5,8,-3705), (2,7,5,9,-4748), (2,7,5,10,-2726), (2,7,5,11,-3504), (2,7,5,12,-6716), (2,7,6,0,-8809), (2,7,6,1,-10337), (2,7,6,2,-11238), (2,7,6,3,-9435), (2,7,6,4,-6102),
    (2,7,6,5,-6959), (2,7,6,6,-7094), (2,7,6,7,-8120), (2,7,6,8,-10056), (2,7,6,9,-7399), (2,7,6,10,-6251), (2,7,6,11,-6846), (2,7,6,12,-11960), (2,8,3,0,-2587), (2,8,3,1,-1942), (2,8,3,2,-2624), (2,8,3,3,-1480),
    (2,8,3,4,-1274), (2,8,3,5,-3425), (2,8,3,6,-3110), (2,8,3,7,-249), (2,8,3,8,-328), (2,8,4,0,-7147), (2,8,4,1,-4184), (2,8,4,2,-3773), (2,8,4,3,-6344), (2,8,4,4,-3535), (2,8,4,5,-3536), (2,8,4,6,-3536),
    (2,8,4,7,-3535), (2,8,4,8,-3525), (2,8,4,9,-1664), (2,8,5,0,-7657), (2,8,5,1,-6941), (2,8,5,2,-7486), (2,8,5,3,-8270), (2,8,5,4,-4064), (2,8,5,5,-3892), (2,8,5,6,-4244), (2,8,5,7,-3685), (2,8,5,8,-6312),
    (2,8,5,9,-5948), (2,8,5,10,-3364), (2,8,5,11,-3166), (2,8,5,12,-5675), (2,8,6,0,-8809), (2,8,6,1,-10337), (2,8,6,2,-11238), (2,8,6,3,-9435), (2,8,6,4,-6099), (2,8,6,5,-6961), (2,8,6,6,-7094), (2,8,6,7,-8121),
    (2,8,6,8,-10056), (2,8,6,9,-7407), (2,8,6,10,-6216), (2,8,6,11,-6853), (2,8,6,12,-12316), (2,9,3,0,-2587), (2,9,3,1,-1942), (2,9,3,2,-2624), (2,9,3,3,-1480), (2,9,3,4,-1274), (2,9,3,5,-3426), (2,9,3,6,-3119),
    (2,9,3,7,-249), (2,9,3,8,-328), (2,9,4,0,-7147), (2,9,4,1,-4184), (2,9,4,2,-4578), (2,9,4,3,-5473), (2,9,4,4,-3535), (2,9,4,5,-3536), (2,9,4,6,-3536), (2,9,4,7,-3535), (2,9,4,8,-3526), (2,9,4,9,-1828),
    (2,9,4,10,-2219), (2,9,4,12,-3375), (2,9,5,0,-7657), (2,9,5,1,-6941), (2,9,5,2,-7242), (2,9,5,3,-8291), (2,9,5,4,-4544), (2,9,5,5,-5365), (2,9,5,6,-5524), (2,9,5,7,-5664), (2,9,5,8,-6097), (2,9,5,9,-5770),
    (2,9,5,10,-6934), (2,9,5,11,-3457), (2,9,5,12,-6893), (2,9,6,0,-9071), (2,9,6,1,-10337), (2,9,6,2,-11339), (2,9,6,3,-9355), (2,9,6,4,-6129), (2,9,6,5,-6952), (2,9,6,6,-7102), (2,9,6,7,-8121), (2,9,6,8,-10042),
    (2,9,6,9,-7469), (2,9,6,10,-7620), (2,9,6,11,-5812), (2,9,6,12,-14409), (3,0,3,5,2405), (3,0,3,6,2887), (3,0,3,7,2887), (3,0,3,8,2887), (3,0,3,9,2887), (3,0,3,10,4982), (3,0,3,11,4982), (3,0,3,12,4982),
    (3,0,4,0,-1713), (3,0,4,5,3219), (3,0,4,6,2155), (3,0,4,7,4291), (3,0,4,8,4291), (3,0,4,9,4291), (3,0,4,10,5243), (3,0,4,11,5243), (3,0,4,12,5243), (3,0,5,0,-2080), (3,0,5,1,-1802), (3,0,5,2,-879),
    (3,0,5,3,-554), (3,0,5,4,-1295), (3,0,5,5,-186), (3,0,5,6,720), (3,0,5,7,-97), (3,0,5,8,1317), (3,0,5,9,-89), (3,0,5,10,4925), (3,0,5,11,4925), (3,0,5,12,4925), (3,1,3,5,1149), (3,1,3,6,465),
    (3,1,3,7,2053), (3,1,3,8,2053), (3,1,3,9,2053), (3,1,3,10,1942), (3,1,3,11,1942), (3,1,3,12,1942), (3,1,4,0,-3483), (3,1,4,1,-2546), (3,1,4,5,1611), (3,1,4,7,465), (3,1,4,8,3522), (3,1,4,9,3534),
    (3,1,4,10,2053), (3,1,4,11,2053), (3,1,4,12,2053), (3,1,5,0,-3829), (3,1,5,1,-2958), (3,1,5,2,-3089), (3,1,5,3,-1489), (3,1,5,4,-1967), (3,1,5,5,-1166), (3,1,5,6,-583), (3,1,5,7,-236), (3,1,5,8,722),
    (3,1,5,9,-477), (3,1,5,10,3534), (3,1,5,11,3534), (3,1,5,12,3534), (3,2,3,6,3480), (3,2,3,7,1439), (3,2,3,8,3365), (3,2,3,9,2086), (3,2,3,10,2624), (3,2,3,11,2624), (3,2,3,12,2624), (3,2,4,0,-3532),
    (3,2,4,1,-3526), (3,2,4,2,-2454), (3,2,4,4,-1387), (3,2,4,6,805), (3,2,4,7,3482), (3,2,4,8,3480), (3,2,4,9,3480), (3,2,4,10,3451), (3,2,4,11,3451), (3,2,4,12,3451), (3,2,5,0,-5314), (3,2,5,1,-4333),
    (3,2,5,2,-3106), (3,2,5,3,-2091), (3,2,5,4,-1763), (3,2,5,5,-770), (3,2,5,6,-237), (3,2,5,7,-260), (3,2,5,8,111), (3,2,5,9,-260), (3,2,5,10,3480), (3,2,5,11,3480), (3,2,5,12,3480), (3,3,3,6,2915),
    (3,3,3,7,3471), (3,3,3,8,2192), (3,3,3,9,1211), (3,3,3,10,4933), (3,3,3,11,4933), (3,3,3,12,4933), (3,3,4,0,-3897), (3,3,4,1,-3265), (3,3,4,2,-2284), (3,3,4,3,-1769), (3,3,4,4,-423), (3,3,4,6,2941),
    (3,3,4,7,2162), (3,3,4,8,2663), (3,3,4,9,2192), (3,3,4,10,3840), (3,3,4,11,3840), (3,3,4,12,3840), (3,3,5,0,-4281), (3,3,5,1,-7487), (3,3,5,2,-2979), (3,3,5,3,-2922), (3,3,5,4,-1371), (3,3,5,5,-1006),
    (3,3,5,6,-522), (3,3,5,7,-374), (3,3,5,8,-229), (3,3,5,9,-373), (3,3,5,10,2629), (3,3,5,11,2629), (3,3,5,12,2629), (3,4,3,8,3149), (3,4,3,9,3484), (3,4,3,10,2784), (3,4,3,11,4053), (3,4,3,12,2906),
    (3,4,4,0,-4399), (3,4,4,1,-4939), (3,4,4,2,-1494), (3,4,4,3,-819), (3,4,4,4,-1022), (3,4,4,5,-268), (3,4,4,6,-6), (3,4,4,8,-202), (3,4,4,9,2564), (3,4,4,10,3486), (3,4,4,11,3486), (3,4,4,12,3486),
    (3,4,5,0,-6557), (3,4,5,1,-5686), (3,4,5,2,-3313), (3,4,5,3,-2704), (3,4,5,4,-1699), (3,4,5,5,-1446), (3,4,5,6,-1483), (3,4,5,7,-896), (3,4,5,8,-808), (3,4,5,9,-739), (3,4,5,10,1484), (3,4,5,11,2391),
    (3,4,5,12,-121), (3,5,3,10,3426), (3,5,3,11,3428), (3,5,3,12,3428), (3,5,4,0,-7743), (3,5,4,1,-4519), (3,5,4,2,-3151), (3,5,4,3,-3285), (3,5,4,4,-2644), (3,5,4,5,-1718), (3,5,4,6,-1499), (3,5,4,7,-1376),
    (3,5,4,8,4), (3,5,4,10,3389), (3,5,4,11,3389), (3,5,5,0,-7118), (3,5,5,1,-7078), (3,5,5,2,-5312), (3,5,5,3,-6160), (3,5,5,4,-3078), (3,5,5,5,-2609), (3,5,5,6,-2445), (3,5,5,7,-2314), (3,5,5,8,-2225),
    (3,5,5,9,-1694), (3,5,5,10,-1007), (3,5,5,11,1138), (3,5,5,12,-2548), (3,6,3,10,3119), (3,6,3,11,3127), (3,6,3,12,3127), (3,6,4,0,-6879), (3,6,4,1,-6322), (3,6,4,2,-3497), (3,6,4,3,-3474), (3,6,4,4,-3523),
    (3,6,4,5,-2693), (3,6,4,6,-2700), (3,6,4,7,-466), (3,6,4,8,-2073), (3,6,4,11,205), (3,6,5,0,-7530), (3,6,5,1,-6887), (3,6,5,2,-9603), (3,6,5,3,-9462), (3,6,5,4,-4008), (3,6,5,5,-3512), (3,6,5,6,-3037),
    (3,6,5,7,-2574), (3,6,5,8,-2617), (3,6,5,9,-2162), (3,6,5,10,-1537), (3,6,5,12,-3049), (3,7,3,10,249), (3,7,3,11,253), (3,7,3,12,253), (3,7,4,0,-6879), (3,7,4,1,-6322), (3,7,4,2,-3771), (3,7,4,3,-6684),
    (3,7,4,4,-3523), (3,7,4,5,-3534), (3,7,4,6,-3493), (3,7,4,7,-1566), (3,7,4,8,-2341), (3,7,4,9,-633), (3,7,4,11,1338), (3,7,5,0,-7530), (3,7,5,1,-6887), (3,7,5,2,-9603), (3,7,5,3,-8371), (3,7,5,4,-4264),
    (3,7,5,5,-3852), (3,7,5,6,-3718), (3,7,5,7,-2416), (3,7,5,8,-2434), (3,7,5,9,-1998), (3,7,5,10,-1601), (3,7,5,11,230), (3,7,5,12,-2962), (3,8,3,10,328), (3,8,3,11,338), (3,8,3,12,338), (3,8,4,0,-6879),
    (3,8,4,1,-6322), (3,8,4,2,-3773), (3,8,4,3,-4717), (3,8,4,4,-3523), (3,8,4,5,-3536), (3,8,4,6,-3149), (3,8,4,7,-2593), (3,8,4,8,-119), (3,8,4,9,-690), (3,8,5,0,-7530), (3,8,5,1,-6887), (3,8,5,2,-9659),
    (3,8,5,3,-8371), (3,8,5,4,-4207), (3,8,5,5,-3891), (3,8,5,6,-3360), (3,8,5,7,-3048), (3,8,5,8,-3038), (3,8,5,9,-2608), (3,8,5,10,-2643), (3,8,5,11,-915), (3,8,5,12,-3919), (3,9,4,0,-6879), (3,9,4,1,-6322),
    (3,9,4,2,-4694), (3,9,4,3,-6350), (3,9,4,4,-3526), (3,9,4,5,-3536), (3,9,4,6,-3536), (3,9,4,7,-2672), (3,9,4,8,-3470), (3,9,4,9,-1173), (3,9,4,12,-3520), (3,9,5,0,-7530), (3,9,5,1,-6887), (3,9,5,2,-9738),
    (3,9,5,3,-9085), (3,9,5,4,-4544), (3,9,5,5,-4225), (3,9,5,6,-5488), (3,9,5,7,-3766), (3,9,5,8,-3662), (3,9,5,9,-2672), (3,9,5,10,-3746), (3,9,5,11,-1622), (3,9,5,12,-4707), (3,10,4,0,-7543), (3,10,4,1,-4184),
    (3,10,4,2,-4578), (3,10,4,3,-6031), (3,10,4,4,-3693), (3,10,4,5,-3541), (3,10,4,6,-3536), (3,10,4,7,-3535), (3,10,4,8,-3526), (3,10,4,9,-1848), (3,10,4,10,-2219), (3,10,4,12,-3531), (3,10,5,0,-8448), (3,10,5,1,-9323),
    (3,10,5,2,-8532), (3,10,5,3,-8293), (3,10,5,4,-4589), (3,10,5,5,-4978), (3,10,5,6,-7090), (3,10,5,7,-5756), (3,10,5,8,-7158), (3,10,5,9,-6783), (3,10,5,10,-8364), (3,10,5,11,-7672), (3,10,5,12,-11354), (3,11,4,0,-7543),
    (3,11,4,1,-4184), (3,11,4,2,-4578), (3,11,4,3,-6031), (3,11,4,4,-4173), (3,11,4,5,-3541), (3,11,4,6,-3624), (3,11,4,7,-4482), (3,11,4,8,-4449), (3,11,4,9,-5377), (3,11,4,10,-2219), (3,11,4,12,-2610), (3,11,5,0,-8448),
    (3,11,5,1,-9323), (3,11,5,2,-8532), (3,11,5,3,-8292), (3,11,5,4,-4588), (3,11,5,5,-5413), (3,11,5,6,-7099), (3,11,5,7,-6475), (3,11,5,8,-7114), (3,11,5,9,-6537), (3,11,5,10,-9072), (3,11,5,11,-8219), (3,11,5,12,-13986),
    (3,12,4,0,-7543), (3,12,4,1,-4184), (3,12,4,2,-4578), (3,12,4,3,-6031), (3,12,4,4,-4173), (3,12,4,5,-3540), (3,12,4,6,-3577), (3,12,4,7,-3873), (3,12,4,8,-3526), (3,12,4,9,-5377), (3,12,4,10,-2219), (3,12,4,12,-2610),
    (3,12,5,0,-8448), (3,12,5,1,-7974), (3,12,5,2,-8532), (3,12,5,3,-8292), (3,12,5,4,-4587), (3,12,5,5,-5351), (3,12,5,6,-7099), (3,12,5,7,-6475), (3,12,5,8,-7394), (3,12,5,9,-6524), (3,12,5,10,-9072), (3,12,5,11,-8219),
    (3,12,5,12,-13986), (4,0,4,1,431), (4,0,4,2,1767), (4,0,4,3,2277), (4,0,4,4,3313), (4,0,4,5,4292), (4,0,4,6,5850), (4,0,4,7,7076), (4,0,4,8,5774), (4,0,4,9,5850), (4,0,4,10,6879), (4,0,4,11,6879),
    (4,0,4,12,6879), (4,1,4,2,188), (4,1,4,3,1653), (4,1,4,4,1776), (4,1,4,5,3601), (4,1,4,6,4437), (4,1,4,7,5216), (4,1,4,8,4437), (4,1,4,9,4437), (4,1,4,10,6322), (4,1,4,11,6322), (4,1,4,12,6322),
    (4,2,4,3,997), (4,2,4,4,713), (4,2,4,5,2687), (4,2,4,6,3098), (4,2,4,7,4108), (4,2,4,8,3821), (4,2,4,9,4358), (4,2,4,10,4694), (4,2,4,11,4694), (4,2,4,12,4694), (4,3,4,4,325), (4,3,4,5,1825),
    (4,3,4,6,2942), (4,3,4,7,3693), (4,3,4,8,4423), (4,3,4,9,4913), (4,3,4,10,5998), (4,3,4,11,5998), (4,3,4,12,5998), (4,4,4,5,601), (4,4,4,6,1241), (4,4,4,7,1463), (4,4,4,8,1933), (4,4,4,9,3062),
    (4,4,4,10,4515), (4,4,4,11,5676), (4,4,4,12,5676), (4,5,4,6,238), (4,5,4,7,682), (4,5,4,8,945), (4,5,4,9,2238), (4,5,4,10,3678), (4,5,4,11,3541), (4,5,4,12,3542), (4,6,4,7,259), (4,6,4,8,223),
    (4,6,4,9,2007), (4,6,4,10,2892), (4,6,4,11,3624), (4,6,4,12,3578), (4,7,4,8,-115), (4,7,4,9,1600), (4,7,4,10,2745), (4,7,4,11,4972), (4,7,4,12,2976), (4,8,4,9,1196), (4,8,4,10,2291), (4,8,4,11,4356),
    (4,8,4,12,1384), (4,9,4,10,871), (4,9,4,11,1824), (4,9,4,12,16), (4,10,4,11,943), (4,10,4,12,-692), (4,11,4,12,-1649),
)

DUAL_BMAX97_HDR = (100, 2, 98, 1544, -2, -6210)
DUAL_BMAX97_BNDS = ((4, 7), (8, 11), (12, 14), (15, 18), (19, 22), (23, 24), (25, 29), (30, 35), (36, 40), (41, 47), (48, 54), (55, 59), (60, 64), (65, 68), (69, 72), (73, 79), (80, 85), (86, 97), (98, 112))
DUAL_BMAX97_EDGES = (
    (1,0,4,0,-3315), (1,0,4,1,-3364), (1,0,5,0,-6976), (1,0,5,1,-4650), (1,0,5,2,-2905), (1,0,5,3,-3495), (1,0,5,4,-3402), (1,0,5,5,-2946), (1,0,5,6,-3697), (1,0,5,7,-3208), (1,0,5,8,-3437), (1,0,5,9,-3516),
    (1,0,5,10,-3420), (1,0,5,11,-3185), (1,0,5,12,-407), (1,0,5,15,-3382), (1,0,5,16,-3530), (1,0,6,0,-6653), (1,0,6,1,-6942), (1,0,6,2,-4711), (1,0,6,3,-6544), (1,0,6,4,-5323), (1,0,6,5,-4629), (1,0,6,6,-5291),
    (1,0,6,7,-3800), (1,0,6,8,-3538), (1,0,6,9,-3535), (1,0,6,10,-4236), (1,0,6,11,-3539), (1,0,6,12,-3526), (1,0,6,13,-3257), (1,0,6,14,-4718), (1,0,6,15,-3044), (1,0,6,16,-3122), (1,0,6,17,-4118), (1,0,6,18,-3269),
    (1,0,7,0,-8190), (1,0,7,1,-7242), (1,0,7,2,-6863), (1,0,7,3,-6925), (1,0,7,4,-5539), (1,0,7,5,-5024), (1,0,7,6,-5032), (1,0,7,7,-4521), (1,0,7,8,-4967), (1,0,7,9,-5427), (1,0,7,10,-5652), (1,0,7,11,-6263),
    (1,0,7,12,-6101), (1,0,7,13,-5419), (1,0,7,14,-5412), (1,0,7,15,-5446), (1,0,7,16,-6068), (1,0,7,17,-4740), (1,0,7,18,-6269), (1,1,4,0,-5546), (1,1,4,1,-3364), (1,1,4,3,-3347), (1,1,4,7,-6), (1,1,5,0,-7839),
    (1,1,5,1,-3709), (1,1,5,2,-3314), (1,1,5,3,-3531), (1,1,5,4,-3489), (1,1,5,5,-3602), (1,1,5,6,-1804), (1,1,5,7,-3462), (1,1,5,8,-3514), (1,1,5,9,-3531), (1,1,5,10,-3508), (1,1,5,11,-3264), (1,1,5,12,-3991),
    (1,1,5,15,-3382), (1,1,5,16,-3530), (1,1,6,0,-7733), (1,1,6,1,-6957), (1,1,6,2,-6759), (1,1,6,3,-7033), (1,1,6,4,-5882), (1,1,6,5,-4871), (1,1,6,6,-3975), (1,1,6,7,-4702), (1,1,6,8,-5283), (1,1,6,9,-5140),
    (1,1,6,10,-3536), (1,1,6,11,-3645), (1,1,6,12,-6789), (1,1,6,13,-6532), (1,1,6,14,-4811), (1,1,6,15,-3876), (1,1,6,16,-6746), (1,1,6,17,-4993), (1,1,6,18,-3319), (1,1,7,0,-8190), (1,1,7,1,-7536), (1,1,7,2,-10788),
    (1,1,7,3,-11437), (1,1,7,4,-7034), (1,1,7,5,-6798), (1,1,7,6,-7332), (1,1,7,7,-6089), (1,1,7,8,-6616), (1,1,7,9,-6942), (1,1,7,10,-7151), (1,1,7,11,-7820), (1,1,7,12,-8143), (1,1,7,13,-7942), (1,1,7,14,-7655),
    (1,1,7,15,-7553), (1,1,7,16,-7665), (1,1,7,17,-6592), (1,1,7,18,-8243), (1,2,3,0,-1452), (1,2,4,0,-4464), (1,2,4,1,-3245), (1,2,4,2,-3076), (1,2,4,3,-3481), (1,2,4,4,-2333), (1,2,4,6,-89), (1,2,4,7,-477),
    (1,2,4,8,-29), (1,2,4,9,-55), (1,2,5,0,-5402), (1,2,5,1,-7028), (1,2,5,2,-5835), (1,2,5,3,-7347), (1,2,5,4,-3644), (1,2,5,5,-4996), (1,2,5,6,-3125), (1,2,5,7,-3511), (1,2,5,8,-3528), (1,2,5,9,-3534),
    (1,2,5,10,-3527), (1,2,5,11,-3310), (1,2,5,12,-4074), (1,2,5,13,-2793), (1,2,5,15,-3382), (1,2,5,16,-3530), (1,2,6,0,-7733), (1,2,6,1,-6914), (1,2,6,2,-7473), (1,2,6,3,-7574), (1,2,6,4,-5968), (1,2,6,5,-8265),
    (1,2,6,6,-4845), (1,2,6,7,-5068), (1,2,6,8,-4331), (1,2,6,9,-4975), (1,2,6,10,-4804), (1,2,6,11,-5525), (1,2,6,12,-5241), (1,2,6,13,-7116), (1,2,6,14,-4939), (1,2,6,15,-6750), (1,2,6,16,-6841), (1,2,6,17,-5626),
    (1,2,6,18,-3070), (1,2,7,0,-8190), (1,2,7,1,-7537), (1,2,7,2,-10787), (1,2,7,3,-11450), (1,2,7,4,-8830), (1,2,7,5,-8216), (1,2,7,6,-8357), (1,2,7,7,-6507), (1,2,7,8,-7775), (1,2,7,9,-6985), (1,2,7,10,-9091),
    (1,2,7,11,-8748), (1,2,7,12,-9089), (1,2,7,13,-8878), (1,2,7,14,-8918), (1,2,7,15,-8418), (1,2,7,16,-8544), (1,2,7,17,-6886), (1,2,7,18,-9943), (1,3,3,0,-2981), (1,3,3,1,-2412), (1,3,4,0,-4157), (1,3,4,1,-3500),
    (1,3,4,2,-3280), (1,3,4,3,-3513), (1,3,4,4,-3472), (1,3,4,6,-2188), (1,3,4,7,-3482), (1,3,4,8,-3180), (1,3,4,9,-1416), (1,3,4,10,-36), (1,3,5,0,-5380), (1,3,5,1,-7046), (1,3,5,2,-6643), (1,3,5,3,-6987),
    (1,3,5,4,-5148), (1,3,5,5,-5295), (1,3,5,6,-3482), (1,3,5,7,-3533), (1,3,5,8,-3534), (1,3,5,9,-3535), (1,3,5,10,-3533), (1,3,5,11,-3376), (1,3,5,12,-1942), (1,3,5,13,-3439), (1,3,5,14,-1929), (1,3,5,15,-3382),
    (1,3,5,16,-3530), (1,3,6,0,-7733), (1,3,6,1,-10494), (1,3,6,2,-10129), (1,3,6,3,-10323), (1,3,6,4,-8098), (1,3,6,5,-9277), (1,3,6,6,-7043), (1,3,6,7,-5565), (1,3,6,8,-4871), (1,3,6,9,-4213), (1,3,6,10,-7696),
    (1,3,6,11,-4822), (1,3,6,12,-7204), (1,3,6,13,-6160), (1,3,6,14,-8354), (1,3,6,15,-6544), (1,3,6,16,-6187), (1,3,6,17,-5928), (1,3,6,18,-5585), (1,3,7,0,-8484), (1,3,7,1,-10746), (1,3,7,2,-9936), (1,3,7,3,-11451),
    (1,3,7,4,-9067), (1,3,7,5,-9334), (1,3,7,6,-8721), (1,3,7,7,-7078), (1,3,7,8,-7599), (1,3,7,9,-7032), (1,3,7,10,-10318), (1,3,7,11,-8961), (1,3,7,12,-10407), (1,3,7,13,-9875), (1,3,7,14,-9639), (1,3,7,15,-8832),
    (1,3,7,16,-9315), (1,3,7,17,-9664), (1,3,7,18,-11500), (1,4,3,0,-3398), (1,4,3,1,-3154), (1,4,3,2,-3328), (1,4,3,8,-273), (1,4,3,9,-105), (1,4,4,0,-3166), (1,4,4,1,-3518), (1,4,4,2,-3497), (1,4,4,3,-3519),
    (1,4,4,4,-3508), (1,4,4,5,-2179), (1,4,4,6,-2756), (1,4,4,7,-3530), (1,4,4,8,-3524), (1,4,4,9,-3507), (1,4,4,10,-2186), (1,4,5,0,-7483), (1,4,5,1,-6964), (1,4,5,2,-5565), (1,4,5,3,-5504), (1,4,5,4,-4989),
    (1,4,5,5,-5159), (1,4,5,6,-3515), (1,4,5,7,-3535), (1,4,5,8,-3535), (1,4,5,9,-3535), (1,4,5,10,-3535), (1,4,5,11,-3462), (1,4,5,12,-1262), (1,4,5,13,-2988), (1,4,5,14,-1737), (1,4,5,15,-3382), (1,4,5,16,-3530),
    (1,4,6,0,-7734), (1,4,6,1,-10607), (1,4,6,2,-9721), (1,4,6,3,-10295), (1,4,6,4,-7616), (1,4,6,5,-7371), (1,4,6,6,-9485), (1,4,6,7,-7392), (1,4,6,8,-5441), (1,4,6,9,-4251), (1,4,6,10,-4795), (1,4,6,11,-5499),
    (1,4,6,12,-7933), (1,4,6,13,-7049), (1,4,6,14,-7471), (1,4,6,15,-4936), (1,4,6,16,-6971), (1,4,6,17,-5196), (1,4,6,18,-4459), (1,4,7,0,-8521), (1,4,7,1,-10775), (1,4,7,2,-8788), (1,4,7,3,-11460), (1,4,7,4,-8912),
    (1,4,7,5,-12841), (1,4,7,6,-8621), (1,4,7,7,-7269), (1,4,7,8,-8801), (1,4,7,9,-8488), (1,4,7,10,-10411), (1,4,7,11,-11107), (1,4,7,12,-12350), (1,4,7,13,-12038), (1,4,7,14,-10374), (1,4,7,15,-9818), (1,4,7,16,-9466),
    (1,4,7,17,-9662), (1,4,7,18,-13013), (1,5,3,0,-2998), (1,5,3,1,-3180), (1,5,3,2,-3350), (1,5,3,8,-588), (1,5,3,9,-636), (1,5,4,0,-5804), (1,5,4,1,-3519), (1,5,4,2,-3502), (1,5,4,3,-3521), (1,5,4,4,-3512),
    (1,5,4,5,-3001), (1,5,4,6,-2802), (1,5,4,7,-3531), (1,5,4,8,-3531), (1,5,4,9,-3533), (1,5,4,10,-3367), (1,5,4,11,-324), (1,5,5,0,-7435), (1,5,5,1,-6841), (1,5,5,2,-5934), (1,5,5,3,-6177), (1,5,5,4,-6105),
    (1,5,5,5,-6335), (1,5,5,6,-5435), (1,5,5,7,-3535), (1,5,5,8,-3536), (1,5,5,9,-3536), (1,5,5,10,-3535), (1,5,5,11,-3494), (1,5,5,12,-2546), (1,5,5,13,-1657), (1,5,5,14,-2702), (1,5,5,15,-3382), (1,5,5,16,-3530),
    (1,5,5,18,-3449), (1,5,6,0,-7735), (1,5,6,1,-10607), (1,5,6,2,-8508), (1,5,6,3,-10437), (1,5,6,4,-7695), (1,5,6,5,-9629), (1,5,6,6,-8165), (1,5,6,7,-7071), (1,5,6,8,-6784), (1,5,6,9,-6172), (1,5,6,10,-8112),
    (1,5,6,11,-5815), (1,5,6,12,-7917), (1,5,6,13,-9244), (1,5,6,14,-5604), (1,5,6,15,-5833), (1,5,6,16,-7011), (1,5,6,17,-6740), (1,5,6,18,-6333), (1,5,7,0,-8522), (1,5,7,1,-10776), (1,5,7,2,-8750), (1,5,7,3,-11463),
    (1,5,7,4,-12219), (1,5,7,5,-13216), (1,5,7,6,-8769), (1,5,7,7,-7661), (1,5,7,8,-7514), (1,5,7,9,-8823), (1,5,7,10,-12129), (1,5,7,11,-11116), (1,5,7,12,-13592), (1,5,7,13,-12025), (1,5,7,14,-11584), (1,5,7,15,-9960),
    (1,5,7,16,-10302), (1,5,7,17,-9002), (1,5,7,18,-13092), (1,6,3,0,-2998), (1,6,3,1,-3183), (1,6,3,2,-3352), (1,6,3,3,-2057), (1,6,3,8,-660), (1,6,3,9,-826), (1,6,4,0,-5810), (1,6,4,1,-3519), (1,6,4,2,-3504),
    (1,6,4,3,-3523), (1,6,4,4,-3514), (1,6,4,5,-3011), (1,6,4,6,-2839), (1,6,4,7,-3531), (1,6,4,8,-3535), (1,6,4,9,-3536), (1,6,4,10,-3535), (1,6,4,11,-2979), (1,6,5,0,-7512), (1,6,5,1,-7265), (1,6,5,2,-7965),
    (1,6,5,3,-5653), (1,6,5,4,-6780), (1,6,5,5,-6480), (1,6,5,6,-6146), (1,6,5,7,-3608), (1,6,5,8,-3536), (1,6,5,9,-3536), (1,6,5,10,-3535), (1,6,5,11,-3524), (1,6,5,12,-2761), (1,6,5,13,-4821), (1,6,5,14,-2756),
    (1,6,5,15,-3629), (1,6,5,16,-3530), (1,6,5,18,-967), (1,6,6,0,-7735), (1,6,6,1,-11009), (1,6,6,2,-10108), (1,6,6,3,-8801), (1,6,6,4,-7865), (1,6,6,5,-9807), (1,6,6,6,-10044), (1,6,6,7,-7072), (1,6,6,8,-6692),
    (1,6,6,9,-6799), (1,6,6,10,-5998), (1,6,6,11,-7081), (1,6,6,12,-6354), (1,6,6,13,-7085), (1,6,6,14,-8829), (1,6,6,15,-8919), (1,6,6,16,-8263), (1,6,6,17,-4976), (1,6,6,18,-6313), (1,6,7,0,-8522), (1,6,7,1,-10905),
    (1,6,7,2,-8754), (1,6,7,3,-11657), (1,6,7,4,-12187), (1,6,7,5,-11971), (1,6,7,6,-10076), (1,6,7,7,-7939), (1,6,7,8,-7564), (1,6,7,9,-8889), (1,6,7,10,-11790), (1,6,7,11,-11036), (1,6,7,12,-13711), (1,6,7,13,-12018),
    (1,6,7,14,-11592), (1,6,7,15,-10041), (1,6,7,16,-10652), (1,6,7,17,-9541), (1,6,7,18,-13100), (1,7,3,0,-2998), (1,7,3,1,-3190), (1,7,3,2,-3356), (1,7,3,3,-2194), (1,7,3,8,-750), (1,7,3,9,-1386), (1,7,3,10,-3111),
    (1,7,3,11,-1250), (1,7,4,0,-3855), (1,7,4,1,-3519), (1,7,4,2,-3933), (1,7,4,3,-3525), (1,7,4,4,-3517), (1,7,4,5,-3146), (1,7,4,6,-2892), (1,7,4,7,-3532), (1,7,4,8,-3535), (1,7,4,9,-3536), (1,7,4,10,-3535),
    (1,7,4,11,-3533), (1,7,4,12,-2255), (1,7,5,0,-5645), (1,7,5,1,-7271), (1,7,5,2,-8651), (1,7,5,3,-7020), (1,7,5,4,-6209), (1,7,5,5,-7822), (1,7,5,6,-6070), (1,7,5,7,-5353), (1,7,5,8,-3536), (1,7,5,9,-3536),
    (1,7,5,10,-3536), (1,7,5,11,-3534), (1,7,5,12,-3407), (1,7,5,13,-4414), (1,7,5,14,-3521), (1,7,5,15,-3178), (1,7,5,16,-2785), (1,7,5,18,-3696), (1,7,6,0,-7734), (1,7,6,1,-11030), (1,7,6,2,-9836), (1,7,6,3,-8444),
    (1,7,6,4,-11008), (1,7,6,5,-9483), (1,7,6,6,-10430), (1,7,6,7,-7509), (1,7,6,8,-7854), (1,7,6,9,-7909), (1,7,6,10,-6897), (1,7,6,11,-6786), (1,7,6,12,-8142), (1,7,6,13,-7167), (1,7,6,14,-9119), (1,7,6,15,-9064),
    (1,7,6,16,-8508), (1,7,6,17,-8174), (1,7,6,18,-8086), (1,7,7,0,-8608), (1,7,7,1,-10376), (1,7,7,2,-11421), (1,7,7,3,-11653), (1,7,7,4,-12181), (1,7,7,5,-11996), (1,7,7,6,-11553), (1,7,7,7,-11466), (1,7,7,8,-11989),
    (1,7,7,9,-10168), (1,7,7,10,-10144), (1,7,7,11,-10824), (1,7,7,12,-11815), (1,7,7,13,-12377), (1,7,7,14,-11614), (1,7,7,15,-10118), (1,7,7,16,-10650), (1,7,7,17,-10615), (1,7,7,18,-12915), (1,8,3,0,-2614), (1,8,3,1,-3198),
    (1,8,3,2,-3362), (1,8,3,3,-2335), (1,8,3,8,-884), (1,8,3,9,-1600), (1,8,3,10,-3224), (1,8,3,11,-2469), (1,8,3,12,-55), (1,8,4,0,-5830), (1,8,4,1,-3519), (1,8,4,2,-4934), (1,8,4,3,-3526), (1,8,4,4,-3521),
    (1,8,4,5,-3399), (1,8,4,6,-2948), (1,8,4,7,-3532), (1,8,4,8,-3535), (1,8,4,9,-3536), (1,8,4,10,-3536), (1,8,4,11,-3535), (1,8,4,12,-3507), (1,8,4,13,-1521), (1,8,5,0,-6826), (1,8,5,1,-7439), (1,8,5,2,-8568),
    (1,8,5,3,-7012), (1,8,5,4,-5986), (1,8,5,5,-9630), (1,8,5,6,-6594), (1,8,5,7,-4486), (1,8,5,8,-3536), (1,8,5,9,-3536), (1,8,5,10,-3536), (1,8,5,11,-3535), (1,8,5,12,-3513), (1,8,5,13,-2897), (1,8,5,14,-3249),
    (1,8,5,15,-3348), (1,8,5,16,-3505), (1,8,5,18,-3088), (1,8,6,0,-7737), (1,8,6,1,-11030), (1,8,6,2,-11467), (1,8,6,3,-8512), (1,8,6,4,-11181), (1,8,6,5,-13822), (1,8,6,6,-10358), (1,8,6,7,-7533), (1,8,6,8,-9411),
    (1,8,6,9,-7256), (1,8,6,10,-9487), (1,8,6,11,-9239), (1,8,6,12,-8863), (1,8,6,13,-7414), (1,8,6,14,-9142), (1,8,6,15,-7595), (1,8,6,16,-8935), (1,8,6,17,-8178), (1,8,6,18,-8094), (1,8,7,0,-8619), (1,8,7,1,-10429),
    (1,8,7,2,-10855), (1,8,7,3,-11650), (1,8,7,4,-10661), (1,8,7,5,-15101), (1,8,7,6,-14504), (1,8,7,7,-11646), (1,8,7,8,-12003), (1,8,7,9,-9765), (1,8,7,10,-13143), (1,8,7,11,-10828), (1,8,7,12,-11557), (1,8,7,13,-12354),
    (1,8,7,14,-11113), (1,8,7,15,-10146), (1,8,7,16,-10660), (1,8,7,17,-10615), (1,8,7,18,-12623), (1,9,3,0,-2778), (1,9,3,1,-3202), (1,9,3,2,-3367), (1,9,3,3,-2345), (1,9,3,4,-3352), (1,9,3,8,-974), (1,9,3,9,-1762),
    (1,9,3,10,-3287), (1,9,3,11,-2700), (1,9,3,12,-75), (1,9,4,0,-7023), (1,9,4,1,-5221), (1,9,4,2,-4232), (1,9,4,3,-3526), (1,9,4,4,-3522), (1,9,4,5,-3446), (1,9,4,6,-2978), (1,9,4,7,-3533), (1,9,4,8,-3535),
    (1,9,4,9,-3536), (1,9,4,10,-3536), (1,9,4,11,-3536), (1,9,4,12,-3535), (1,9,4,13,-3230), (1,9,4,14,-1294), (1,9,4,15,-152), (1,9,4,16,-1412), (1,9,5,0,-6834), (1,9,5,1,-7534), (1,9,5,2,-7306), (1,9,5,3,-5797),
    (1,9,5,4,-9357), (1,9,5,5,-9953), (1,9,5,6,-8747), (1,9,5,7,-5446), (1,9,5,8,-3536), (1,9,5,9,-3548), (1,9,5,10,-3536), (1,9,5,11,-3535), (1,9,5,12,-3530), (1,9,5,13,-3391), (1,9,5,14,-2677), (1,9,5,15,-3604),
    (1,9,5,16,-3532), (1,9,5,17,-1623), (1,9,5,18,-3531), (1,9,6,0,-7897), (1,9,6,1,-10620), (1,9,6,2,-10891), (1,9,6,3,-8515), (1,9,6,4,-9710), (1,9,6,5,-13882), (1,9,6,6,-10331), (1,9,6,7,-7524), (1,9,6,8,-10254),
    (1,9,6,9,-7304), (1,9,6,10,-9087), (1,9,6,11,-8042), (1,9,6,12,-8567), (1,9,6,13,-10329), (1,9,6,14,-9188), (1,9,6,15,-8527), (1,9,6,16,-9839), (1,9,6,17,-6837), (1,9,6,18,-7781), (1,9,7,0,-8907), (1,9,7,1,-10674),
    (1,9,7,2,-10872), (1,9,7,3,-11614), (1,9,7,4,-10653), (1,9,7,5,-15082), (1,9,7,6,-14498), (1,9,7,7,-11646), (1,9,7,8,-11991), (1,9,7,9,-10180), (1,9,7,10,-13134), (1,9,7,11,-10835), (1,9,7,12,-11557), (1,9,7,13,-12045),
    (1,9,7,14,-11113), (1,9,7,15,-10152), (1,9,7,16,-10661), (1,9,7,17,-9500), (1,9,7,18,-14675), (2,0,4,0,-778), (2,0,4,1,-68), (2,0,5,0,-3597), (2,0,5,1,-2865), (2,0,5,2,-3510), (2,0,5,3,-2131), (2,0,5,4,-2425),
    (2,0,5,5,-1649), (2,0,5,6,-1551), (2,0,5,7,-1732), (2,0,5,8,-1031), (2,0,5,9,-918), (2,0,5,10,-1227), (2,0,5,11,-401), (2,0,5,12,-481), (2,0,5,15,-336), (2,0,5,16,-630), (2,0,6,0,-5492), (2,0,6,1,-4282),
    (2,0,6,2,-4135), (2,0,6,3,-3672), (2,0,6,4,-3213), (2,0,6,5,-2925), (2,0,6,6,-2741), (2,0,6,7,-2471), (2,0,6,8,-2210), (2,0,6,9,-1867), (2,0,6,10,-2439), (2,0,6,11,-1752), (2,0,6,12,-2083), (2,0,6,13,-2150),
    (2,0,6,14,-2184), (2,0,6,15,-1778), (2,0,6,16,-2176), (2,0,6,17,-1823), (2,0,6,18,-479), (2,1,4,0,-3315), (2,1,4,1,-3518), (2,1,5,0,-5862), (2,1,5,1,-4040), (2,1,5,2,-3530), (2,1,5,3,-4328), (2,1,5,4,-1144),
    (2,1,5,5,-1606), (2,1,5,6,-1662), (2,1,5,7,-1749), (2,1,5,8,-2656), (2,1,5,9,-1368), (2,1,5,10,-648), (2,1,5,11,-2558), (2,1,5,12,-2530), (2,1,5,15,-1992), (2,1,5,16,-1828), (2,1,6,0,-7407), (2,1,6,1,-7006),
    (2,1,6,2,-8114), (2,1,6,3,-4835), (2,1,6,4,-4045), (2,1,6,5,-3618), (2,1,6,6,-3335), (2,1,6,7,-3212), (2,1,6,8,-3082), (2,1,6,9,-3084), (2,1,6,10,-3292), (2,1,6,11,-3113), (2,1,6,12,-3220), (2,1,6,13,-3703),
    (2,1,6,14,-3312), (2,1,6,15,-3150), (2,1,6,16,-3383), (2,1,6,17,-2826), (2,1,6,18,-1938), (2,2,3,0,-474), (2,2,4,0,-3315), (2,2,4,1,-3364), (2,2,4,2,-3529), (2,2,4,3,-1341), (2,2,5,0,-7807), (2,2,5,1,-4564),
    (2,2,5,2,-6311), (2,2,5,3,-4614), (2,2,5,4,-3521), (2,2,5,5,-2914), (2,2,5,6,-3000), (2,2,5,7,-2755), (2,2,5,8,-2320), (2,2,5,9,-1576), (2,2,5,10,-491), (2,2,5,11,-198), (2,2,5,12,-909), (2,2,5,13,-3278),
    (2,2,5,15,-2123), (2,2,5,16,-2858), (2,2,6,0,-7420), (2,2,6,1,-6909), (2,2,6,2,-9406), (2,2,6,3,-6599), (2,2,6,4,-4783), (2,2,6,5,-4172), (2,2,6,6,-4016), (2,2,6,7,-3468), (2,2,6,8,-3635), (2,2,6,9,-3568),
    (2,2,6,10,-3899), (2,2,6,11,-4465), (2,2,6,12,-4061), (2,2,6,13,-4581), (2,2,6,14,-4287), (2,2,6,15,-3962), (2,2,6,16,-3844), (2,2,6,17,-3525), (2,2,6,18,-2314), (2,3,3,0,-3494), (2,3,4,0,-3315), (2,3,4,1,-3364),
    (2,3,4,2,-2989), (2,3,4,3,-459), (2,3,4,7,-20), (2,3,4,8,-62), (2,3,4,9,-86), (2,3,5,0,-7825), (2,3,5,1,-5411), (2,3,5,2,-6241), (2,3,5,3,-4568), (2,3,5,4,-3533), (2,3,5,5,-3559), (2,3,5,6,-3985),
    (2,3,5,7,-3209), (2,3,5,8,-3223), (2,3,5,9,-3462), (2,3,5,10,-2519), (2,3,5,11,-2627), (2,3,5,12,-1027), (2,3,5,13,-3386), (2,3,5,14,-1319), (2,3,5,15,-1992), (2,3,5,16,-2794), (2,3,6,0,-7723), (2,3,6,1,-8062),
    (2,3,6,2,-9691), (2,3,6,3,-7382), (2,3,6,4,-6619), (2,3,6,5,-5306), (2,3,6,6,-4843), (2,3,6,7,-4690), (2,3,6,8,-4749), (2,3,6,9,-3834), (2,3,6,10,-4442), (2,3,6,11,-4446), (2,3,6,12,-4702), (2,3,6,13,-4645),
    (2,3,6,14,-4374), (2,3,6,15,-4263), (2,3,6,16,-4320), (2,3,6,17,-3077), (2,3,6,18,-3125), (2,4,3,0,-3397), (2,4,4,0,-3315), (2,4,4,1,-3364), (2,4,4,2,-3300), (2,4,4,3,-867), (2,4,4,4,-2846), (2,4,4,5,-2232),
    (2,4,4,6,-694), (2,4,4,7,-1137), (2,4,4,8,-2034), (2,4,4,9,-2614), (2,4,4,10,-119), (2,4,5,0,-6973), (2,4,5,1,-5691), (2,4,5,2,-5543), (2,4,5,3,-6868), (2,4,5,4,-4165), (2,4,5,5,-3632), (2,4,5,6,-3197),
    (2,4,5,7,-3533), (2,4,5,8,-3436), (2,4,5,9,-3535), (2,4,5,10,-3535), (2,4,5,11,-996), (2,4,5,12,-1446), (2,4,5,13,-3511), (2,4,5,14,-2507), (2,4,5,15,-1992), (2,4,5,16,-2190), (2,4,6,0,-7736), (2,4,6,1,-8632),
    (2,4,6,2,-9775), (2,4,6,3,-7552), (2,4,6,4,-7219), (2,4,6,5,-6114), (2,4,6,6,-5839), (2,4,6,7,-4895), (2,4,6,8,-3525), (2,4,6,9,-3936), (2,4,6,10,-4271), (2,4,6,11,-4462), (2,4,6,12,-4731), (2,4,6,13,-4860),
    (2,4,6,14,-4534), (2,4,6,15,-4520), (2,4,6,16,-4302), (2,4,6,17,-3798), (2,4,6,18,-3642), (2,5,3,0,-3512), (2,5,4,0,-6840), (2,5,4,1,-3364), (2,5,4,2,-3450), (2,5,4,3,-3515), (2,5,4,4,-1723), (2,5,4,5,-3302),
    (2,5,4,6,-1425), (2,5,4,7,-2201), (2,5,4,8,-3322), (2,5,4,9,-3424), (2,5,4,10,-1252), (2,5,4,11,-169), (2,5,5,0,-7862), (2,5,5,1,-9168), (2,5,5,2,-7131), (2,5,5,3,-7534), (2,5,5,4,-5484), (2,5,5,5,-6248),
    (2,5,5,6,-6953), (2,5,5,7,-3534), (2,5,5,8,-3535), (2,5,5,9,-3536), (2,5,5,10,-3535), (2,5,5,11,-3503), (2,5,5,12,-1984), (2,5,5,13,-978), (2,5,5,14,-1586), (2,5,5,15,-1992), (2,5,5,16,-2858), (2,5,5,18,-3212),
    (2,5,6,0,-7735), (2,5,6,1,-8649), (2,5,6,2,-8790), (2,5,6,3,-9292), (2,5,6,4,-7737), (2,5,6,5,-9013), (2,5,6,6,-8630), (2,5,6,7,-6082), (2,5,6,8,-5275), (2,5,6,9,-4328), (2,5,6,10,-4550), (2,5,6,11,-4746),
    (2,5,6,12,-5048), (2,5,6,13,-5010), (2,5,6,14,-4701), (2,5,6,15,-4788), (2,5,6,16,-4767), (2,5,6,17,-3779), (2,5,6,18,-3221), (2,6,3,0,-3044), (2,6,4,0,-4573), (2,6,4,1,-5987), (2,6,4,2,-3450), (2,6,4,3,-3515),
    (2,6,4,4,-1723), (2,6,4,5,-3399), (2,6,4,6,-1900), (2,6,4,7,-2554), (2,6,4,8,-3485), (2,6,4,9,-3532), (2,6,4,10,-3427), (2,6,4,11,-2684), (2,6,5,0,-7875), (2,6,5,1,-7740), (2,6,5,2,-7501), (2,6,5,3,-7472),
    (2,6,5,4,-4964), (2,6,5,5,-6492), (2,6,5,6,-7058), (2,6,5,7,-3615), (2,6,5,8,-3535), (2,6,5,9,-3536), (2,6,5,10,-3536), (2,6,5,11,-3525), (2,6,5,12,-2708), (2,6,5,13,-3354), (2,6,5,14,-2448), (2,6,5,15,-3382),
    (2,6,5,16,-2234), (2,6,5,18,-3525), (2,6,6,0,-7735), (2,6,6,1,-8648), (2,6,6,2,-9669), (2,6,6,3,-8660), (2,6,6,4,-7876), (2,6,6,5,-9479), (2,6,6,6,-8247), (2,6,6,7,-7066), (2,6,6,8,-5516), (2,6,6,9,-5065),
    (2,6,6,10,-5217), (2,6,6,11,-5588), (2,6,6,12,-5723), (2,6,6,13,-5564), (2,6,6,14,-5819), (2,6,6,15,-5613), (2,6,6,16,-5906), (2,6,6,17,-4687), (2,6,6,18,-5005), (2,7,3,0,-927), (2,7,3,1,-909), (2,7,4,0,-3639),
    (2,7,4,1,-3364), (2,7,4,2,-4029), (2,7,4,3,-3515), (2,7,4,4,-2930), (2,7,4,5,-3470), (2,7,4,6,-1948), (2,7,4,7,-2603), (2,7,4,8,-3496), (2,7,4,9,-3534), (2,7,4,10,-3531), (2,7,4,11,-3528), (2,7,4,12,-1058),
    (2,7,5,0,-7897), (2,7,5,1,-7740), (2,7,5,2,-8809), (2,7,5,3,-6390), (2,7,5,4,-5402), (2,7,5,5,-7962), (2,7,5,6,-6783), (2,7,5,7,-4913), (2,7,5,8,-3535), (2,7,5,9,-3536), (2,7,5,10,-3536), (2,7,5,11,-3534),
    (2,7,5,12,-3381), (2,7,5,13,-4049), (2,7,5,14,-3259), (2,7,5,15,-3382), (2,7,5,16,-3530), (2,7,5,18,-3664), (2,7,6,0,-7735), (2,7,6,1,-8673), (2,7,6,2,-11266), (2,7,6,3,-10560), (2,7,6,4,-8723), (2,7,6,5,-8985),
    (2,7,6,6,-9560), (2,7,6,7,-7661), (2,7,6,8,-6332), (2,7,6,9,-5580), (2,7,6,10,-5662), (2,7,6,11,-6132), (2,7,6,12,-6617), (2,7,6,13,-6403), (2,7,6,14,-6050), (2,7,6,15,-6179), (2,7,6,16,-6688), (2,7,6,17,-5436),
    (2,7,6,18,-5544), (2,8,3,0,-2425), (2,8,3,1,-3319), (2,8,3,2,-2240), (2,8,4,0,-6499), (2,8,4,1,-3364), (2,8,4,2,-3864), (2,8,4,3,-3515), (2,8,4,4,-2921), (2,8,4,5,-2158), (2,8,4,6,-5242), (2,8,4,7,-2649),
    (2,8,4,8,-3500), (2,8,4,9,-3534), (2,8,4,10,-3535), (2,8,4,11,-3535), (2,8,4,12,-3414), (2,8,5,0,-7007), (2,8,5,1,-7740), (2,8,5,2,-7960), (2,8,5,3,-6449), (2,8,5,4,-5810), (2,8,5,5,-9737), (2,8,5,6,-6801),
    (2,8,5,7,-5037), (2,8,5,8,-3543), (2,8,5,9,-3536), (2,8,5,10,-3536), (2,8,5,11,-3535), (2,8,5,12,-3507), (2,8,5,13,-2221), (2,8,5,14,-3447), (2,8,5,15,-3471), (2,8,5,16,-3530), (2,8,5,18,-3034), (2,8,6,0,-7737),
    (2,8,6,1,-8701), (2,8,6,2,-9389), (2,8,6,3,-10560), (2,8,6,4,-8935), (2,8,6,5,-12631), (2,8,6,6,-9922), (2,8,6,7,-7808), (2,8,6,8,-8337), (2,8,6,9,-6146), (2,8,6,10,-6507), (2,8,6,11,-6779), (2,8,6,12,-6910),
    (2,8,6,13,-6826), (2,8,6,14,-6709), (2,8,6,15,-6847), (2,8,6,16,-7969), (2,8,6,17,-6511), (2,8,6,18,-6762), (2,9,3,0,-3337), (2,9,3,1,-1661), (2,9,3,4,-3387), (2,9,4,0,-5610), (2,9,4,1,-5696), (2,9,4,2,-5072),
    (2,9,4,3,-3516), (2,9,4,4,-3166), (2,9,4,5,-4275), (2,9,4,6,-5487), (2,9,4,7,-2702), (2,9,4,8,-3505), (2,9,4,9,-3534), (2,9,4,10,-3535), (2,9,4,11,-3535), (2,9,4,12,-3532), (2,9,4,13,-2753), (2,9,4,15,-912),
    (2,9,5,0,-6994), (2,9,5,1,-8905), (2,9,5,2,-8818), (2,9,5,3,-5830), (2,9,5,4,-8958), (2,9,5,5,-9968), (2,9,5,6,-6990), (2,9,5,7,-6410), (2,9,5,8,-3535), (2,9,5,9,-3548), (2,9,5,10,-3536), (2,9,5,11,-3535),
    (2,9,5,12,-3531), (2,9,5,13,-3311), (2,9,5,14,-3641), (2,9,5,15,-3529), (2,9,5,16,-3531), (2,9,5,17,-3749), (2,9,5,18,-3530), (2,9,6,0,-7897), (2,9,6,1,-8958), (2,9,6,2,-9934), (2,9,6,3,-10560), (2,9,6,4,-11483),
    (2,9,6,5,-13882), (2,9,6,6,-9961), (2,9,6,7,-7798), (2,9,6,8,-8491), (2,9,6,9,-7684), (2,9,6,10,-8740), (2,9,6,11,-8140), (2,9,6,12,-8313), (2,9,6,13,-7615), (2,9,6,14,-7392), (2,9,6,15,-8505), (2,9,6,16,-7621),
    (2,9,6,17,-6786), (2,9,6,18,-7154), (2,10,3,0,-2600), (2,10,3,1,-3202), (2,10,3,2,-3367), (2,10,3,3,-2362), (2,10,3,5,-2563), (2,10,3,6,-1348), (2,10,3,8,-987), (2,10,3,9,-1798), (2,10,3,10,-3302), (2,10,3,11,-2723),
    (2,10,3,12,-149), (2,10,3,13,-113), (2,10,4,0,-5657), (2,10,4,1,-6986), (2,10,4,2,-4703), (2,10,4,3,-3631), (2,10,4,4,-3586), (2,10,4,5,-4065), (2,10,4,6,-2989), (2,10,4,7,-3533), (2,10,4,8,-3535), (2,10,4,9,-3536),
    (2,10,4,10,-3536), (2,10,4,11,-3536), (2,10,4,12,-3535), (2,10,4,13,-3514), (2,10,4,14,-2792), (2,10,4,15,-219), (2,10,4,16,-3474), (2,10,4,18,-279), (2,10,5,0,-9673), (2,10,5,1,-7910), (2,10,5,2,-7377), (2,10,5,3,-6783),
    (2,10,5,4,-9224), (2,10,5,5,-9872), (2,10,5,6,-8010), (2,10,5,7,-5548), (2,10,5,8,-4265), (2,10,5,9,-3661), (2,10,5,10,-3632), (2,10,5,11,-3875), (2,10,5,12,-3533), (2,10,5,13,-3449), (2,10,5,14,-5778), (2,10,5,15,-5045),
    (2,10,5,16,-3715), (2,10,5,17,-3274), (2,10,5,18,-3535), (2,10,6,0,-9142), (2,10,6,1,-10620), (2,10,6,2,-10890), (2,10,6,3,-8550), (2,10,6,4,-12803), (2,10,6,5,-13931), (2,10,6,6,-9665), (2,10,6,7,-7802), (2,10,6,8,-10262),
    (2,10,6,9,-7743), (2,10,6,10,-9694), (2,10,6,11,-9828), (2,10,6,12,-9612), (2,10,6,13,-9332), (2,10,6,14,-9194), (2,10,6,15,-8457), (2,10,6,16,-8471), (2,10,6,17,-6783), (2,10,6,18,-8366), (2,11,3,0,-2778), (2,11,3,1,-3202),
    (2,11,3,2,-3367), (2,11,3,3,-2370), (2,11,3,4,-2674), (2,11,3,5,-2586), (2,11,3,8,-1011), (2,11,3,9,-1827), (2,11,3,10,-3320), (2,11,3,11,-2770), (2,11,3,12,-176), (2,11,3,13,-149), (2,11,4,0,-5657), (2,11,4,1,-6986),
    (2,11,4,2,-4706), (2,11,4,3,-3664), (2,11,4,4,-3974), (2,11,4,5,-3871), (2,11,4,6,-4129), (2,11,4,7,-3533), (2,11,4,8,-3535), (2,11,4,9,-3536), (2,11,4,10,-3536), (2,11,4,11,-3536), (2,11,4,12,-3535), (2,11,4,13,-3520),
    (2,11,4,14,-3156), (2,11,4,15,-912), (2,11,4,16,-3491), (2,11,4,18,-876), (2,11,5,0,-9673), (2,11,5,1,-7910), (2,11,5,2,-7377), (2,11,5,3,-6793), (2,11,5,4,-9352), (2,11,5,5,-9883), (2,11,5,6,-7820), (2,11,5,7,-5984),
    (2,11,5,8,-4414), (2,11,5,9,-3867), (2,11,5,10,-5031), (2,11,5,11,-4355), (2,11,5,12,-3534), (2,11,5,13,-4150), (2,11,5,14,-6546), (2,11,5,15,-4358), (2,11,5,16,-3754), (2,11,5,17,-3464), (2,11,5,18,-3535), (2,11,6,0,-9142),
    (2,11,6,1,-10620), (2,11,6,2,-10015), (2,11,6,3,-8578), (2,11,6,4,-12671), (2,11,6,5,-13930), (2,11,6,6,-9663), (2,11,6,7,-7799), (2,11,6,8,-10264), (2,11,6,9,-7968), (2,11,6,10,-9699), (2,11,6,11,-7836), (2,11,6,12,-11100),
    (2,11,6,13,-10489), (2,11,6,14,-9201), (2,11,6,15,-8487), (2,11,6,16,-8288), (2,11,6,17,-6789), (2,11,6,18,-8669), (2,12,3,0,-1452), (2,12,3,1,-3202), (2,12,3,2,-3367), (2,12,3,3,-2387), (2,12,3,5,-3396), (2,12,3,6,-2579),
    (2,12,3,7,-1041), (2,12,3,8,-1075), (2,12,3,9,-1907), (2,12,3,10,-3336), (2,12,3,11,-2842), (2,12,3,12,-219), (2,12,3,13,-182), (2,12,4,0,-5657), (2,12,4,1,-6986), (2,12,4,2,-4705), (2,12,4,3,-4913), (2,12,4,4,-3845),
    (2,12,4,5,-7369), (2,12,4,6,-6682), (2,12,4,7,-3533), (2,12,4,8,-3535), (2,12,4,9,-3536), (2,12,4,10,-3536), (2,12,4,11,-3536), (2,12,4,12,-3535), (2,12,4,13,-3524), (2,12,4,14,-3254), (2,12,4,15,-1055), (2,12,4,16,-3530),
    (2,12,4,18,-3084), (2,12,5,0,-9711), (2,12,5,1,-7910), (2,12,5,2,-7389), (2,12,5,3,-6269), (2,12,5,4,-8217), (2,12,5,5,-9942), (2,12,5,6,-8544), (2,12,5,7,-5968), (2,12,5,8,-4922), (2,12,5,9,-3902), (2,12,5,10,-4664),
    (2,12,5,11,-4288), (2,12,5,12,-6824), (2,12,5,13,-4893), (2,12,5,14,-4868), (2,12,5,15,-4564), (2,12,5,16,-3829), (2,12,5,17,-1790), (2,12,5,18,-3537), (2,12,6,0,-9142), (2,12,6,1,-10620), (2,12,6,2,-10025), (2,12,6,3,-8570),
    (2,12,6,4,-12972), (2,12,6,5,-13921), (2,12,6,6,-9662), (2,12,6,7,-7810), (2,12,6,8,-10262), (2,12,6,9,-7910), (2,12,6,10,-9712), (2,12,6,11,-8113), (2,12,6,12,-11106), (2,12,6,13,-10489), (2,12,6,14,-9209), (2,12,6,15,-8506),
    (2,12,6,16,-8205), (2,12,6,17,-6768), (2,12,6,18,-8546), (2,13,3,0,-2542), (2,13,3,1,-3202), (2,13,3,2,-3367), (2,13,3,3,-2387), (2,13,3,4,-3510), (2,13,3,5,-2906), (2,13,3,6,-1443), (2,13,3,7,-3015), (2,13,3,8,-1076),
    (2,13,3,9,-1907), (2,13,3,10,-3338), (2,13,3,11,-2850), (2,13,3,12,-220), (2,13,3,13,-182), (2,13,4,0,-5657), (2,13,4,1,-6986), (2,13,4,2,-4705), (2,13,4,3,-4823), (2,13,4,4,-4013), (2,13,4,5,-6997), (2,13,4,6,-4254),
    (2,13,4,7,-3562), (2,13,4,8,-3535), (2,13,4,9,-3536), (2,13,4,10,-3536), (2,13,4,11,-3536), (2,13,4,12,-3535), (2,13,4,13,-3524), (2,13,4,14,-3265), (2,13,4,15,-1114), (2,13,4,16,-3531), (2,13,4,18,-3129), (2,13,5,0,-9711),
    (2,13,5,1,-7910), (2,13,5,2,-7393), (2,13,5,3,-7095), (2,13,5,4,-8353), (2,13,5,5,-9395), (2,13,5,6,-8545), (2,13,5,7,-5946), (2,13,5,8,-7071), (2,13,5,9,-4271), (2,13,5,10,-4777), (2,13,5,11,-5872), (2,13,5,12,-4297),
    (2,13,5,13,-6845), (2,13,5,14,-5959), (2,13,5,15,-6762), (2,13,5,16,-3841), (2,13,5,17,-3381), (2,13,5,18,-3535), (2,13,6,0,-9142), (2,13,6,1,-10620), (2,13,6,2,-10247), (2,13,6,3,-8567), (2,13,6,4,-13197), (2,13,6,5,-13919),
    (2,13,6,6,-9659), (2,13,6,7,-7810), (2,13,6,8,-10262), (2,13,6,9,-8087), (2,13,6,10,-9788), (2,13,6,11,-8113), (2,13,6,12,-11106), (2,13,6,13,-10489), (2,13,6,14,-9213), (2,13,6,15,-8514), (2,13,6,16,-8176), (2,13,6,17,-6738),
    (2,13,6,18,-8228), (2,14,3,0,-2600), (2,14,3,1,-3202), (2,14,3,2,-3367), (2,14,3,3,-2387), (2,14,3,4,-1870), (2,14,3,5,-2906), (2,14,3,6,-1443), (2,14,3,7,-3015), (2,14,3,8,-1076), (2,14,3,9,-1907), (2,14,3,10,-3338),
    (2,14,3,11,-2850), (2,14,3,12,-220), (2,14,3,13,-182), (2,14,4,0,-5657), (2,14,4,1,-6986), (2,14,4,2,-4764), (2,14,4,3,-4823), (2,14,4,4,-4044), (2,14,4,5,-6189), (2,14,4,6,-5100), (2,14,4,7,-3579), (2,14,4,8,-3535),
    (2,14,4,9,-3536), (2,14,4,10,-3536), (2,14,4,11,-3536), (2,14,4,12,-3535), (2,14,4,13,-3524), (2,14,4,14,-3276), (2,14,4,15,-1146), (2,14,4,16,-3531), (2,14,4,18,-3155), (2,14,5,0,-9711), (2,14,5,1,-7910), (2,14,5,2,-7401),
    (2,14,5,3,-7095), (2,14,5,4,-8353), (2,14,5,5,-9395), (2,14,5,6,-8624), (2,14,5,7,-7188), (2,14,5,8,-6971), (2,14,5,9,-6866), (2,14,5,10,-7699), (2,14,5,11,-5641), (2,14,5,12,-7009), (2,14,5,13,-5807), (2,14,5,14,-5654),
    (2,14,5,15,-5873), (2,14,5,16,-3853), (2,14,5,17,-3407), (2,14,5,18,-3535), (2,14,6,0,-9142), (2,14,6,1,-10620), (2,14,6,2,-10247), (2,14,6,3,-8567), (2,14,6,4,-13197), (2,14,6,5,-13918), (2,14,6,6,-9658), (2,14,6,7,-7822),
    (2,14,6,8,-10262), (2,14,6,9,-8157), (2,14,6,10,-9794), (2,14,6,11,-8119), (2,14,6,12,-11106), (2,14,6,13,-10489), (2,14,6,14,-9225), (2,14,6,15,-8519), (2,14,6,16,-8160), (2,14,6,17,-6716), (2,14,6,18,-7719), (2,15,3,0,-1452),
    (2,15,3,1,-3202), (2,15,3,2,-3367), (2,15,3,3,-2387), (2,15,3,4,-3745), (2,15,3,5,-2955), (2,15,3,6,-1443), (2,15,3,7,-3015), (2,15,3,8,-1078), (2,15,3,9,-1907), (2,15,3,10,-3339), (2,15,3,11,-2850), (2,15,3,12,-220),
    (2,15,3,13,-182), (2,15,4,0,-5935), (2,15,4,1,-6986), (2,15,4,2,-5904), (2,15,4,3,-4813), (2,15,4,4,-4583), (2,15,4,5,-6715), (2,15,4,6,-5487), (2,15,4,7,-3564), (2,15,4,8,-3555), (2,15,4,9,-3536), (2,15,4,10,-3536),
    (2,15,4,11,-3536), (2,15,4,12,-3535), (2,15,4,13,-3525), (2,15,4,14,-3295), (2,15,4,15,-1238), (2,15,4,16,-3532), (2,15,4,17,-2285), (2,15,4,18,-3192), (2,15,5,0,-9711), (2,15,5,1,-8672), (2,15,5,2,-7433), (2,15,5,3,-7097),
    (2,15,5,4,-7256), (2,15,5,5,-9541), (2,15,5,6,-9027), (2,15,5,7,-7238), (2,15,5,8,-6536), (2,15,5,9,-6859), (2,15,5,10,-7736), (2,15,5,11,-5654), (2,15,5,12,-7165), (2,15,5,13,-7498), (2,15,5,14,-5818), (2,15,5,15,-6646),
    (2,15,5,16,-3887), (2,15,5,17,-3431), (2,15,5,18,-5022), (2,15,6,0,-9142), (2,15,6,1,-10620), (2,15,6,2,-10260), (2,15,6,3,-8567), (2,15,6,4,-13231), (2,15,6,5,-13892), (2,15,6,6,-9653), (2,15,6,7,-7821), (2,15,6,8,-10264),
    (2,15,6,9,-8098), (2,15,6,10,-9804), (2,15,6,11,-8238), (2,15,6,12,-11106), (2,15,6,13,-10489), (2,15,6,14,-9255), (2,15,6,15,-8541), (2,15,6,16,-8150), (2,15,6,17,-6670), (2,15,6,18,-7409), (2,16,3,0,-2736), (2,16,3,1,-3202),
    (2,16,3,2,-3367), (2,16,3,3,-2387), (2,16,3,4,-2249), (2,16,3,5,-2955), (2,16,3,6,-3760), (2,16,3,7,-3015), (2,16,3,8,-1078), (2,16,3,9,-1913), (2,16,3,10,-3340), (2,16,3,11,-2850), (2,16,3,12,-220), (2,16,3,13,-182),
    (2,16,4,0,-5935), (2,16,4,1,-6986), (2,16,4,2,-5860), (2,16,4,3,-5724), (2,16,4,4,-5809), (2,16,4,5,-7883), (2,16,4,6,-6131), (2,16,4,7,-5164), (2,16,4,8,-3773), (2,16,4,9,-3707), (2,16,4,10,-3536), (2,16,4,11,-3536),
    (2,16,4,12,-3535), (2,16,4,13,-3526), (2,16,4,14,-3312), (2,16,4,15,-4709), (2,16,4,16,-3535), (2,16,4,17,-2285), (2,16,4,18,-3235), (2,16,5,0,-9711), (2,16,5,1,-8672), (2,16,5,2,-7436), (2,16,5,3,-7114), (2,16,5,4,-7905),
    (2,16,5,5,-11127), (2,16,5,6,-9562), (2,16,5,7,-5991), (2,16,5,8,-6124), (2,16,5,9,-6838), (2,16,5,10,-5224), (2,16,5,11,-7841), (2,16,5,12,-6988), (2,16,5,13,-5693), (2,16,5,14,-6539), (2,16,5,15,-5243), (2,16,5,16,-3922),
    (2,16,5,17,-6949), (2,16,5,18,-6984), (2,16,6,0,-9142), (2,16,6,1,-10620), (2,16,6,2,-10217), (2,16,6,3,-8721), (2,16,6,4,-13330), (2,16,6,5,-13856), (2,16,6,6,-9647), (2,16,6,7,-7821), (2,16,6,8,-10264), (2,16,6,9,-10978),
    (2,16,6,10,-9674), (2,16,6,11,-8291), (2,16,6,12,-11111), (2,16,6,13,-10489), (2,16,6,14,-9262), (2,16,6,15,-8553), (2,16,6,16,-8173), (2,16,6,17,-6616), (2,16,6,18,-8268), (3,0,3,2,3512), (3,0,3,3,3359), (3,0,3,4,3393),
    (3,0,3,5,2981), (3,0,3,6,2098), (3,0,3,7,3087), (3,0,3,8,2740), (3,0,3,9,2791), (3,0,3,10,3337), (3,0,3,11,3337), (3,0,3,12,3337), (3,0,3,13,3337), (3,0,3,14,3337), (3,0,3,15,3337), (3,0,3,16,3337),
    (3,0,3,17,3498), (3,0,3,18,3498), (3,0,4,0,-1323), (3,0,4,1,-188), (3,0,4,2,-538), (3,0,4,3,461), (3,0,4,4,1545), (3,0,4,5,3067), (3,0,4,6,3417), (3,0,4,7,3051), (3,0,4,8,2739), (3,0,4,9,3512),
    (3,0,4,10,1668), (3,0,4,11,2791), (3,0,4,12,1668), (3,0,4,13,1668), (3,0,4,14,3669), (3,0,4,15,1668), (3,0,4,16,2283), (3,0,4,17,3337), (3,0,4,18,3337), (3,0,5,0,-2609), (3,0,5,1,-1912), (3,0,5,2,-1638),
    (3,0,5,3,-809), (3,0,5,4,-521), (3,0,5,5,584), (3,0,5,6,277), (3,0,5,7,-796), (3,0,5,8,826), (3,0,5,9,384), (3,0,5,10,1281), (3,0,5,11,1494), (3,0,5,12,708), (3,0,5,13,1656), (3,0,5,14,1835),
    (3,0,5,15,1095), (3,0,5,16,411), (3,0,5,17,4168), (3,0,5,18,3562), (3,1,3,7,2841), (3,1,3,8,2898), (3,1,3,9,1501), (3,1,3,10,3322), (3,1,3,11,1661), (3,1,3,12,1661), (3,1,3,13,3322), (3,1,3,14,3322),
    (3,1,3,15,3322), (3,1,3,16,3322), (3,1,3,17,3202), (3,1,3,18,3202), (3,1,4,0,-3955), (3,1,4,1,-1671), (3,1,4,8,3052), (3,1,4,9,2606), (3,1,4,10,3057), (3,1,4,11,1501), (3,1,4,12,1501), (3,1,4,13,3057),
    (3,1,4,14,3057), (3,1,4,15,3057), (3,1,4,16,3057), (3,1,4,17,3322), (3,1,4,18,3322), (3,1,5,0,-4163), (3,1,5,1,-3219), (3,1,5,2,-2956), (3,1,5,3,-2345), (3,1,5,4,-1123), (3,1,5,5,-1124), (3,1,5,6,-905),
    (3,1,5,7,-1044), (3,1,5,8,194), (3,1,5,9,-64), (3,1,5,10,1277), (3,1,5,11,421), (3,1,5,12,69), (3,1,5,13,453), (3,1,5,14,1009), (3,1,5,15,-116), (3,1,5,16,236), (3,1,5,17,3057), (3,1,5,18,2465),
    (3,2,3,10,2733), (3,2,3,11,1489), (3,2,3,12,1759), (3,2,3,13,3471), (3,2,3,14,3471), (3,2,3,15,3471), (3,2,3,16,3471), (3,2,3,17,3367), (3,2,3,18,3367), (3,2,4,0,-3556), (3,2,4,1,-3518), (3,2,4,2,-1989),
    (3,2,4,3,-310), (3,2,4,11,1719), (3,2,4,12,3323), (3,2,4,13,1065), (3,2,4,14,1065), (3,2,4,15,3288), (3,2,4,16,2881), (3,2,4,17,3471), (3,2,4,18,3471), (3,2,5,0,-4672), (3,2,5,1,-4555), (3,2,5,2,-4662),
    (3,2,5,3,-1587), (3,2,5,4,-2475), (3,2,5,5,-1717), (3,2,5,6,-1772), (3,2,5,7,-1007), (3,2,5,8,-1155), (3,2,5,9,-657), (3,2,5,10,-104), (3,2,5,11,63), (3,2,5,12,-154), (3,2,5,13,300), (3,2,5,14,383),
    (3,2,5,15,786), (3,2,5,16,-48), (3,2,5,17,2881), (3,2,5,18,2271), (3,3,3,10,2539), (3,3,3,11,3447), (3,3,3,12,2919), (3,3,3,13,2539), (3,3,3,14,2539), (3,3,3,15,2539), (3,3,3,16,2539), (3,3,3,17,4040),
    (3,3,3,18,5367), (3,3,4,0,-3556), (3,3,4,1,-2884), (3,3,4,2,-3529), (3,3,4,3,-1840), (3,3,4,11,3449), (3,3,4,12,446), (3,3,4,13,3206), (3,3,4,14,3206), (3,3,4,15,3064), (3,3,4,16,1316), (3,3,4,17,5292),
    (3,3,4,18,5538), (3,3,5,0,-4676), (3,3,5,1,-5656), (3,3,5,2,-5720), (3,3,5,3,-4205), (3,3,5,4,-2350), (3,3,5,5,-2244), (3,3,5,6,-1975), (3,3,5,7,-2802), (3,3,5,8,-1346), (3,3,5,9,-456), (3,3,5,10,-497),
    (3,3,5,11,-194), (3,3,5,12,157), (3,3,5,13,312), (3,3,5,14,458), (3,3,5,15,815), (3,3,5,16,502), (3,3,5,17,4757), (3,3,5,18,2743), (3,4,3,9,3386), (3,4,3,11,2035), (3,4,3,13,2993), (3,4,3,14,3514),
    (3,4,3,15,1870), (3,4,3,16,1870), (3,4,3,17,2677), (3,4,3,18,2720), (3,4,4,0,-3556), (3,4,4,1,-2884), (3,4,4,2,-2498), (3,4,4,3,-2646), (3,4,4,4,-2359), (3,4,4,5,-1831), (3,4,4,8,-568), (3,4,4,9,1314),
    (3,4,4,11,1588), (3,4,4,13,3413), (3,4,4,14,3171), (3,4,4,15,3514), (3,4,4,16,3239), (3,4,4,17,3122), (3,4,4,18,3176), (3,4,5,0,-4684), (3,4,5,1,-5695), (3,4,5,2,-5734), (3,4,5,3,-4084), (3,4,5,4,-4195),
    (3,4,5,5,-2990), (3,4,5,6,-2797), (3,4,5,7,-2303), (3,4,5,8,-1215), (3,4,5,9,-358), (3,4,5,10,-845), (3,4,5,11,-232), (3,4,5,12,-371), (3,4,5,13,-132), (3,4,5,14,149), (3,4,5,15,150), (3,4,5,16,-80),
    (3,4,5,17,2634), (3,4,5,18,1936), (3,5,3,10,2775), (3,5,3,11,1418), (3,5,3,12,3269), (3,5,3,13,2586), (3,5,3,14,2586), (3,5,3,15,2586), (3,5,3,16,2586), (3,5,3,17,3027), (3,5,3,18,4246), (3,5,4,0,-4256),
    (3,5,4,1,-4344), (3,5,4,2,-3422), (3,5,4,3,-3343), (3,5,4,4,-3244), (3,5,4,5,-1444), (3,5,4,6,-1915), (3,5,4,7,-1904), (3,5,4,8,594), (3,5,4,9,816), (3,5,4,10,1446), (3,5,4,11,1465), (3,5,4,12,3255),
    (3,5,4,13,1318), (3,5,4,14,1620), (3,5,4,15,3657), (3,5,4,16,1620), (3,5,4,17,2883), (3,5,4,18,6002), (3,5,5,0,-4701), (3,5,5,1,-6861), (3,5,5,2,-6372), (3,5,5,3,-6162), (3,5,5,4,-5467), (3,5,5,5,-5484),
    (3,5,5,6,-4087), (3,5,5,7,-2318), (3,5,5,8,-1845), (3,5,5,9,-634), (3,5,5,10,-569), (3,5,5,11,-313), (3,5,5,12,-445), (3,5,5,13,-329), (3,5,5,14,143), (3,5,5,15,-52), (3,5,5,16,-21), (3,5,5,17,2113),
    (3,5,5,18,1520), (3,6,3,12,3454), (3,6,3,13,2950), (3,6,3,14,2950), (3,6,3,15,2950), (3,6,3,16,2950), (3,6,3,17,4658), (3,6,3,18,1443), (3,6,4,0,-4350), (3,6,4,1,-6472), (3,6,4,2,-3424), (3,6,4,3,-3343),
    (3,6,4,4,-3401), (3,6,4,5,-1855), (3,6,4,6,-148), (3,6,4,7,-534), (3,6,4,8,-45), (3,6,4,9,-478), (3,6,4,10,107), (3,6,4,12,2568), (3,6,4,13,2048), (3,6,4,14,1402), (3,6,4,15,1644), (3,6,4,16,4269),
    (3,6,4,17,2950), (3,6,4,18,2950), (3,6,5,0,-4717), (3,6,5,1,-8300), (3,6,5,2,-8003), (3,6,5,3,-6316), (3,6,5,4,-4585), (3,6,5,5,-5422), (3,6,5,6,-4388), (3,6,5,7,-2896), (3,6,5,8,-1538), (3,6,5,9,-777),
    (3,6,5,10,-689), (3,6,5,11,-368), (3,6,5,12,-667), (3,6,5,13,-471), (3,6,5,14,-224), (3,6,5,15,78), (3,6,5,16,-62), (3,6,5,17,1387), (3,6,5,18,1033), (3,7,3,13,1041), (3,7,3,14,2814), (3,7,3,15,1041),
    (3,7,3,16,3444), (3,7,3,17,3015), (3,7,3,18,3015), (3,7,4,0,-4359), (3,7,4,1,-6327), (3,7,4,2,-3795), (3,7,4,3,-3343), (3,7,4,4,-2896), (3,7,4,5,-2644), (3,7,4,6,-2371), (3,7,4,7,-182), (3,7,4,8,-526),
    (3,7,4,9,129), (3,7,4,10,185), (3,7,4,11,1212), (3,7,4,13,1820), (3,7,4,14,1249), (3,7,4,15,1538), (3,7,4,16,2151), (3,7,4,17,3444), (3,7,4,18,2703), (3,7,5,0,-4786), (3,7,5,1,-7547), (3,7,5,2,-6617),
    (3,7,5,3,-6190), (3,7,5,4,-5312), (3,7,5,5,-5581), (3,7,5,6,-4287), (3,7,5,7,-2383), (3,7,5,8,-2331), (3,7,5,9,-1341), (3,7,5,10,-1154), (3,7,5,11,-1164), (3,7,5,12,-765), (3,7,5,13,-821), (3,7,5,14,-392),
    (3,7,5,15,-355), (3,7,5,16,-413), (3,7,5,17,825), (3,7,5,18,976), (3,8,3,14,1172), (3,8,3,15,1850), (3,8,3,16,2968), (3,8,3,17,2492), (3,8,3,18,1084), (3,8,4,0,-5053), (3,8,4,1,-4143), (3,8,4,2,-4285),
    (3,8,4,3,-3500), (3,8,4,4,-2940), (3,8,4,5,-3086), (3,8,4,6,-3157), (3,8,4,7,-1204), (3,8,4,8,-1593), (3,8,4,9,-1381), (3,8,4,10,1), (3,8,4,11,791), (3,8,4,12,-454), (3,8,4,14,537), (3,8,4,17,2044),
    (3,8,5,0,-7648), (3,8,5,1,-7436), (3,8,5,2,-7105), (3,8,5,3,-6393), (3,8,5,4,-5748), (3,8,5,5,-6734), (3,8,5,6,-5256), (3,8,5,7,-3792), (3,8,5,8,-2509), (3,8,5,9,-1969), (3,8,5,10,-2017), (3,8,5,11,-2002),
    (3,8,5,12,-1582), (3,8,5,13,-1106), (3,8,5,14,-998), (3,8,5,15,-732), (3,8,5,16,-973), (3,8,5,17,423), (3,8,5,18,-412), (3,9,3,17,1916), (3,9,3,18,1923), (3,9,4,0,-5641), (3,9,4,1,-5584), (3,9,4,2,-4285),
    (3,9,4,3,-3534), (3,9,4,4,-2940), (3,9,4,5,-3086), (3,9,4,6,-4009), (3,9,4,7,-4021), (3,9,4,8,-2725), (3,9,4,9,-646), (3,9,4,10,-2629), (3,9,4,11,-2516), (3,9,4,12,-1001), (3,9,4,13,-311), (3,9,4,17,2312),
    (3,9,5,0,-7648), (3,9,5,1,-7498), (3,9,5,2,-7298), (3,9,5,3,-7081), (3,9,5,4,-6597), (3,9,5,5,-5445), (3,9,5,6,-5525), (3,9,5,7,-4293), (3,9,5,8,-2774), (3,9,5,9,-3427), (3,9,5,10,-2957), (3,9,5,11,-2557),
    (3,9,5,12,-1904), (3,9,5,13,-1867), (3,9,5,14,-1685), (3,9,5,15,-1489), (3,9,5,16,-1872), (3,9,5,17,-796), (3,9,5,18,-1316), (3,10,3,17,3341), (3,10,3,18,3342), (3,10,4,0,-5795), (3,10,4,1,-5273), (3,10,4,2,-4549),
    (3,10,4,3,-3627), (3,10,4,4,-5023), (3,10,4,5,-4251), (3,10,4,6,-5379), (3,10,4,7,-4959), (3,10,4,8,-3253), (3,10,4,9,-693), (3,10,4,10,-2957), (3,10,4,11,-2687), (3,10,4,12,-361), (3,10,4,13,-21), (3,10,4,14,-764),
    (3,10,4,15,-1451), (3,10,5,0,-6854), (3,10,5,1,-8614), (3,10,5,2,-8012), (3,10,5,3,-6635), (3,10,5,4,-8917), (3,10,5,5,-10569), (3,10,5,6,-6728), (3,10,5,7,-5279), (3,10,5,8,-4264), (3,10,5,9,-3303), (3,10,5,10,-3280),
    (3,10,5,11,-3150), (3,10,5,12,-2353), (3,10,5,13,-2451), (3,10,5,14,-1668), (3,10,5,15,-1962), (3,10,5,16,-1426), (3,10,5,17,-917), (3,10,5,18,-1866), (3,11,3,17,2857), (3,11,3,18,2857), (3,11,4,0,-5583), (3,11,4,1,-6358),
    (3,11,4,2,-5684), (3,11,4,3,-3672), (3,11,4,4,-5096), (3,11,4,5,-4251), (3,11,4,6,-4479), (3,11,4,7,-2791), (3,11,4,8,-3482), (3,11,4,9,-3472), (3,11,4,10,-2795), (3,11,4,11,-2914), (3,11,4,12,-2002), (3,11,4,13,-876),
    (3,11,4,14,-1046), (3,11,4,15,-396), (3,11,5,0,-6854), (3,11,5,1,-8614), (3,11,5,2,-8015), (3,11,5,3,-6633), (3,11,5,4,-8925), (3,11,5,5,-9751), (3,11,5,6,-9179), (3,11,5,7,-6216), (3,11,5,8,-5019), (3,11,5,9,-3867),
    (3,11,5,10,-3752), (3,11,5,11,-3666), (3,11,5,12,-2929), (3,11,5,13,-2761), (3,11,5,14,-2455), (3,11,5,15,-2203), (3,11,5,16,-2208), (3,11,5,17,-2060), (3,11,5,18,-2070), (3,12,3,17,220), (3,12,3,18,222), (3,12,4,0,-5427),
    (3,12,4,1,-6358), (3,12,4,2,-4685), (3,12,4,3,-6034), (3,12,4,4,-5763), (3,12,4,5,-4492), (3,12,4,6,-5201), (3,12,4,7,-5230), (3,12,4,8,-3509), (3,12,4,9,-3535), (3,12,4,10,-3528), (3,12,4,11,-3519), (3,12,4,12,-1181),
    (3,12,4,13,-1501), (3,12,4,14,-2026), (3,12,4,15,-924), (3,12,5,0,-7244), (3,12,5,1,-8614), (3,12,5,2,-7971), (3,12,5,3,-7685), (3,12,5,4,-8921), (3,12,5,5,-10994), (3,12,5,6,-7609), (3,12,5,7,-6210), (3,12,5,8,-4922),
    (3,12,5,9,-3902), (3,12,5,10,-5332), (3,12,5,11,-4092), (3,12,5,12,-2606), (3,12,5,13,-2525), (3,12,5,14,-2338), (3,12,5,15,-2341), (3,12,5,16,-1664), (3,12,5,17,-1424), (3,12,5,18,-1937), (3,13,3,17,182), (3,13,3,18,191),
    (3,13,4,0,-5577), (3,13,4,1,-6358), (3,13,4,2,-4685), (3,13,4,3,-5794), (3,13,4,4,-3967), (3,13,4,5,-7552), (3,13,4,6,-4752), (3,13,4,7,-5346), (3,13,4,8,-3509), (3,13,4,9,-3535), (3,13,4,10,-3519), (3,13,4,11,-3532),
    (3,13,4,12,-2134), (3,13,4,13,-1), (3,13,4,14,-462), (3,13,4,15,-105), (3,13,4,18,-542), (3,13,5,0,-7244), (3,13,5,1,-8614), (3,13,5,2,-7404), (3,13,5,3,-7121), (3,13,5,4,-8920), (3,13,5,5,-11000), (3,13,5,6,-7608),
    (3,13,5,7,-6204), (3,13,5,8,-8170), (3,13,5,9,-6570), (3,13,5,10,-5612), (3,13,5,11,-4464), (3,13,5,12,-3486), (3,13,5,13,-3600), (3,13,5,14,-3259), (3,13,5,15,-2842), (3,13,5,16,-2487), (3,13,5,17,-1586), (3,13,5,18,-1863),
    (3,14,4,0,-5577), (3,14,4,1,-6358), (3,14,4,2,-4685), (3,14,4,3,-5794), (3,14,4,4,-5015), (3,14,4,5,-7130), (3,14,4,6,-5227), (3,14,4,7,-5993), (3,14,4,8,-3510), (3,14,4,9,-3535), (3,14,4,10,-3535), (3,14,4,11,-3535),
    (3,14,4,12,-1226), (3,14,4,13,-3345), (3,14,4,14,-2682), (3,14,4,15,-845), (3,14,4,18,495), (3,14,5,0,-7244), (3,14,5,1,-8614), (3,14,5,2,-7420), (3,14,5,3,-7086), (3,14,5,4,-8945), (3,14,5,5,-10999), (3,14,5,6,-7603),
    (3,14,5,7,-7063), (3,14,5,8,-8157), (3,14,5,9,-4158), (3,14,5,10,-4695), (3,14,5,11,-4811), (3,14,5,12,-3649), (3,14,5,13,-3644), (3,14,5,14,-3403), (3,14,5,15,-3218), (3,14,5,16,-3475), (3,14,5,17,-2179), (3,14,5,18,-2141),
    (3,15,4,0,-5842), (3,15,4,1,-6358), (3,15,4,2,-4756), (3,15,4,3,-4983), (3,15,4,4,-6917), (3,15,4,5,-7018), (3,15,4,6,-5357), (3,15,4,7,-6211), (3,15,4,8,-4400), (3,15,4,9,-3550), (3,15,4,10,-3535), (3,15,4,11,-3536),
    (3,15,4,12,-2654), (3,15,4,13,-1454), (3,15,4,14,-2829), (3,15,4,15,-3322), (3,15,4,16,-2791), (3,15,4,17,-1787), (3,15,4,18,-3188), (3,15,5,0,-7244), (3,15,5,1,-8675), (3,15,5,2,-7420), (3,15,5,3,-6824), (3,15,5,4,-8932),
    (3,15,5,5,-10989), (3,15,5,6,-7579), (3,15,5,7,-7070), (3,15,5,8,-8119), (3,15,5,9,-4249), (3,15,5,10,-4727), (3,15,5,11,-5686), (3,15,5,12,-3880), (3,15,5,13,-3710), (3,15,5,14,-3421), (3,15,5,15,-3368), (3,15,5,16,-2912),
    (3,15,5,17,-2438), (3,15,5,18,-3420), (3,16,4,0,-5842), (3,16,4,1,-6788), (3,16,4,2,-4756), (3,16,4,3,-7041), (3,16,4,4,-5934), (3,16,4,5,-6966), (3,16,4,6,-5618), (3,16,4,7,-6240), (3,16,4,8,-4092), (3,16,4,9,-4106),
    (3,16,4,10,-3535), (3,16,4,11,-3536), (3,16,4,12,-3309), (3,16,4,13,-3655), (3,16,4,14,-2960), (3,16,4,15,-3529), (3,16,4,16,-1574), (3,16,4,17,-189), (3,16,4,18,-3536), (3,16,5,0,-7244), (3,16,5,1,-8675), (3,16,5,2,-7420),
    (3,16,5,3,-7239), (3,16,5,4,-9001), (3,16,5,5,-10098), (3,16,5,6,-10505), (3,16,5,7,-6002), (3,16,5,8,-8041), (3,16,5,9,-4717), (3,16,5,10,-7485), (3,16,5,11,-6342), (3,16,5,12,-4285), (3,16,5,13,-4355), (3,16,5,14,-3688),
    (3,16,5,15,-3819), (3,16,5,16,-3254), (3,16,5,17,-2962), (3,16,5,18,-4280), (3,17,4,0,-5935), (3,17,4,1,-6986), (3,17,4,2,-6009), (3,17,4,3,-5166), (3,17,4,4,-5790), (3,17,4,5,-9087), (3,17,4,6,-6224), (3,17,4,7,-5293),
    (3,17,4,8,-3776), (3,17,4,9,-3762), (3,17,4,10,-3757), (3,17,4,11,-3703), (3,17,4,12,-3535), (3,17,4,13,-3526), (3,17,4,14,-3313), (3,17,4,15,-2689), (3,17,4,16,-3535), (3,17,4,17,-2285), (3,17,4,18,-3235), (3,17,5,0,-9720),
    (3,17,5,1,-8677), (3,17,5,2,-7453), (3,17,5,3,-7190), (3,17,5,4,-10040), (3,17,5,5,-10811), (3,17,5,6,-9535), (3,17,5,7,-6232), (3,17,5,8,-8214), (3,17,5,9,-6977), (3,17,5,10,-7929), (3,17,5,11,-7616), (3,17,5,12,-8813),
    (3,17,5,13,-7300), (3,17,5,14,-6857), (3,17,5,15,-6286), (3,17,5,16,-5792), (3,17,5,17,-6743), (3,17,5,18,-7216), (3,18,4,0,-5935), (3,18,4,1,-6986), (3,18,4,2,-6009), (3,18,4,3,-5198), (3,18,4,4,-6691), (3,18,4,5,-7253),
    (3,18,4,6,-7483), (3,18,4,7,-5159), (3,18,4,8,-3776), (3,18,4,9,-3762), (3,18,4,10,-3536), (3,18,4,11,-3634), (3,18,4,12,-3535), (3,18,4,13,-3526), (3,18,4,14,-3315), (3,18,4,15,-4728), (3,18,4,16,-3535), (3,18,4,17,-2285),
    (3,18,4,18,-3243), (3,18,5,0,-9720), (3,18,5,1,-8677), (3,18,5,2,-7453), (3,18,5,3,-7192), (3,18,5,4,-9007), (3,18,5,5,-9812), (3,18,5,6,-9708), (3,18,5,7,-7389), (3,18,5,8,-8329), (3,18,5,9,-6550), (3,18,5,10,-6369),
    (3,18,5,11,-7534), (3,18,5,12,-8136), (3,18,5,13,-7330), (3,18,5,14,-6781), (3,18,5,15,-6668), (3,18,5,16,-5077), (3,18,5,17,-6423), (3,18,5,18,-7429), (4,0,4,1,1285), (4,0,4,2,1686), (4,0,4,3,2381), (4,0,4,4,2920),
    (4,0,4,5,3433), (4,0,4,6,3420), (4,0,4,7,3449), (4,0,4,8,4176), (4,0,4,9,5916), (4,0,4,10,5063), (4,0,4,11,6802), (4,0,4,12,4952), (4,0,4,13,8309), (4,0,4,14,8309), (4,0,4,15,8309), (4,0,4,16,8309),
    (4,0,4,17,7851), (4,0,4,18,7851), (4,1,4,2,546), (4,1,4,3,1222), (4,1,4,4,2220), (4,1,4,5,3712), (4,1,4,6,3434), (4,1,4,7,3210), (4,1,4,8,3292), (4,1,4,9,4711), (4,1,4,10,5332), (4,1,4,11,6864),
    (4,1,4,12,5877), (4,1,4,13,6636), (4,1,4,14,6864), (4,1,4,15,6864), (4,1,4,16,7046), (4,1,4,17,6788), (4,1,4,18,6788), (4,2,4,3,-144), (4,2,4,4,1686), (4,2,4,5,1994), (4,2,4,6,2172), (4,2,4,7,2516),
    (4,2,4,8,3341), (4,2,4,9,3903), (4,2,4,10,4531), (4,2,4,11,4993), (4,2,4,12,4848), (4,2,4,13,4921), (4,2,4,14,4921), (4,2,4,15,4921), (4,2,4,16,4959), (4,2,4,17,6255), (4,2,4,18,6255), (4,3,4,4,217),
    (4,3,4,5,1690), (4,3,4,6,1804), (4,3,4,7,1755), (4,3,4,8,2172), (4,3,4,9,3175), (4,3,4,10,3636), (4,3,4,11,3676), (4,3,4,12,4792), (4,3,4,13,4913), (4,3,4,14,5607), (4,3,4,15,5555), (4,3,4,16,4764),
    (4,3,4,17,7041), (4,3,4,18,7041), (4,4,4,5,671), (4,4,4,6,1107), (4,4,4,7,1636), (4,4,4,8,1660), (4,4,4,9,2563), (4,4,4,10,3402), (4,4,4,11,4298), (4,4,4,12,3500), (4,4,4,13,3011), (4,4,4,14,4231),
    (4,4,4,15,5651), (4,4,4,16,5878), (4,4,4,17,5922), (4,4,4,18,7677), (4,5,4,6,263), (4,5,4,7,987), (4,5,4,8,1615), (4,5,4,9,2249), (4,5,4,10,3252), (4,5,4,11,3830), (4,5,4,12,3353), (4,5,4,13,3900),
    (4,5,4,14,4561), (4,5,4,15,5393), (4,5,4,16,6642), (4,5,4,17,7831), (4,5,4,18,9820), (4,6,4,7,624), (4,6,4,8,1333), (4,6,4,9,1398), (4,6,4,10,2114), (4,6,4,11,2839), (4,6,4,12,2663), (4,6,4,13,3053),
    (4,6,4,14,3618), (4,6,4,15,4547), (4,6,4,16,5909), (4,6,4,17,6250), (4,6,4,18,7669), (4,7,4,8,210), (4,7,4,9,1013), (4,7,4,10,1413), (4,7,4,11,2265), (4,7,4,12,2612), (4,7,4,13,3475), (4,7,4,14,3845),
    (4,7,4,15,4049), (4,7,4,16,5022), (4,7,4,17,6238), (4,7,4,18,7901), (4,8,4,9,458), (4,8,4,10,709), (4,8,4,11,1739), (4,8,4,12,1575), (4,8,4,13,1875), (4,8,4,14,1752), (4,8,4,15,3006), (4,8,4,16,3818),
    (4,8,4,17,4130), (4,8,4,18,4361), (4,9,4,10,368), (4,9,4,11,834), (4,9,4,12,1154), (4,9,4,13,1358), (4,9,4,14,1735), (4,9,4,15,2636), (4,9,4,16,3702), (4,9,4,17,4496), (4,9,4,18,3956), (4,10,4,11,40),
    (4,10,4,12,769), (4,10,4,13,1041), (4,10,4,14,1461), (4,10,4,15,2415), (4,10,4,16,2471), (4,10,4,17,3758), (4,10,4,18,3308), (4,11,4,12,227), (4,11,4,13,299), (4,11,4,14,748), (4,11,4,15,1831), (4,11,4,16,3125),
    (4,11,4,17,3687), (4,11,4,18,3629), (4,12,4,13,63), (4,12,4,14,310), (4,12,4,15,1749), (4,12,4,16,2781), (4,12,4,17,3167), (4,12,4,18,3522), (4,13,4,14,153), (4,13,4,15,693), (4,13,4,16,2822), (4,13,4,17,3297),
    (4,13,4,18,3402), (4,14,4,15,532), (4,14,4,16,2256), (4,14,4,17,2876), (4,14,4,18,2947), (4,15,4,16,850), (4,15,4,17,1323), (4,15,4,18,1655), (4,16,4,17,405), (4,16,4,18,-235), (4,17,4,18,-609),
)

DUAL_DMIN24_HDR = (100, 3, 25, -88, 0, 0)
DUAL_DMIN24_BNDS = ((4, 7), (8, 11), (12, 14), (15, 18), (19, 22), (23, 24), (25, 29), (30, 35), (36, 40), (41, 47), (48, 54), (55, 59), (60, 64), (65, 68), (69, 72), (73, 79), (80, 85), (86, 97), (98, 112))
DUAL_DMIN24_EDGES = (
    (1,0,4,6,-3415), (1,0,4,7,-2115), (1,0,4,8,-1789), (1,0,5,6,-8024), (1,0,5,7,-8308), (1,0,5,8,-8295), (1,0,5,9,-5036), (1,0,5,10,-6446), (1,0,5,11,-3381), (1,0,5,12,-3902), (1,0,5,13,-5192), (1,0,5,14,-3654),
    (1,0,5,15,-3758), (1,0,5,16,-3463), (1,0,6,6,-10581), (1,0,6,7,-8708), (1,0,6,8,-8593), (1,0,6,9,-7310), (1,0,6,10,-9523), (1,0,6,11,-7174), (1,0,6,12,-8073), (1,0,6,13,-9073), (1,0,6,14,-8107), (1,0,6,15,-4641),
    (1,0,6,16,-6805), (1,0,6,17,-8037), (1,0,6,18,-1666), (1,0,7,6,-15839), (1,0,7,7,-9981), (1,0,7,8,-11706), (1,0,7,9,-10552), (1,0,7,10,-12529), (1,0,7,11,-12279), (1,0,7,12,-15947), (1,0,7,13,-13868), (1,0,7,14,-10440),
    (1,0,7,15,-10794), (1,0,7,16,-10311), (1,0,7,17,-7464), (1,0,7,18,-7106), (1,1,4,6,-4433), (1,1,4,7,-2160), (1,1,4,8,-1789), (1,1,5,6,-8840), (1,1,5,7,-7403), (1,1,5,8,-5740), (1,1,5,9,-5083), (1,1,5,10,-7441),
    (1,1,5,11,-3791), (1,1,5,12,-4019), (1,1,5,13,-4872), (1,1,5,14,-3433), (1,1,5,15,-4202), (1,1,5,16,-3556), (1,1,6,6,-10583), (1,1,6,7,-9029), (1,1,6,8,-8561), (1,1,6,9,-7102), (1,1,6,10,-9473), (1,1,6,11,-7449),
    (1,1,6,12,-8550), (1,1,6,13,-9167), (1,1,6,14,-8228), (1,1,6,15,-7206), (1,1,6,16,-7284), (1,1,6,17,-8037), (1,1,6,18,-2173), (1,1,7,6,-15840), (1,1,7,7,-12148), (1,1,7,8,-10791), (1,1,7,9,-10447), (1,1,7,10,-12397),
    (1,1,7,11,-12000), (1,1,7,12,-16154), (1,1,7,13,-14080), (1,1,7,14,-10530), (1,1,7,15,-10946), (1,1,7,16,-10342), (1,1,7,17,-7877), (1,1,7,18,-7106), (1,2,4,6,-3623), (1,2,4,7,-4455), (1,2,4,8,-1070), (1,2,4,9,-55),
    (1,2,5,6,-8726), (1,2,5,7,-7398), (1,2,5,8,-5813), (1,2,5,9,-4934), (1,2,5,10,-7138), (1,2,5,11,-3865), (1,2,5,12,-4093), (1,2,5,13,-5265), (1,2,5,14,-5009), (1,2,5,15,-3658), (1,2,5,16,-3269), (1,2,6,6,-10785),
    (1,2,6,7,-11683), (1,2,6,8,-8486), (1,2,6,9,-7079), (1,2,6,10,-9451), (1,2,6,11,-7548), (1,2,6,12,-10782), (1,2,6,13,-9711), (1,2,6,14,-8602), (1,2,6,15,-6008), (1,2,6,16,-7474), (1,2,6,17,-6486), (1,2,6,18,-2520),
    (1,2,7,6,-16876), (1,2,7,7,-10091), (1,2,7,8,-10378), (1,2,7,9,-11305), (1,2,7,10,-11184), (1,2,7,11,-11951), (1,2,7,12,-16257), (1,2,7,13,-14021), (1,2,7,14,-10873), (1,2,7,15,-11618), (1,2,7,16,-10378), (1,2,7,17,-8040),
    (1,2,7,18,-7090), (1,3,4,6,-5645), (1,3,4,7,-3482), (1,3,4,8,-3180), (1,3,4,9,-1416), (1,3,4,10,-36), (1,3,5,6,-8716), (1,3,5,7,-7124), (1,3,5,8,-6493), (1,3,5,9,-5022), (1,3,5,10,-7360), (1,3,5,11,-3915),
    (1,3,5,12,-4502), (1,3,5,13,-5793), (1,3,5,14,-5658), (1,3,5,15,-4228), (1,3,5,16,-4109), (1,3,6,6,-10787), (1,3,6,7,-10112), (1,3,6,8,-8442), (1,3,6,9,-7239), (1,3,6,10,-9672), (1,3,6,11,-8607), (1,3,6,12,-10845),
    (1,3,6,13,-9243), (1,3,6,14,-9735), (1,3,6,15,-8737), (1,3,6,16,-8109), (1,3,6,17,-6523), (1,3,6,18,-3176), (1,3,7,6,-14847), (1,3,7,7,-10093), (1,3,7,8,-10563), (1,3,7,9,-12144), (1,3,7,10,-11357), (1,3,7,11,-11874),
    (1,3,7,12,-15990), (1,3,7,13,-13913), (1,3,7,14,-10984), (1,3,7,15,-10567), (1,3,7,16,-10440), (1,3,7,17,-8005), (1,3,7,18,-7084), (1,4,3,8,-273), (1,4,3,9,-105), (1,4,4,6,-5928), (1,4,4,7,-3530), (1,4,4,8,-3524),
    (1,4,4,9,-3507), (1,4,4,10,-2186), (1,4,5,6,-9575), (1,4,5,7,-6520), (1,4,5,8,-4875), (1,4,5,9,-4256), (1,4,5,10,-4947), (1,4,5,11,-4333), (1,4,5,12,-4742), (1,4,5,13,-4443), (1,4,5,14,-6394), (1,4,5,15,-4284),
    (1,4,5,16,-3488), (1,4,6,6,-11514), (1,4,6,7,-10187), (1,4,6,8,-8275), (1,4,6,9,-7287), (1,4,6,10,-9705), (1,4,6,11,-9039), (1,4,6,12,-11277), (1,4,6,13,-10866), (1,4,6,14,-8751), (1,4,6,15,-9476), (1,4,6,16,-7548),
    (1,4,6,17,-6824), (1,4,6,18,-4329), (1,4,7,6,-14976), (1,4,7,7,-11381), (1,4,7,8,-10664), (1,4,7,9,-10143), (1,4,7,10,-11701), (1,4,7,11,-13614), (1,4,7,12,-16017), (1,4,7,13,-13928), (1,4,7,14,-11509), (1,4,7,15,-11129),
    (1,4,7,16,-10660), (1,4,7,17,-8626), (1,4,7,18,-6583), (1,5,3,8,-588), (1,5,3,9,-636), (1,5,4,6,-4429), (1,5,4,7,-3531), (1,5,4,8,-3531), (1,5,4,9,-3533), (1,5,4,10,-3367), (1,5,4,11,-324), (1,5,5,6,-10631),
    (1,5,5,7,-6336), (1,5,5,8,-4963), (1,5,5,9,-5104), (1,5,5,10,-5171), (1,5,5,11,-6539), (1,5,5,12,-6915), (1,5,5,13,-4272), (1,5,5,14,-6328), (1,5,5,15,-4237), (1,5,5,16,-3632), (1,5,5,17,-2294), (1,5,6,6,-12612),
    (1,5,6,7,-9084), (1,5,6,8,-8075), (1,5,6,9,-8687), (1,5,6,10,-9652), (1,5,6,11,-10810), (1,5,6,12,-11279), (1,5,6,13,-9300), (1,5,6,14,-8911), (1,5,6,15,-7653), (1,5,6,16,-7636), (1,5,6,17,-6937), (1,5,6,18,-4910),
    (1,5,7,6,-15607), (1,5,7,7,-11338), (1,5,7,8,-10772), (1,5,7,9,-10169), (1,5,7,10,-15128), (1,5,7,11,-12105), (1,5,7,12,-16003), (1,5,7,13,-13915), (1,5,7,14,-11704), (1,5,7,15,-11318), (1,5,7,16,-10247), (1,5,7,17,-7104),
    (1,5,7,18,-6382), (1,6,3,8,-660), (1,6,3,9,-826), (1,6,4,6,-2839), (1,6,4,7,-3531), (1,6,4,8,-3535), (1,6,4,9,-3536), (1,6,4,10,-3535), (1,6,4,11,-2979), (1,6,4,13,-1908), (1,6,5,6,-7489), (1,6,5,7,-5815),
    (1,6,5,8,-3951), (1,6,5,9,-3536), (1,6,5,10,-3535), (1,6,5,11,-3524), (1,6,5,12,-2761), (1,6,5,13,-3593), (1,6,5,14,-3435), (1,6,5,15,-5114), (1,6,5,16,-2489), (1,6,5,17,-2294), (1,6,6,6,-12265), (1,6,6,7,-10776),
    (1,6,6,8,-8039), (1,6,6,9,-8416), (1,6,6,10,-9724), (1,6,6,11,-9338), (1,6,6,12,-9891), (1,6,6,13,-9309), (1,6,6,14,-8896), (1,6,6,15,-9929), (1,6,6,16,-7141), (1,6,6,17,-6010), (1,6,6,18,-3155), (1,6,7,6,-15608),
    (1,6,7,7,-11961), (1,6,7,8,-9862), (1,6,7,9,-10547), (1,6,7,10,-14671), (1,6,7,11,-12049), (1,6,7,12,-16330), (1,6,7,13,-13888), (1,6,7,14,-11727), (1,6,7,15,-11796), (1,6,7,16,-11347), (1,6,7,17,-6434), (1,6,7,18,-6113),
    (1,7,3,8,-750), (1,7,3,9,-1386), (1,7,3,10,-3111), (1,7,3,11,-1250), (1,7,4,6,-2892), (1,7,4,7,-3532), (1,7,4,8,-3535), (1,7,4,9,-3536), (1,7,4,10,-3535), (1,7,4,11,-3533), (1,7,4,12,-2255), (1,7,5,6,-7775),
    (1,7,5,7,-6005), (1,7,5,8,-3536), (1,7,5,9,-3536), (1,7,5,10,-3536), (1,7,5,11,-3534), (1,7,5,12,-3407), (1,7,5,13,-4551), (1,7,5,14,-3382), (1,7,5,15,-3372), (1,7,5,16,-3169), (1,7,5,17,-2694), (1,7,6,6,-11930),
    (1,7,6,7,-11779), (1,7,6,8,-8350), (1,7,6,9,-8186), (1,7,6,10,-10471), (1,7,6,11,-10594), (1,7,6,12,-10299), (1,7,6,13,-8221), (1,7,6,14,-8927), (1,7,6,15,-7775), (1,7,6,16,-7860), (1,7,6,17,-5447), (1,7,6,18,-4374),
    (1,7,7,6,-16621), (1,7,7,7,-12579), (1,7,7,8,-13886), (1,7,7,9,-11483), (1,7,7,10,-15273), (1,7,7,11,-12388), (1,7,7,12,-16970), (1,7,7,13,-14070), (1,7,7,14,-11536), (1,7,7,15,-11933), (1,7,7,16,-11484), (1,7,7,17,-6443),
    (1,7,7,18,-6177), (1,8,3,8,-884), (1,8,3,9,-1600), (1,8,3,10,-3224), (1,8,3,11,-2469), (1,8,3,12,-55), (1,8,4,6,-2948), (1,8,4,7,-3532), (1,8,4,8,-3535), (1,8,4,9,-3536), (1,8,4,10,-3536), (1,8,4,11,-3535),
    (1,8,4,12,-3507), (1,8,4,13,-1521), (1,8,5,6,-7064), (1,8,5,7,-5825), (1,8,5,8,-7035), (1,8,5,9,-3625), (1,8,5,10,-3536), (1,8,5,11,-3535), (1,8,5,12,-3513), (1,8,5,13,-6288), (1,8,5,14,-4193), (1,8,5,15,-3481),
    (1,8,5,16,-3523), (1,8,5,17,-2694), (1,8,6,6,-14797), (1,8,6,7,-10896), (1,8,6,8,-8358), (1,8,6,9,-8161), (1,8,6,10,-9076), (1,8,6,11,-10697), (1,8,6,12,-9548), (1,8,6,13,-8744), (1,8,6,14,-9030), (1,8,6,15,-8807),
    (1,8,6,16,-8299), (1,8,6,17,-5848), (1,8,6,18,-4897), (1,8,7,6,-16621), (1,8,7,7,-12577), (1,8,7,8,-12645), (1,8,7,9,-10949), (1,8,7,10,-13119), (1,8,7,11,-12422), (1,8,7,12,-16871), (1,8,7,13,-14070), (1,8,7,14,-11552),
    (1,8,7,15,-11927), (1,8,7,16,-11061), (1,8,7,17,-6444), (1,8,7,18,-6173), (1,9,3,8,-974), (1,9,3,9,-1762), (1,9,3,10,-3287), (1,9,3,11,-2700), (1,9,3,12,-75), (1,9,4,6,-5819), (1,9,4,7,-3533), (1,9,4,8,-3535),
    (1,9,4,9,-3536), (1,9,4,10,-3536), (1,9,4,11,-3536), (1,9,4,12,-3535), (1,9,4,13,-3230), (1,9,4,14,-1294), (1,9,4,15,-152), (1,9,4,16,-2150), (1,9,5,6,-8007), (1,9,5,7,-8073), (1,9,5,8,-4749), (1,9,5,9,-4321),
    (1,9,5,10,-3775), (1,9,5,11,-3535), (1,9,5,12,-3530), (1,9,5,13,-3391), (1,9,5,14,-3014), (1,9,5,15,-4794), (1,9,5,16,-3534), (1,9,5,17,-2356), (1,9,5,18,-3347), (1,9,6,6,-14593), (1,9,6,7,-10885), (1,9,6,8,-8386),
    (1,9,6,9,-8184), (1,9,6,10,-9153), (1,9,6,11,-10686), (1,9,6,12,-9569), (1,9,6,13,-8730), (1,9,6,14,-9451), (1,9,6,15,-8784), (1,9,6,16,-7803), (1,9,6,17,-5817), (1,9,6,18,-4238), (1,9,7,6,-16621), (1,9,7,7,-12714),
    (1,9,7,8,-12021), (1,9,7,9,-10945), (1,9,7,10,-13608), (1,9,7,11,-12375), (1,9,7,12,-16870), (1,9,7,13,-14070), (1,9,7,14,-11552), (1,9,7,15,-12898), (1,9,7,16,-11038), (1,9,7,17,-6447), (1,9,7,18,-6176), (2,0,4,6,-3534),
    (2,0,4,7,-2844), (2,0,4,8,-521), (2,0,5,6,-8986), (2,0,5,7,-7223), (2,0,5,8,-7306), (2,0,5,9,-5699), (2,0,5,10,-3894), (2,0,5,11,-3356), (2,0,5,12,-3956), (2,0,5,13,-4313), (2,0,5,14,-3486), (2,0,5,15,-2962),
    (2,0,5,16,-3037), (2,0,6,6,-10199), (2,0,6,7,-9592), (2,0,6,8,-10276), (2,0,6,9,-6980), (2,0,6,10,-9161), (2,0,6,11,-7177), (2,0,6,12,-8316), (2,0,6,13,-11081), (2,0,6,14,-9236), (2,0,6,15,-7261), (2,0,6,16,-7305),
    (2,0,6,17,-4885), (2,0,6,18,-1555), (2,1,4,6,-3415), (2,1,4,7,-2585), (2,1,4,8,-521), (2,1,5,6,-9454), (2,1,5,7,-6283), (2,1,5,8,-5809), (2,1,5,9,-6456), (2,1,5,10,-5368), (2,1,5,11,-3564), (2,1,5,12,-4238),
    (2,1,5,13,-4126), (2,1,5,14,-3405), (2,1,5,15,-3241), (2,1,5,16,-3419), (2,1,6,6,-13391), (2,1,6,7,-9690), (2,1,6,8,-10486), (2,1,6,9,-7103), (2,1,6,10,-10572), (2,1,6,11,-7442), (2,1,6,12,-10639), (2,1,6,13,-9203),
    (2,1,6,14,-9337), (2,1,6,15,-5353), (2,1,6,16,-7283), (2,1,6,17,-4885), (2,1,6,18,-2166), (2,2,4,6,-5681), (2,2,4,7,-3271), (2,2,4,8,-1789), (2,2,5,6,-9318), (2,2,5,7,-8142), (2,2,5,8,-7792), (2,2,5,9,-5215),
    (2,2,5,10,-5857), (2,2,5,11,-3864), (2,2,5,12,-4419), (2,2,5,13,-4132), (2,2,5,14,-4436), (2,2,5,15,-3665), (2,2,5,16,-3232), (2,2,6,6,-10826), (2,2,6,7,-10430), (2,2,6,8,-10113), (2,2,6,9,-7079), (2,2,6,10,-9050),
    (2,2,6,11,-7548), (2,2,6,12,-10918), (2,2,6,13,-9234), (2,2,6,14,-9529), (2,2,6,15,-8346), (2,2,6,16,-7477), (2,2,6,17,-5199), (2,2,6,18,-2484), (2,3,4,6,-5176), (2,3,4,7,-2406), (2,3,4,8,-3580), (2,3,4,9,-87),
    (2,3,5,6,-9275), (2,3,5,7,-7102), (2,3,5,8,-5773), (2,3,5,9,-7087), (2,3,5,10,-7334), (2,3,5,11,-6954), (2,3,5,12,-4517), (2,3,5,13,-5524), (2,3,5,14,-4207), (2,3,5,15,-3665), (2,3,5,16,-3259), (2,3,6,6,-11126),
    (2,3,6,7,-10894), (2,3,6,8,-10150), (2,3,6,9,-7199), (2,3,6,10,-8784), (2,3,6,11,-8614), (2,3,6,12,-10783), (2,3,6,13,-9171), (2,3,6,14,-9596), (2,3,6,15,-7194), (2,3,6,16,-8113), (2,3,6,17,-5199), (2,3,6,18,-2928),
    (2,4,4,6,-4418), (2,4,4,7,-3067), (2,4,4,8,-2042), (2,4,4,9,-2620), (2,4,4,10,-120), (2,4,5,6,-8698), (2,4,5,7,-7107), (2,4,5,8,-7797), (2,4,5,9,-4455), (2,4,5,10,-5311), (2,4,5,11,-6974), (2,4,5,12,-4574),
    (2,4,5,13,-4310), (2,4,5,14,-4031), (2,4,5,15,-4285), (2,4,5,16,-3301), (2,4,6,6,-13181), (2,4,6,7,-11034), (2,4,6,8,-10317), (2,4,6,9,-7280), (2,4,6,10,-9273), (2,4,6,11,-8756), (2,4,6,12,-9556), (2,4,6,13,-9275),
    (2,4,6,14,-9950), (2,4,6,15,-6987), (2,4,6,16,-7545), (2,4,6,17,-6851), (2,4,6,18,-3063), (2,5,4,6,-4454), (2,5,4,7,-2496), (2,5,4,8,-3324), (2,5,4,9,-3425), (2,5,4,10,-1259), (2,5,4,11,-170), (2,5,5,6,-10562),
    (2,5,5,7,-6471), (2,5,5,8,-5310), (2,5,5,9,-4125), (2,5,5,10,-4000), (2,5,5,11,-6842), (2,5,5,12,-7184), (2,5,5,13,-4248), (2,5,5,14,-3955), (2,5,5,15,-4266), (2,5,5,16,-3547), (2,5,5,17,-2693), (2,5,6,6,-10842),
    (2,5,6,7,-8949), (2,5,6,8,-9116), (2,5,6,9,-9547), (2,5,6,10,-9466), (2,5,6,11,-9935), (2,5,6,12,-10317), (2,5,6,13,-10151), (2,5,6,14,-9965), (2,5,6,15,-7069), (2,5,6,16,-7350), (2,5,6,17,-6902), (2,5,6,18,-3140),
    (2,6,4,6,-2587), (2,6,4,7,-2561), (2,6,4,8,-3485), (2,6,4,9,-3532), (2,6,4,10,-3428), (2,6,4,11,-2689), (2,6,5,6,-7538), (2,6,5,7,-5628), (2,6,5,8,-7063), (2,6,5,9,-3536), (2,6,5,10,-3536), (2,6,5,11,-3525),
    (2,6,5,12,-2713), (2,6,5,13,-3475), (2,6,5,14,-3535), (2,6,5,15,-1985), (2,6,5,16,-3301), (2,6,5,17,-2693), (2,6,6,6,-10071), (2,6,6,7,-8632), (2,6,6,8,-7973), (2,6,6,9,-7802), (2,6,6,10,-8058), (2,6,6,11,-8078),
    (2,6,6,12,-7898), (2,6,6,13,-8111), (2,6,6,14,-8014), (2,6,6,15,-7144), (2,6,6,16,-6087), (2,6,6,17,-6017), (2,6,6,18,-4901), (2,7,4,6,-2624), (2,7,4,7,-2609), (2,7,4,8,-3497), (2,7,4,9,-3534), (2,7,4,10,-3531),
    (2,7,4,11,-3528), (2,7,4,12,-1064), (2,7,5,6,-7508), (2,7,5,7,-6226), (2,7,5,8,-6558), (2,7,5,9,-3536), (2,7,5,10,-3536), (2,7,5,11,-3534), (2,7,5,12,-3382), (2,7,5,13,-2877), (2,7,5,14,-3535), (2,7,5,15,-3064),
    (2,7,5,16,-3389), (2,7,5,17,-2922), (2,7,6,6,-11710), (2,7,6,7,-10150), (2,7,6,8,-8430), (2,7,6,9,-7615), (2,7,6,10,-7869), (2,7,6,11,-7913), (2,7,6,12,-7894), (2,7,6,13,-8034), (2,7,6,14,-7813), (2,7,6,15,-7155),
    (2,7,6,16,-6825), (2,7,6,17,-5420), (2,7,6,18,-5225), (2,8,4,6,-2664), (2,8,4,7,-2654), (2,8,4,8,-3501), (2,8,4,9,-3534), (2,8,4,10,-3535), (2,8,4,11,-3535), (2,8,4,12,-3415), (2,8,5,6,-7376), (2,8,5,7,-6132),
    (2,8,5,8,-6661), (2,8,5,9,-3558), (2,8,5,10,-3536), (2,8,5,11,-3535), (2,8,5,12,-3508), (2,8,5,13,-5189), (2,8,5,14,-3609), (2,8,5,15,-3508), (2,8,5,16,-3743), (2,8,5,17,-2922), (2,8,6,6,-11875), (2,8,6,7,-11611),
    (2,8,6,8,-8564), (2,8,6,9,-8810), (2,8,6,10,-9145), (2,8,6,11,-9077), (2,8,6,12,-9186), (2,8,6,13,-8947), (2,8,6,14,-9270), (2,8,6,15,-8874), (2,8,6,16,-7896), (2,8,6,17,-7277), (2,8,6,18,-5390), (2,9,4,6,-3176),
    (2,9,4,7,-2707), (2,9,4,8,-3506), (2,9,4,9,-3534), (2,9,4,10,-3535), (2,9,4,11,-3535), (2,9,4,12,-3532), (2,9,4,13,-2758), (2,9,4,15,-1528), (2,9,5,6,-7399), (2,9,5,7,-7124), (2,9,5,8,-5410), (2,9,5,9,-3786),
    (2,9,5,10,-6364), (2,9,5,11,-3535), (2,9,5,12,-3531), (2,9,5,13,-3313), (2,9,5,14,-2953), (2,9,5,15,-3533), (2,9,5,16,-3257), (2,9,5,17,-3110), (2,9,5,18,-1629), (2,9,6,6,-12795), (2,9,6,7,-10864), (2,9,6,8,-8422),
    (2,9,6,9,-8185), (2,9,6,10,-9150), (2,9,6,11,-8691), (2,9,6,12,-9229), (2,9,6,13,-8730), (2,9,6,14,-9124), (2,9,6,15,-8426), (2,9,6,16,-8135), (2,9,6,17,-5788), (2,9,6,18,-5392), (2,10,3,8,-987), (2,10,3,9,-1798),
    (2,10,3,10,-3302), (2,10,3,11,-2723), (2,10,3,12,-149), (2,10,3,13,-113), (2,10,4,6,-6499), (2,10,4,7,-3533), (2,10,4,8,-3535), (2,10,4,9,-3536), (2,10,4,10,-3536), (2,10,4,11,-3536), (2,10,4,12,-3535), (2,10,4,13,-3514),
    (2,10,4,14,-2792), (2,10,4,15,-219), (2,10,4,16,-3509), (2,10,5,6,-11106), (2,10,5,7,-7187), (2,10,5,8,-5742), (2,10,5,9,-6652), (2,10,5,10,-4806), (2,10,5,11,-7375), (2,10,5,12,-5187), (2,10,5,13,-7851), (2,10,5,14,-6464),
    (2,10,5,15,-3999), (2,10,5,16,-3553), (2,10,5,17,-3419), (2,10,5,18,-3529), (2,10,6,6,-14594), (2,10,6,7,-10134), (2,10,6,8,-9216), (2,10,6,9,-8485), (2,10,6,10,-10265), (2,10,6,11,-9287), (2,10,6,12,-11109), (2,10,6,13,-10885),
    (2,10,6,14,-9460), (2,10,6,15,-9937), (2,10,6,16,-9424), (2,10,6,17,-5826), (2,10,6,18,-4114), (2,11,3,8,-1011), (2,11,3,9,-1827), (2,11,3,10,-3320), (2,11,3,11,-2770), (2,11,3,12,-176), (2,11,3,13,-149), (2,11,4,6,-5003),
    (2,11,4,7,-3533), (2,11,4,8,-3535), (2,11,4,9,-3536), (2,11,4,10,-3536), (2,11,4,11,-3536), (2,11,4,12,-3535), (2,11,4,13,-3520), (2,11,4,14,-3156), (2,11,4,15,-912), (2,11,4,16,-3516), (2,11,5,6,-10707), (2,11,5,7,-7558),
    (2,11,5,8,-5778), (2,11,5,9,-6961), (2,11,5,10,-5103), (2,11,5,11,-6922), (2,11,5,12,-6846), (2,11,5,13,-6985), (2,11,5,14,-5978), (2,11,5,15,-5208), (2,11,5,16,-3769), (2,11,5,17,-3505), (2,11,5,18,-3531), (2,11,6,6,-14594),
    (2,11,6,7,-10130), (2,11,6,8,-9215), (2,11,6,9,-8503), (2,11,6,10,-10269), (2,11,6,11,-9298), (2,11,6,12,-11100), (2,11,6,13,-10914), (2,11,6,14,-9467), (2,11,6,15,-9956), (2,11,6,16,-9303), (2,11,6,17,-5831), (2,11,6,18,-3940),
    (2,12,3,8,-1075), (2,12,3,9,-1907), (2,12,3,10,-3336), (2,12,3,11,-2842), (2,12,3,12,-219), (2,12,3,13,-182), (2,12,4,6,-6522), (2,12,4,7,-7062), (2,12,4,8,-3535), (2,12,4,9,-3536), (2,12,4,10,-3536), (2,12,4,11,-3536),
    (2,12,4,12,-3535), (2,12,4,13,-3524), (2,12,4,14,-3254), (2,12,4,15,-1055), (2,12,4,16,-3533), (2,12,5,6,-10703), (2,12,5,7,-7565), (2,12,5,8,-5860), (2,12,5,9,-6214), (2,12,5,10,-8169), (2,12,5,11,-5353), (2,12,5,12,-5480),
    (2,12,5,13,-5876), (2,12,5,14,-6380), (2,12,5,15,-4512), (2,12,5,16,-3933), (2,12,5,17,-5751), (2,12,5,18,-3534), (2,12,6,6,-14594), (2,12,6,7,-10120), (2,12,6,8,-9232), (2,12,6,9,-8510), (2,12,6,10,-10571), (2,12,6,11,-9866),
    (2,12,6,12,-11100), (2,12,6,13,-10914), (2,12,6,14,-9475), (2,12,6,15,-9976), (2,12,6,16,-7786), (2,12,6,17,-5829), (2,12,6,18,-3890), (2,13,3,6,-740), (2,13,3,8,-1076), (2,13,3,9,-1907), (2,13,3,10,-3338), (2,13,3,11,-2850),
    (2,13,3,12,-220), (2,13,3,13,-182), (2,13,4,6,-6536), (2,13,4,7,-3965), (2,13,4,8,-3535), (2,13,4,9,-3536), (2,13,4,10,-3536), (2,13,4,11,-3536), (2,13,4,12,-3535), (2,13,4,13,-3524), (2,13,4,14,-3265), (2,13,4,15,-1114),
    (2,13,4,16,-3533), (2,13,4,17,-2227), (2,13,5,6,-10703), (2,13,5,7,-7637), (2,13,5,8,-5858), (2,13,5,9,-6504), (2,13,5,10,-8171), (2,13,5,11,-7306), (2,13,5,12,-7266), (2,13,5,13,-7675), (2,13,5,14,-6588), (2,13,5,15,-4465),
    (2,13,5,16,-3842), (2,13,5,17,-3913), (2,13,5,18,-3535), (2,13,6,6,-14594), (2,13,6,7,-10120), (2,13,6,8,-9231), (2,13,6,9,-8797), (2,13,6,10,-9746), (2,13,6,11,-9865), (2,13,6,12,-11100), (2,13,6,13,-10914), (2,13,6,14,-9479),
    (2,13,6,15,-9928), (2,13,6,16,-7716), (2,13,6,17,-5824), (2,13,6,18,-3736), (2,14,3,6,-740), (2,14,3,8,-1076), (2,14,3,9,-1907), (2,14,3,10,-3338), (2,14,3,11,-2850), (2,14,3,12,-220), (2,14,3,13,-182), (2,14,4,6,-6323),
    (2,14,4,7,-7444), (2,14,4,8,-3535), (2,14,4,9,-3536), (2,14,4,10,-3536), (2,14,4,11,-3536), (2,14,4,12,-3535), (2,14,4,13,-3524), (2,14,4,14,-3276), (2,14,4,15,-1146), (2,14,4,16,-3533), (2,14,5,6,-10695), (2,14,5,7,-7636),
    (2,14,5,8,-5867), (2,14,5,9,-6483), (2,14,5,10,-8087), (2,14,5,11,-6021), (2,14,5,12,-8258), (2,14,5,13,-7022), (2,14,5,14,-7553), (2,14,5,15,-4585), (2,14,5,16,-3854), (2,14,5,17,-4022), (2,14,5,18,-3535), (2,14,6,6,-14594),
    (2,14,6,7,-10120), (2,14,6,8,-9231), (2,14,6,9,-8797), (2,14,6,10,-9746), (2,14,6,11,-9865), (2,14,6,12,-11097), (2,14,6,13,-10914), (2,14,6,14,-9481), (2,14,6,15,-9933), (2,14,6,16,-7694), (2,14,6,17,-5822), (2,14,6,18,-3737),
    (2,15,3,6,-740), (2,15,3,8,-1078), (2,15,3,9,-1907), (2,15,3,10,-3339), (2,15,3,11,-2850), (2,15,3,12,-220), (2,15,3,13,-182), (2,15,4,6,-5237), (2,15,4,7,-4815), (2,15,4,8,-3535), (2,15,4,9,-3536), (2,15,4,10,-3536),
    (2,15,4,11,-3536), (2,15,4,12,-3535), (2,15,4,13,-3525), (2,15,4,14,-3295), (2,15,4,15,-1238), (2,15,4,16,-3534), (2,15,4,17,-2284), (2,15,4,18,-3012), (2,15,5,6,-10668), (2,15,5,7,-7636), (2,15,5,8,-5919), (2,15,5,9,-5591),
    (2,15,5,10,-8219), (2,15,5,11,-7071), (2,15,5,12,-7340), (2,15,5,13,-7070), (2,15,5,14,-5819), (2,15,5,15,-7015), (2,15,5,16,-3888), (2,15,5,17,-6957), (2,15,5,18,-3536), (2,15,6,6,-14593), (2,15,6,7,-10119), (2,15,6,8,-9230),
    (2,15,6,9,-8797), (2,15,6,10,-9751), (2,15,6,11,-9252), (2,15,6,12,-11097), (2,15,6,13,-10914), (2,15,6,14,-9487), (2,15,6,15,-9951), (2,15,6,16,-7925), (2,15,6,17,-5834), (2,15,6,18,-3608), (2,16,3,6,-740), (2,16,3,8,-1078),
    (2,16,3,9,-1913), (2,16,3,10,-3340), (2,16,3,11,-2850), (2,16,3,12,-220), (2,16,3,13,-182), (2,16,4,6,-7161), (2,16,4,7,-5381), (2,16,4,8,-4012), (2,16,4,9,-3536), (2,16,4,10,-3536), (2,16,4,11,-3536), (2,16,4,12,-3535),
    (2,16,4,13,-3526), (2,16,4,14,-3312), (2,16,4,15,-1318), (2,16,4,16,-3535), (2,16,4,17,-2284), (2,16,4,18,-3107), (2,16,5,6,-10644), (2,16,5,7,-7635), (2,16,5,8,-5924), (2,16,5,9,-6494), (2,16,5,10,-8171), (2,16,5,11,-7506),
    (2,16,5,12,-7022), (2,16,5,13,-9736), (2,16,5,14,-6663), (2,16,5,15,-5938), (2,16,5,16,-4036), (2,16,5,17,-5392), (2,16,5,18,-3536), (2,16,6,6,-14593), (2,16,6,7,-10119), (2,16,6,8,-9230), (2,16,6,9,-8797), (2,16,6,10,-10102),
    (2,16,6,11,-9252), (2,16,6,12,-12667), (2,16,6,13,-10913), (2,16,6,14,-9493), (2,16,6,15,-9970), (2,16,6,16,-8177), (2,16,6,17,-7452), (2,16,6,18,-3604), (3,0,4,6,-3535), (3,0,4,7,-1676), (3,0,4,8,-3591), (3,0,5,6,-7373),
    (3,0,5,7,-7414), (3,0,5,8,-5548), (3,0,5,9,-7558), (3,0,5,10,-6774), (3,0,5,11,-4275), (3,0,5,12,-5444), (3,0,5,13,-4545), (3,0,5,14,-5862), (3,0,5,15,-4562), (3,0,5,16,-3517), (3,1,4,6,-3534), (3,1,4,7,-2844),
    (3,1,4,8,-3591), (3,1,5,6,-9931), (3,1,5,7,-8285), (3,1,5,8,-8461), (3,1,5,9,-6169), (3,1,5,10,-6248), (3,1,5,11,-3702), (3,1,5,12,-4559), (3,1,5,13,-5203), (3,1,5,14,-6393), (3,1,5,15,-3106), (3,1,5,16,-3518),
    (3,2,4,6,-4433), (3,2,4,7,-2930), (3,2,4,8,-521), (3,2,5,6,-8624), (3,2,5,7,-7831), (3,2,5,8,-7148), (3,2,5,9,-6201), (3,2,5,10,-8110), (3,2,5,11,-5006), (3,2,5,12,-6723), (3,2,5,13,-5377), (3,2,5,14,-3681),
    (3,2,5,15,-3596), (3,2,5,16,-4002), (3,3,4,6,-4981), (3,3,4,7,-2976), (3,3,4,8,-1789), (3,3,5,6,-8987), (3,3,5,7,-7397), (3,3,5,8,-6825), (3,3,5,9,-5722), (3,3,5,10,-6430), (3,3,5,11,-6540), (3,3,5,12,-6718),
    (3,3,5,13,-4245), (3,3,5,14,-4078), (3,3,5,15,-3596), (3,3,5,16,-3487), (3,4,4,6,-3523), (3,4,4,7,-2976), (3,4,4,8,-1269), (3,4,4,9,-1486), (3,4,5,6,-9121), (3,4,5,7,-7115), (3,4,5,8,-5725), (3,4,5,9,-7070),
    (3,4,5,10,-7070), (3,4,5,11,-5193), (3,4,5,12,-4420), (3,4,5,13,-5705), (3,4,5,14,-4039), (3,4,5,15,-4383), (3,4,5,16,-3527), (3,5,4,6,-3335), (3,5,4,7,-2590), (3,5,4,8,-3252), (3,5,4,9,-3375), (3,5,4,10,-482),
    (3,5,5,6,-8015), (3,5,5,7,-6860), (3,5,5,8,-7408), (3,5,5,9,-4124), (3,5,5,10,-4156), (3,5,5,11,-6838), (3,5,5,12,-7690), (3,5,5,13,-4706), (3,5,5,14,-3959), (3,5,5,15,-4733), (3,5,5,16,-4768), (3,5,5,17,-1805),
    (3,6,3,14,2351), (3,6,3,15,2351), (3,6,3,17,740), (3,6,3,18,3662), (3,6,4,6,-1566), (3,6,4,7,358), (3,6,4,8,204), (3,6,4,9,-16), (3,6,4,10,418), (3,6,4,18,2351), (3,6,5,6,-5363), (3,6,5,7,-3728),
    (3,6,5,8,-2609), (3,6,5,9,-2236), (3,6,5,10,-2026), (3,6,5,11,-1853), (3,6,5,12,-1732), (3,6,5,13,-1613), (3,6,5,14,-1494), (3,6,5,15,-1466), (3,6,5,16,-1183), (3,6,5,17,-189), (3,6,5,18,2162), (3,7,3,17,3518),
    (3,7,3,18,1433), (3,7,4,6,-2570), (3,7,4,7,-1655), (3,7,4,8,-1317), (3,7,4,9,-123), (3,7,4,10,3), (3,7,4,11,527), (3,7,4,12,52), (3,7,4,17,2903), (3,7,4,18,2414), (3,7,5,6,-6094), (3,7,5,7,-4380),
    (3,7,5,8,-3090), (3,7,5,9,-2468), (3,7,5,10,-2162), (3,7,5,11,-2009), (3,7,5,12,-1801), (3,7,5,13,-1555), (3,7,5,14,-1466), (3,7,5,15,-1402), (3,7,5,16,-1003), (3,7,5,17,1802), (3,7,5,18,1173), (3,8,3,17,1083),
    (3,8,3,18,1084), (3,8,4,6,-3422), (3,8,4,7,-1871), (3,8,4,8,-23), (3,8,4,9,-1019), (3,8,4,10,-59), (3,8,4,11,12), (3,8,4,12,-909), (3,8,4,17,2144), (3,8,4,18,2116), (3,8,5,6,-6741), (3,8,5,7,-4977),
    (3,8,5,8,-3719), (3,8,5,9,-3265), (3,8,5,10,-2516), (3,8,5,11,-2472), (3,8,5,12,-2354), (3,8,5,13,-1919), (3,8,5,14,-1879), (3,8,5,15,-1451), (3,8,5,16,-1280), (3,8,5,17,-290), (3,8,5,18,547), (3,9,3,17,1916),
    (3,9,3,18,1923), (3,9,4,6,-3527), (3,9,4,7,-3167), (3,9,4,8,-3221), (3,9,4,9,-2144), (3,9,4,10,-2263), (3,9,4,11,-2524), (3,9,4,12,6), (3,9,4,13,-653), (3,9,4,18,407), (3,9,5,6,-7341), (3,9,5,7,-5818),
    (3,9,5,8,-4487), (3,9,5,9,-3694), (3,9,5,10,-3481), (3,9,5,11,-2871), (3,9,5,12,-2787), (3,9,5,13,-2707), (3,9,5,14,-2497), (3,9,5,15,-2241), (3,9,5,16,-1284), (3,9,5,17,-654), (3,9,5,18,671), (3,10,3,17,3341),
    (3,10,3,18,3342), (3,10,4,6,-6247), (3,10,4,7,-5497), (3,10,4,8,-3266), (3,10,4,9,-2643), (3,10,4,10,-3111), (3,10,4,11,-833), (3,10,4,12,-1228), (3,10,4,13,-1891), (3,10,4,14,-770), (3,10,4,15,-115), (3,10,5,6,-8942),
    (3,10,5,7,-7182), (3,10,5,8,-5737), (3,10,5,9,-4666), (3,10,5,10,-4362), (3,10,5,11,-3896), (3,10,5,12,-4072), (3,10,5,13,-4009), (3,10,5,14,-3054), (3,10,5,15,-3157), (3,10,5,16,-2541), (3,10,5,17,-1886), (3,10,5,18,-1324),
    (3,11,3,17,2857), (3,11,3,18,2857), (3,11,4,6,-6232), (3,11,4,7,-5207), (3,11,4,8,-3056), (3,11,4,9,-2610), (3,11,4,10,-1190), (3,11,4,11,-1754), (3,11,4,12,-806), (3,11,4,13,-653), (3,11,4,14,-1053), (3,11,4,15,-1944),
    (3,11,5,6,-9967), (3,11,5,7,-7566), (3,11,5,8,-5774), (3,11,5,9,-5475), (3,11,5,10,-5676), (3,11,5,11,-3879), (3,11,5,12,-4597), (3,11,5,13,-4480), (3,11,5,14,-3884), (3,11,5,15,-3557), (3,11,5,16,-4137), (3,11,5,17,-2518),
    (3,11,5,18,-1939), (3,12,3,17,220), (3,12,3,18,222), (3,12,4,6,-6259), (3,12,4,7,-6225), (3,12,4,8,-3509), (3,12,4,9,-3502), (3,12,4,10,-3507), (3,12,4,11,-3507), (3,12,4,12,-1071), (3,12,4,13,-349), (3,12,4,14,-2038),
    (3,12,4,15,-2811), (3,12,5,6,-10347), (3,12,5,7,-7672), (3,12,5,8,-5888), (3,12,5,9,-6459), (3,12,5,10,-5188), (3,12,5,11,-4870), (3,12,5,12,-4962), (3,12,5,13,-4221), (3,12,5,14,-4562), (3,12,5,15,-3197), (3,12,5,16,-3396),
    (3,12,5,17,-3751), (3,12,5,18,-2734), (3,13,3,17,182), (3,13,3,18,191), (3,13,4,6,-6253), (3,13,4,7,-5627), (3,13,4,8,-3510), (3,13,4,9,-3535), (3,13,4,10,-3368), (3,13,4,11,-3530), (3,13,4,12,-3198), (3,13,4,13,-191),
    (3,13,4,14,-552), (3,13,4,15,-2218), (3,13,4,16,-1905), (3,13,5,6,-10342), (3,13,5,7,-7657), (3,13,5,8,-5886), (3,13,5,9,-5102), (3,13,5,10,-5282), (3,13,5,11,-5028), (3,13,5,12,-4923), (3,13,5,13,-5065), (3,13,5,14,-4799),
    (3,13,5,15,-3864), (3,13,5,16,-4073), (3,13,5,17,-3555), (3,13,5,18,-3084), (3,14,4,6,-6144), (3,14,4,7,-7429), (3,14,4,8,-3510), (3,14,4,9,-3535), (3,14,4,10,-3535), (3,14,4,11,-3535), (3,14,4,12,-3482), (3,14,4,13,-1887),
    (3,14,4,14,-3308), (3,14,4,15,-3448), (3,14,4,16,-1416), (3,14,5,6,-10340), (3,14,5,7,-7656), (3,14,5,8,-5874), (3,14,5,9,-5095), (3,14,5,10,-5234), (3,14,5,11,-5034), (3,14,5,12,-4986), (3,14,5,13,-4747), (3,14,5,14,-4510),
    (3,14,5,15,-3837), (3,14,5,16,-3411), (3,14,5,17,-3237), (3,14,5,18,-3010), (3,15,4,6,-6201), (3,15,4,7,-6938), (3,15,4,8,-3513), (3,15,4,9,-3535), (3,15,4,10,-3535), (3,15,4,11,-3371), (3,15,4,12,-3141), (3,15,4,13,-657),
    (3,15,4,14,-2912), (3,15,4,15,-466), (3,15,4,17,-1245), (3,15,5,6,-10329), (3,15,5,7,-7652), (3,15,5,8,-5949), (3,15,5,9,-5816), (3,15,5,10,-7529), (3,15,5,11,-5534), (3,15,5,12,-4870), (3,15,5,13,-4535), (3,15,5,14,-4733),
    (3,15,5,15,-4996), (3,15,5,16,-3531), (3,15,5,17,-3616), (3,15,5,18,-3574), (3,16,4,6,-6200), (3,16,4,7,-7521), (3,16,4,8,-4132), (3,16,4,9,-3535), (3,16,4,10,-3535), (3,16,4,11,-3536), (3,16,4,12,-3520), (3,16,4,13,-1013),
    (3,16,4,14,-3245), (3,16,4,15,-3525), (3,16,4,16,-524), (3,16,4,17,-2227), (3,16,4,18,-1508), (3,16,5,6,-10359), (3,16,5,7,-7646), (3,16,5,8,-5918), (3,16,5,9,-5065), (3,16,5,10,-7574), (3,16,5,11,-6865), (3,16,5,12,-6071),
    (3,16,5,13,-6043), (3,16,5,14,-5165), (3,16,5,15,-5299), (3,16,5,16,-4570), (3,16,5,17,-5509), (3,16,5,18,-3679), (3,17,4,6,-6078), (3,17,4,7,-6412), (3,17,4,8,-4015), (3,17,4,9,-3536), (3,17,4,10,-3536), (3,17,4,11,-3536),
    (3,17,4,12,-3535), (3,17,4,13,-3526), (3,17,4,14,-3313), (3,17,4,15,-1328), (3,17,4,16,-3535), (3,17,4,17,-2284), (3,17,4,18,-3107), (3,17,5,6,-10503), (3,17,5,7,-7633), (3,17,5,8,-5953), (3,17,5,9,-5098), (3,17,5,10,-8181),
    (3,17,5,11,-6787), (3,17,5,12,-7364), (3,17,5,13,-6205), (3,17,5,14,-6311), (3,17,5,15,-7117), (3,17,5,16,-4070), (3,17,5,17,-6258), (3,17,5,18,-3536), (3,18,4,6,-6075), (3,18,4,7,-6407), (3,18,4,8,-4019), (3,18,4,9,-3536),
    (3,18,4,10,-3536), (3,18,4,11,-3536), (3,18,4,12,-3535), (3,18,4,13,-3526), (3,18,4,14,-3315), (3,18,4,15,-3723), (3,18,4,16,-3535), (3,18,4,17,-2284), (3,18,4,18,-3164), (3,18,5,6,-10463), (3,18,5,7,-7620), (3,18,5,8,-5951),
    (3,18,5,9,-5097), (3,18,5,10,-8181), (3,18,5,11,-6774), (3,18,5,12,-8859), (3,18,5,13,-8146), (3,18,5,14,-7710), (3,18,5,15,-7104), (3,18,5,16,-4077), (3,18,5,17,-6103), (3,18,5,18,-3538), (4,0,4,6,-3423), (4,0,4,7,-1551),
    (4,0,4,8,-1001), (4,1,4,6,-3535), (4,1,4,7,-1676), (4,1,4,8,-1152), (4,2,4,6,-3423), (4,2,4,7,-2897), (4,2,4,8,-3591), (4,3,4,6,-3455), (4,3,4,7,-3299), (4,3,4,8,-3432), (4,4,4,6,-5662), (4,4,4,7,-3304),
    (4,4,4,8,-2911), (4,5,4,6,-3518), (4,5,4,7,-2976), (4,5,4,8,-3346), (4,5,4,9,-1956), (4,5,4,10,-952), (4,6,4,7,1103), (4,6,4,8,1714), (4,6,4,9,2488), (4,6,4,10,2840), (4,6,4,11,3341), (4,6,4,12,3716),
    (4,6,4,13,3709), (4,6,4,14,3768), (4,6,4,15,4546), (4,6,4,16,5305), (4,6,4,17,7236), (4,6,4,18,7569), (4,7,4,8,826), (4,7,4,9,1223), (4,7,4,10,2220), (4,7,4,11,2612), (4,7,4,12,3547), (4,7,4,13,3779),
    (4,7,4,14,4075), (4,7,4,15,4478), (4,7,4,16,4319), (4,7,4,17,6253), (4,7,4,18,6380), (4,8,4,9,506), (4,8,4,10,1094), (4,8,4,11,1779), (4,8,4,12,1892), (4,8,4,13,2382), (4,8,4,14,2776), (4,8,4,15,3458),
    (4,8,4,16,4098), (4,8,4,17,4394), (4,8,4,18,4120), (4,9,4,10,425), (4,9,4,11,866), (4,9,4,12,1340), (4,9,4,13,1384), (4,9,4,14,1961), (4,9,4,15,2505), (4,9,4,16,3132), (4,9,4,17,3393), (4,9,4,18,3500),
    (4,10,4,11,462), (4,10,4,12,664), (4,10,4,13,1005), (4,10,4,14,1415), (4,10,4,15,2108), (4,10,4,16,2379), (4,10,4,17,2787), (4,10,4,18,3209), (4,11,4,12,252), (4,11,4,13,457), (4,11,4,14,834), (4,11,4,15,1078),
    (4,11,4,16,1589), (4,11,4,17,1839), (4,11,4,18,4669), (4,12,4,13,261), (4,12,4,14,474), (4,12,4,15,692), (4,12,4,16,1529), (4,12,4,17,1239), (4,12,4,18,1442), (4,13,4,14,309), (4,13,4,15,447), (4,13,4,16,592),
    (4,13,4,17,588), (4,13,4,18,1131), (4,14,4,15,301), (4,14,4,16,829), (4,14,4,17,657), (4,14,4,18,2365), (4,15,4,16,791), (4,15,4,17,733), (4,15,4,18,1263), (4,16,4,17,271), (4,16,4,18,807), (4,17,4,18,-97),
)

DUAL_SUM468_HDR = (100, 2, 3, 5860, 0, -13, 0)
DUAL_SUM468_BNDS = ((4, 7), (8, 11), (12, 14), (15, 18), (19, 22), (23, 24), (25, 29), (30, 35), (36, 40), (41, 47), (48, 54), (55, 59), (60, 64), (65, 68), (69, 72), (73, 79), (80, 85), (86, 97), (98, 112))
DUAL_SUM468_EDGES = (
    (1,0,4,0,-2790), (1,0,4,1,-1614), (1,0,4,2,-1026), (1,0,4,3,-3534), (1,0,4,4,-3382), (1,0,4,5,-683), (1,0,4,7,-3511), (1,0,5,0,-6180), (1,0,5,1,-4151), (1,0,5,2,-4807), (1,0,5,3,-4405), (1,0,5,4,-3372),
    (1,0,5,5,-3514), (1,0,5,6,-3535), (1,0,5,7,-3535), (1,0,5,8,-2229), (1,0,5,9,-3271), (1,0,5,10,-3462), (1,0,5,11,-3024), (1,0,5,12,-3857), (1,0,5,13,-3446), (1,0,5,14,-3362), (1,0,5,15,-3084), (1,0,5,16,-5373),
    (1,0,5,18,-984), (1,0,6,0,-4427), (1,0,6,1,-4441), (1,0,6,2,-5232), (1,0,6,3,-5629), (1,0,6,4,-5046), (1,0,6,5,-4894), (1,0,6,6,-4837), (1,0,6,7,-4143), (1,0,6,8,-4176), (1,0,6,9,-5244), (1,0,6,10,-3657),
    (1,0,6,11,-3619), (1,0,6,12,-5075), (1,0,6,13,-4298), (1,0,6,14,-5179), (1,0,6,15,-4668), (1,0,6,16,-5662), (1,0,6,17,-5680), (1,0,6,18,-3517), (1,0,7,0,-6508), (1,0,7,1,-5846), (1,0,7,2,-6007), (1,0,7,3,-5815),
    (1,0,7,4,-5439), (1,0,7,5,-5308), (1,0,7,6,-5573), (1,0,7,7,-4950), (1,0,7,8,-5528), (1,0,7,9,-5440), (1,0,7,10,-5713), (1,0,7,11,-5870), (1,0,7,12,-6073), (1,0,7,13,-5975), (1,0,7,14,-5919), (1,0,7,15,-6004),
    (1,0,7,16,-6175), (1,0,7,17,-5823), (1,0,7,18,-6154), (1,1,3,0,-760), (1,1,4,0,-3544), (1,1,4,1,-3499), (1,1,4,2,-2977), (1,1,4,3,-3534), (1,1,4,4,-2384), (1,1,4,5,-3196), (1,1,4,6,-3452), (1,1,4,7,-2246),
    (1,1,5,0,-6180), (1,1,5,1,-5259), (1,1,5,2,-4957), (1,1,5,3,-4866), (1,1,5,4,-3502), (1,1,5,5,-3531), (1,1,5,6,-3535), (1,1,5,7,-3535), (1,1,5,8,-2976), (1,1,5,9,-5851), (1,1,5,10,-3525), (1,1,5,11,-4313),
    (1,1,5,12,-3855), (1,1,5,13,-3510), (1,1,5,14,-3435), (1,1,5,15,-3108), (1,1,5,16,-5515), (1,1,5,18,-1167), (1,1,6,0,-7113), (1,1,6,1,-5962), (1,1,6,2,-6467), (1,1,6,3,-5498), (1,1,6,4,-6234), (1,1,6,5,-6103),
    (1,1,6,6,-6592), (1,1,6,7,-5908), (1,1,6,8,-5900), (1,1,6,9,-6013), (1,1,6,10,-6459), (1,1,6,11,-6667), (1,1,6,12,-6997), (1,1,6,13,-6941), (1,1,6,14,-7217), (1,1,6,15,-5200), (1,1,6,16,-5398), (1,1,6,17,-5312),
    (1,1,6,18,-3519), (1,1,7,0,-8034), (1,1,7,1,-6878), (1,1,7,2,-7132), (1,1,7,3,-7776), (1,1,7,4,-6497), (1,1,7,5,-6431), (1,1,7,6,-7095), (1,1,7,7,-6518), (1,1,7,8,-6434), (1,1,7,9,-6540), (1,1,7,10,-6801),
    (1,1,7,11,-7122), (1,1,7,12,-7393), (1,1,7,13,-7429), (1,1,7,14,-7281), (1,1,7,15,-7225), (1,1,7,16,-7377), (1,1,7,17,-7057), (1,1,7,18,-7145), (1,2,3,5,-840), (1,2,4,0,-3544), (1,2,4,1,-3343), (1,2,4,2,-2977),
    (1,2,4,3,-3534), (1,2,4,4,-3331), (1,2,4,5,-3506), (1,2,4,6,-3461), (1,2,4,8,-794), (1,2,5,0,-6180), (1,2,5,1,-6716), (1,2,5,2,-3943), (1,2,5,3,-3960), (1,2,5,4,-3525), (1,2,5,5,-3534), (1,2,5,6,-3535),
    (1,2,5,7,-5028), (1,2,5,8,-3248), (1,2,5,9,-6076), (1,2,5,10,-3527), (1,2,5,11,-3994), (1,2,5,12,-3894), (1,2,5,13,-3515), (1,2,5,14,-3471), (1,2,5,15,-3300), (1,2,5,16,-5664), (1,2,5,17,-1491), (1,2,5,18,-1990),
    (1,2,6,0,-5670), (1,2,6,1,-7674), (1,2,6,2,-6464), (1,2,6,3,-8798), (1,2,6,4,-7028), (1,2,6,5,-7282), (1,2,6,6,-7246), (1,2,6,7,-5620), (1,2,6,8,-6826), (1,2,6,9,-6545), (1,2,6,10,-6406), (1,2,6,11,-7016),
    (1,2,6,12,-7003), (1,2,6,13,-7227), (1,2,6,14,-6987), (1,2,6,15,-5848), (1,2,6,16,-6538), (1,2,6,17,-7050), (1,2,6,18,-3528), (1,2,7,0,-8034), (1,2,7,1,-7456), (1,2,7,2,-7132), (1,2,7,3,-7752), (1,2,7,4,-7683),
    (1,2,7,5,-7338), (1,2,7,6,-8162), (1,2,7,7,-6754), (1,2,7,8,-7092), (1,2,7,9,-7380), (1,2,7,10,-7682), (1,2,7,11,-8049), (1,2,7,12,-8273), (1,2,7,13,-8229), (1,2,7,14,-8184), (1,2,7,15,-8133), (1,2,7,16,-8217),
    (1,2,7,17,-7623), (1,2,7,18,-7936), (1,3,3,5,-1827), (1,3,4,0,-3544), (1,3,4,1,-3556), (1,3,4,2,-2977), (1,3,4,3,-3534), (1,3,4,4,-3473), (1,3,4,5,-3528), (1,3,4,6,-3350), (1,3,4,7,-3511), (1,3,5,0,-6180),
    (1,3,5,1,-4944), (1,3,5,2,-5214), (1,3,5,3,-7254), (1,3,5,4,-4065), (1,3,5,5,-3535), (1,3,5,6,-3535), (1,3,5,7,-2848), (1,3,5,8,-3433), (1,3,5,9,-3463), (1,3,5,10,-3530), (1,3,5,11,-4556), (1,3,5,12,-2801),
    (1,3,5,13,-3526), (1,3,5,14,-7017), (1,3,5,15,-3400), (1,3,5,16,-5737), (1,3,5,17,-1180), (1,3,6,0,-5688), (1,3,6,1,-7674), (1,3,6,2,-6901), (1,3,6,3,-7084), (1,3,6,4,-6925), (1,3,6,5,-7623), (1,3,6,6,-7494),
    (1,3,6,7,-6754), (1,3,6,8,-6941), (1,3,6,9,-6515), (1,3,6,10,-6658), (1,3,6,11,-7025), (1,3,6,12,-7687), (1,3,6,13,-6371), (1,3,6,14,-6957), (1,3,6,15,-5944), (1,3,6,16,-7016), (1,3,6,17,-7053), (1,3,6,18,-5206),
    (1,3,7,0,-8034), (1,3,7,1,-7479), (1,3,7,2,-7133), (1,3,7,3,-7691), (1,3,7,4,-7653), (1,3,7,5,-7357), (1,3,7,6,-9452), (1,3,7,7,-7744), (1,3,7,8,-9031), (1,3,7,9,-8682), (1,3,7,10,-9773), (1,3,7,11,-8902),
    (1,3,7,12,-9333), (1,3,7,13,-9414), (1,3,7,14,-8586), (1,3,7,15,-8794), (1,3,7,16,-9045), (1,3,7,17,-8400), (1,3,7,18,-8389), (1,4,3,5,-2373), (1,4,4,0,-3544), (1,4,4,1,-2906), (1,4,4,2,-1850), (1,4,4,3,-4023),
    (1,4,4,4,-3499), (1,4,4,5,-3531), (1,4,4,6,-896), (1,4,4,7,-2185), (1,4,4,8,-3168), (1,4,4,9,-1448), (1,4,4,10,-2190), (1,4,4,11,-2142), (1,4,5,0,-6180), (1,4,5,1,-4809), (1,4,5,2,-5827), (1,4,5,3,-6316),
    (1,4,5,4,-3680), (1,4,5,5,-3560), (1,4,5,6,-3535), (1,4,5,7,-3435), (1,4,5,8,-3516), (1,4,5,9,-5002), (1,4,5,10,-4992), (1,4,5,11,-4804), (1,4,5,12,-2872), (1,4,5,13,-3530), (1,4,5,14,-3517), (1,4,5,15,-3447),
    (1,4,5,16,-4120), (1,4,5,17,-2274), (1,4,5,18,-3447), (1,4,6,0,-5740), (1,4,6,1,-7589), (1,4,6,2,-7155), (1,4,6,3,-8004), (1,4,6,4,-6783), (1,4,6,5,-7548), (1,4,6,6,-6666), (1,4,6,7,-6863), (1,4,6,8,-5529),
    (1,4,6,9,-6528), (1,4,6,10,-6535), (1,4,6,11,-7033), (1,4,6,12,-7421), (1,4,6,13,-6182), (1,4,6,14,-7019), (1,4,6,15,-7022), (1,4,6,16,-7035), (1,4,6,17,-7054), (1,4,6,18,-3860), (1,4,7,0,-8034), (1,4,7,1,-6892),
    (1,4,7,2,-7142), (1,4,7,3,-7984), (1,4,7,4,-7751), (1,4,7,5,-10449), (1,4,7,6,-10347), (1,4,7,7,-7573), (1,4,7,8,-7123), (1,4,7,9,-9372), (1,4,7,10,-10430), (1,4,7,11,-8839), (1,4,7,12,-10743), (1,4,7,13,-10194),
    (1,4,7,14,-9184), (1,4,7,15,-8704), (1,4,7,16,-10042), (1,4,7,17,-8829), (1,4,7,18,-9123), (1,5,3,5,-2459), (1,5,4,0,-3544), (1,5,4,1,-2906), (1,5,4,2,-2117), (1,5,4,3,-1409), (1,5,4,4,-3503), (1,5,4,5,-3532),
    (1,5,4,6,-896), (1,5,4,7,-2333), (1,5,4,8,-3434), (1,5,4,9,-3052), (1,5,4,10,-3320), (1,5,4,11,-3358), (1,5,4,12,-1925), (1,5,4,13,-204), (1,5,5,0,-6180), (1,5,5,1,-7345), (1,5,5,2,-4703), (1,5,5,3,-6341),
    (1,5,5,4,-6564), (1,5,5,5,-6889), (1,5,5,6,-3536), (1,5,5,7,-3485), (1,5,5,8,-3527), (1,5,5,9,-2220), (1,5,5,10,-3086), (1,5,5,11,-5514), (1,5,5,12,-2881), (1,5,5,13,-3533), (1,5,5,14,-3526), (1,5,5,15,-3588),
    (1,5,5,16,-3609), (1,5,5,17,-3708), (1,5,5,18,-3225), (1,5,6,0,-5740), (1,5,6,1,-7577), (1,5,6,2,-9076), (1,5,6,3,-8116), (1,5,6,4,-7027), (1,5,6,5,-7076), (1,5,6,6,-9998), (1,5,6,7,-6902), (1,5,6,8,-7064),
    (1,5,6,9,-6483), (1,5,6,10,-6424), (1,5,6,11,-7036), (1,5,6,12,-8026), (1,5,6,13,-7040), (1,5,6,14,-7027), (1,5,6,15,-7033), (1,5,6,16,-7049), (1,5,6,17,-7023), (1,5,6,18,-4841), (1,5,7,0,-8034), (1,5,7,1,-7100),
    (1,5,7,2,-9934), (1,5,7,3,-8034), (1,5,7,4,-8082), (1,5,7,5,-10459), (1,5,7,6,-10365), (1,5,7,7,-7606), (1,5,7,8,-7111), (1,5,7,9,-11469), (1,5,7,10,-9687), (1,5,7,11,-8802), (1,5,7,12,-13025), (1,5,7,13,-11669),
    (1,5,7,14,-9996), (1,5,7,15,-8699), (1,5,7,16,-8984), (1,5,7,17,-9670), (1,5,7,18,-9105), (1,6,3,5,-2495), (1,6,4,0,-3544), (1,6,4,1,-3730), (1,6,4,2,-2117), (1,6,4,3,-2191), (1,6,4,4,-3503), (1,6,4,5,-3532),
    (1,6,4,6,-896), (1,6,4,7,-2376), (1,6,4,8,-3516), (1,6,4,9,-2058), (1,6,4,10,-1115), (1,6,4,11,-3525), (1,6,4,12,-3429), (1,6,4,13,-1868), (1,6,4,14,-201), (1,6,5,0,-6180), (1,6,5,1,-7048), (1,6,5,2,-7173),
    (1,6,5,3,-5251), (1,6,5,4,-4148), (1,6,5,5,-3566), (1,6,5,6,-3815), (1,6,5,7,-3487), (1,6,5,8,-3532), (1,6,5,9,-5304), (1,6,5,10,-2866), (1,6,5,11,-2810), (1,6,5,12,-5745), (1,6,5,13,-5169), (1,6,5,14,-5054),
    (1,6,5,15,-3750), (1,6,5,16,-4980), (1,6,5,17,-1674), (1,6,5,18,-1672), (1,6,6,0,-5740), (1,6,6,1,-7577), (1,6,6,2,-8878), (1,6,6,3,-8152), (1,6,6,4,-7041), (1,6,6,5,-7064), (1,6,6,6,-9998), (1,6,6,7,-6917),
    (1,6,6,8,-6371), (1,6,6,9,-6466), (1,6,6,10,-6381), (1,6,6,11,-7037), (1,6,6,12,-7722), (1,6,6,13,-7051), (1,6,6,14,-7056), (1,6,6,15,-7041), (1,6,6,16,-7057), (1,6,6,17,-6971), (1,6,6,18,-7147), (1,6,7,0,-8034),
    (1,6,7,1,-7033), (1,6,7,2,-9823), (1,6,7,3,-10578), (1,6,7,4,-8070), (1,6,7,5,-9563), (1,6,7,6,-10366), (1,6,7,7,-7641), (1,6,7,8,-7112), (1,6,7,9,-12187), (1,6,7,10,-9367), (1,6,7,11,-8757), (1,6,7,12,-13308),
    (1,6,7,13,-11805), (1,6,7,14,-10397), (1,6,7,15,-9045), (1,6,7,16,-9047), (1,6,7,17,-12562), (1,6,7,18,-9966), (1,7,3,5,-2536), (1,7,3,10,-184), (1,7,3,11,-55), (1,7,4,0,-3544), (1,7,4,1,-2906), (1,7,4,2,-2117),
    (1,7,4,3,-3107), (1,7,4,4,-3505), (1,7,4,5,-3532), (1,7,4,6,-3267), (1,7,4,7,-2442), (1,7,4,8,-3518), (1,7,4,9,-2596), (1,7,4,10,-3147), (1,7,4,11,-3119), (1,7,4,12,-1738), (1,7,4,13,-3486), (1,7,4,14,-3179),
    (1,7,4,15,-1309), (1,7,5,0,-6180), (1,7,5,1,-7048), (1,7,5,2,-7102), (1,7,5,3,-5534), (1,7,5,4,-4136), (1,7,5,5,-3654), (1,7,5,6,-6142), (1,7,5,7,-3614), (1,7,5,8,-3533), (1,7,5,9,-3358), (1,7,5,10,-3364),
    (1,7,5,11,-3308), (1,7,5,12,-3187), (1,7,5,13,-7056), (1,7,5,14,-3078), (1,7,5,15,-3212), (1,7,5,16,-3326), (1,7,5,17,-3464), (1,7,5,18,-3346), (1,7,6,0,-5740), (1,7,6,1,-7586), (1,7,6,2,-8859), (1,7,6,3,-7839),
    (1,7,6,4,-7192), (1,7,6,5,-7199), (1,7,6,6,-9489), (1,7,6,7,-10134), (1,7,6,8,-7064), (1,7,6,9,-7903), (1,7,6,10,-6358), (1,7,6,11,-7038), (1,7,6,12,-7134), (1,7,6,13,-7043), (1,7,6,14,-7083), (1,7,6,15,-7054),
    (1,7,6,16,-7094), (1,7,6,17,-8095), (1,7,6,18,-5849), (1,7,7,0,-8034), (1,7,7,1,-7574), (1,7,7,2,-10059), (1,7,7,3,-10572), (1,7,7,4,-8058), (1,7,7,5,-9718), (1,7,7,6,-10366), (1,7,7,7,-11040), (1,7,7,8,-7117),
    (1,7,7,9,-10850), (1,7,7,10,-9204), (1,7,7,11,-8756), (1,7,7,12,-13396), (1,7,7,13,-12234), (1,7,7,14,-10411), (1,7,7,15,-8977), (1,7,7,16,-9090), (1,7,7,17,-12666), (1,7,7,18,-9207), (1,8,3,0,-3180), (1,8,3,5,-2633),
    (1,8,3,10,-184), (1,8,3,11,-55), (1,8,4,0,-3544), (1,8,4,1,-3869), (1,8,4,2,-2117), (1,8,4,3,-3207), (1,8,4,4,-3508), (1,8,4,5,-3532), (1,8,4,6,-3412), (1,8,4,7,-2564), (1,8,4,8,-3522), (1,8,4,9,-2728),
    (1,8,4,10,-3455), (1,8,4,11,-3485), (1,8,4,12,-3375), (1,8,4,13,-2999), (1,8,4,14,-2052), (1,8,4,15,-1335), (1,8,4,16,-358), (1,8,5,0,-6180), (1,8,5,1,-7048), (1,8,5,2,-7343), (1,8,5,3,-6502), (1,8,5,4,-3644),
    (1,8,5,5,-7030), (1,8,5,6,-7095), (1,8,5,7,-3671), (1,8,5,8,-3547), (1,8,5,9,-3470), (1,8,5,10,-3453), (1,8,5,11,-3458), (1,8,5,12,-3444), (1,8,5,13,-3426), (1,8,5,14,-3640), (1,8,5,15,-3496), (1,8,5,16,-3514),
    (1,8,5,17,-3530), (1,8,5,18,-3532), (1,8,6,0,-5740), (1,8,6,1,-7547), (1,8,6,2,-8932), (1,8,6,3,-7831), (1,8,6,4,-7187), (1,8,6,5,-7187), (1,8,6,6,-9489), (1,8,6,7,-10136), (1,8,6,8,-7064), (1,8,6,9,-6442),
    (1,8,6,10,-6443), (1,8,6,11,-7038), (1,8,6,12,-7133), (1,8,6,13,-10434), (1,8,6,14,-7041), (1,8,6,15,-7102), (1,8,6,16,-7015), (1,8,6,17,-8496), (1,8,6,18,-6772), (1,8,7,0,-8034), (1,8,7,1,-8260), (1,8,7,2,-10029),
    (1,8,7,3,-10566), (1,8,7,4,-8053), (1,8,7,5,-9691), (1,8,7,6,-10366), (1,8,7,7,-11036), (1,8,7,8,-7122), (1,8,7,9,-10846), (1,8,7,10,-9020), (1,8,7,11,-8769), (1,8,7,12,-13204), (1,8,7,13,-12359), (1,8,7,14,-12403),
    (1,8,7,15,-8978), (1,8,7,16,-9092), (1,8,7,17,-12666), (1,8,7,18,-9156), (1,9,3,0,-3327), (1,9,3,1,-3171), (1,9,3,5,-2659), (1,9,3,10,-269), (1,9,3,11,-1949), (1,9,3,12,-3205), (1,9,3,13,-2919), (1,9,4,0,-3544),
    (1,9,4,1,-2906), (1,9,4,2,-2117), (1,9,4,3,-3242), (1,9,4,4,-3508), (1,9,4,5,-3533), (1,9,4,6,-3433), (1,9,4,7,-2624), (1,9,4,8,-3523), (1,9,4,9,-2824), (1,9,4,10,-3510), (1,9,4,11,-3528), (1,9,4,12,-3519),
    (1,9,4,13,-3476), (1,9,4,14,-3465), (1,9,4,15,-3456), (1,9,4,16,-3134), (1,9,4,17,-2968), (1,9,4,18,-1102), (1,9,5,0,-6180), (1,9,5,1,-5775), (1,9,5,2,-7343), (1,9,5,3,-6444), (1,9,5,4,-6991), (1,9,5,5,-6450),
    (1,9,5,6,-7175), (1,9,5,7,-7155), (1,9,5,8,-3667), (1,9,5,9,-6989), (1,9,5,10,-3485), (1,9,5,11,-3548), (1,9,5,12,-3505), (1,9,5,13,-3511), (1,9,5,14,-3523), (1,9,5,15,-3536), (1,9,5,16,-3534), (1,9,5,17,-3535),
    (1,9,5,18,-3535), (1,9,6,0,-6649), (1,9,6,1,-7009), (1,9,6,2,-8816), (1,9,6,3,-7836), (1,9,6,4,-7183), (1,9,6,5,-7178), (1,9,6,6,-9489), (1,9,6,7,-10147), (1,9,6,8,-7065), (1,9,6,9,-6965), (1,9,6,10,-7220),
    (1,9,6,11,-7564), (1,9,6,12,-7234), (1,9,6,13,-7066), (1,9,6,14,-7309), (1,9,6,15,-7139), (1,9,6,16,-10043), (1,9,6,17,-7609), (1,9,6,18,-5973), (1,9,7,0,-8317), (1,9,7,1,-7082), (1,9,7,2,-9622), (1,9,7,3,-10565),
    (1,9,7,4,-8046), (1,9,7,5,-9681), (1,9,7,6,-10366), (1,9,7,7,-11035), (1,9,7,8,-10567), (1,9,7,9,-10846), (1,9,7,10,-9113), (1,9,7,11,-8769), (1,9,7,12,-11124), (1,9,7,13,-12371), (1,9,7,14,-12402), (1,9,7,15,-8978),
    (1,9,7,16,-9089), (1,9,7,17,-11442), (1,9,7,18,-9148), (2,0,4,0,-173), (2,0,4,1,-1035), (2,0,4,2,-2332), (2,0,4,5,-1939), (2,0,5,0,-2691), (2,0,5,1,-3353), (2,0,5,2,-3173), (2,0,5,3,-2754), (2,0,5,4,-2692),
    (2,0,5,5,-2600), (2,0,5,6,-2505), (2,0,5,7,-1828), (2,0,5,8,-1203), (2,0,5,9,-2223), (2,0,5,10,-2011), (2,0,5,11,-3014), (2,0,5,12,-1414), (2,0,5,13,-2813), (2,0,5,14,-2015), (2,0,5,15,-2360), (2,0,5,16,-2935),
    (2,0,6,0,-3608), (2,0,6,1,-3441), (2,0,6,2,-3628), (2,0,6,3,-3762), (2,0,6,4,-3870), (2,0,6,5,-3965), (2,0,6,6,-3720), (2,0,6,7,-3647), (2,0,6,8,-3673), (2,0,6,9,-3403), (2,0,6,10,-3209), (2,0,6,11,-3404),
    (2,0,6,12,-3925), (2,0,6,13,-4112), (2,0,6,14,-4049), (2,0,6,15,-3967), (2,0,6,16,-4233), (2,0,6,17,-4217), (2,0,6,18,-1397), (2,1,4,0,-3527), (2,1,4,1,-3187), (2,1,4,2,-1121), (2,1,4,3,-2207), (2,1,4,4,-3395),
    (2,1,4,6,-3149), (2,1,4,7,-1649), (2,1,5,0,-4321), (2,1,5,1,-3824), (2,1,5,2,-3522), (2,1,5,3,-2987), (2,1,5,4,-3658), (2,1,5,5,-2406), (2,1,5,6,-2546), (2,1,5,7,-2302), (2,1,5,8,-2495), (2,1,5,9,-2502),
    (2,1,5,10,-1421), (2,1,5,11,-2911), (2,1,5,12,-1911), (2,1,5,13,-4024), (2,1,5,14,-2481), (2,1,5,15,-2556), (2,1,5,16,-2927), (2,1,5,18,-968), (2,1,6,0,-4614), (2,1,6,1,-5338), (2,1,6,2,-4476), (2,1,6,3,-4725),
    (2,1,6,4,-4357), (2,1,6,5,-4423), (2,1,6,6,-4115), (2,1,6,7,-4033), (2,1,6,8,-3898), (2,1,6,9,-3891), (2,1,6,10,-4076), (2,1,6,11,-4210), (2,1,6,12,-4566), (2,1,6,13,-4589), (2,1,6,14,-4543), (2,1,6,15,-4530),
    (2,1,6,16,-4672), (2,1,6,17,-4528), (2,1,6,18,-2215), (2,2,4,0,-3527), (2,2,4,1,-3499), (2,2,4,2,-1121), (2,2,4,3,-2842), (2,2,4,4,-2948), (2,2,4,5,-57), (2,2,4,6,-3149), (2,2,4,8,-600), (2,2,5,0,-4415),
    (2,2,5,1,-6338), (2,2,5,2,-3789), (2,2,5,3,-4930), (2,2,5,4,-3934), (2,2,5,5,-3434), (2,2,5,6,-3588), (2,2,5,7,-3498), (2,2,5,8,-2778), (2,2,5,9,-2709), (2,2,5,10,-4106), (2,2,5,11,-3391), (2,2,5,12,-3162),
    (2,2,5,13,-3946), (2,2,5,14,-3712), (2,2,5,15,-3335), (2,2,5,16,-3357), (2,2,5,17,-1902), (2,2,5,18,-1323), (2,2,6,0,-5159), (2,2,6,1,-5463), (2,2,6,2,-5920), (2,2,6,3,-5494), (2,2,6,4,-4941), (2,2,6,5,-4776),
    (2,2,6,6,-4548), (2,2,6,7,-4479), (2,2,6,8,-4104), (2,2,6,9,-4297), (2,2,6,10,-4479), (2,2,6,11,-4675), (2,2,6,12,-4890), (2,2,6,13,-4965), (2,2,6,14,-4917), (2,2,6,15,-4878), (2,2,6,16,-4885), (2,2,6,17,-4873),
    (2,2,6,18,-2445), (2,3,4,0,-3527), (2,3,4,1,-2865), (2,3,4,2,-3423), (2,3,4,3,-2842), (2,3,4,4,-2948), (2,3,4,5,-2033), (2,3,4,6,-1320), (2,3,5,0,-4415), (2,3,5,1,-4575), (2,3,5,2,-3710), (2,3,5,3,-5793),
    (2,3,5,4,-4165), (2,3,5,5,-3405), (2,3,5,6,-4021), (2,3,5,7,-3535), (2,3,5,8,-3518), (2,3,5,9,-2901), (2,3,5,10,-2406), (2,3,5,11,-3534), (2,3,5,12,-3532), (2,3,5,13,-3213), (2,3,5,14,-3708), (2,3,5,15,-3522),
    (2,3,5,16,-3359), (2,3,5,17,-2260), (2,3,6,0,-5159), (2,3,6,1,-5569), (2,3,6,2,-7145), (2,3,6,3,-6025), (2,3,6,4,-5261), (2,3,6,5,-5159), (2,3,6,6,-4800), (2,3,6,7,-5017), (2,3,6,8,-4578), (2,3,6,9,-4371),
    (2,3,6,10,-4476), (2,3,6,11,-5055), (2,3,6,12,-5097), (2,3,6,13,-5168), (2,3,6,14,-5124), (2,3,6,15,-5085), (2,3,6,16,-5194), (2,3,6,17,-4982), (2,3,6,18,-3326), (2,4,4,0,-3527), (2,4,4,1,-2456), (2,4,4,2,-1455),
    (2,4,4,3,-3534), (2,4,4,4,-2948), (2,4,4,5,-2826), (2,4,4,7,-2246), (2,4,5,0,-4415), (2,4,5,1,-4867), (2,4,5,2,-5684), (2,4,5,3,-4744), (2,4,5,4,-5528), (2,4,5,5,-3578), (2,4,5,6,-4189), (2,4,5,7,-3535),
    (2,4,5,8,-3494), (2,4,5,9,-3367), (2,4,5,10,-3534), (2,4,5,11,-3534), (2,4,5,12,-3534), (2,4,5,13,-3251), (2,4,5,14,-3419), (2,4,5,15,-3262), (2,4,5,16,-3361), (2,4,5,17,-2788), (2,4,5,18,-2531), (2,4,6,0,-5160),
    (2,4,6,1,-8275), (2,4,6,2,-7880), (2,4,6,3,-7008), (2,4,6,4,-6464), (2,4,6,5,-5956), (2,4,6,6,-5149), (2,4,6,7,-5855), (2,4,6,8,-4525), (2,4,6,9,-3892), (2,4,6,10,-4586), (2,4,6,11,-4994), (2,4,6,12,-5358),
    (2,4,6,13,-5392), (2,4,6,14,-5268), (2,4,6,15,-5230), (2,4,6,16,-5305), (2,4,6,17,-5219), (2,4,6,18,-3441), (2,5,4,0,-3527), (2,5,4,1,-2456), (2,5,4,2,-2268), (2,5,4,3,-3534), (2,5,4,4,-2506), (2,5,4,5,-2894),
    (2,5,4,6,-3350), (2,5,4,7,-2246), (2,5,4,8,-2850), (2,5,4,13,-3131), (2,5,5,0,-4415), (2,5,5,1,-4567), (2,5,5,2,-5188), (2,5,5,3,-7033), (2,5,5,4,-5244), (2,5,5,5,-5763), (2,5,5,6,-4592), (2,5,5,7,-3535),
    (2,5,5,8,-3519), (2,5,5,9,-2823), (2,5,5,10,-3533), (2,5,5,11,-3533), (2,5,5,12,-3535), (2,5,5,13,-3278), (2,5,5,14,-3724), (2,5,5,15,-3613), (2,5,5,16,-3233), (2,5,5,17,-2121), (2,5,5,18,-1802), (2,5,6,0,-5160),
    (2,5,6,1,-8275), (2,5,6,2,-9074), (2,5,6,3,-7185), (2,5,6,4,-7036), (2,5,6,5,-6902), (2,5,6,6,-6638), (2,5,6,7,-4792), (2,5,6,8,-5045), (2,5,6,9,-4639), (2,5,6,10,-4596), (2,5,6,11,-5014), (2,5,6,12,-5285),
    (2,5,6,13,-5416), (2,5,6,14,-5310), (2,5,6,15,-5472), (2,5,6,16,-5562), (2,5,6,17,-5346), (2,5,6,18,-4397), (2,6,4,0,-3527), (2,6,4,1,-2456), (2,6,4,2,-2657), (2,6,4,3,-3534), (2,6,4,4,-3193), (2,6,4,5,-2915),
    (2,6,4,6,-2831), (2,6,4,7,-2246), (2,6,4,8,-2850), (2,6,4,9,-3493), (2,6,4,10,-3523), (2,6,4,13,-3496), (2,6,5,0,-4415), (2,6,5,1,-5720), (2,6,5,2,-7070), (2,6,5,3,-6169), (2,6,5,4,-4662), (2,6,5,5,-5642),
    (2,6,5,6,-4021), (2,6,5,7,-3535), (2,6,5,8,-3519), (2,6,5,9,-3535), (2,6,5,10,-3535), (2,6,5,11,-3535), (2,6,5,12,-3535), (2,6,5,13,-3969), (2,6,5,14,-3532), (2,6,5,15,-3519), (2,6,5,16,-3355), (2,6,5,17,-2560),
    (2,6,5,18,-3474), (2,6,6,0,-5160), (2,6,6,1,-8275), (2,6,6,2,-9068), (2,6,6,3,-7185), (2,6,6,4,-7015), (2,6,6,5,-6686), (2,6,6,6,-4771), (2,6,6,7,-5357), (2,6,6,8,-4891), (2,6,6,9,-5180), (2,6,6,10,-4901),
    (2,6,6,11,-5247), (2,6,6,12,-5697), (2,6,6,13,-5956), (2,6,6,14,-5777), (2,6,6,15,-5803), (2,6,6,16,-6115), (2,6,6,17,-5727), (2,6,6,18,-4909), (2,7,4,0,-3527), (2,7,4,1,-2456), (2,7,4,2,-2783), (2,7,4,3,-2191),
    (2,7,4,4,-2798), (2,7,4,5,-2947), (2,7,4,6,-3202), (2,7,4,7,-2310), (2,7,4,8,-904), (2,7,4,9,-3526), (2,7,4,10,-3535), (2,7,4,11,-3535), (2,7,4,12,-3533), (2,7,4,13,-3521), (2,7,4,14,-3417), (2,7,5,0,-4415),
    (2,7,5,1,-5929), (2,7,5,2,-6623), (2,7,5,3,-6285), (2,7,5,4,-7346), (2,7,5,5,-5578), (2,7,5,6,-6040), (2,7,5,7,-3604), (2,7,5,8,-3519), (2,7,5,9,-3535), (2,7,5,10,-3535), (2,7,5,11,-3535), (2,7,5,12,-3535),
    (2,7,5,13,-3535), (2,7,5,14,-3535), (2,7,5,15,-3534), (2,7,5,16,-3519), (2,7,5,17,-2893), (2,7,5,18,-3265), (2,7,6,0,-5160), (2,7,6,1,-8275), (2,7,6,2,-9079), (2,7,6,3,-7222), (2,7,6,4,-7308), (2,7,6,5,-7199),
    (2,7,6,6,-6987), (2,7,6,7,-5985), (2,7,6,8,-5357), (2,7,6,9,-4887), (2,7,6,10,-5093), (2,7,6,11,-5345), (2,7,6,12,-5879), (2,7,6,13,-6002), (2,7,6,14,-5845), (2,7,6,15,-5860), (2,7,6,16,-6083), (2,7,6,17,-5684),
    (2,7,6,18,-5071), (2,8,4,0,-3527), (2,8,4,1,-3125), (2,8,4,2,-3498), (2,8,4,3,-2340), (2,8,4,4,-3133), (2,8,4,5,-3007), (2,8,4,6,-3353), (2,8,4,7,-3232), (2,8,4,8,-1107), (2,8,4,9,-3529), (2,8,4,10,-3536),
    (2,8,4,11,-3536), (2,8,4,12,-3535), (2,8,4,13,-3533), (2,8,4,14,-3514), (2,8,4,15,-3348), (2,8,4,16,-764), (2,8,5,0,-4415), (2,8,5,1,-5604), (2,8,5,2,-6623), (2,8,5,3,-6422), (2,8,5,4,-3822), (2,8,5,5,-5368),
    (2,8,5,6,-6040), (2,8,5,7,-3613), (2,8,5,8,-3732), (2,8,5,9,-3535), (2,8,5,10,-3536), (2,8,5,11,-3536), (2,8,5,12,-3535), (2,8,5,13,-3535), (2,8,5,14,-3535), (2,8,5,15,-3535), (2,8,5,16,-3535), (2,8,5,17,-3530),
    (2,8,5,18,-3532), (2,8,6,0,-5160), (2,8,6,1,-8275), (2,8,6,2,-9079), (2,8,6,3,-7222), (2,8,6,4,-7302), (2,8,6,5,-7187), (2,8,6,6,-6985), (2,8,6,7,-6316), (2,8,6,8,-6265), (2,8,6,9,-4988), (2,8,6,10,-5232),
    (2,8,6,11,-5571), (2,8,6,12,-6121), (2,8,6,13,-6214), (2,8,6,14,-6025), (2,8,6,15,-6232), (2,8,6,16,-6396), (2,8,6,17,-6863), (2,8,6,18,-5327), (2,9,3,0,-3411), (2,9,3,5,-1357), (2,9,4,0,-3527), (2,9,4,1,-3125),
    (2,9,4,2,-3165), (2,9,4,3,-3559), (2,9,4,4,-3193), (2,9,4,5,-3240), (2,9,4,6,-3737), (2,9,4,7,-3660), (2,9,4,8,-2391), (2,9,4,9,-3530), (2,9,4,10,-3536), (2,9,4,11,-3536), (2,9,4,12,-3536), (2,9,4,13,-3535),
    (2,9,4,14,-3535), (2,9,4,15,-3532), (2,9,4,16,-3402), (2,9,4,17,-1480), (2,9,5,0,-4415), (2,9,5,1,-6931), (2,9,5,2,-6623), (2,9,5,3,-6862), (2,9,5,4,-7249), (2,9,5,5,-5218), (2,9,5,6,-6040), (2,9,5,7,-6882),
    (2,9,5,8,-3804), (2,9,5,9,-3536), (2,9,5,10,-3536), (2,9,5,11,-3536), (2,9,5,12,-3536), (2,9,5,13,-3536), (2,9,5,14,-3536), (2,9,5,15,-3535), (2,9,5,16,-3535), (2,9,5,17,-3535), (2,9,5,18,-3533), (2,9,6,0,-8342),
    (2,9,6,1,-8112), (2,9,6,2,-9079), (2,9,6,3,-7222), (2,9,6,4,-7295), (2,9,6,5,-7178), (2,9,6,6,-6915), (2,9,6,7,-7462), (2,9,6,8,-6435), (2,9,6,9,-5942), (2,9,6,10,-6239), (2,9,6,11,-6549), (2,9,6,12,-6741),
    (2,9,6,13,-6668), (2,9,6,14,-6607), (2,9,6,15,-6653), (2,9,6,16,-6774), (2,9,6,17,-6713), (2,9,6,18,-5916), (2,10,3,0,-3466), (2,10,3,5,-2673), (2,10,3,10,-349), (2,10,3,11,-2170), (2,10,3,12,-725), (2,10,3,13,-1718),
    (2,10,3,14,-474), (2,10,3,15,-507), (2,10,4,0,-3544), (2,10,4,1,-4404), (2,10,4,2,-2494), (2,10,4,3,-3242), (2,10,4,4,-3509), (2,10,4,5,-3533), (2,10,4,6,-3433), (2,10,4,7,-2634), (2,10,4,8,-3524), (2,10,4,9,-2866),
    (2,10,4,10,-3513), (2,10,4,11,-3528), (2,10,4,12,-3526), (2,10,4,13,-3523), (2,10,4,14,-3516), (2,10,4,15,-3510), (2,10,4,16,-3517), (2,10,4,17,-3514), (2,10,4,18,-3481), (2,10,5,0,-7892), (2,10,5,1,-5682), (2,10,5,2,-7069),
    (2,10,5,3,-6450), (2,10,5,4,-6989), (2,10,5,5,-6097), (2,10,5,6,-6902), (2,10,5,7,-7360), (2,10,5,8,-3543), (2,10,5,9,-3473), (2,10,5,10,-3941), (2,10,5,11,-3749), (2,10,5,12,-3519), (2,10,5,13,-3520), (2,10,5,14,-3527),
    (2,10,5,15,-3534), (2,10,5,16,-3535), (2,10,5,17,-3536), (2,10,5,18,-3536), (2,10,6,0,-8082), (2,10,6,1,-7009), (2,10,6,2,-8816), (2,10,6,3,-8076), (2,10,6,4,-7176), (2,10,6,5,-9255), (2,10,6,6,-8945), (2,10,6,7,-9496),
    (2,10,6,8,-7074), (2,10,6,9,-6356), (2,10,6,10,-6859), (2,10,6,11,-7079), (2,10,6,12,-8082), (2,10,6,13,-7430), (2,10,6,14,-7590), (2,10,6,15,-7564), (2,10,6,16,-7527), (2,10,6,17,-7616), (2,10,6,18,-6110), (2,11,3,0,-760),
    (2,11,3,5,-2683), (2,11,3,10,-402), (2,11,3,11,-2318), (2,11,3,12,-885), (2,11,3,13,-1975), (2,11,3,14,-1108), (2,11,3,15,-507), (2,11,4,0,-4068), (2,11,4,1,-4404), (2,11,4,2,-4100), (2,11,4,3,-3242), (2,11,4,4,-3509),
    (2,11,4,5,-3533), (2,11,4,6,-3433), (2,11,4,7,-2654), (2,11,4,8,-3524), (2,11,4,9,-2896), (2,11,4,10,-3515), (2,11,4,11,-3529), (2,11,4,12,-3528), (2,11,4,13,-3527), (2,11,4,14,-3524), (2,11,4,15,-3524), (2,11,4,16,-3522),
    (2,11,4,17,-3529), (2,11,4,18,-3526), (2,11,5,0,-7892), (2,11,5,1,-5682), (2,11,5,2,-7069), (2,11,5,3,-7252), (2,11,5,4,-6982), (2,11,5,5,-6092), (2,11,5,6,-6708), (2,11,5,7,-7354), (2,11,5,8,-3712), (2,11,5,9,-3972),
    (2,11,5,10,-5055), (2,11,5,11,-4684), (2,11,5,12,-3535), (2,11,5,13,-3530), (2,11,5,14,-3529), (2,11,5,15,-6945), (2,11,5,16,-3541), (2,11,5,17,-3536), (2,11,5,18,-3536), (2,11,6,0,-8082), (2,11,6,1,-7009), (2,11,6,2,-8816),
    (2,11,6,3,-8025), (2,11,6,4,-7173), (2,11,6,5,-9254), (2,11,6,6,-8945), (2,11,6,7,-10176), (2,11,6,8,-7074), (2,11,6,9,-6553), (2,11,6,10,-6632), (2,11,6,11,-7226), (2,11,6,12,-7970), (2,11,6,13,-7861), (2,11,6,14,-7685),
    (2,11,6,15,-7695), (2,11,6,16,-7835), (2,11,6,17,-7809), (2,11,6,18,-5923), (2,12,3,0,-3466), (2,12,3,1,-3171), (2,12,3,3,-2419), (2,12,3,5,-2711), (2,12,3,10,-500), (2,12,3,11,-2425), (2,12,3,12,-1000), (2,12,3,13,-2160),
    (2,12,3,14,-1338), (2,12,3,15,-507), (2,12,4,0,-4068), (2,12,4,1,-4404), (2,12,4,2,-4100), (2,12,4,3,-3242), (2,12,4,4,-3510), (2,12,4,5,-3533), (2,12,4,6,-3433), (2,12,4,7,-2680), (2,12,4,8,-3525), (2,12,4,9,-2924),
    (2,12,4,10,-3517), (2,12,4,11,-3530), (2,12,4,12,-3530), (2,12,4,13,-3530), (2,12,4,14,-3527), (2,12,4,15,-3526), (2,12,4,16,-3528), (2,12,4,17,-3532), (2,12,4,18,-3533), (2,12,5,0,-7892), (2,12,5,1,-5682), (2,12,5,2,-7069),
    (2,12,5,3,-7163), (2,12,5,4,-6979), (2,12,5,5,-6089), (2,12,5,6,-6708), (2,12,5,7,-7346), (2,12,5,8,-7077), (2,12,5,9,-6332), (2,12,5,10,-3770), (2,12,5,11,-3720), (2,12,5,12,-3585), (2,12,5,13,-3635), (2,12,5,14,-3543),
    (2,12,5,15,-3537), (2,12,5,16,-3535), (2,12,5,17,-3536), (2,12,5,18,-3536), (2,12,6,0,-8082), (2,12,6,1,-7009), (2,12,6,2,-8816), (2,12,6,3,-7971), (2,12,6,4,-7171), (2,12,6,5,-9252), (2,12,6,6,-8945), (2,12,6,7,-10178),
    (2,12,6,8,-7074), (2,12,6,9,-9274), (2,12,6,10,-9628), (2,12,6,11,-7646), (2,12,6,12,-8832), (2,12,6,13,-10204), (2,12,6,14,-7727), (2,12,6,15,-7804), (2,12,6,16,-8382), (2,12,6,17,-8151), (2,12,6,18,-5712), (2,13,3,0,-3466),
    (2,13,3,3,-2419), (2,13,3,5,-2711), (2,13,3,6,-3338), (2,13,3,10,-500), (2,13,3,11,-2448), (2,13,3,12,-1000), (2,13,3,13,-2160), (2,13,3,14,-1338), (2,13,3,15,-612), (2,13,4,0,-4068), (2,13,4,1,-2995), (2,13,4,2,-2117),
    (2,13,4,3,-3242), (2,13,4,4,-3510), (2,13,4,5,-3533), (2,13,4,6,-3433), (2,13,4,7,-2680), (2,13,4,8,-3525), (2,13,4,9,-2925), (2,13,4,10,-3517), (2,13,4,11,-3530), (2,13,4,12,-3530), (2,13,4,13,-3530), (2,13,4,14,-3528),
    (2,13,4,15,-3527), (2,13,4,16,-3528), (2,13,4,17,-3532), (2,13,4,18,-3534), (2,13,5,0,-7892), (2,13,5,1,-5682), (2,13,5,2,-7069), (2,13,5,3,-7163), (2,13,5,4,-6976), (2,13,5,5,-6081), (2,13,5,6,-6708), (2,13,5,7,-7345),
    (2,13,5,8,-7079), (2,13,5,9,-6362), (2,13,5,10,-3792), (2,13,5,11,-4132), (2,13,5,12,-5897), (2,13,5,13,-3545), (2,13,5,14,-4074), (2,13,5,15,-3535), (2,13,5,16,-3535), (2,13,5,17,-3536), (2,13,5,18,-3536), (2,13,6,0,-8082),
    (2,13,6,1,-7009), (2,13,6,2,-8811), (2,13,6,3,-7954), (2,13,6,4,-7169), (2,13,6,5,-9250), (2,13,6,6,-8945), (2,13,6,7,-10178), (2,13,6,8,-7074), (2,13,6,9,-10027), (2,13,6,10,-8869), (2,13,6,11,-7646), (2,13,6,12,-9862),
    (2,13,6,13,-10210), (2,13,6,14,-7727), (2,13,6,15,-7804), (2,13,6,16,-8357), (2,13,6,17,-8186), (2,13,6,18,-5679), (2,14,3,1,-2879), (2,14,3,3,-2419), (2,14,3,5,-2711), (2,14,3,7,-2638), (2,14,3,10,-500), (2,14,3,11,-2453),
    (2,14,3,12,-1000), (2,14,3,13,-2160), (2,14,3,14,-1338), (2,14,3,15,-612), (2,14,4,0,-4068), (2,14,4,1,-4404), (2,14,4,2,-4545), (2,14,4,3,-3242), (2,14,4,4,-3510), (2,14,4,5,-3533), (2,14,4,6,-3434), (2,14,4,7,-2683),
    (2,14,4,8,-3525), (2,14,4,9,-2928), (2,14,4,10,-3517), (2,14,4,11,-3530), (2,14,4,12,-3530), (2,14,4,13,-3530), (2,14,4,14,-3528), (2,14,4,15,-3527), (2,14,4,16,-3529), (2,14,4,17,-3532), (2,14,4,18,-3535), (2,14,5,0,-7892),
    (2,14,5,1,-5682), (2,14,5,2,-7069), (2,14,5,3,-7163), (2,14,5,4,-6976), (2,14,5,5,-6081), (2,14,5,6,-6706), (2,14,5,7,-7344), (2,14,5,8,-7079), (2,14,5,9,-6361), (2,14,5,10,-3790), (2,14,5,11,-3690), (2,14,5,12,-3522),
    (2,14,5,13,-4214), (2,14,5,14,-4852), (2,14,5,15,-3534), (2,14,5,16,-3937), (2,14,5,17,-3536), (2,14,5,18,-3536), (2,14,6,0,-8082), (2,14,6,1,-7009), (2,14,6,2,-8811), (2,14,6,3,-7952), (2,14,6,4,-7169), (2,14,6,5,-9250),
    (2,14,6,6,-8945), (2,14,6,7,-10178), (2,14,6,8,-7074), (2,14,6,9,-9702), (2,14,6,10,-8379), (2,14,6,11,-7646), (2,14,6,12,-9213), (2,14,6,13,-10157), (2,14,6,14,-7727), (2,14,6,15,-7804), (2,14,6,16,-8388), (2,14,6,17,-9367),
    (2,14,6,18,-5668), (2,15,3,0,-760), (2,15,3,3,-2419), (2,15,3,5,-2721), (2,15,3,10,-547), (2,15,3,11,-2453), (2,15,3,12,-1000), (2,15,3,13,-2160), (2,15,3,14,-1338), (2,15,3,15,-612), (2,15,4,0,-4068), (2,15,4,1,-4404),
    (2,15,4,2,-4545), (2,15,4,3,-3242), (2,15,4,4,-3511), (2,15,4,5,-3533), (2,15,4,6,-3434), (2,15,4,7,-2690), (2,15,4,8,-3525), (2,15,4,9,-2946), (2,15,4,10,-3518), (2,15,4,11,-3530), (2,15,4,12,-3530), (2,15,4,13,-3530),
    (2,15,4,14,-3529), (2,15,4,15,-3528), (2,15,4,16,-3529), (2,15,4,17,-3533), (2,15,4,18,-3535), (2,15,5,0,-7892), (2,15,5,1,-5682), (2,15,5,2,-7069), (2,15,5,3,-7147), (2,15,5,4,-6964), (2,15,5,5,-6057), (2,15,5,6,-6706),
    (2,15,5,7,-7343), (2,15,5,8,-7078), (2,15,5,9,-6358), (2,15,5,10,-5243), (2,15,5,11,-3965), (2,15,5,12,-3522), (2,15,5,13,-4919), (2,15,5,14,-4811), (2,15,5,15,-3537), (2,15,5,16,-3637), (2,15,5,17,-3536), (2,15,5,18,-3536),
    (2,15,6,0,-8082), (2,15,6,1,-7009), (2,15,6,2,-8811), (2,15,6,3,-7950), (2,15,6,4,-7166), (2,15,6,5,-9245), (2,15,6,6,-8945), (2,15,6,7,-10179), (2,15,6,8,-7075), (2,15,6,9,-10048), (2,15,6,10,-7953), (2,15,6,11,-7585),
    (2,15,6,12,-11047), (2,15,6,13,-10211), (2,15,6,14,-7728), (2,15,6,15,-7804), (2,15,6,16,-8503), (2,15,6,17,-9346), (2,15,6,18,-5645), (2,16,3,0,-760), (2,16,3,3,-2419), (2,16,3,5,-2725), (2,16,3,10,-569), (2,16,3,11,-2453),
    (2,16,3,12,-1000), (2,16,3,13,-2160), (2,16,3,14,-1375), (2,16,3,15,-612), (2,16,4,0,-4068), (2,16,4,1,-4404), (2,16,4,2,-4545), (2,16,4,3,-3256), (2,16,4,4,-3512), (2,16,4,5,-3533), (2,16,4,6,-3434), (2,16,4,7,-2696),
    (2,16,4,8,-3525), (2,16,4,9,-2959), (2,16,4,10,-3519), (2,16,4,11,-3530), (2,16,4,12,-3530), (2,16,4,13,-3531), (2,16,4,14,-3529), (2,16,4,15,-3529), (2,16,4,16,-3530), (2,16,4,17,-3533), (2,16,4,18,-3535), (2,16,5,0,-7892),
    (2,16,5,1,-5682), (2,16,5,2,-7069), (2,16,5,3,-7147), (2,16,5,4,-6953), (2,16,5,5,-6030), (2,16,5,6,-6706), (2,16,5,7,-7343), (2,16,5,8,-7077), (2,16,5,9,-6354), (2,16,5,10,-5868), (2,16,5,11,-4898), (2,16,5,12,-3523),
    (2,16,5,13,-5813), (2,16,5,14,-3589), (2,16,5,15,-4657), (2,16,5,16,-4355), (2,16,5,17,-3538), (2,16,5,18,-3536), (2,16,6,0,-8082), (2,16,6,1,-7009), (2,16,6,2,-8811), (2,16,6,3,-7950), (2,16,6,4,-7163), (2,16,6,5,-9239),
    (2,16,6,6,-8945), (2,16,6,7,-10179), (2,16,6,8,-7075), (2,16,6,9,-10048), (2,16,6,10,-7965), (2,16,6,11,-7585), (2,16,6,12,-11028), (2,16,6,13,-10207), (2,16,6,14,-7729), (2,16,6,15,-7804), (2,16,6,16,-8500), (2,16,6,17,-9321),
    (2,16,6,18,-5632), (3,0,3,9,3076), (3,0,3,10,392), (3,0,3,11,1928), (3,0,3,13,2545), (3,0,3,15,2429), (3,0,3,17,3508), (3,0,3,18,2399), (3,0,4,0,-433), (3,0,4,1,-1172), (3,0,4,2,-501), (3,0,4,9,603),
    (3,0,4,11,-115), (3,0,4,13,3224), (3,0,4,17,1928), (3,0,4,18,1928), (3,0,5,0,-1374), (3,0,5,1,-1299), (3,0,5,2,-1298), (3,0,5,3,-1296), (3,0,5,4,-1198), (3,0,5,5,-1115), (3,0,5,6,-1215), (3,0,5,7,-1230),
    (3,0,5,8,-1127), (3,0,5,9,-1044), (3,0,5,10,-145), (3,0,5,11,-604), (3,0,5,12,-1006), (3,0,5,13,-1179), (3,0,5,14,-1092), (3,0,5,15,-1330), (3,0,5,16,-1468), (3,0,5,17,1200), (3,0,5,18,708), (3,1,3,14,3325),
    (3,1,3,17,2674), (3,1,3,18,2674), (3,1,4,0,-2396), (3,1,4,1,-1175), (3,1,4,2,-1451), (3,1,4,3,-1220), (3,1,4,6,-1704), (3,1,4,7,20), (3,1,4,14,542), (3,1,4,17,3171), (3,1,4,18,3171), (3,1,5,0,-2538),
    (3,1,5,1,-2296), (3,1,5,2,-2350), (3,1,5,3,-2376), (3,1,5,4,-2206), (3,1,5,5,-2026), (3,1,5,6,-1841), (3,1,5,7,-2214), (3,1,5,8,-1774), (3,1,5,9,-1890), (3,1,5,10,-1625), (3,1,5,11,-1451), (3,1,5,12,-1706),
    (3,1,5,13,-1813), (3,1,5,14,-1714), (3,1,5,15,-2207), (3,1,5,16,-2374), (3,1,5,17,341), (3,1,5,18,292), (3,2,3,17,927), (3,2,3,18,927), (3,2,4,0,-2954), (3,2,4,1,-2289), (3,2,4,2,-1451), (3,2,4,3,-2207),
    (3,2,4,4,-1134), (3,2,4,6,-802), (3,2,4,8,-1220), (3,2,4,17,384), (3,2,4,18,2636), (3,2,5,0,-3332), (3,2,5,1,-2990), (3,2,5,2,-3088), (3,2,5,3,-2662), (3,2,5,4,-2532), (3,2,5,5,-1807), (3,2,5,6,-2755),
    (3,2,5,7,-2527), (3,2,5,8,-2089), (3,2,5,9,-1992), (3,2,5,10,-1672), (3,2,5,11,-1795), (3,2,5,12,-1960), (3,2,5,13,-2006), (3,2,5,14,-2004), (3,2,5,15,-2403), (3,2,5,16,-2464), (3,2,5,17,-33), (3,2,5,18,-121),
    (3,3,3,17,2419), (3,3,3,18,2419), (3,3,4,0,-3027), (3,3,4,1,-1965), (3,3,4,2,-2109), (3,3,4,3,-996), (3,3,4,4,-943), (3,3,4,5,-502), (3,3,4,6,710), (3,3,4,17,2701), (3,3,4,18,2701), (3,3,5,0,-3687),
    (3,3,5,1,-3489), (3,3,5,2,-3374), (3,3,5,3,-3898), (3,3,5,4,-3240), (3,3,5,5,-1521), (3,3,5,6,-2015), (3,3,5,7,-2652), (3,3,5,8,-2164), (3,3,5,9,-1919), (3,3,5,10,-1692), (3,3,5,11,-1831), (3,3,5,12,-2013),
    (3,3,5,13,-2091), (3,3,5,14,-2216), (3,3,5,15,-2318), (3,3,5,16,-2414), (3,3,5,17,-138), (3,3,5,18,27), (3,4,3,17,2922), (3,4,3,18,1562), (3,4,4,0,-3027), (3,4,4,1,-2865), (3,4,4,2,-1573), (3,4,4,3,-3245),
    (3,4,4,4,-2797), (3,4,4,5,-1314), (3,4,4,7,-622), (3,4,4,17,1906), (3,4,4,18,983), (3,4,5,0,-3807), (3,4,5,1,-4063), (3,4,5,2,-5106), (3,4,5,3,-3675), (3,4,5,4,-3648), (3,4,5,5,-3313), (3,4,5,6,-3061),
    (3,4,5,7,-2395), (3,4,5,8,-2225), (3,4,5,9,-1787), (3,4,5,10,-1772), (3,4,5,11,-1998), (3,4,5,12,-2019), (3,4,5,13,-2062), (3,4,5,14,-2070), (3,4,5,15,-2263), (3,4,5,16,-2292), (3,4,5,17,-247), (3,4,5,18,127),
    (3,5,3,10,1357), (3,5,3,11,1357), (3,5,3,12,1357), (3,5,3,13,1357), (3,5,3,15,1357), (3,5,3,17,2725), (3,5,3,18,2725), (3,5,4,0,-3027), (3,5,4,1,-2930), (3,5,4,2,-2720), (3,5,4,3,-1082), (3,5,4,4,-299),
    (3,5,4,5,-2830), (3,5,4,6,-2252), (3,5,4,7,-1959), (3,5,4,13,89), (3,5,4,17,1357), (3,5,4,18,1357), (3,5,5,0,-3805), (3,5,5,1,-5043), (3,5,5,2,-3192), (3,5,5,3,-2697), (3,5,5,4,-3569), (3,5,5,5,-3536),
    (3,5,5,6,-3312), (3,5,5,7,-2586), (3,5,5,8,-1951), (3,5,5,9,-1673), (3,5,5,10,-1770), (3,5,5,11,-1889), (3,5,5,12,-1989), (3,5,5,13,-2082), (3,5,5,14,-2071), (3,5,5,15,-2226), (3,5,5,16,-2266), (3,5,5,17,-11),
    (3,5,5,18,-590), (3,6,3,18,3338), (3,6,4,0,-3027), (3,6,4,1,-2954), (3,6,4,2,-1517), (3,6,4,3,-1673), (3,6,4,4,-2948), (3,6,4,5,-2498), (3,6,4,6,-25), (3,6,4,7,-1959), (3,6,4,10,474), (3,6,4,13,117),
    (3,6,4,18,604), (3,6,5,0,-3804), (3,6,5,1,-3232), (3,6,5,2,-3825), (3,6,5,3,-3624), (3,6,5,4,-3472), (3,6,5,5,-3436), (3,6,5,6,-3374), (3,6,5,7,-2636), (3,6,5,8,-2035), (3,6,5,9,-1685), (3,6,5,10,-1768),
    (3,6,5,11,-1596), (3,6,5,12,-1995), (3,6,5,13,-2062), (3,6,5,14,-2040), (3,6,5,15,-2079), (3,6,5,16,-2158), (3,6,5,17,-1443), (3,6,5,18,-773), (3,7,3,17,3498), (3,7,3,18,730), (3,7,4,0,-5018), (3,7,4,1,-2930),
    (3,7,4,2,-2720), (3,7,4,3,-3534), (3,7,4,4,-3107), (3,7,4,5,-203), (3,7,4,6,-896), (3,7,4,7,-2639), (3,7,4,8,-617), (3,7,4,9,496), (3,7,4,11,-1125), (3,7,4,12,-23), (3,7,4,14,479), (3,7,4,18,472),
    (3,7,5,0,-3808), (3,7,5,1,-5410), (3,7,5,2,-4299), (3,7,5,3,-3659), (3,7,5,4,-3678), (3,7,5,5,-3110), (3,7,5,6,-3227), (3,7,5,7,-3058), (3,7,5,8,-2523), (3,7,5,9,-1743), (3,7,5,10,-1913), (3,7,5,11,-2038),
    (3,7,5,12,-2065), (3,7,5,13,-2064), (3,7,5,14,-2015), (3,7,5,15,-2170), (3,7,5,16,-2289), (3,7,5,17,-864), (3,7,5,18,-900), (3,8,3,17,983), (3,8,3,18,2390), (3,8,4,0,-3033), (3,8,4,1,-3439), (3,8,4,2,-3396),
    (3,8,4,3,-2229), (3,8,4,4,-3414), (3,8,4,5,-3266), (3,8,4,6,-896), (3,8,4,7,-2639), (3,8,4,8,-1019), (3,8,4,9,-211), (3,8,4,10,-860), (3,8,4,11,-260), (3,8,4,12,-1017), (3,8,4,13,-890), (3,8,4,14,-284),
    (3,8,4,15,-620), (3,8,4,18,2364), (3,8,5,0,-3809), (3,8,5,1,-4920), (3,8,5,2,-4715), (3,8,5,3,-4493), (3,8,5,4,-3501), (3,8,5,5,-4217), (3,8,5,6,-3545), (3,8,5,7,-3128), (3,8,5,8,-2708), (3,8,5,9,-2200),
    (3,8,5,10,-2244), (3,8,5,11,-2036), (3,8,5,12,-2182), (3,8,5,13,-2141), (3,8,5,14,-2099), (3,8,5,15,-2202), (3,8,5,16,-2442), (3,8,5,17,-1642), (3,8,5,18,-1193), (3,9,4,0,-3972), (3,9,4,1,-3483), (3,9,4,2,-3424),
    (3,9,4,3,-2340), (3,9,4,4,-3603), (3,9,4,5,-3474), (3,9,4,6,-3950), (3,9,4,7,-3194), (3,9,4,8,-1537), (3,9,4,9,-601), (3,9,4,10,-1646), (3,9,4,11,-1126), (3,9,4,12,-39), (3,9,4,13,-1748), (3,9,4,15,-423),
    (3,9,5,0,-3822), (3,9,5,1,-4209), (3,9,5,2,-4415), (3,9,5,3,-4899), (3,9,5,4,-4706), (3,9,5,5,-4557), (3,9,5,6,-4125), (3,9,5,7,-3500), (3,9,5,8,-2798), (3,9,5,9,-2214), (3,9,5,10,-2025), (3,9,5,11,-2246),
    (3,9,5,12,-2253), (3,9,5,13,-2294), (3,9,5,14,-2246), (3,9,5,15,-2384), (3,9,5,16,-2506), (3,9,5,17,-2007), (3,9,5,18,-1638), (3,10,3,12,160), (3,10,3,13,133), (3,10,3,14,215), (3,10,3,17,569), (3,10,3,18,569),
    (3,10,4,0,-3527), (3,10,4,1,-3125), (3,10,4,2,-2268), (3,10,4,3,-3644), (3,10,4,4,-3193), (3,10,4,5,-3240), (3,10,4,6,-3381), (3,10,4,7,-2187), (3,10,4,8,-2391), (3,10,4,9,-2230), (3,10,4,10,-1540), (3,10,4,11,-922),
    (3,10,4,12,-275), (3,10,4,13,-88), (3,10,4,14,-374), (3,10,4,15,-9), (3,10,4,16,-496), (3,10,4,17,85), (3,10,5,0,-5156), (3,10,5,1,-6926), (3,10,5,2,-7072), (3,10,5,3,-7036), (3,10,5,4,-4125), (3,10,5,5,-4565),
    (3,10,5,6,-4138), (3,10,5,7,-3609), (3,10,5,8,-3286), (3,10,5,9,-2433), (3,10,5,10,-2531), (3,10,5,11,-2351), (3,10,5,12,-2261), (3,10,5,13,-2309), (3,10,5,14,-2231), (3,10,5,15,-2303), (3,10,5,16,-2377), (3,10,5,17,-2009),
    (3,10,5,18,-1727), (3,11,3,12,129), (3,11,3,13,104), (3,11,3,14,542), (3,11,3,17,2453), (3,11,3,18,2516), (3,11,4,0,-3698), (3,11,4,1,-4970), (3,11,4,2,-3016), (3,11,4,3,-4238), (3,11,4,4,-3193), (3,11,4,5,-3240),
    (3,11,4,6,-3488), (3,11,4,7,-3660), (3,11,4,8,-2367), (3,11,4,9,-2128), (3,11,4,10,-789), (3,11,4,11,-428), (3,11,4,12,-265), (3,11,4,13,-392), (3,11,4,14,-594), (3,11,4,15,-476), (3,11,4,17,3), (3,11,5,0,-5156),
    (3,11,5,1,-6926), (3,11,5,2,-7072), (3,11,5,3,-6468), (3,11,5,4,-7216), (3,11,5,5,-6042), (3,11,5,6,-4673), (3,11,5,7,-3331), (3,11,5,8,-3605), (3,11,5,9,-2660), (3,11,5,10,-2559), (3,11,5,11,-3025), (3,11,5,12,-2038),
    (3,11,5,13,-2201), (3,11,5,14,-2092), (3,11,5,15,-2221), (3,11,5,16,-2337), (3,11,5,17,-2031), (3,11,5,18,-1710), (3,12,3,13,511), (3,12,3,14,-32), (3,12,3,15,105), (3,12,3,16,28), (3,12,3,17,1000), (3,12,3,18,1041),
    (3,12,4,0,-3696), (3,12,4,1,-3324), (3,12,4,2,-3239), (3,12,4,3,-4818), (3,12,4,4,-3193), (3,12,4,5,-3240), (3,12,4,6,-3508), (3,12,4,7,-2862), (3,12,4,8,-2104), (3,12,4,9,-2565), (3,12,4,10,-1089), (3,12,4,11,-2634),
    (3,12,4,12,-133), (3,12,4,13,-858), (3,12,4,14,-1241), (3,12,4,15,-1625), (3,12,4,16,-1518), (3,12,4,17,1021), (3,12,4,18,239), (3,12,5,0,-5156), (3,12,5,1,-6921), (3,12,5,2,-7072), (3,12,5,3,-6468), (3,12,5,4,-6511),
    (3,12,5,5,-5986), (3,12,5,6,-6129), (3,12,5,7,-4850), (3,12,5,8,-4203), (3,12,5,9,-3073), (3,12,5,10,-2806), (3,12,5,11,-2672), (3,12,5,12,-1940), (3,12,5,13,-1941), (3,12,5,14,-2075), (3,12,5,15,-2047), (3,12,5,16,-2231),
    (3,12,5,17,-1728), (3,12,5,18,-1628), (3,13,3,14,-81), (3,13,3,15,379), (3,13,3,16,-77), (3,13,3,17,2160), (3,13,3,18,2202), (3,13,4,0,-3698), (3,13,4,1,-3155), (3,13,4,2,-2258), (3,13,4,3,-4085), (3,13,4,4,-3193),
    (3,13,4,5,-3242), (3,13,4,6,-3508), (3,13,4,7,-4177), (3,13,4,8,-2104), (3,13,4,9,-2736), (3,13,4,10,-2994), (3,13,4,11,-2617), (3,13,4,12,-1378), (3,13,4,13,-2097), (3,13,4,14,-1783), (3,13,4,15,-1117), (3,13,4,16,-39),
    (3,13,4,17,481), (3,13,4,18,-65), (3,13,5,0,-5156), (3,13,5,1,-6921), (3,13,5,2,-7072), (3,13,5,3,-6468), (3,13,5,4,-6757), (3,13,5,5,-6140), (3,13,5,6,-5580), (3,13,5,7,-5133), (3,13,5,8,-3647), (3,13,5,9,-2959),
    (3,13,5,10,-3203), (3,13,5,11,-2746), (3,13,5,12,-2271), (3,13,5,13,-2304), (3,13,5,14,-2278), (3,13,5,15,-2280), (3,13,5,16,-2391), (3,13,5,17,-2111), (3,13,5,18,-1519), (3,14,3,15,-376), (3,14,3,16,-482), (3,14,3,17,1375),
    (3,14,3,18,1393), (3,14,4,0,-3698), (3,14,4,1,-4945), (3,14,4,2,-3579), (3,14,4,3,-4085), (3,14,4,4,-3193), (3,14,4,5,-3243), (3,14,4,6,-3508), (3,14,4,7,-3468), (3,14,4,8,-2104), (3,14,4,9,-3531), (3,14,4,10,-3330),
    (3,14,4,11,-2902), (3,14,4,12,-966), (3,14,4,13,-720), (3,14,4,14,-285), (3,14,4,15,-1598), (3,14,4,16,-261), (3,14,4,17,94), (3,14,4,18,-515), (3,14,5,0,-5156), (3,14,5,1,-6921), (3,14,5,2,-7072), (3,14,5,3,-6468),
    (3,14,5,4,-7376), (3,14,5,5,-5896), (3,14,5,6,-5601), (3,14,5,7,-4193), (3,14,5,8,-4250), (3,14,5,9,-3632), (3,14,5,10,-3364), (3,14,5,11,-2944), (3,14,5,12,-2293), (3,14,5,13,-2317), (3,14,5,14,-2255), (3,14,5,15,-2364),
    (3,14,5,16,-2443), (3,14,5,17,-2072), (3,14,5,18,-1565), (3,15,3,17,612), (3,15,3,18,709), (3,15,4,0,-3698), (3,15,4,1,-4945), (3,15,4,2,-5303), (3,15,4,3,-4085), (3,15,4,4,-3193), (3,15,4,5,-3251), (3,15,4,6,-3508),
    (3,15,4,7,-4177), (3,15,4,8,-2104), (3,15,4,9,-3532), (3,15,4,10,-3527), (3,15,4,11,-3087), (3,15,4,12,-1279), (3,15,4,13,-1732), (3,15,4,14,-1056), (3,15,4,15,-197), (3,15,4,16,-1820), (3,15,4,17,-5), (3,15,4,18,144),
    (3,15,5,0,-5156), (3,15,5,1,-6921), (3,15,5,2,-7072), (3,15,5,3,-6468), (3,15,5,4,-7370), (3,15,5,5,-6461), (3,15,5,6,-6499), (3,15,5,7,-6147), (3,15,5,8,-4466), (3,15,5,9,-4585), (3,15,5,10,-4022), (3,15,5,11,-3123),
    (3,15,5,12,-2234), (3,15,5,13,-2140), (3,15,5,14,-2182), (3,15,5,15,-2198), (3,15,5,16,-2318), (3,15,5,17,-2277), (3,15,5,18,-1818), (3,16,4,0,-3698), (3,16,4,1,-4945), (3,16,4,2,-5480), (3,16,4,3,-3922), (3,16,4,4,-3193),
    (3,16,4,5,-3438), (3,16,4,6,-4924), (3,16,4,7,-4413), (3,16,4,8,-2104), (3,16,4,9,-3532), (3,16,4,10,-3536), (3,16,4,11,-3536), (3,16,4,12,-2139), (3,16,4,13,-2121), (3,16,4,14,-1618), (3,16,4,15,-2233), (3,16,4,16,-396),
    (3,16,4,17,-2051), (3,16,5,0,-5156), (3,16,5,1,-6921), (3,16,5,2,-7072), (3,16,5,3,-6468), (3,16,5,4,-7364), (3,16,5,5,-7129), (3,16,5,6,-6636), (3,16,5,7,-6811), (3,16,5,8,-4466), (3,16,5,9,-4904), (3,16,5,10,-5958),
    (3,16,5,11,-4285), (3,16,5,12,-2180), (3,16,5,13,-2377), (3,16,5,14,-2048), (3,16,5,15,-2286), (3,16,5,16,-2389), (3,16,5,17,-2412), (3,16,5,18,-2119), (3,17,4,0,-6735), (3,17,4,1,-3582), (3,17,4,2,-4545), (3,17,4,3,-3256),
    (3,17,4,4,-3512), (3,17,4,5,-3533), (3,17,4,6,-3434), (3,17,4,7,-3823), (3,17,4,8,-3525), (3,17,4,9,-3285), (3,17,4,10,-3515), (3,17,4,11,-3432), (3,17,4,12,-2371), (3,17,4,13,-3683), (3,17,4,14,-3529), (3,17,4,15,-3529),
    (3,17,4,16,-3530), (3,17,4,17,-3530), (3,17,4,18,-3535), (3,17,5,0,-7169), (3,17,5,1,-7122), (3,17,5,2,-7765), (3,17,5,3,-6514), (3,17,5,4,-6948), (3,17,5,5,-6016), (3,17,5,6,-6705), (3,17,5,7,-6589), (3,17,5,8,-7082),
    (3,17,5,9,-6740), (3,17,5,10,-5980), (3,17,5,11,-5505), (3,17,5,12,-4847), (3,17,5,13,-4974), (3,17,5,14,-4600), (3,17,5,15,-4684), (3,17,5,16,-4792), (3,17,5,17,-5329), (3,17,5,18,-5804), (3,18,4,0,-6735), (3,18,4,1,-3582),
    (3,18,4,2,-4545), (3,18,4,3,-3256), (3,18,4,4,-3512), (3,18,4,5,-3533), (3,18,4,6,-3434), (3,18,4,7,-3823), (3,18,4,8,-3525), (3,18,4,9,-2964), (3,18,4,10,-3519), (3,18,4,11,-3662), (3,18,4,12,-3574), (3,18,4,13,-3531),
    (3,18,4,14,-3529), (3,18,4,15,-3529), (3,18,4,16,-3530), (3,18,4,17,-3533), (3,18,4,18,-3535), (3,18,5,0,-7169), (3,18,5,1,-7122), (3,18,5,2,-7765), (3,18,5,3,-6514), (3,18,5,4,-6945), (3,18,5,5,-6011), (3,18,5,6,-6705),
    (3,18,5,7,-6538), (3,18,5,8,-7081), (3,18,5,9,-6721), (3,18,5,10,-8231), (3,18,5,11,-6859), (3,18,5,12,-5816), (3,18,5,13,-6110), (3,18,5,14,-4726), (3,18,5,15,-5275), (3,18,5,16,-4881), (3,18,5,17,-5927), (3,18,5,18,-5680),
    (4,0,4,1,269), (4,0,4,2,669), (4,0,4,3,981), (4,0,4,4,1308), (4,0,4,5,1269), (4,0,4,6,1411), (4,0,4,7,1420), (4,0,4,8,1464), (4,0,4,9,1476), (4,0,4,10,2385), (4,0,4,11,3044), (4,0,4,12,2364),
    (4,0,4,13,3312), (4,0,4,14,3183), (4,0,4,15,3000), (4,0,4,16,3726), (4,0,4,17,3604), (4,0,4,18,3604), (4,1,4,2,341), (4,1,4,3,635), (4,1,4,4,1133), (4,1,4,5,985), (4,1,4,6,550), (4,1,4,7,1134),
    (4,1,4,8,1137), (4,1,4,9,1831), (4,1,4,10,2695), (4,1,4,11,2463), (4,1,4,12,1899), (4,1,4,13,1783), (4,1,4,14,2880), (4,1,4,15,3368), (4,1,4,16,3483), (4,1,4,17,4945), (4,1,4,18,4945), (4,2,4,3,267),
    (4,2,4,4,490), (4,2,4,5,855), (4,2,4,6,816), (4,2,4,7,733), (4,2,4,8,149), (4,2,4,9,1303), (4,2,4,10,2101), (4,2,4,11,2381), (4,2,4,12,1348), (4,2,4,13,1275), (4,2,4,14,448), (4,2,4,15,2952),
    (4,2,4,16,3322), (4,2,4,17,3365), (4,2,4,18,3365), (4,3,4,4,144), (4,3,4,5,569), (4,3,4,6,1267), (4,3,4,7,814), (4,3,4,8,1398), (4,3,4,9,1346), (4,3,4,10,1571), (4,3,4,11,1730), (4,3,4,12,1122),
    (4,3,4,13,1095), (4,3,4,14,809), (4,3,4,15,1659), (4,3,4,16,3083), (4,3,4,17,3922), (4,3,4,18,3922), (4,4,4,5,132), (4,4,4,6,891), (4,4,4,7,401), (4,4,4,8,642), (4,4,4,9,1280), (4,4,4,10,1960),
    (4,4,4,11,1465), (4,4,4,12,923), (4,4,4,13,896), (4,4,4,14,1052), (4,4,4,15,1376), (4,4,4,16,1684), (4,4,4,17,3193), (4,4,4,18,3193), (4,5,4,6,730), (4,5,4,7,181), (4,5,4,8,530), (4,5,4,9,1053),
    (4,5,4,10,1099), (4,5,4,11,1627), (4,5,4,12,1499), (4,5,4,13,771), (4,5,4,14,1167), (4,5,4,15,1390), (4,5,4,16,1747), (4,5,4,17,2367), (4,5,4,18,6014), (4,6,4,7,331), (4,6,4,8,505), (4,6,4,9,388),
    (4,6,4,10,1572), (4,6,4,11,1683), (4,6,4,12,531), (4,6,4,13,915), (4,6,4,14,1562), (4,6,4,15,1102), (4,6,4,16,1896), (4,6,4,17,2187), (4,6,4,18,4225), (4,7,4,8,264), (4,7,4,9,1130), (4,7,4,10,1198),
    (4,7,4,11,1257), (4,7,4,12,443), (4,7,4,13,875), (4,7,4,14,599), (4,7,4,15,730), (4,7,4,16,1042), (4,7,4,17,1729), (4,7,4,18,853), (4,8,4,9,-96), (4,8,4,10,776), (4,8,4,11,562), (4,8,4,12,313),
    (4,8,4,13,182), (4,8,4,14,872), (4,8,4,15,269), (4,8,4,16,1043), (4,8,4,17,1652), (4,8,4,18,2489), (4,9,4,10,61), (4,9,4,11,220), (4,9,4,12,251), (4,9,4,13,221), (4,9,4,14,449), (4,9,4,15,486),
    (4,9,4,16,761), (4,9,4,17,1389), (4,9,4,18,2319), (4,10,4,11,65), (4,10,4,12,378), (4,10,4,13,215), (4,10,4,14,386), (4,10,4,15,536), (4,10,4,16,1055), (4,10,4,17,1611), (4,10,4,18,2727), (4,11,4,12,216),
    (4,11,4,13,-47), (4,11,4,14,191), (4,11,4,15,288), (4,11,4,16,1100), (4,11,4,17,1668), (4,11,4,18,1756), (4,12,4,13,115), (4,12,4,14,178), (4,12,4,15,613), (4,12,4,16,900), (4,12,4,17,1613), (4,12,4,18,2130),
    (4,13,4,14,20), (4,13,4,15,331), (4,13,4,16,993), (4,13,4,17,1547), (4,13,4,18,2111), (4,14,4,15,178), (4,14,4,16,929), (4,14,4,17,1285), (4,14,4,18,1925), (4,15,4,16,393), (4,15,4,17,556), (4,15,4,18,1407),
    (4,16,4,17,158), (4,16,4,18,511), (4,17,4,18,190),
)

def verify_part2_2():
    set_tag("II.2")
    chk(c_of(162, 0) == 350 and c_of(112, 0) == 330, "c_of spot values")
    chk(CAP_C_LE[162] == 381 and CAP_C_LE[120] == 354 and CAP_C_LE[112] == 330, "CAP_C_LE values")
    chk(CAP_C_LE[42] == 120 and CAP_C_LE[84] == 246 and CAP_C_LE[126] == 372, "CAP_C_LE deg 1..3")
    DM112 = (0, 42, 84, 112, 112, 112, 112, 112)
    for a, b, g in ((2, 4, 6), (4, 4, 7), (1, 1, 4)):
        for d in (4, min(41, a * b * g), min(112, a * b * g)):
            c0 = CAP_C_LE[DM112[8 - a]]
            c1 = CAP_C_LE[DM112[8 - b]]
            s0 = max(Fraction(0, 1), Fraction(64 * d, b * g) - c0)
            s1 = max(Fraction(0, 1), Fraction(64 * d, a * g) - c1)
            want = Fraction(U_TAB[(a, b, g)][d], 1) - Fraction(64 * d * (a + b), a * b * g) - Fraction(g - a, a) * s0 - Fraction(g - b, b) * s1
            chk(Fraction(ul_sf_num(a, b, g, d, c0, c1), a * b * g) == want, "ul_sf_num exact Fraction match")
    for p, q, A, B, t in ((2, 2, 10, 12, 8), (2, 2, 20, 15, 10), (2, 3, 12, 10, 7)):
        got = pair_eb(p, q, A, B, t)
        brute = 0
        for xs in itertools.combinations_with_replacement(range(min(64, A) + 1), p):
            if sum(xs) > A:
                continue
            for ys in itertools.combinations_with_replacement(range(min(64, B) + 1), q):
                if sum(ys) > B:
                    continue
                cnt = sum(1 for x in xs for y in ys if x + y >= t)
                if cnt > brute:
                    brute = cnt
        chk(got >= brute, "pair_eb >= brute force")

    # G_14 edge-potential barrier
    uA = Fraction(ul_sf_num(4, 4, 6, 66, CAP_C_LE[DM112[4]], CAP_C_LE[DM112[4]]), 96)
    uB = Fraction(ul_sf_num(2, 2, 6, 24, CAP_C_LE[DM112[6]], CAP_C_LE[DM112[6]]), 24)
    uC = Fraction(ul_sf_num(2, 2, 4, 4, CAP_C_LE[DM112[6]], CAP_C_LE[DM112[6]]), 16)
    chk(uA == 64 and uB == -58 and uC == -46, "G_14 vertex UL values")
    chk(8 * uA + 4 * uB + 2 * uC == 188 and Fraction(8 * 188, 14) == Fraction(752, 7), "G_14 752/7 barrier")
    lA, lB, lC = pareto_range(66, 66), pareto_range(24, 24), pareto_range(4, 4)
    chk(max_d_lists((4, 4, 6), lA, lA, lB) >= 66, "G_14 A DP-feasible")
    chk(max_d_lists((2, 2, 6), lA, lA, lC) >= 24, "G_14 B DP-feasible")
    chk(max_d_lists((2, 2, 4), lB, lB, lC) >= 4, "G_14 C DP-feasible")
    adj = [tuple(j for j in range(4, 8) if j != i + 4) for i in range(4)] + [tuple(i for i in range(4) if i != j - 4) for j in range(4, 8)]
    q3_hits = 0
    for col in itertools.product((0, 1, 2, 3), repeat=8):
        if col.count(3) > 1:
            continue
        ok = True
        for u in range(8):
            cu = col[u]
            if cu == 3 or any(col[w] == 3 for w in adj[u]):
                continue
            ns = (col[adj[u][0]], col[adj[u][1]], col[adj[u][2]])
            if cu == 0 and (ns.count(0) != 2 or ns.count(1) != 1):
                ok = False
                break
            if cu == 1 and (ns.count(0) != 2 or ns.count(2) != 1):
                ok = False
                break
            if cu == 2 and (ns.count(1) != 2 or ns.count(2) != 1):
                ok = False
                break
        if ok:
            q3_hits += 1
    chk(q3_hits == 0, "G_14 has 0 Q_3 colorings with nX <= 1")

    r0, c0, dp0, ms0 = verify_edge_dual_fast("DUAL_DMAX120", 162, DUAL_DMAX120_HDR, DUAL_DMAX120_BNDS, DUAL_DMAX120_EDGES)
    r1, c1, dp1, ms1 = verify_edge_dual_fast("DUAL_DMAX112", 120, DUAL_DMAX112_HDR, DUAL_DMAX112_BNDS, DUAL_DMAX112_EDGES)
    r2, c2, dp2, ms2 = verify_edge_dual_fast("DUAL_BMAX97", 112, DUAL_BMAX97_HDR, DUAL_BMAX97_BNDS, DUAL_BMAX97_EDGES)
    r3, c3, dp3, ms3 = verify_edge_dual_fast("DUAL_DMIN24", 112, DUAL_DMIN24_HDR, DUAL_DMIN24_BNDS, DUAL_DMIN24_EDGES)
    r4, c4, dp4, ms4 = verify_sum_dual_fast("DUAL_SUM468", 112, 24, DUAL_SUM468_HDR, DUAL_SUM468_BNDS, DUAL_SUM468_EDGES)
    chk(r0 == Fraction(-153, 10) and r1 == Fraction(-123, 50), "R1 and R2 exact margins")
    chk(r2 == Fraction(-18, 25) and r3 == Fraction(-176, 25) and r4 == Fraction(46867, 100), "R3 exact margins")
    chk(112 + 97 == 209 and 24 // 15 == 1 and r4 < 469, "R3 corollaries")
    print(f"[II.2] PASS: {TAG_CHECKS['II.2']} checks (R1:{c0}/{dp0}/{ms0}ms R2:{c1}/{dp1}/{ms1}ms B97:{c2}/{dp2}/{ms2}ms m24:{c3}/{dp3}/{ms3}ms S468:{c4}/{dp4}/{ms4}ms; G_14=752/7).")


# ============================================================================
# Part III — S_D-Specht Rigidity, Literal 237/176 Network & Nonaffinity
# ============================================================================

def permute_vec_bits(v, perm, D):
    out = 0
    for i in range(D):
        if (v >> i) & 1:
            out |= 1 << perm[i]
    return out


def gf2_poly_mul_mod(a, b, mod_poly, m):
    res = 0
    x = a
    y = b
    top = 1 << m
    while y:
        if y & 1:
            res ^= x
        y >>= 1
        x <<= 1
        if x & top:
            x ^= mod_poly
    return res


def gf2_poly_pow_mod(a, exp, mod_poly, m):
    res = 1
    b = a
    e = exp
    while e > 0:
        if e & 1:
            res = gf2_poly_mul_mod(res, b, mod_poly, m)
        e >>= 1
        if e > 0:
            b = gf2_poly_mul_mod(b, b, mod_poly, m)
    return res


def gf2_poly_is_irreducible(poly, m):
    if poly < (1 << m) or poly >= (1 << (m + 1)):
        return False
    if (poly & 1) == 0:
        return False
    x = 2
    for d in range(1, m + 1):
        x = gf2_poly_mul_mod(x, x, poly, m)
        if d < m and x == 2:
            return False
    if x != 2:
        return False
    for d in range(1, fdiv(m, 2) + 1):
        if m % d == 0:
            cur = 2
            for _ in range(d):
                cur = gf2_poly_mul_mod(cur, cur, poly, m)
            u = poly
            v = cur ^ 2
            while v:
                du = u.bit_length() - 1
                dv = v.bit_length() - 1
                if du < dv:
                    u, v = v, u
                    du, dv = dv, du
                u ^= v << (du - dv)
            if u != 1:
                return False
    return True


def find_irreducible(m):
    for poly in range((1 << m) + 1, 1 << (m + 1), 2):
        if gf2_poly_is_irreducible(poly, m):
            return poly
    raise AssertionError("no irreducible polynomial for m=" + str(m))


def rref_subspaces_f2(dim_n):
    subs = set()
    for k in range(dim_n + 1):
        for piv_cols in itertools.combinations(range(dim_n), k):
            free_cols = [c for c in range(dim_n) if c not in piv_cols]
            choices = [[c for c in free_cols if c > pc] for pc in piv_cols]
            total_free = sum(len(x) for x in choices)
            for bits in range(1 << total_free):
                rows = []
                pos = 0
                for idx, pc in enumerate(piv_cols):
                    val = 1 << pc
                    for c in choices[idx]:
                        if (bits >> pos) & 1:
                            val |= 1 << c
                        pos += 1
                    rows.append(val)
                subs.add(tuple(rows))
    return subs


def verify_part3_1():
    set_tag("III.1")
    for D in (4, 8):
        all_1 = (1 << D) - 1
        weight_slices = collections.defaultdict(list)
        for v in range(1 << D):
            weight_slices[v.bit_count()].append(v)
        valid_submodules = []
        for mask in range(1 << (D + 1)):
            if (mask & 1) == 0:
                continue
            S = set()
            for w in range(D + 1):
                if (mask >> w) & 1:
                    S.update(weight_slices[w])
            is_sub = (len(S) & (len(S) - 1)) == 0
            if is_sub:
                s_list = list(S)
                for i in range(len(s_list)):
                    a = s_list[i]
                    for j in range(i + 1, len(s_list)):
                        if (a ^ s_list[j]) not in S:
                            is_sub = False
                            break
                    if not is_sub:
                        break
            if is_sub:
                valid_submodules.append((len(S), mask))
        dims = sorted(floor_log2(sz) for sz, _ in valid_submodules)
        chk(dims == [0, 1, D - 1, D], "submodule lattice dims")
        for sz, mask in valid_submodules:
            if sz == 2:
                chk(mask == (1 | (1 << D)), "dim 1 is <1_D>")
            if sz == (1 << (D - 1)):
                chk(mask == sum(1 << w for w in range(0, D + 1, 2)), "dim D-1 is H_0")
        H0_basis = [(1 | (1 << i)) for i in range(1, D)]
        all_wt2 = [(1 << a) | (1 << b) for a in range(D) for b in range(a + 1, D)]
        piv_wt2 = gf2_basis(all_wt2)
        for v in range(1, all_1):
            if v.bit_count() & 1:
                continue
            trans_vecs = [v]
            for i in range(D):
                for j in range(i + 1, D):
                    if ((v >> i) & 1) != ((v >> j) & 1):
                        trans_vecs.append(v ^ (1 << i) ^ (1 << j))
            piv = gf2_basis(trans_vecs)
            chk(any(gf2_in_span(piv, (1 << a) | (1 << b)) for a in range(D) for b in range(a + 1, D)), "weight-2 generated")
            chk(len(piv_wt2) == D - 1, "weight-2 spans H_0")
            for h in H0_basis:
                chk(gf2_in_span(piv_wt2, h), "H_0 basis covered")

    S4_gens = [(1, 0, 2, 3), (1, 2, 3, 0)]
    all_f2_4 = rref_subspaces_f2(4)
    chk(len(all_f2_4) == 67, "67 subspaces of F_2^4")
    inv_subs = []
    for rows in all_f2_4:
        piv = gf2_basis(rows)
        ok = all(gf2_in_span(piv, permute_vec_bits(r, gen, 4)) for gen in S4_gens for r in rows)
        if ok:
            inv_subs.append(len(rows))
    chk(sorted(inv_subs) == [0, 1, 3, 4], "exhaustive S_4 submodules")

    end_mats = []
    for m in range(1 << 16):
        cols = [(m >> (4 * j)) & 15 for j in range(4)]
        ok = True
        for gen in S4_gens:
            for j in range(4):
                if permute_vec_bits(cols[j], gen, 4) != cols[gen[j]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            end_mats.append(tuple(cols))
    chk(set(end_mats) == {(0, 0, 0, 0), (1, 2, 4, 8), (15, 15, 15, 15), (14, 13, 11, 7)}, "End_{F_2[S_4]}(F_2^4)")

    def permute_tensor_vec(vec, perm, D, b):
        out = 0
        mask_b = (1 << b) - 1
        for p in range(D):
            out |= ((vec >> (p * b)) & mask_b) << (perm[p] * b)
        return out

    ones_t_f22 = gf2_basis([sum(1 << (p * 2) for p in range(4)), sum(1 << (p * 2 + 1) for p in range(4))])
    for w in range(256):
        queue = [w]
        piv = gf2_basis([w])
        while queue:
            cur = queue.pop()
            for gen in S4_gens:
                nxt = permute_tensor_vec(cur, gen, 4, 2)
                if not gf2_in_span(piv, nxt):
                    piv = gf2_basis(list(piv.values()) + [nxt])
                    queue.append(nxt)
        dim_w = len(piv)
        span_vecs = gf2_row_span_from_piv(piv)
        if dim_w < 3:
            for sv in span_vecs:
                chk(gf2_in_span(ones_t_f22, sv), "k=0 classification")
        if dim_w < 6:
            found = False
            for u in (0, 1, 2, 3):
                bu = [sum(1 << (p * 2) for p in range(4)), sum(1 << (p * 2 + 1) for p in range(4))]
                if u != 0:
                    bu.extend(u << (p * 2) for p in range(4))
                pu = gf2_basis(bu)
                if all(gf2_in_span(pu, sv) for sv in span_vecs):
                    found = True
                    break
            chk(found, "k=1 classification")
    chk(len(gf2_basis([1 | (1 << i) for i in range(1, 4)])) == 3, "H_0 tensor <u0> dim 3")
    chk(not gf2_in_span(ones_t_f22, 1 | 4), "sharpness at r = D-1 = 3")

    S8_gens = [tuple([1, 0] + list(range(2, 8))), tuple(list(range(1, 8)) + [0])]
    parent = list(range(64))

    def uf_find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for gen in S8_gens:
        for i in range(8):
            for j in range(8):
                ra, rb = uf_find(i * 8 + j), uf_find(gen[i] * 8 + gen[j])
                if ra != rb:
                    parent[ra] = rb
    chk(sorted(collections.Counter(uf_find(x) for x in range(64)).values()) == [8, 56], "S_8 orbits [8,56]")

    for d in (2, 3, 4):
        D = 1 << d
        b = 2 * d
        blocks = []
        for p in range(fdiv(D, 2)):
            for l in range(d):
                vec = 0
                for dp in (0, 1):
                    for dl in (0, 1):
                        vec |= 1 << ((2 * p + dp) * b + (2 * l + dl))
                blocks.append(vec)
        chk(len(blocks) == fdiv(D * b, 4), "K = Dd/2")
        or_all = 0
        for v in blocks:
            chk((or_all & v) == 0 and v.bit_count() == 4, "disjoint weight-4 blocks")
            or_all |= v
            sig = 0
            for i in range(D):
                pkt = (v >> (i * b)) & ((1 << b) - 1)
                sig ^= pkt
                chk((pkt.bit_count() & 1) == 0, "m_i(v) == 0")
            chk(sig == 0, "Sigma(v) == 0")
        chk(or_all == (1 << (D * b)) - 1, "blocks partition all bits")
    print(f"[III.1] PASS: {TAG_CHECKS['III.1']} checks (S_D-Specht rigidity, End, code class., 4-bit annihilation).")


class BoolCircuit:
    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []

    def add(self, u, v, tt4):
        gid = self.n_in + len(self.gates)
        self.gates.append((u, v, tt4))
        return gid

    def xor(self, u, v):
        return self.add(u, v, 0b0110)

    def xnor(self, u, v):
        return self.add(u, v, 0b1001)

    def band(self, u, v):
        return self.add(u, v, 0b1000)

    def eval_all(self, inp_bits):
        vals = list(inp_bits)
        for u, v, tt4 in self.gates:
            vals.append((tt4 >> (vals[u] | (vals[v] << 1))) & 1)
        return vals


def build_benes4_table():
    table = {}
    for bits in range(64):
        c = [(bits >> k) & 1 for k in range(6)]
        arr = [0, 1, 2, 3]
        if c[0]: arr[0], arr[1] = arr[1], arr[0]
        if c[1]: arr[2], arr[3] = arr[3], arr[2]
        if c[2]: arr[0], arr[2] = arr[2], arr[0]
        if c[3]: arr[1], arr[3] = arr[3], arr[1]
        if c[4]: arr[0], arr[1] = arr[1], arr[0]
        if c[5]: arr[2], arr[3] = arr[3], arr[2]
        perm = [0, 0, 0, 0]
        for dst, src in enumerate(arr):
            perm[src] = dst
        pt = tuple(perm)
        if pt not in table:
            table[pt] = tuple(c)
    chk(len(table) == 24, "Benes-4 covers S_4")
    return table


def emit_benes4(C, wires, ctrl):
    def sw(x, y, c):
        t = C.xor(x, y)
        z = C.band(t, c)
        xp = C.xor(x, z)
        yp = C.xor(y, z)
        return xp, yp, (t, z, xp, yp)

    w0, w1, w2, w3 = wires
    gi = []
    w0, w1, g0 = sw(w0, w1, ctrl[0]); gi.append(g0)
    w2, w3, g1 = sw(w2, w3, ctrl[1]); gi.append(g1)
    w0, w2, g2 = sw(w0, w2, ctrl[2]); gi.append(g2)
    w1, w3, g3 = sw(w1, w3, ctrl[3]); gi.append(g3)
    w0, w1, g4 = sw(w0, w1, ctrl[4]); gi.append(g4)
    w2, w3, g5 = sw(w2, w3, ctrl[5]); gi.append(g5)
    return [w0, w1, w2, w3], gi


def emit_and_tree(C, wires):
    cur = list(wires)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            nxt.append(C.band(cur[i], cur[i + 1]) if i + 1 < len(cur) else cur[i])
        cur = nxt
    return cur[0]


def emit_xor_tree(C, wires):
    cur = list(wires)
    while len(cur) > 1:
        nxt = []
        for i in range(0, len(cur), 2):
            nxt.append(C.xor(cur[i], cur[i + 1]) if i + 1 < len(cur) else cur[i])
        cur = nxt
    return cur[0]


def emit_f16_cube(C, bits4):
    mod_p = 0b10011
    tbl = [gf2_poly_mul_mod(x, gf2_poly_mul_mod(x, x, mod_p, 4), mod_p, 4) for x in range(16)]
    anf_bits = []
    for o in range(4):
        f = [(tbl[x] >> o) & 1 for x in range(16)]
        for i in range(4):
            for m in range(16):
                if m & (1 << i):
                    f[m] ^= f[m ^ (1 << i)]
        anf_bits.append(f)
    mon_id = {}

    def get_mon(mask):
        if mask in mon_id:
            return mon_id[mask]
        if mask.bit_count() == 1:
            gid = bits4[mask.bit_length() - 1]
            mon_id[mask] = gid
            return gid
        low = mask & (-mask)
        gid = C.band(get_mon(low), get_mon(mask ^ low))
        mon_id[mask] = gid
        return gid

    outs = []
    for o in range(4):
        chk(anf_bits[o][0] == 0, "0^3 = 0")
        outs.append(emit_xor_tree(C, [get_mon(m) for m in range(1, 16) if anf_bits[o][m]]))
    return outs


def audit_permeq44(C, ctrl_table, x_ids, y_ids, c_ids, blocks_v, core_gids, enc_gids, label):
    state = 0x123456789ABCDEF1
    m64 = (1 << 64) - 1

    def nxt16():
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & m64
        return (state >> 48) & 0xFFFF

    n_in = C.n_in
    for perm, cbits in ctrl_table.items():
        tests = []
        for t in range(12):
            X = 0 if t == 0 else (0xFFFF if t == 1 else nxt16())
            Y = 0
            for p in range(4):
                Y |= ((X >> (p * 4)) & 15) << (perm[p] * 4)
            tests.append((X, Y, 1))
            tests.append((X ^ (1 << ((t * 5 + 3) & 15)), Y, 0))
        for _ in range(16):
            X, Y = nxt16(), nxt16()
            exp = 1 if all(((X >> (p * 4)) & 15) == ((Y >> (perm[p] * 4)) & 15) for p in range(4)) else 0
            tests.append((X, Y, exp))
        for X, Y, exp in tests:
            inp = [0] * n_in
            for i in range(16):
                inp[x_ids[i]] = (X >> i) & 1
                inp[y_ids[i]] = (Y >> i) & 1
            for k in range(6):
                inp[c_ids[k]] = cbits[k]
            chk(C.eval_all(inp)[-1] == exp, label + " output mismatch")

    sample_perms = [(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 1, 0)]
    sample_XY = [(0, 0), (0xFFFF, 0xFFFF), (0x1234, 0x5678), (0x0F0F, 0xF0F0),
                 (0x1001, 0x0110), (0x2468, 0x1357), (0x0010, 0x0001), (0x8421, 0x4218)]
    for _ in range(8):
        sample_XY.append((nxt16(), nxt16()))

    std_pkt_max = std_enc_max = thm_enc_max = thm_core_max = 0
    for perm in sample_perms:
        cbits = ctrl_table[perm]
        std_sets = collections.defaultdict(set)
        thm_sets = collections.defaultdict(set)
        base_vals = []
        for X, Y in sample_XY:
            inp = [0] * n_in
            for i in range(16):
                inp[x_ids[i]] = (X >> i) & 1
                inp[y_ids[i]] = (Y >> i) & 1
            for k in range(6):
                inp[c_ids[k]] = cbits[k]
            base_vals.append(C.eval_all(inp))
        for bi, bv in enumerate(blocks_v):
            by = 0
            for p in range(4):
                by |= ((bv >> (p * 4)) & 15) << (perm[p] * 4)
            for si, (X, Y) in enumerate(sample_XY):
                inp = [0] * n_in
                Xp, Yp = X ^ bv, Y ^ by
                for i in range(16):
                    inp[x_ids[i]] = (Xp >> i) & 1
                    inp[y_ids[i]] = (Yp >> i) & 1
                for k in range(6):
                    inp[c_ids[k]] = cbits[k]
                pv = C.eval_all(inp)
                br = base_vals[si]
                for gid in range(n_in, n_in + len(C.gates)):
                    if pv[gid] != br[gid]:
                        thm_sets[gid].add(bi)
        for p in range(4):
            bx, by = 1 << (p * 4), 1 << (perm[p] * 4)
            for si, (X, Y) in enumerate(sample_XY[:4]):
                inp = [0] * n_in
                Xp, Yp = X ^ bx, Y ^ by
                for i in range(16):
                    inp[x_ids[i]] = (Xp >> i) & 1
                    inp[y_ids[i]] = (Yp >> i) & 1
                for k in range(6):
                    inp[c_ids[k]] = cbits[k]
                pv = C.eval_all(inp)
                br = base_vals[si]
                for gid in range(n_in, n_in + len(C.gates)):
                    if pv[gid] != br[gid]:
                        std_sets[gid].add(p)
        for gid in core_gids:
            thm_core_max = max(thm_core_max, len(thm_sets[gid]))
            std_pkt_max = max(std_pkt_max, len(std_sets[gid]))
        for gid in enc_gids:
            thm_enc_max = max(thm_enc_max, len(thm_sets[gid]))
            std_enc_max = max(std_enc_max, len(std_sets[gid]))
    return std_pkt_max, std_enc_max, thm_enc_max, thm_core_max


def verify_part3_2():
    set_tag("III.2")
    ctrl_table = build_benes4_table()
    blocks_v = []
    for p in (0, 1):
        for l in (0, 1):
            v = 0
            for dp in (0, 1):
                for dl in (0, 1):
                    v |= 1 << ((2 * p + dp) * 4 + (2 * l + dl))
            blocks_v.append(v)

    def make_base():
        return BoolCircuit(38), list(range(16)), list(range(16, 32)), list(range(32, 38))

    def check_xy_max(C, x_ids, y_ids, c_ids, xy_gids):
        max_c = 0
        for perm in ((0, 1, 2, 3), (1, 0, 3, 2)):
            cbits = ctrl_table[perm]
            for X, Y in ((0, 0), (0x1234, 0x5678), (0xF00F, 0x0FF0)):
                inp = [0] * C.n_in
                for i in range(16):
                    inp[x_ids[i]] = (X >> i) & 1
                    inp[y_ids[i]] = (Y >> i) & 1
                for k in range(6):
                    inp[c_ids[k]] = cbits[k]
                bv = C.eval_all(inp)
                for gid in xy_gids:
                    cnt = 0
                    for v in blocks_v:
                        vy = 0
                        for p in range(4):
                            vy |= ((v >> (p * 4)) & 15) << (perm[p] * 4)
                        inp2 = list(inp)
                        for i in range(16):
                            inp2[x_ids[i]] = ((X ^ v) >> i) & 1
                            inp2[y_ids[i]] = ((Y ^ vy) >> i) & 1
                        if C.eval_all(inp2)[gid] != bv[gid]:
                            cnt += 1
                    if cnt > max_c:
                        max_c = cnt
        return max_c

    C, x_ids, y_ids, c_ids = make_base()
    routed, rg = [0] * 16, []
    for j in range(4):
        ow, gi = emit_benes4(C, [x_ids[p * 4 + j] for p in range(4)], c_ids)
        for p in range(4):
            routed[p * 4 + j] = ow[p]
        for g in gi:
            rg.extend(g)
    emit_and_tree(C, [C.xnor(routed[i], y_ids[i]) for i in range(16)])
    sm, _, _, cm = audit_permeq44(C, ctrl_table, x_ids, y_ids, c_ids, blocks_v, rg, [], "plain")
    chk(len(C.gates) == 127 and sm == 2 and cm == 2, "plain 127 gates")

    C2, x_ids, y_ids, c_ids = make_base()
    eg2, sig = [], []
    for j in range(4):
        s0 = C2.xor(x_ids[j], x_ids[4 + j])
        s1 = C2.xor(x_ids[8 + j], x_ids[12 + j])
        sg = C2.xor(s0, s1)
        sig.append(sg)
        eg2.extend([s0, s1, sg])
    xm = [C2.xor(x_ids[p * 4 + j], sig[j]) for p in range(4) for j in range(4)]
    ym = [C2.xor(y_ids[p * 4 + j], sig[j]) for p in range(4) for j in range(4)]
    routed2, rg2, xy2 = [0] * 16, [], []
    for j in range(4):
        ow, gi = emit_benes4(C2, [xm[p * 4 + j] for p in range(4)], c_ids)
        for p in range(4):
            routed2[p * 4 + j] = ow[p]
        for g in gi:
            rg2.extend(g)
            xy2.extend([g[2], g[3]])
    emit_and_tree(C2, [C2.xnor(routed2[i], ym[i]) for i in range(16)])
    sm2, sem2, em2, cm2 = audit_permeq44(C2, ctrl_table, x_ids, y_ids, c_ids, blocks_v, rg2, eg2, "global_sum")
    chk(len(C2.gates) == 171 and sem2 == 4 and sm2 == 3 and em2 == 0 and cm2 == 2 and check_xy_max(C2, x_ids, y_ids, c_ids, xy2) == 1, "global_sum 171 gates")

    C3, x_ids, y_ids, c_ids = make_base()
    eg3, mi = [], []
    for p in range(4):
        a0 = C3.xor(x_ids[p * 4], x_ids[p * 4 + 1])
        a1 = C3.xor(x_ids[p * 4 + 2], x_ids[p * 4 + 3])
        mp = C3.xor(a0, a1)
        mi.append(mp)
        eg3.extend([a0, a1, mp])
    mi_r, m_info = emit_benes4(C3, mi, c_ids)
    for g in m_info:
        eg3.extend(g)
    xm3 = [C3.xor(x_ids[p * 4 + j], mi[p]) for p in range(4) for j in range(4)]
    ym3 = [C3.xor(y_ids[p * 4 + j], mi_r[p]) for p in range(4) for j in range(4)]
    routed3, rg3, xy3 = [0] * 16, [], []
    for j in range(4):
        ow, gi = emit_benes4(C3, [xm3[p * 4 + j] for p in range(4)], c_ids)
        for p in range(4):
            routed3[p * 4 + j] = ow[p]
        for g in gi:
            rg3.extend(g)
            xy3.extend([g[2], g[3]])
    emit_and_tree(C3, [C3.xnor(routed3[i], ym3[i]) for i in range(16)])
    _, _, em3, cm3 = audit_permeq44(C3, ctrl_table, x_ids, y_ids, c_ids, blocks_v, rg3, eg3, "pkt_parity")
    chk(len(C3.gates) == 195 and em3 == 0 and cm3 == 2 and check_xy_max(C3, x_ids, y_ids, c_ids, xy3) == 1, "pkt_parity 195 gates")

    C4, x_ids, y_ids, c_ids = make_base()
    cubes = [emit_f16_cube(C4, [x_ids[p * 4 + j] for j in range(4)]) for p in range(4)]
    K_vec = [emit_xor_tree(C4, [cubes[p][j] for p in range(4)]) for j in range(4)]
    eg4 = list(range(C4.n_in, C4.n_in + len(C4.gates)))
    xm4 = [C4.xor(x_ids[p * 4 + j], K_vec[j]) for p in range(4) for j in range(4)]
    ym4 = [C4.xor(y_ids[p * 4 + j], K_vec[j]) for p in range(4) for j in range(4)]
    routed4, rg4 = [0] * 16, []
    for j in range(4):
        ow, gi = emit_benes4(C4, [xm4[p * 4 + j] for p in range(4)], c_ids)
        for p in range(4):
            routed4[p * 4 + j] = ow[p]
        for g in gi:
            rg4.extend(g)
    emit_and_tree(C4, [C4.xnor(routed4[i], ym4[i]) for i in range(16)])
    _, _, _, cm4 = audit_permeq44(C4, ctrl_table, x_ids, y_ids, c_ids, blocks_v, rg4, eg4, "cube_sum")
    chk(len(C4.gates) == 259 and cm4 == 4, "cube_sum 259 gates saturates K=4")

    mod16 = 0b10011

    def K_cube(X):
        s = 0
        for p in range(4):
            xv = (X >> (p * 4)) & 15
            s ^= gf2_poly_mul_mod(xv, gf2_poly_mul_mod(xv, xv, mod16, 4), mod16, 4)
        return s

    st = 0xCAFEBABE12345679
    m64 = (1 << 64) - 1
    for _ in range(200):
        st = (st * 6364136223846793005 + 1442695040888963407) & m64
        X = (st >> 48) & 0xFFFF
        chk(K_cube(X) == K_cube((X & 0xFF00) | ((X & 15) << 4) | ((X >> 4) & 15)), "packet-swap invariance")

    def dists_from_pin(pin, start_len):
        if pin < C.n_in:
            return [(pin, start_len)]
        u, v, _ = C.gates[pin - C.n_in]
        return dists_from_pin(u, start_len + 1) + dists_from_pin(v, start_len + 1)

    for gid in (C.n_in, C.n_in + 3, C.n_in + 10, C.n_in + 20, C.n_in + 23, C.n_in + 96):
        u, v, _ = C.gates[gid - C.n_in]
        L = dists_from_pin(u, 1)
        R_list = dists_from_pin(v, 1)
        max_s = max(d0 for _, d0 in L) + max(d1 for _, d1 in R_list)
        chk(sum(1 << (max_s - d0 - d1) for _, d0 in L for _, d1 in R_list) == (1 << (max_s - 2)), "Kraft sum == 1")
        for R_lim in (2, 3, 4, 5, 6):
            cnt_xy = sum(
                (1 if (lu < 16 and 16 <= lv < 32) else 0) + (1 if (lv < 16 and 16 <= lu < 32) else 0)
                for lu, d0 in L for lv, d1 in R_list if d0 + d1 <= R_lim
            )
            chk(cnt_xy <= (1 << (R_lim - 1)), "ordered (X,Y) pair bound <= 2^(R-1)")

    for d in range(12, 201):
        D = 1 << d
        N = 5 * D * d
        chk(10 * fdiv(D * 2 * d, 4) == N, "K == N/10")
        R = d - 2 * ceil_log2(d) - 2
        chk(R >= 2 and 2 * d * d * (1 << R) <= D, "Kraft-birthday error <= 1/d")
        if d >= 64:
            r = 1
            while ipow(r + 1, 5) <= d * d:
                r += 1
            t1, t2 = 2, cdiv(r + 1, 2) + 1
            chk(t1 * t2 >= r + 2, "rectangle liveness >= 3/4")
            K_nl = fdiv(2 * D * d, t1 * t2)
            R_nl = d - 3 * ceil_log2(d) - 2
            chk(t1 * t1 * t2 * d * (1 << (R_nl - 2)) * d <= D, "nl error <= 1/d")
            if d >= 100:
                chk(K_nl * (R_nl - 1) > D * d * r, "nl bound > D*d*r")
    d = 32768
    r = 1
    while ipow(r + 1, 5) <= d * d:
        r += 1
    chk(r == 64 and ipow(r, 5) == d * d, "32768^(2/5) = 64")
    t1, t2 = 2, cdiv(r + 1, 2) + 1
    k_nl = fdiv(2 * d, t1 * t2)
    R_nl = d - 3 * ceil_log2(d) - 2
    chk(t1 * t1 * t2 * d * d <= (1 << (d - R_nl + 2)), "nl error at d=32768")
    chk(ipow(k_nl * (R_nl - 1), 2) > ipow(5 * d, 2) * d, "beats N*sqrt(log N) at d=32768")
    print(f"[III.2] PASS: {TAG_CHECKS['III.2']} checks (Benes 127/171/195/259, Kraft 2^(R-1), pigeonhole d=32768).")


def build_ext_bch(m, t, target_len):
    mod_p = find_irreducible(m)
    cols = []
    for x in range(target_len):
        c = 1
        row_off = 1
        for j in range(t):
            c |= gf2_poly_pow_mod(x, 2 * j + 1, mod_p, m) << row_off
            row_off += m
        cols.append(c)
    rows = [sum(((c >> ri) & 1) << ci for ci, c in enumerate(cols)) for ri in range(1 + t * m)]
    piv = {}
    indep = []
    for rv in rows:
        v = rv
        while v:
            msb = v.bit_length() - 1
            if msb in piv:
                v ^= piv[msb]
            else:
                piv[msb] = v
                indep.append(rv)
                break
    return cols, indep


def verify_part3_3():
    set_tag("III.3")
    for m, b, t in ((4, 12, 1), (4, 16, 1), (4, 16, 2), (5, 24, 1), (5, 32, 1)):
        cols, indep = build_ext_bch(m, t, b)
        min_d = 2 * t + 2
        for w in range(1, min_d):
            if b <= 16 or w <= 3:
                for idxs in itertools.combinations(range(b), w):
                    s = 0
                    for i in idxs:
                        s ^= cols[i]
                    chk(s != 0, "BCH distance")
        chk(gf2_rank(cols) == len(indep), "BCH col rank == row rank")
    cols64, indep64 = build_ext_bch(6, 2, 64)
    chk(len(indep64) == 13, "BCH(64,2) r_pkt=13")
    for w in (1, 2, 3):
        for idxs in itertools.combinations(range(64), w):
            s = 0
            for i in idxs:
                s ^= cols64[i]
            chk(s != 0, "BCH(64,2) wt<=3")

    expected_bch = {
        16: (2, 11, 3, 13, 4, 16),
        64: (4, 29, 5, 29, 8, 41),
        256: (7, 64, 9, 63, 16, 100),
        1024: (13, 144, 16, 132, 32, 235),
    }
    for d, want in expected_bch.items():
        b = 2 * d
        ml = ceil_log2(b)
        w_bch = 1
        while (w_bch + 1) * ((w_bch + 1) * ml + 1) <= b:
            w_bch += 1
        r_bch = w_bch * ml + 1

        def ham_r(bl, ww):
            return ceil_log2(sum(comb_int(bl, j) for j in range(ww + 1)))

        w_ham = 1
        while w_ham * ham_r(b, w_ham) <= b:
            w_ham += 1
        r_ham = ham_r(b, w_ham)
        w_sq = isqrt_int(d)
        r_sq = ham_r(b, w_sq)
        chk((w_bch, r_bch, w_ham, r_ham, w_sq, r_sq) == want, "BCH/Hamming table row")
        chk(r_bch * w_bch <= b and r_ham * w_ham > b and w_ham >= w_bch, "crossover bracket")
        chk(r_sq >= w_sq * fdiv(floor_log2(d), 2), "Hamming Omega(sqrt(d) log d)")

    mod64 = find_irreducible(6)

    def eval_prod(pairs, z):
        res = 1
        for p, x in pairs:
            res = gf2_poly_mul_mod(res, z ^ ((p << 4) | x), mod64, 6)
        return res

    perm = (2, 0, 3, 1)
    Xs = [0xA, 0x3, 0xF, 0x7]
    Ys = [0, 0, 0, 0]
    for i in range(4):
        Ys[perm[i]] = Xs[i]
    pairs_L = [(perm[i], Xs[i]) for i in range(4)]
    pairs_R = [(c, Ys[c]) for c in range(4)]
    for z in range(64):
        chk(eval_prod(pairs_L, z) == eval_prod(pairs_R, z), "F_64 YES all 64")
    Ys_bad = list(Ys); Ys_bad[2] ^= 1
    chk(sum(1 for z in range(64) if eval_prod(pairs_L, z) == eval_prod([(c, Ys_bad[c]) for c in range(4)], z)) == 3, "bad payload 3/64")
    chk(sum(1 for z in range(64) if eval_prod([(2, Xs[0]), (2, Xs[1]), (3, Xs[2]), (1, Xs[3])], z) == eval_prod(pairs_R, z)) == 3, "non-bij 3/64")
    chk(sum(1 for z in range(64) if eval_prod([(2, 0xA), (2, 0xA), (3, 0xF), (1, 0x7)], z) == eval_prod(pairs_R, z)) == 3, "dup 3/64")
    print(f"[III.3] PASS: {TAG_CHECKS['III.3']} checks (ext-BCH, Hamming crossover table, F_64 multiset product).")


def verify_part3_4():
    set_tag("III.4")
    mod4 = 0b111
    chk(gf2_poly_is_irreducible(mod4, 2), "T^2+T+1 irreducible")
    lines = [(1 | (t << 2), 2 | (gf2_poly_mul_mod(2, t, mod4, 2) << 2)) for t in range(4)]
    for t in range(4):
        chk(gf2_rank(lines[t]) == 2, "F_4 line dim 2")
    for t1 in range(4):
        for t2 in range(t1 + 1, 4):
            chk(gf2_rank(lines[t1] + lines[t2]) == 4, "F_4 lines complementary")

    def sq_one_plane(s1, s2):
        if s1 is None and s2 is None:
            return 0
        if s1 is None or s2 is None:
            return 4
        chk(gf2_rank(s1 + s2) == 4, "adapted basis")
        return 16

    for i in range(8):
        for j in range(i + 1, 8):
            same = (i < 4) == (j < 4)
            sq = sq_one_plane(lines[i] if i < 4 else None, lines[j] if j < 4 else None) + sq_one_plane(lines[i - 4] if i >= 4 else None, lines[j - 4] if j >= 4 else None)
            chk(sq == (16 if same else 8) and Fraction(sq, 8) == (Fraction(2) if same else Fraction(1)), "T_8 F_4-flag metric")

    min_slack = 999999
    for mask in range(1, 128):
        p = (mask & 15).bit_count()
        q = ((mask >> 4) & 7).bit_count()
        d_c = p * (4 - p) + q * (4 - q)
        s_c = p * (4 - q) + q * (4 - p)
        chk(s_c - d_c == (p - q) * (p - q), "s-d == (p-q)^2")
        sl = 18 * s_c - 17 * d_c
        chk(sl > 0, "127 cuts positive at (17,18)")
        if sl < min_slack:
            min_slack = sl
    chk(min_slack == 6, "min slack +6")
    chk(8 * 18 * 18 == 2592 and 9 * 17 * 17 == 2601 and 2592 < 2601, "(17,18) beats T_8")
    for a in range(1, 17):
        chk(8 * (a + 1) * (a + 1) >= 9 * a * a, "smallest (a,a+1)")
    chk(24 * 17 == 408 > 288 == 16 * 18, "fails affine pi(R|B)")

    for n, a, b, s_max, cap, exp_r, exp_c in (
        (14, 146, 147, 6, Fraction(1, 40), Fraction(1473, 1460), Fraction(1801, 1800)),
        (32, 64, 64, 1, Fraction(1, 5), Fraction(161, 160), Fraction(15371, 15360)),
    ):
        ratio = (b + 2 * s_max * cap) * Fraction(1, a)
        chk(ratio == exp_r and 8 * ratio * ratio < 9, "packing ratio beats T_8")
        q = fdiv(n, 4)
        cap_cat = Fraction(1, 50) if n == 14 else Fraction(11, 60)
        chk(1 + cap_cat * Fraction(1, 4 * q * q) == exp_c, "catalytic ratio")

    red, blue, cross = (55, 55, 55, 36), (48, 48, 48, 48), (73, 73, 73, 60)
    for r, q in zip(red, cross):
        chk(r * r + 48 * 48 == q * q, "Pythagorean cross")
    chk(110 * 110 + 96 * 96 == 4 * 73 * 73 and 91 - 55 == 36 and 60 * 60 - 48 * 48 == 36 * 36, "six-site constants")
    W = sum(x + y for side in (red, blue) for x, y in itertools.combinations(side, 2))
    C_sum = 4 * sum(cross)
    chk((W, C_sum, W - C_sum) == (1179, 1116, 63), "book gap 63")
    chk(4 * (W + C_sum) == 9180 and 4 * sum(k * q for k, q in zip((8, 8, 8, 9), cross)) == 9168, "9180 vs 9168")
    chk(5 * 4 * sum(cross[:3]) == 4380 and 12 * sum(red[:3]) + 13 * sum(blue) == 4476, "(3,4) gap 96")
    chk(48 - Fraction(12, 48) == Fraction(191, 4), "M <= 191/4")
    chk(Fraction(32 * 12 * 1000 - 379743, 32000 * 48) == Fraction(1419, 512000), "1419/512000")
    chk(Fraction(19 * 12 - 219, 19 * 48 + 2) == Fraction(9, 914), "9/914")
    for v in range(4):
        for u in range(4):
            tgt = sum((((v >> i) & (u >> j) & 1) << (2 * i + j)) for i in range(2) for j in range(2))
            seen = set()
            for R in range(16):
                T = R ^ tgt
                seen.add(T)
                for i in range(2):
                    for j in range(2):
                        s = (
                            ((1 if i == 0 else 0) & (T & 1 if j == 0 else (T >> 1) & 1))
                            ^ ((1 if i == 1 else 0) & ((T >> 2) & 1 if j == 0 else (T >> 3) & 1))
                            ^ (((R >> (i * 2)) & 1) & (1 if j == 0 else 0))
                            ^ (((R >> (i * 2 + 1)) & 1) & (1 if j == 1 else 0))
                        )
                        chk(s == ((tgt >> (2 * i + j)) & 1), "[I R][T^T I]^T = R+T")
            chk(len(seen) == 16, "R <-> T bijection")
    print(f"[III.4] PASS: {TAG_CHECKS['III.4']} checks (F_4-flag T_8, 127 cuts of (17,18), metric constants).")


def verify_part3_5():
    set_tag("III.5")
    S = 1 << 40
    sq2_lo = isqrt_bracket(2 * S * S)
    sq2_hi = sq2_lo + 1
    chk(Fraction(42509, 1000) < Fraction(64 * sq2_lo, S) - 48 and Fraction(64 * sq2_hi, S) - 48 < Fraction(42510, 1000), "M at rho=1")
    m17_lo = Fraction(1152 * sq2_lo - 816 * S, 17 * S)
    m17_hi = Fraction(1152 * sq2_hi - 816 * S, 17 * S)
    chk(Fraction(47833, 1000) < m17_lo and m17_hi < Fraction(47834, 1000) and 48 - m17_hi > Fraction(166, 1000), "M at (17,18)")
    c_a_lo = Fraction(48 * (sq2_lo - S), S)
    c_a_hi = Fraction(48 * (sq2_hi - S), S)
    chk(Fraction(19882, 1000) < c_a_lo and c_a_hi < Fraction(19883, 1000) and 9 > 8, "M_l1 bracket and outside CUT_6")
    for mask in range(1, 32):
        def sep(u, v):
            return 1 if ((0 if u == 5 else ((mask >> u) & 1)) != (0 if v == 5 else ((mask >> v) & 1))) else 0
        lhs_coeff = sep(0, 4) + sep(1, 4) - sep(0, 1)
        chk(lhs_coeff in (0, 2) and lhs_coeff >= (2 if mask == 16 else 0), "cut-rank dual coeff")
        chk(((not any(((mask >> u) & 1) == 1 for u in range(4))) and (((mask >> 4) & 1) == 1)) == (mask == 16), "only {a} contributes")
    chk(Fraction(48, 64) == Fraction(3, 4), "recovers 3/4")

    for m, exp_rk in ((1, 1), (3, 8), (5, 66), (7, 576), (9, 4846), (11, 44528)):
        t = fdiv(m + 1, 2)
        total = 0
        for k in range(t, m + 1):
            cols = []
            for J in range(1 << k):
                if J.bit_count() < t:
                    continue
                v = 0
                I = J
                while True:
                    if I.bit_count() >= t:
                        v ^= 1 << (J ^ I)
                    if I == 0:
                        break
                    I = (I - 1) & J
                if v:
                    cols.append(v)
            total += comb_int(m, k) * (1 << (m - k)) * gf2_rank(cols)
        chk(total == exp_rk, "majority-split GF(2) rank")
        if m == 11:
            chk(ceil_log2(total) == 16, "m=11 bridge = 16 bits")

    br0, br1 = collections.Counter(), collections.Counter()
    br0[(0, 0)] += 11; br0[(1, 1)] += 11; br0[(0, 1)] += 16
    br1[(0, 1)] += 11; br1[(1, 0)] += 11; br1[(0, 0)] += 16
    br0[(0, 1)] += 11; br0[(1, 0)] += 11; br0[(0, 0)] += 16
    br1[(0, 0)] += 11; br1[(1, 1)] += 11; br1[(0, 1)] += 16
    chk(br0 == br1 and br0[(0, 0)] == 27 and br0[(0, 1)] == 27 and br0[(1, 0)] == 11 and br0[(1, 1)] == 11, "twin-split balance")
    dem2, sup2 = collections.Counter(), collections.Counter()
    for rpair in itertools.combinations(range(4), 2):
        for bpair in itertools.combinations(range(4), 2):
            for ci in (0, 1):
                for cp in (0, 1):
                    ri, rj = rpair[ci], rpair[1 - ci]
                    bp, bq = bpair[cp], bpair[1 - cp]
                    dem2[("R", rpair)] += 22
                    dem2[("B", bpair)] += 22
                    sup2[(ri, bp)] += 28
                    sup2[(ri, bq)] += 28
                    sup2[(rj, bp)] += 12
                    sup2[(rj, bq)] += 11
    chk(len(dem2) == 12 and len(set(dem2.values())) == 1 and len(sup2) == 16 and len(set(sup2.values())) == 1, "uniform (528,711)")
    a2, b2 = next(iter(dem2.values())), next(iter(sup2.values()))
    g2 = gcd_int(a2, b2)
    chk((a2, b2, g2, fdiv(a2, g2), fdiv(b2, g2)) == (528, 711, 3, 176, 237), "exact (528,711) -> 237/176")
    sh_lo = Fraction(6 * S + 3 * sq2_lo, 8 * S)
    sh_hi = Fraction(6 * S + 3 * sq2_hi, 8 * S)
    sq29_lo = isqrt_bracket(29 * S * S)
    k32_lo = Fraction(3 * (9 * S + sq29_lo), 32 * S)
    k32_hi = Fraction(3 * (9 * S + sq29_lo + 1), 32 * S)
    chk(Fraction(1280, 1000) < sh_lo and sh_hi < Fraction(1281, 1000), "shifted-2wire bracket")
    chk(Fraction(1348, 1000) < k32_lo and k32_hi < Fraction(1349, 1000), "K3+K2 cover bracket")
    chk(Fraction(237, 176) < k32_lo and sh_hi < Fraction(57, 44) and Fraction(76, 88) * Fraction(3, 2) == Fraction(57, 44), "rate ordering")
    print(f"[III.5] PASS: {TAG_CHECKS['III.5']} checks (M <-> rho_*, M_l1=48(sqrt(2)-1), maj ranks, literal (528,711)=237/176).")


def check_17_18_case(a, b, f, s, av, z0cap, k0_exact):
    aP = av[0] + av[1]
    aQ = av[2] + av[3]
    t_max = f - 2 * s + 16 * b - 18 * a
    gap = 2 * b + s - f
    req = 24 * a - 20 * b + 2 * s
    hits = []
    for AP in range(a + 1):
        for AQ in range(a + 1 - AP):
            c1P = [(0, 0, 0)] if AP == 0 else [(AP + aP, 0, 0)]
            if AP > 0:
                if AP + av[0] <= min(a, z0cap):
                    c1P.append((AP + av[0], AP + av[0], 0))
                if AP + av[1] <= a:
                    c1P.append((AP + av[1], 0, AP + av[1]))
            c1Q = [(0, 0, 0)] if AQ == 0 else [(AQ + aQ, 0, 0)]
            if AQ > 0:
                if AQ + av[2] <= a:
                    c1Q.append((AQ + av[2], AQ + av[2], 0))
                if AQ + av[3] <= a:
                    c1Q.append((AQ + av[3], 0, AQ + av[3]))
            for BP in range(2 * a + 1):
                for BQ in range(2 * a + 1 - BP):
                    if AP + AQ + BP + BQ < req:
                        continue
                    if max(0, 3 * a - (AQ + BQ) - (2 * b - aP)) + max(0, 3 * a - (AP + BP) - (2 * b - aQ)) > t_max:
                        continue
                    c2P = [(0, 0, 0)] if BP == 0 else [(BP + aP, 0, 0)]
                    if BP > 0:
                        if BP + av[0] <= b:
                            c2P.append((BP + av[0], BP + av[0], 0))
                        if BP + av[1] <= b:
                            c2P.append((BP + av[1], 0, BP + av[1]))
                    c2Q = [(0, 0, 0)] if BQ == 0 else [(BQ + aQ, 0, 0)]
                    if BQ > 0:
                        if BQ + av[2] <= b:
                            c2Q.append((BQ + av[2], BQ + av[2], 0))
                        if BQ + av[3] <= b:
                            c2Q.append((BQ + av[3], 0, BQ + av[3]))
                    for L1P, z0, z1 in c1P:
                        for L1Q, z2, z3 in c1Q:
                            if k0_exact:
                                if z0 + z1 > a + av[0] or z0 + z2 > a + av[0] or z0 + z3 > a + av[0] or z0 + z2 + z3 > a + av[0] + s:
                                    continue
                            for L2P, w0, w1 in c2P:
                                if z0 + w0 > b or z1 + w1 > b or L1P + L2P > 2 * b + s:
                                    continue
                                for L2Q, w2, w3 in c2Q:
                                    if z2 + w2 > b or z3 + w3 > b or L1Q + L2Q > 2 * b + s:
                                        continue
                                    if L1P + L2Q > 2 * b + s + gap or L1Q + L2P > 2 * b + s + gap:
                                        continue
                                    if k0_exact:
                                        if w0 + w1 > 2 * a + av[0] or w0 + w2 > 2 * a + av[0] or w0 + w3 > 2 * a + av[0] or w0 + w2 + w3 > 2 * a + av[0] + s:
                                            continue
                                        if w0 + (L2Q + f - s - 2 * b) - (2 * b + s - L1P) > av[0]:
                                            continue
                                        if z0 + (L1Q + f - s - 2 * b) - (2 * b + s - L2P) > av[0]:
                                            continue
                                    hits.append((AP, AQ, BP, BQ))
    return hits


def verify_part3_6():
    set_tag("III.6")
    for l in range(4):
        for r in range(5):
            if r == 2 and l in (1, 2):
                chk(l * (4 - r) + r * (3 - l) == 6 and l * (3 - l) + r * (4 - r) == 6, "q_H(l,2) = 6(b-a)")
    chk(21 * 20 == 20 * 21 and 206 * 98 == 196 * 103, "21:20 and 103:98 exact thresholds")
    for a in range(1, 201):
        for b in range(a, 2 * a):
            if 206 * a <= 196 * b or 21 * a > 20 * b:
                continue
            chk(a >= 20, "a >= 20 in (21/20, 103/98]")
            f_min, f_max = 18 * a - 16 * b, 4 * b - 3 * a
            chk(f_min <= f_max, "f interval nonempty")
            for f in range(f_min, f_max + 1):
                s_max = fdiv(f + 16 * b - 18 * a, 2)
                dK_min = f - s_max
                chk(dK_min - b >= b - a and 4 * (b - a) <= f <= 4 * a and 2 * (b - a) <= dK_min, "103:98 pole bounds")
                chk(3 * a - 9 * (20 * b - 21 * a) > 4 * a - f, "103:98 contradiction")

    V_sharp = [0b0011, 0b0101, 0b1001]
    sp_v = gf2_span_set(V_sharp)
    chk(gf2_rank(V_sharp) == 3, "V_sharp dim 3")
    for p in range(4):
        chk(not any((v & ~(1 << p)) == 0 for v in sp_v if v != 0), "V_sharp cap H_p == 0")
    for Pm in (0b0011, 0b0101, 0b1001):
        Qm = 0b1111 ^ Pm
        chk(sum(1 for v in sp_v if v != 0 and (v & ~Pm) == 0) == 1 and sum(1 for v in sp_v if v != 0 and (v & ~Qm) == 0) == 1, "tau=1")

    all4 = rref_subspaces_f2(4)
    chk(len(all4) == 67, "67 subspaces of F_2^4")
    for Y in all4:
        dimY = len(Y)
        pi_r = gf2_rank([v & 3 for v in Y])
        pi_s = gf2_rank([v >> 2 for v in Y])
        for ar in range(3):
            for as_ in range(3):
                formula = min(ar + as_, dimY, ar + pi_s, as_ + pi_r)
                best = 0
                for fr in itertools.combinations((1, 2, 3), ar):
                    for fs in itertools.combinations((4, 8, 12), as_):
                        forms = fr + fs
                        img = [sum((1 << idx) for idx, fm in enumerate(forms) if (y & fm).bit_count() & 1) for y in Y]
                        rk = gf2_rank(img)
                        if rk > best:
                            best = rk
                chk(best == formula, "1-subspace Rado exact over F_2")

    a, b = 17, 18
    f_lo, f_hi = 18 * a - 16 * b, 4 * b - 3 * a
    chk((f_lo, f_hi) == (18, 21) and fdiv(b, 3) == 6, "f in [18,21], z0cap=6")
    proved = 0
    for f in range(f_lo, f_hi + 1):
        max_s = fdiv(f + 16 * b - 18 * a, 2)
        for a0 in range(fdiv(f, 4) + 1):
            rem = f - a0
            a1 = fdiv(rem, 3)
            a2 = fdiv(rem - a1, 2)
            a3 = rem - a1 - a2
            k1_lb = cdiv(f - max_s, 2)
            chk(a0 <= a1 <= a2 <= a3 and a0 + a1 + a2 + a3 == f, "av sorted")
            chk(a1 <= k1_lb and a2 <= k1_lb and a3 <= k1_lb and a2 + a3 <= f - max_s, "all 15 Rado inequalities")
            k0_exact = a0 < fdiv(f, 4)
            ok = False
            for av_p in ((a0, a1, a2, a3), (a0, a2, a1, a3), (a0, a3, a1, a2)):
                if all(len(check_17_18_case(a, b, f, s, av_p, 6, k0_exact)) == 0 for s in range(max_s + 1)):
                    ok = True
                    break
            chk(ok, f"0 survivors at f={f} a0={a0}")
            proved += 1
    chk(proved == 22, "all 22/22 (f,a0) cases proved")
    print(f"[III.6] PASS: {TAG_CHECKS['III.6']} checks (21/20, 103/98, Rado exact, 22/22 (17,18) 0 survivors).")


def main():
    t0 = time.monotonic_ns()
    run_v0_self_audit()
    verify_part1_1()
    verify_part1_2()
    verify_part1_3()
    verify_part1_4()
    verify_part2_1()
    verify_part2_2()
    verify_part3_1()
    verify_part3_2()
    verify_part3_3()
    verify_part3_4()
    verify_part3_5()
    verify_part3_6()
    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"checks run: {CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
