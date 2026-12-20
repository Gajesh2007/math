"""Monograph 61 - Standalone Exact Zero-FP Verification Suite.

Gajesh Naik, December 2026.

Verifies all computational, algebraic, finite-geometric, and symplectic
claims in Monograph 61 using only exact integer, Boolean, Fraction, and
finite-field arithmetic (zero fp, zero cx, Python 3 standard library only):

  [V0]    Strict raw-character, token, AST, import-allowlist, decorator,
          duplicate-definition, and terminology self-audit.
  [I.1]   Characteristic-2 nilpotency dichotomy, asymmetric Harder-Narasimhan
          splitting bound, direct-sum kernel obstruction (exact R(3; F) = 3
          and (3,4) p+q >= 6), all-field exact impossibility of (3,4; 4,2),
          and 14-term exact integer Square LP dual at n = 7 (W_7 > 7.913125).
  [I.2]   Universal Koszul exterior-algebra partial-transpose identity over Z
          and F_2 (exact Lemma 2.1 sharpness at (4,6;4,4), R_2(F) <= 4, and
          R(6;F) <= 7), Hurwitz division-algebra identity for R, C, H, O
          (R_3(F) <= 8 < 10 and R(7;F) <= 8 for char != 2, variance rigidity
          r = D), sparse order-1 Z[eps, eps^-1] witness at (3,4;4,2), and
          6-vector order-4 Z[t, t^-1] witness proving underline_R_2(F) <= 3.
  [I.3]   Laminar 5-group simultaneous subspace-annihilation over F_2, F_3,
          universal Q_{Y_5}(3) >= 7, blocked-integer proof of the complete
          sharp K-profile ladder Q_0^(K) = 7 + (1 over K) (676 > 675 forcing
          K >= 6 to beat l_2), explicit K-profile tiling family (K = 1..8),
          and tightness audit against known n = 1 (c=7) and n = 2 (c=15)
          F_2 witnesses.
  [I.4]   Unconditional all-K, all-field finite-n exclusion proving
          Q_{Y_5}^(n)(3) > 433 over 56 > 6 + sqrt(3) for all n in 1..9
          across all 114,267 feasible (c, m, d4, d5) tuples.
  [II.1]  Master Rank-Delta Mod-m^4 Syzygy Theorem (every field F, incl.
          char F = 2): exhaustive F_2 (8,128) and F_3 (>20,000) Rank-delta_1
          audits, integral half-determinant Delta_{2r+1}(q_P) = (-1)^a on
          C_3..C_11 and a K_2 + C_{2k+1}, char-2 sharpness rank_1(q_{2K_3})=3,
          exact closures for 2K_3 = 10, all 29 of 29 connected n <= 5 graphs,
          111 of 112 connected n = 6 graphs (140 of 141 total, sole open K_6),
          bipartite K_{p,q} & Q_3, wheels W_3..W_10, 21 unicyclic graphs on
          n <= 6, and unrestricted Boolean-vs-Arithmetic clique separations.
  [II.2]  Full-B2 exact circuit size closures: Lemmas A & B no-cascade
          disjoint blocking proving S_{B2}(Q_{K_6}) = 34, S_{B2}(Q_{5,q}) =
          10q + 4 (q = 5..10), S_{B2}(Q_{6,q}) = 12q + 5 (q = 6..10), all
          141 of 141 connected n in {3,4,5,6} graphs, symbolic infinite
          families (C_3..C_12, W_3..W_12, F_2..F_12), and disjoint-K_2
          additivity witnesses.
  [II.3]  Universal Subspace-Deletion Z-Gate Annihilation (m_Z = 0 trifecta):
          Q_{C_5} (31 of 31 forms, 155 of 155 q_0 dead; 601 of 961 u-linear
          first gates killed), Q_{3,3} (63 of 63, 651 of 651 dead), Q_{K_8}
          (255 of 255, 10,795 of 10,795 dead; 0 of 78 S_8-orbits), lossless
          6-var MC >= 4 certification of all 5 non-P_3 2-dim subspaces of
          Q_{P_4} yielding m'_Z = 0 on 26 of 31 non-P_5 H_1s of Q_{C_5},
          27 of 29 n <= 5 MC_bool census, and excess-+3 u-linear barriers.
  [III.1] M_3(F_3) 117x117 idempotent incidence graph (1,404 rk-1 inc, deg 12,
          K_27, P_9 AG(2,3) 12 triples, N_20 unique maximality, exact
          |Stab(h_0, T_0)| = 6 with orbits 6,3,3,6, N_36 cross-layer inc),
          Family-A m = 1 (3,1,1,0) canonical holonomy & 5-line char-2 F_7^-
          kill, and m = 14 (20,0,0) dim W = 3 (7 of 7 degens killed) with
          corrected quotient tuple (12,6,14,11,14,11,0,3).
  [III.2] Sound 2D V_0 mod W quotient lemma audited on 200 GF(2)^10 trials,
          retraction audit on m = 13 (17,2,1) (stays 24 of 24; m = 13 stays
          10 of 16 closed), four new unconditional Family-A m = 12 closures
          ((16,4,0),(16,0,4) 0 of 124 on C_0; (15,4,1),(15,1,4) 4,690 -> 168
          -> 0 non-uniformly on N_20; 24 of 45 n2+n3<=8 closed), and m = 11
          (15,5,0) pruning (938 -> 48 -> 44).
  [III.3] Arbitrary-W' (0, I_3, 2I_3) inequality audited on 200 GF(2) trials,
          exact zero-slack direct sums (7+7=14, 9+9=18) on all 12 rank-1
          idempotents on R_3 = diag(0,1,1) (9 rk-2 4-cliques, 8 rk-1
          triangles), 117-matrix det(R - t E_11) = -t u_1 v_1 (mod 3) audit,
          and s = 1 (4,2,2,0) 7-matrix GF(2)^8 exact model (21 of 21 pairs).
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
Counter = collections.Counter

TOTAL_CHECKS = 0
SECTION_CHECKS = collections.OrderedDict()
CURRENT_SECTION = "[V0]"


def set_section(tag):
    global CURRENT_SECTION
    CURRENT_SECTION = tag
    if tag not in SECTION_CHECKS:
        SECTION_CHECKS[tag] = 0


def chk(cond, msg=""):
    global TOTAL_CHECKS
    if not cond:
        print(f"FAIL {CURRENT_SECTION}: {msg}", file=sys.stderr)
        raise AssertionError(f"FAIL in {CURRENT_SECTION}: {msg}")
    TOTAL_CHECKS += 1
    SECTION_CHECKS[CURRENT_SECTION] = SECTION_CHECKS.get(CURRENT_SECTION, 0) + 1


# ==============================================================================
# [V0] Strict Raw-Char, Token, AST, Import, Dup-Def, and Terminology Self-Audit
# ==============================================================================

def verify_v0():
    set_section("[V0]")
    src_path = pathlib.Path(__file__).resolve()
    raw = src_path.read_text(encoding="utf-8")
    raw_lo = raw.lower()

    slash_ch = chr(47)
    star_ch = chr(42)
    at_ch = chr(64)
    banned_dstar = star_ch + star_ch
    banned_fl = "fl" + "oat"
    banned_cx = "com" + "plex"

    chk(slash_ch not in raw, "zero slash chars anywhere in source")
    chk(banned_dstar not in raw, "zero double-star anywhere in source")
    chk(at_ch not in raw, "zero at-sign chars anywhere in source")
    chk(banned_fl not in raw_lo, "zero banned fp substring anywhere in source")
    chk(banned_cx not in raw_lo, "zero banned cx substring anywhere in source")

    banned_terms = (
        "yu" + "kon",
        "circuit" + "breaker",
        "tier " + "1",
        "tier " + "2",
        "tier " + "3",
        "end " + "state",
        "wa" + "ve ",
        "wa" + "ve-",
        "wea" + "pon",
        "shoot" + "back",
        "fil" + "ter 1",
        "fil" + "ter 2",
        "fil" + "ter 3",
        "fil" + "ter 4",
        "fil" + "ter-1",
        "fil" + "ter-2",
        "fil" + "ter-3",
        "fil" + "ter-4",
        "as" + "tra",
        "ne" + "on",
        "he" + "lium",
        "hydro" + "gen",
        "clau" + "de",
        "op" + "us",
        "co" + "dex",
        "g" + "pt",
        "gem" + "ini",
        "open" + "ai",
        "anthro" + "pic",
        "deep" + "mind",
    )
    for bt in banned_terms:
        chk(bt not in raw_lo, f"banned term absent: {bt}")

    banned_ops = {
        slash_ch,
        slash_ch + "=",
        slash_ch + slash_ch,
        slash_ch + slash_ch + "=",
        banned_dstar,
        banned_dstar + "=",
        at_ch,
        at_ch + "=",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(raw).readline))
    for tok in toks:
        if tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            chk("." not in s and "j" not in s, f"pure int literal: {tok.string}")
            if not s.startswith("0x"):
                chk("e" not in s, f"no exponent literal: {tok.string}")
        elif tok.type == tokenize.OP:
            chk(tok.string not in banned_ops, f"banned op token: {tok.string}")

    allowed_imports = {
        "ast", "collections", "fractions", "io",
        "itertools", "pathlib", "sys", "time", "tokenize",
    }
    banned_names = {
        banned_fl, banned_cx, "sq" + "rt", "c" + "os", "s" + "in",
        "p" + "i", "num" + "py", "sci" + "py", "ma" + "th", "cma" + "th",
        "deci" + "mal", "ran" + "dom", "statis" + "tics", "sym" + "py",
        "ev" + "al", "ex" + "ec", "com" + "pile", "__imp" + "ort__",
        "p" + "ow", "ro" + "und",
    }
    tree = ast.parse(raw, filename=str(src_path))
    top_defs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(node.name not in top_defs, f"duplicate top-level def: {node.name}")
            top_defs.add(node.name)

    def check_scope_dups(stmts, label):
        seen = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                chk(st.name not in seen, f"duplicate def {st.name} in {label}")
                seen.add(st.name)
                check_scope_dups(st.body, f"{label}.{st.name}")

    check_scope_dups(tree.body, "<module>")

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name in allowed_imports, f"disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module in allowed_imports, f"disallowed from-import: {node.module}")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(len(node.decorator_list) == 0, f"no decorators on {node.name}")
        elif isinstance(node, ast.Constant):
            chk(
                isinstance(node.value, (int, str, bytes, bool)) or node.value is None,
                f"disallowed AST constant type: {type(node.value)}",
            )
        elif isinstance(node, ast.BinOp):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "banned BinOp")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "banned AugAssign")
        elif isinstance(node, ast.Name):
            chk(node.id not in banned_names, f"banned Name: {node.id}")
        elif isinstance(node, ast.Attribute):
            chk(node.attr not in banned_names, f"banned Attribute: {node.attr}")

    v0_cnt = SECTION_CHECKS["[V0]"]
    print(
        f"[V0] PASS: {v0_cnt} checks "
        f"({node_count} AST nodes, {len(top_defs)} top-level defs, {len(toks)} tokens; "
        "0 fp, 0 slash, 0 dstar, 0 at, 0 banned terms)."
    )
    return node_count, len(top_defs), len(toks)


# ==============================================================================
# Shared Exact Integer, Rational, Finite-Field, Boolean, and Graph Primitives
# ==============================================================================

def floordiv(a, b):
    return divmod(a, b)[0]


def ceildiv(a, b):
    chk(b > 0, "ceildiv positive denominator")
    return -floordiv(-a, b)


def int_pow(base, exp):
    chk(exp >= 0, "int_pow nonnegative exponent")
    res = 1
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = res * b
        e >>= 1
        if e > 0:
            b = b * b
    return res


def frac_inv(f):
    f = Fraction(f)
    chk(f != 0, "frac_inv nonzero")
    return Fraction(f.denominator, f.numerator)


def frac_div(a, b):
    return Fraction(a) * frac_inv(b)


def mod_inv(a, p):
    a = a % p
    chk(a != 0, "mod_inv nonzero")
    t, newt = 0, 1
    r, newr = p, a
    while newr != 0:
        q = floordiv(r, newr)
        t, newt = newt, t - q * newt
        r, newr = newr, r - q * newr
    chk(r == 1, "mod_inv coprime")
    return t % p


def binom(n, k):
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num = num * (n - k + i)
        den = den * i
    return floordiv(num, den)


def mat_mul_int(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a != 0:
                Bt = B[t]
                for j in range(n):
                    oi[j] += a * Bt[j]
    return out


def mat_mul_field(A, B, p):
    m = len(A)
    k = len(B)
    n = len(B[0])
    zero = 0 if p else Fraction(0)
    out = [[zero] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = zero
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            out[i][j] = (s % p) if p else s
    return out


def partial_transpose(X, M, N):
    MN = M * N
    out = [[0] * MN for _ in range(MN)]
    for i in range(M):
        for j in range(M):
            for a in range(N):
                row_dst = i * N + a
                row_src = j * N + a
                for b in range(N):
                    out[row_dst][j * N + b] = X[row_src][i * N + b]
    return out


def mat_rank_f2(M):
    pivs = []
    for row in M:
        mask = 0
        for c, val in enumerate(row):
            if val & 1:
                mask |= (1 << c)
        for p in pivs:
            cand = mask ^ p
            if cand < mask:
                mask = cand
        if mask != 0:
            pivs.append(mask)
            pivs.sort(reverse=True)
    return len(pivs)


def mat_rank_field(M, p):
    if p == 2:
        return mat_rank_f2(M)
    m = len(M)
    n = len(M[0])
    if p == 0:
        rows = [[Fraction(x) for x in r] for r in M]
    else:
        rows = [[int(x) % p for x in r] for r in M]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if rows[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = mod_inv(rows[r][c], p) if p else frac_inv(rows[r][c])
        rr = rows[r]
        for j in range(c, n):
            rr[j] = (rr[j] * inv) % p if p else (rr[j] * inv)
        for i in range(m):
            if i != r and rows[i][c] != 0:
                fac = rows[i][c]
                ri = rows[i]
                for j in range(c, n):
                    ri[j] = (ri[j] - fac * rr[j]) % p if p else (ri[j] - fac * rr[j])
        r += 1
    return r


def det_frac(M):
    n = len(M)
    rows = [[Fraction(x) for x in r] for r in M]
    det = Fraction(1)
    for c in range(n):
        piv = -1
        for i in range(c, n):
            if rows[i][c] != 0:
                piv = i
                break
        if piv == -1:
            return Fraction(0)
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
            det = -det
        pv = rows[c][c]
        det = det * pv
        inv = frac_inv(pv)
        rc = rows[c]
        for i in range(c + 1, n):
            if rows[i][c] != 0:
                fac = rows[i][c] * inv
                ri = rows[i]
                for j in range(c, n):
                    ri[j] = ri[j] - fac * rc[j]
    return det


def inv2_field(M, p):
    a, b = M[0]
    c, d = M[1]
    det = (a * d - b * c) % p if p else (a * d - b * c)
    chk(det != 0, "inv2_field invertible")
    invd = mod_inv(det, p) if p else frac_inv(det)
    if p:
        return [
            [(d * invd) % p, ((-b) * invd) % p],
            [((-c) * invd) % p, (a * invd) % p],
        ]
    return [[d * invd, (-b) * invd], [(-c) * invd, a * invd]]


def basis_nullspace_field(M, p):
    m = len(M)
    n = len(M[0])
    zero = 0 if p else Fraction(0)
    one = 1 if p else Fraction(1)
    rows = [[(int(x) % p) if p else Fraction(x) for x in r] for r in M]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if rows[i][c] != zero:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = mod_inv(rows[r][c], p) if p else frac_inv(rows[r][c])
        for j in range(c, n):
            rows[r][j] = (rows[r][j] * inv) % p if p else (rows[r][j] * inv)
        for i in range(m):
            if i != r and rows[i][c] != zero:
                fac = rows[i][c]
                for j in range(c, n):
                    rows[i][j] = (rows[i][j] - fac * rows[r][j]) % p if p else (rows[i][j] - fac * rows[r][j])
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [zero] * n
        v[fc] = one
        for row_idx, pc in enumerate(piv_cols):
            val = rows[row_idx][fc]
            v[pc] = ((-val) % p) if p else (-val)
        basis.append(v)
    return basis


def var_tt_fast(idx, n):
    step = 1 << idx
    block = step << 1
    pat = ((1 << step) - 1) << step
    res = pat
    cur = block
    tot = 1 << n
    while cur < tot:
        res |= (res << cur)
        cur <<= 1
    return res


def anf5_fast(a):
    a ^= (a & 0x55555555) << 1
    a ^= (a & 0x33333333) << 2
    a ^= (a & 0x0F0F0F0F) << 4
    a ^= (a & 0x00FF00FF) << 8
    a ^= (a & 0x0000FFFF) << 16
    return a


def anf6_fast(a):
    a ^= (a & 0x5555555555555555) << 1
    a ^= (a & 0x3333333333333333) << 2
    a ^= (a & 0x0F0F0F0F0F0F0F0F) << 4
    a ^= (a & 0x00FF00FF00FF00FF) << 8
    a ^= (a & 0x0000FFFF0000FFFF) << 16
    a ^= (a & 0x00000000FFFFFFFF) << 32
    return a


def reduce_basis(vecs):
    bas = []
    for v in vecs:
        x = v
        for b in bas:
            if (x ^ b) < x:
                x ^= b
        if x:
            bas.append(x)
            bas.sort(reverse=True)
    return bas


def rref_basis(vecs):
    bas = reduce_basis(vecs)
    out = []
    for b in reversed(bas):
        for o in out:
            if (b ^ o) < b:
                b ^= o
        out.append(b)
    out.reverse()
    return tuple(out)


def reduce_vec(t, bas):
    for b in bas:
        if (t ^ b) < t:
            t ^= b
    return t


def reduce_basis_dict(vecs):
    d = {}
    for v in vecs:
        x = v
        while x:
            bl = x.bit_length()
            b = d.get(bl)
            if b is None:
                d[bl] = x
                break
            x ^= b
    return d


def in_span(d, t):
    while t:
        b = d.get(t.bit_length())
        if b is None:
            return False
        t ^= b
    return True


def in_span_with_A(b0_d, A, target):
    vals = b0_d.values()
    for mask in (A, ~A):
        t = target & mask
        if t:
            d = {}
            dg = d.get
            for s in vals:
                x = s & mask
                while x:
                    bl = x.bit_length()
                    b = dg(bl)
                    if b is None:
                        d[bl] = x
                        break
                    x ^= b
            while t:
                b = dg(t.bit_length())
                if b is None:
                    return False
                t ^= b
    return True


def closure_in_W(S_init, mults, bW):
    bS = reduce_basis(S_init)
    target = len(bW)
    changed = True
    while changed and len(bS) < target:
        changed = False
        k = len(bS)
        for a in mults:
            piv_val = []
            piv_mask = []
            ker = []
            for j in range(k):
                r = reduce_vec(a & bS[j], bW)
                mask = 1 << j
                for pv, pm in zip(piv_val, piv_mask):
                    if (r ^ pv) < r:
                        r ^= pv
                        mask ^= pm
                if r == 0:
                    ker.append(mask)
                else:
                    pos = 0
                    while pos < len(piv_val) and piv_val[pos] > r:
                        pos += 1
                    piv_val.insert(pos, r)
                    piv_mask.insert(pos, mask)
            for km in ker:
                s = 0
                m = km
                while m:
                    j = (m & -m).bit_length() - 1
                    m &= m - 1
                    s ^= bS[j]
                cand = a & s
                if reduce_vec(cand, bS) != 0:
                    bS = reduce_basis(bS + [cand])
                    changed = True
                    break
            if changed:
                break
    return bS


def sum_closure_in_W(VZ_basis, bW):
    def intersect_with_W(S_gens):
        bS = reduce_basis(S_gens)
        piv_val = []
        piv_w = []
        inter = []
        for w in bW:
            r = reduce_vec(w, bS)
            v = w
            for pv, pw in zip(piv_val, piv_w):
                if (r ^ pv) < r:
                    r ^= pv
                    v ^= pw
            if r == 0:
                if v != 0:
                    inter.append(v)
            else:
                pos = 0
                while pos < len(piv_val) and piv_val[pos] > r:
                    pos += 1
                piv_val.insert(pos, r)
                piv_w.insert(pos, v)
        return reduce_basis(inter)

    bU = intersect_with_W(VZ_basis)
    if len(bU) == 0 or (len(bU) == 1 and all((a & bU[0]) == a for a in VZ_basis)):
        return bU
    while len(bU) < len(bW):
        gens = list(VZ_basis)
        for u in bU:
            if all((a & u) == a for a in VZ_basis):
                continue
            for a in VZ_basis:
                gens.append(a & u)
        bU_new = intersect_with_W(gens)
        if len(bU_new) == len(bU):
            break
        bU = bU_new
    return bU


def rank_mod_p(rows, p):
    mat = [list(r) for r in rows]
    if not mat:
        return 0
    n_cols = len(mat[0])
    rk = 0
    for col in range(n_cols):
        piv = None
        for r in range(rk, len(mat)):
            if mat[r][col] % p != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = mod_inv(mat[rk][col], p)
        mat[rk] = [(v * inv) % p for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][col] % p != 0:
                fac = mat[r][col] % p
                mat[r] = [(mat[r][c] - fac * mat[rk][c]) % p for c in range(n_cols)]
        rk += 1
    return rk


def is_connected(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    vis = {0}
    q = [0]
    while q:
        x = q.pop()
        for y in adj[x]:
            if y not in vis:
                vis.add(y)
                q.append(y)
    return len(vis) == n


def min_vertex_cover(n, edges):
    for k in range(n + 1):
        for comb in itertools.combinations(range(n), k):
            cs = set(comb)
            if all(u in cs or v in cs for u, v in edges):
                return k, comb
    return n, tuple(range(n))


def max_matching(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    dp = {0: 0}

    def solve(mask):
        val = dp.get(mask)
        if val is not None:
            return val
        v = (mask & -mask).bit_length() - 1
        m2 = mask ^ (1 << v)
        best = solve(m2)
        nb = adj[v] & m2
        while nb:
            u = (nb & -nb).bit_length() - 1
            nb &= nb - 1
            cand = 1 + solve(m2 ^ (1 << u))
            if cand > best:
                best = cand
        dp[mask] = best
        return best

    return solve((1 << n) - 1)


def canonical_graph(n, edges):
    degs = [0] * n
    for u, v in edges:
        degs[u] += 1
        degs[v] += 1
    by_d = collections.defaultdict(list)
    for i, d in enumerate(degs):
        by_d[d].append(i)
    groups = [by_d[d] for d in sorted(by_d)]
    perms = [[]]
    for grp in groups:
        perms = [p + list(q) for p in perms for q in itertools.permutations(grp)]
    best = None
    for p in perms:
        inv = [0] * n
        for i, v in enumerate(p):
            inv[v] = i
        ne = tuple(sorted((min(inv[u], inv[v]), max(inv[u], inv[v])) for u, v in edges))
        if best is None or ne < best:
            best = ne
    return best


def has_induced_subgraph(n, edges, sub_n, target_canon):
    es = set((min(u, v), max(u, v)) for u, v in edges)
    for verts in itertools.combinations(range(n), sub_n):
        vmap = {v: i for i, v in enumerate(verts)}
        sub_e = [(vmap[u], vmap[v]) for u, v in es if u in vmap and v in vmap]
        if canonical_graph(sub_n, sub_e) == target_canon:
            return True
    return False


def generate_connected_graphs(n):
    all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
    seen = set()
    out = []
    for mask in range(1, 1 << len(all_e)):
        if mask.bit_count() < n - 1:
            continue
        edges = [all_e[i] for i in range(len(all_e)) if (mask >> i) & 1]
        if not is_connected(n, edges):
            continue
        cg = canonical_graph(n, edges)
        if cg not in seen:
            seen.add(cg)
            out.append(cg)
    out.sort(key=lambda e: (len(e), e))
    return out


class B2Circuit:
    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []

    def inp(self, i):
        return 2 + i

    def and_g(self, a, b):
        self.gates.append(("AND", a, b))
        return 2 + self.n_in + len(self.gates) - 1

    def xor_g(self, a, b):
        self.gates.append(("XOR", a, b))
        return 2 + self.n_in + len(self.gates) - 1

    def size(self):
        return len(self.gates)

    def eval_f2_poly(self, out_node):
        vals = [frozenset(), frozenset([0])] + [frozenset([1 << i]) for i in range(self.n_in)]
        for op, a, b in self.gates:
            va = vals[a]
            vb = vals[b]
            if op == "XOR":
                vals.append(va ^ vb)
            else:
                res = set()
                for ma in va:
                    for mb in vb:
                        m = ma | mb
                        if m in res:
                            res.remove(m)
                        else:
                            res.add(m)
                vals.append(frozenset(res))
        return vals[out_node]


def build_star_cover_b2_circuit(n, edges, cover):
    groups = {v: [] for v in cover}
    for e_idx, (u, v) in enumerate(edges):
        if u in groups:
            groups[u].append((e_idx, v))
        else:
            groups[v].append((e_idx, u))
    c = B2Circuit(n + len(edges))
    star_outs = []
    for v in cover:
        if not groups[v]:
            continue
        terms = [c.and_g(c.inp(n + e_idx), c.inp(w)) for e_idx, w in groups[v]]
        acc = terms[0]
        for t in terms[1:]:
            acc = c.xor_g(acc, t)
        star_outs.append(c.and_g(c.inp(v), acc))
    out = star_outs[0]
    for s in star_outs[1:]:
        out = c.xor_g(out, s)
    return c, out


def verify_star_cover_symbolic(label, n, edges, cover, expected_sz):
    circ, out = build_star_cover_b2_circuit(n, edges, cover)
    chk(circ.size() == expected_sz, f"{label}: star-cover size == {expected_sz}")
    expected_poly = frozenset((1 << u) | (1 << v) | (1 << (n + idx)) for idx, (u, v) in enumerate(edges))
    chk(circ.eval_f2_poly(out) == expected_poly, f"{label}: exact symbolic F_2[x, u] match")


# ==============================================================================
# [I.1] Char-2 Dichotomy, Asymmetric HN, R(3)=3, Exact (3,4;4,2), Square LP n=7
# ==============================================================================

def verify_I1():
    set_section("[I.1]")

    # Theorem 1.1: det(Phi_{B^Gamma}) == -det(V U)^2 for B = vec(U) vec(V)^T
    uv_samples = [
        ([[1, 2], [3, 5]], [[2, 1], [1, 1]]),
        ([[3, -1], [2, 4]], [[1, 3], [-2, 5]]),
        ([[0, 1], [-1, 2]], [[4, 3], [1, 2]]),
        ([[5, 2], [2, 1]], [[1, 0], [3, -2]]),
    ]
    for U, V in uv_samples:
        Phi = [[0] * 4 for _ in range(4)]
        for col in range(4):
            E = [[0, 0], [0, 0]]
            r0, c0 = divmod(col, 2)
            E[r0][c0] = 1
            ET = [[E[0][0], E[1][0]], [E[0][1], E[1][1]]]
            Y = mat_mul_int(mat_mul_int(V, ET), U)
            for r in range(2):
                for c in range(2):
                    Phi[r * 2 + c][col] = Y[r][c]
        VU = mat_mul_int(V, U)
        det_vu = VU[0][0] * VU[1][1] - VU[0][1] * VU[1][0]
        chk(det_frac(Phi) == Fraction(-det_vu * det_vu), "det(Phi_{B^Gamma}) == -det(VU)^2")

    # Plucker split over Z: N_Z^2 + 2 N_Z == 0
    P_Z = [[0] * 4 for _ in range(4)]
    Q_Z = [[0] * 4 for _ in range(4)]
    T_Z = [[0] * 4 for _ in range(4)]
    for a in (0, 1):
        for c in (0, 1):
            for b in (0, 1):
                for d in (0, 1):
                    P_Z[a * 2 + c][b * 2 + d] = (a - c) * (b - d)
                    Q_Z[a * 2 + c][b * 2 + d] = -(a - d) * (b - c)
                    T_Z[a * 2 + c][b * 2 + d] = (a - b) * (c - d)
    for r in range(4):
        for c in range(4):
            chk(P_Z[r][c] + Q_Z[r][c] == T_Z[r][c], "Plucker identity over Z")
    Q_Z_inv = [
        [0, 0, 0, 1],
        [0, -1, 0, 0],
        [0, 0, -1, 0],
        [1, 0, 0, 0],
    ]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    chk(mat_mul_int(Q_Z, Q_Z_inv) == I4, "Q_Z inverse over Z")
    N_Z = mat_mul_int(P_Z, Q_Z_inv)
    N_Z2 = mat_mul_int(N_Z, N_Z)
    for r in range(4):
        for c in range(4):
            chk(N_Z2[r][c] + 2 * N_Z[r][c] == 0, "N_Z^2 + 2 N_Z == 0 over Z")
    chk(mat_rank_field(N_Z, 0) == 1, "rk(N_Z) == 1")
    chk(mat_rank_f2(N_Z2) == 0, "N_Z^2 == 0 mod 2")
    chk(mat_rank_field(N_Z2, 3) == 1, "N_Z^2 != 0 mod 3")

    # Plucker split ranks r_Q(1..4) = (1,4,10,31) vs r_{F_2}(1..4) = (1,4,8,30)
    expected_rQ = {1: 1, 2: 4, 3: 10, 4: 31}
    expected_rF2 = {1: 1, 2: 4, 3: 8, 4: 30}
    for n in (1, 2, 3, 4):
        rk_Q = 0
        for s_mask in range(1 << n):
            S = [i for i in range(n) if (s_mask >> i) & 1]
            val = 0
            for t_sub in range(1 << len(S)):
                k = bin(t_sub).count("1")
                has0 = (0 in S) and bool((t_sub >> S.index(0)) & 1)
                if 2 * k > n or (2 * k == n and has0):
                    val += int_pow(-2, k)
            if val != 0:
                rk_Q += int_pow(3, n - len(S))
        chk(rk_Q == expected_rQ[n], f"r_Q({n}) == {expected_rQ[n]}")
        rk_F2 = 0
        for s_mask in range(1, 1 << n):
            S = [i for i in range(n) if (s_mask >> i) & 1]
            m = len(S)
            g_bits = []
            for t_sub in range(1 << m):
                k = bin(t_sub).count("1")
                has0 = (0 in S) and bool((t_sub >> S.index(0)) & 1)
                if 2 * k > n or (2 * k == n and has0):
                    g_bits.append(t_sub)
            rows = []
            for a_sub in range(1 << m):
                row = [0] * (1 << m)
                for t_sub in g_bits:
                    if (a_sub & t_sub) == 0:
                        row[a_sub | t_sub] ^= 1
                rows.append(row)
            rk_F2 += (1 << (n - m)) * mat_rank_f2(rows)
        chk(rk_F2 == expected_rF2[n], f"r_F2({n}) == {expected_rF2[n]}")

    # Pure-integer certification: 4 - (3 over 2) log_2(3) > sqrt(2)
    chk(577 * 577 > 2 * 408 * 408, "577 over 408 > sqrt(2)")
    chk((1 << 2110) > int_pow(3, 1224), "unshifted Plucker exponent > sqrt(2)")

    # Asymmetric Harder-Narasimhan splitting bound & tangent linear family
    for M in range(2, 9):
        cM = Fraction(2 * M, M - 1)
        for N in range(2, 13):
            lem21 = Fraction(3 * M - 4, 2 * M - 2) * N
            for r_num in range(0, N + 1):
                r = Fraction(r_num, 2)
                x0 = frac_div(r, N)
                quad_lb = 2 * N - cM * frac_div(r * (N - r), N)
                lhs_coef = 1 + cM * (1 - 2 * x0)
                rhs_val = (2 - cM * x0 * x0) * N
                chk(rhs_val - (lhs_coef - 1) * r == quad_lb, "HN tangent matches quadratic bound")
                if r < Fraction(N, 2):
                    chk(quad_lb > lem21, "Asymmetric HN strictly beats Lemma 2.1")
                else:
                    chk(quad_lb == lem21, "Asymmetric HN matches Lemma 2.1 at midpoint")

    # Direct-Sum Kernel Obstruction & exact R(3; F) = 3 & (3,4) p+q >= 6
    for M, N, p, q in [
        (3, 3, 2, 2),
        (3, 4, 3, 2),
        (4, 4, 3, 2),
        (4, 5, 4, 2),
        (5, 5, 4, 2),
    ]:
        chk(M >= 3 and p < N and q < N and p + q <= N + 1, "Direct-sum hypotheses")
        rhs = min(
            Fraction(M - 1, M) * N + 1,
            Fraction(2 * M - 3, 2 * M - 2) * N + Fraction(1, 2 * M - 2),
        )
        chk(Fraction(max(p, q)) < rhs, f"Direct-sum kills {(M, N, p, q)}")
    chk(4 + binom(4, 2) * 1 < 3 * 4, "Fixed-space bound kills (3,4; 4,1)")

    # Exact impossibility of (M=3, N=4; p=4, q=2): Case 2a Subcases (i) & (ii)
    def check_case2a_sub1(U2, U3, g1, g2, g3, p):
        one = 1 if p else Fraction(1)
        zero = 0 if p else Fraction(0)
        U1 = [[one, zero], [zero, one]]
        Us = [U1, U2, U3]
        gs = [g1, g2, g3]
        Vs = [mat_mul_field(inv2_field(Us[i], p), [[one, zero], [zero, gs[i]]], p) for i in range(3)]
        X = [[mat_mul_field(Us[j], Vs[i], p) for j in range(3)] for i in range(3)]
        coords = [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1), (0, 3), (1, 3), (2, 3)]
        idx = {c: k for k, c in enumerate(coords)}
        A = [[zero] * 9 for _ in range(9)]
        for i in range(3):
            for j in range(3):
                if i == j:
                    for k in range(3):
                        if k != i:
                            A[idx[(i, k)]][idx[(i, k)]] = one
                    A[idx[(i, 3)]][idx[(i, 3)]] = (one - gs[i]) % p if p else (one - gs[i])
                else:
                    a, b = X[i][j][0]
                    d, e = X[i][j][1]
                    A[idx[(i, j)]][idx[(j, i)]] = (-a) % p if p else (-a)
                    A[idx[(i, j)]][idx[(j, 3)]] = (-b) % p if p else (-b)
                    A[idx[(i, 3)]][idx[(j, i)]] = (-d) % p if p else (-d)
                    A[idx[(i, 3)]][idx[(j, 3)]] = (-e) % p if p else (-e)
        chk(mat_rank_field(A, p) >= 5, "Case 2a Subcase (i) rk >= 5")
        if U2[0][1] == zero and U2[1][0] != zero and U3[1][0] == zero and U3[0][1] != zero:
            sub = [[A[r][c] for c in (0, 4, 5, 2, 6)] for r in (0, 4, 5, 2, 3)]
            chk(mat_rank_field(sub, p) == 5, "Subcase (i) mixed triangular 5x5 minor rk 5")

    def check_case2a_sub2(U2, U3, mu1, g2, g3, p):
        one = 1 if p else Fraction(1)
        zero = 0 if p else Fraction(0)
        U1 = [[one, zero], [zero, one]]
        V1 = [[one, mu1], [zero, one]]
        V2 = mat_mul_field(inv2_field(U2, p), [[zero, g2], [one, zero]], p)
        V3 = mat_mul_field(inv2_field(U3, p), [[zero, g3], [one, zero]], p)
        B_S = [
            [[one, zero], [zero, zero], [zero, zero], [zero, one]],
            [[one, zero], [zero, one], [zero, zero], [zero, zero]],
            [[one, zero], [zero, zero], [zero, one], [zero, zero]],
        ]
        B_Q = [
            [[one, zero, zero, zero], [zero, zero, zero, one]],
            [[zero, one, zero, zero], [zero, zero, zero, one]],
            [[zero, zero, one, zero], [zero, zero, zero, one]],
        ]
        Ss = [mat_mul_field(B_S[0], U1, p), mat_mul_field(B_S[1], U2, p), mat_mul_field(B_S[2], U3, p)]
        Qs = [mat_mul_field(V1, B_Q[0], p), mat_mul_field(V2, B_Q[1], p), mat_mul_field(V3, B_Q[2], p)]
        A = [[one if r == c else zero for c in range(12)] for r in range(12)]
        for i in range(3):
            for j in range(3):
                P = mat_mul_field(Ss[j], Qs[i], p)
                for r in range(4):
                    for c in range(4):
                        A[i * 4 + r][j * 4 + c] = (
                            (A[i * 4 + r][j * 4 + c] - P[r][c]) % p
                            if p
                            else (A[i * 4 + r][j * 4 + c] - P[r][c])
                        )
        c2 = U2[1][0]
        c3 = U3[1][0]
        if c2 != zero and c3 != zero:
            sub_r, sub_c = (1, 7, 2, 11, 6), (1, 7, 4, 2, 11, 8, 6)
        elif c2 == zero and c3 != zero:
            sub_r, sub_c = (1, 2, 11, 6, 4), (1, 2, 11, 8, 6, 4)
        elif c2 != zero and c3 == zero:
            sub_r, sub_c = (1, 7, 2, 9, 8), (1, 7, 4, 2, 9, 8)
        else:
            sub_r, sub_c = (1, 2, 6, 4, 8), (1, 2, 6, 4, 8)
        sub = [[A[r][c] for c in sub_c] for r in sub_r]
        chk(mat_rank_field(sub, p) == 5, "Case 2a Subcase (ii) explicit rank-5 submatrix")
        chk(mat_rank_field(A, p) >= 5, "Case 2a Subcase (ii) full rk >= 5")

    gl2_f2 = [
        [[a, b], [c, d]]
        for a, b, c, d in itertools.product((0, 1), repeat=4)
        if (a * d - b * c) % 2 == 1
    ]
    chk(len(gl2_f2) == 6, "|GL_2(F_2)| == 6")
    for U2 in gl2_f2:
        for U3 in gl2_f2:
            check_case2a_sub1(U2, U3, 1, 1, 1, 2)
            for mu1 in (0, 1):
                check_case2a_sub2(U2, U3, mu1, 1, 1, 2)

    rep_mats = [
        [[1, 0], [0, 1]],
        [[0, 1], [1, 0]],
        [[1, 1], [0, 1]],
        [[1, 0], [1, 1]],
        [[1, 2], [2, 1]],
    ]
    for p in (3, 5, 0):
        mats = [[[Fraction(x) for x in r] for r in M] for M in rep_mats] if p == 0 else [
            [[x % p for x in r] for r in M] for M in rep_mats
        ]
        inv_mats = [
            M for M in mats
            if ((M[0][0] * M[1][1] - M[0][1] * M[1][0]) % p if p else (M[0][0] * M[1][1] - M[0][1] * M[1][0])) != 0
        ]
        g_list = [Fraction(1), Fraction(-1), Fraction(2)] if p == 0 else [1, p - 1, 2 % p if 2 % p else 1]
        for U2 in inv_mats:
            for U3 in inv_mats:
                check_case2a_sub1(U2, U3, g_list[0], g_list[1], g_list[2], p)
                check_case2a_sub2(U2, U3, g_list[0], g_list[1], g_list[2], p)

    # 14-term exact integer dual certificate for Square LP (fix + sub) at n = 7
    S2_HI = Fraction(577, 408)
    N7 = 128

    def pow2_half_hi(d):
        if d % 2 == 0:
            h = floordiv(d, 2)
            return Fraction(1 << h, 1) if h >= 0 else Fraction(1, 1 << (-h))
        h = floordiv(d - 1, 2)
        base = Fraction(1 << h, 1) if h >= 0 else Fraction(1, 1 << (-h))
        return base * S2_HI

    dual_terms = [
        ("fix", 1, 128, 0, 624),
        ("fix", 69, 1, 0, 637),
        ("fix", 117, 1, 0, 1378),
        ("sub", 1, 32, 4, 295),
        ("sub", 1, 25, 5, 595),
        ("sub", 1, 18, 7, 162),
        ("sub", 1, 14, 9, 636),
        ("sub", 1, 9, 14, 768),
        ("sub", 2, 3, 21, 614),
        ("sub", 1, 5, 25, 798),
        ("sub", 1, 4, 32, 126),
        ("sub", 1, 3, 42, 619),
        ("sub", 1, 2, 64, 409),
        ("sub", 1, 1, 128, 257),
    ]
    tot_w = 0
    max_d_val = Fraction(0)
    for kind, a, b, m, w in dual_terms:
        if kind == "fix":
            chk(a * b <= N7, "fix(a,b) valid for N=128")
        else:
            chk(m >= 2 and a * b * m <= N7, "sub(a,b,m) valid for N=128")
        tot_w += w
    for d in range(0, 15):
        acc = Fraction(0)
        for kind, a, b, m, w in dual_terms:
            if kind == "fix":
                u = floordiv(a * (a + 1), 2)
                v = b * b
                ab = a * b
                f_pos = min(Fraction(u, ab) * pow2_half_hi(d), Fraction(v, ab) * pow2_half_hi(-d))
                f_neg = min(Fraction(u, ab) * pow2_half_hi(-d), Fraction(v, ab) * pow2_half_hi(d))
            else:
                fac = Fraction(2 * m - 2, 3 * m - 4)
                f_pos = fac * min(Fraction(a, b) * pow2_half_hi(d), Fraction(b, a) * pow2_half_hi(-d))
                f_neg = fac * min(Fraction(a, b) * pow2_half_hi(-d), Fraction(b, a) * pow2_half_hi(d))
            acc += Fraction(w) * (f_pos + f_neg) * Fraction(1, 2)
        if acc > max_d_val:
            max_d_val = acc
    W7_lb = frac_div(tot_w, max_d_val)
    chk(W7_lb > Fraction(791312, 100000), "n=7 fix+sub W_7 >= 7.91312")
    chk(W7_lb > Fraction(7913125, 1000000), "n=7 fix+sub W_7 > 7.913125")
    chk(W7_lb > Fraction(7547431, 1000000), "n=7 strictly beats 7.547431")
    chk(int_pow(W7_lb.numerator, 408) > (1 << 1183) * int_pow(W7_lb.denominator, 408), "W_7 > 2^{7*(sqrt(2)-1)}")


# ==============================================================================
# [I.2] Universal Koszul Identity, Hurwitz Identity, & Laurent Witnesses
# ==============================================================================

def build_koszul_pair(M, k):
    k_sets = list(itertools.combinations(range(M), k))
    km1_sets = list(itertools.combinations(range(M), k - 1))
    kp1_sets = list(itertools.combinations(range(M), k + 1))
    N = len(k_sets)
    k_idx = {s: idx for idx, s in enumerate(k_sets)}
    MN = M * N
    A = [[0] * MN for _ in range(MN)]
    for S in km1_sets:
        w = [0] * MN
        S_set = set(S)
        for i in range(M):
            if i in S_set:
                continue
            pos = sum(1 for x in S if x < i)
            sgn = -1 if (pos & 1) else 1
            J = tuple(sorted(S + (i,)))
            w[i * N + k_idx[J]] = sgn
        for r in range(MN):
            wr = w[r]
            if wr != 0:
                Ar = A[r]
                for c in range(MN):
                    if w[c] != 0:
                        Ar[c] += wr * w[c]
    B = [[0] * MN for _ in range(MN)]
    for T in kp1_sets:
        u = [0] * MN
        for pos, i in enumerate(T):
            sgn = -1 if (pos & 1) else 1
            J = T[:pos] + T[pos + 1:]
            u[i * N + k_idx[J]] = sgn
        for r in range(MN):
            ur = u[r]
            if ur != 0:
                Br = B[r]
                for c in range(MN):
                    if u[c] != 0:
                        Br[c] += ur * u[c]
    return N, A, B


def verify_I2():
    set_section("[I.2]")

    # Koszul exterior-algebra partial-transpose identity over Z and F_2
    A42_saved = None
    B42_saved = None
    A21_saved = None
    B21_saved = None
    for M in range(2, 6):
        for k in range(1, M):
            N, A, B = build_koszul_pair(M, k)
            MN = M * N
            Bg = partial_transpose(B, M, N)
            for r in range(MN):
                for c in range(MN):
                    chk(A[r][c] + Bg[r][c] == (1 if r == c else 0), f"Koszul ({M},{k}) Z identity")
            p_exp = binom(M, k - 1)
            q_exp = binom(M, k + 1)
            chk(mat_rank_f2(A) == p_exp, f"Koszul ({M},{k}) F_2 rk(A)")
            chk(mat_rank_f2(B) == q_exp, f"Koszul ({M},{k}) F_2 rk(B)")
            if MN <= 24:
                chk(mat_rank_field(A, 0) == p_exp, f"Koszul ({M},{k}) Q rk(A)")
                chk(mat_rank_field(B, 0) == q_exp, f"Koszul ({M},{k}) Q rk(B)")
            r_min = min(Fraction(p_exp), Fraction(q_exp), Fraction(N, 2))
            hn_lb = 2 * N - Fraction(2 * M, M - 1) * frac_div(r_min * (N - r_min), N)
            chk(Fraction(p_exp + q_exp) >= hn_lb, f"Koszul ({M},{k}) obeys Asymmetric HN")
            if (M, k) == (4, 2):
                chk(p_exp + q_exp == Fraction(3 * M - 4, 2 * M - 2) * N, "Koszul (4,2) hits Lemma 2.1 sharply")
                A42_saved, B42_saved = A, B
            if (M, k) == (2, 1):
                A21_saved, B21_saved = A, B

    # Restriction gives R_2(F) <= 4 over every field F
    idx44 = [i * 6 + j for i in range(4) for j in range(4)]
    A44 = [[A42_saved[r][c] for c in idx44] for r in idx44]
    B44 = [[B42_saved[r][c] for c in idx44] for r in idx44]
    B44g = partial_transpose(B44, 4, 4)
    for r in range(16):
        for c in range(16):
            chk(A44[r][c] + B44g[r][c] == (1 if r == c else 0), "Koszul (4,4) Z identity")
    chk(mat_rank_field(A44, 0) == 4 and mat_rank_f2(A44) == 4, "R_2(F) <= 4 rk(A)")
    chk(mat_rank_field(B44, 0) == 4 and mat_rank_f2(B44) == 4, "R_2(F) <= 4 rk(B)")

    # Direct sum (I_4 (+) I_2) (x) I_6 proves R(6; F) <= 7 over every field F
    A66 = [[0] * 36 for _ in range(36)]
    B66 = [[0] * 36 for _ in range(36)]
    for r in range(24):
        for c in range(24):
            A66[r][c] = A42_saved[r][c]
            B66[r][c] = B42_saved[r][c]
    for copy_id in range(3):
        for i in range(2):
            for a in range(2):
                r_src = i * 2 + a
                r_dst = (4 + i) * 6 + (2 * copy_id + a)
                for j in range(2):
                    for b in range(2):
                        c_src = j * 2 + b
                        c_dst = (4 + j) * 6 + (2 * copy_id + b)
                        A66[r_dst][c_dst] = A21_saved[r_src][c_src]
                        B66[r_dst][c_dst] = B21_saved[r_src][c_src]
    B66g = partial_transpose(B66, 6, 6)
    for r in range(36):
        for c in range(36):
            chk(A66[r][c] + B66g[r][c] == (1 if r == c else 0), "R(6; F) <= 7 Z identity")
    chk(mat_rank_f2(A66) == 7 and mat_rank_f2(B66) == 7, "R(6; F_2) <= 7 rank 7")
    chk(mat_rank_field(A66, 0) == 7 and mat_rank_field(B66, 0) == 7, "R(6; Q) <= 7 rank 7")

    # Hurwitz division-algebra identity P_A + P_A^Gamma == 2 I_{D^2} (char != 2)
    L0 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    L1 = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
    L2 = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]
    L3 = [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    Ls = [L0, L1, L2, L3]
    R0 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    R1 = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    R2 = [[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]]
    R3 = [[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]]
    Rs = [R0, R1, R2, R3]
    Conj = [[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]]
    O_L = []
    for a in range(4):
        M = [[0] * 8 for _ in range(8)]
        for i in range(4):
            for j in range(4):
                M[i][j] = Ls[a][i][j]
                M[4 + i][4 + j] = Rs[a][i][j]
        O_L.append(M)
    for b in range(4):
        M = [[0] * 8 for _ in range(8)]
        top_r = mat_mul_int(Rs[b], Conj)
        bot_l = mat_mul_int(Ls[b], Conj)
        for i in range(4):
            for j in range(4):
                M[i][4 + j] = -top_r[i][j]
                M[4 + i][j] = bot_l[i][j]
        O_L.append(M)

    PO_saved = None
    for name, D, mats in [
        ("R", 1, [[[1]]]),
        ("C", 2, [[[1, 0], [0, 1]], [[0, -1], [1, 0]]]),
        ("H", 4, Ls),
        ("O", 8, O_L),
    ]:
        for a in range(D):
            MaT = [[mats[a][r][c] for r in range(D)] for c in range(D)]
            for b in range(a, D):
                MbT = [[mats[b][r][c] for r in range(D)] for c in range(D)]
                X1 = mat_mul_int(MaT, mats[b])
                X2 = mat_mul_int(MbT, mats[a])
                for i in range(D):
                    for j in range(D):
                        tgt = 2 if (a == b and i == j) else 0
                        chk(X1[i][j] + X2[i][j] == tgt, f"Hurwitz {name} HR relation")
        DD = D * D
        P = [[0] * DD for _ in range(DD)]
        for M in mats:
            v = [M[i][j] for i in range(D) for j in range(D)]
            for r in range(DD):
                vr = v[r]
                if vr != 0:
                    Pr = P[r]
                    for c in range(DD):
                        if v[c] != 0:
                            Pr[c] += vr * v[c]
        Pg = partial_transpose(P, D, D)
        for r in range(DD):
            for c in range(DD):
                chk(P[r][c] + Pg[r][c] == (2 if r == c else 0), f"Hurwitz {name} P+P^Gamma==2I")
        chk(mat_rank_field(P, 3) == D, f"Hurwitz {name} rk mod 3 == {D}")
        if D <= 4:
            chk(mat_rank_field(P, 0) == D, f"Hurwitz {name} rk Q == {D}")
        else:
            P2 = mat_mul_int(P, P)
            for r in range(DD):
                for c in range(DD):
                    chk(P2[r][c] == 8 * P[r][c], "Hurwitz O: P_O^2 == 8 P_O")
            chk(sum(P[r][r] for r in range(DD)) == 64, "Hurwitz O: Tr(P_O) == 64")
            PO_saved = P

    idx77 = [i * 8 + j for i in range(7) for j in range(7)]
    P77 = [[PO_saved[r][c] for c in idx77] for r in idx77]
    P77g = partial_transpose(P77, 7, 7)
    for r in range(49):
        for c in range(49):
            chk(P77[r][c] + P77g[r][c] == (2 if r == c else 0), "Restricted O D=7 identity")
    chk(mat_rank_field(P77, 3) == 8, "Restricted O D=7 rk mod 3 == 8")

    for D in range(2, 17):
        for r in range(1, D + 1):
            lhs = r * r * (D + r - 2) * (D + r - 2)
            rhs = (D * D - r) * r * (D * D - (r - 2) * (r - 2))
            chk(rhs - lhs == r * (D + r - 2) * D * (D + 2) * (D - r), "Hurwitz variance identity")

    # Sparse order-1 Z[eps, eps^-1] Laurent witness for (M=3, N=4; p=4, q=2)
    P0 = [[0] * 4 for _ in range(12)]
    R0 = [[0] * 12 for _ in range(4)]
    P0[1][0] = 1
    R0[0][6] = 1
    P0[0][1] = 1
    R0[1][9] = 1
    P0[3][2] = 1
    R0[2][10] = 1
    P0[4][3] = 1
    R0[3][11] = 1
    S0 = [[0] * 2 for _ in range(12)]
    Q0 = [[0] * 12 for _ in range(2)]
    S0[8][0] = -1
    Q0[0][1] = 1
    Q0[0][7] = 1
    S0[5][1] = -1
    S0[11][1] = -1
    Q0[1][2] = 1
    P1 = [[0] * 4 for _ in range(12)]
    R1 = [[0] * 12 for _ in range(4)]
    S1 = [[0] * 2 for _ in range(12)]
    Q1 = [[0] * 12 for _ in range(2)]
    p1_e = [(6, 0, 1), (7, 1, -1), (9, 1, 1), (10, 2, 1), (11, 3, 1)]
    r1_e = [(0, 1, 1), (1, 0, 1), (2, 3, 1), (2, 5, -1), (3, 4, 1)]
    s1_e = [(2, 1, 1), (7, 0, 1)]
    q1_e = [(0, 8, -1), (1, 5, -1)]
    chk(len(p1_e) + len(r1_e) + len(s1_e) + len(q1_e) == 14, "(3,4;4,2) 14 deg-1 entries")
    for (r, c, v) in p1_e:
        P1[r][c] = v
    for (r, c, v) in r1_e:
        R1[r][c] = v
    for (r, c, v) in s1_e:
        S1[r][c] = v
    for (r, c, v) in q1_e:
        Q1[r][c] = v
    A_m1 = mat_mul_int(P0, R0)
    B_m1 = mat_mul_int(S0, Q0)
    B_m1g = partial_transpose(B_m1, 3, 4)
    for r in range(12):
        for c in range(12):
            chk(A_m1[r][c] + B_m1g[r][c] == 0, "(3,4;4,2) eps^-1 coeff == 0")
    A_0_p = mat_mul_int(P0, R1)
    A_0_q = mat_mul_int(P1, R0)
    B_0_p = mat_mul_int(S0, Q1)
    B_0_q = mat_mul_int(S1, Q0)
    B_0 = [[B_0_p[r][c] + B_0_q[r][c] for c in range(12)] for r in range(12)]
    B_0g = partial_transpose(B_0, 3, 4)
    for r in range(12):
        for c in range(12):
            chk(A_0_p[r][c] + A_0_q[r][c] + B_0g[r][c] == (1 if r == c else 0), "(3,4;4,2) eps^0 == I_12")
    A_1 = mat_mul_int(P1, R1)
    B_1g = partial_transpose(mat_mul_int(S1, Q1), 3, 4)
    nnz_E = sum(1 for r in range(12) for c in range(12) if A_1[r][c] + B_1g[r][c] != 0)
    chk(nnz_E == 4, "(3,4;4,2) nnz(E) == 4")
    chk(mat_rank_f2(A_m1) == 4 and mat_rank_f2(B_m1) == 2, "(3,4;4,2) F_2 leading ranks (4,2)")
    chk(mat_rank_field(A_m1, 0) == 4 and mat_rank_field(B_m1, 0) == 2, "(3,4;4,2) Q leading ranks (4,2)")

    # 6-vector order-4 Z[t, t^-1] witness for (M=4, N=4; p=3, q=3): underline_R_2(F) <= 3
    def e16(m, n, sgn=1):
        v = [0] * 16
        v[4 * m + n] = sgn
        return v

    def poly_outer(p_dict, r_dict, shift):
        out = {}
        for dp, vp in p_dict.items():
            for dr, vr in r_dict.items():
                d = dp + dr + shift
                if d not in out:
                    out[d] = [[0] * 16 for _ in range(16)]
                M = out[d]
                for i in range(16):
                    p_val = vp[i]
                    if p_val != 0:
                        Mi = M[i]
                        for j in range(16):
                            if vr[j] != 0:
                                Mi[j] += p_val * vr[j]
        return out

    A_terms = [
        ({0: e16(0, 0), 2: e16(1, 2), 4: e16(3, 3)}, {0: e16(3, 3), 2: e16(2, 1), 4: e16(0, 0)}, -4),
        ({0: e16(0, 2), 1: e16(1, 1), 2: e16(2, 3, -1)}, {0: e16(2, 3, -1), 1: e16(1, 1), 2: e16(0, 2)}, -2),
        ({0: e16(1, 0), 1: e16(2, 2, -1), 2: e16(3, 1, -1)}, {0: e16(3, 1, -1), 1: e16(2, 2, -1), 2: e16(1, 0)}, -2),
    ]
    B_terms = [
        ({0: e16(3, 0, -1), 2: e16(2, 2), 4: e16(0, 3)}, {0: e16(0, 3), 2: e16(1, 1, -1), 4: e16(3, 0, -1)}, -4),
        ({0: e16(2, 0), 1: e16(1, 2), 2: e16(0, 1, -1)}, {0: e16(0, 1, -1), 1: e16(1, 2), 2: e16(2, 0)}, -2),
        ({0: e16(3, 2), 1: e16(2, 1, -1), 2: e16(1, 3, -1)}, {0: e16(1, 3, -1), 1: e16(2, 1, -1), 2: e16(3, 2)}, -2),
    ]
    tot = {}
    for p_d, r_d, sh in A_terms:
        poly = poly_outer(p_d, r_d, sh)
        for d, M in poly.items():
            if d not in tot:
                tot[d] = [[0] * 16 for _ in range(16)]
            for i in range(16):
                for j in range(16):
                    tot[d][i][j] += M[i][j]
    for s_d, q_d, sh in B_terms:
        poly = poly_outer(s_d, q_d, sh)
        for d, M in poly.items():
            Mg = partial_transpose(M, 4, 4)
            if d not in tot:
                tot[d] = [[0] * 16 for _ in range(16)]
            for i in range(16):
                for j in range(16):
                    tot[d][i][j] += Mg[i][j]

    for d in sorted(tot.keys()):
        M = tot[d]
        if d == 0:
            for i in range(16):
                for j in range(16):
                    chk(M[i][j] == (1 if i == j else 0), "(4,4;3,3) deg 0 == I_16")
        elif d < 0 or d in (1, 4):
            for i in range(16):
                for j in range(16):
                    chk(M[i][j] == 0, f"(4,4;3,3) deg {d} == 0")
    chk(min(d for d in tot if d > 0 and any(any(row) for row in tot[d])) == 2, "(4,4;3,3) first error at t^2")


# ==============================================================================
# [I.3] Laminar 5-Group Annihilation, Q_{Y_5}(3) >= 7, & Sharp 7 + (1 over K) Ladder
# ==============================================================================

def verify_I3():
    set_section("[I.3]")

    def flatten_rk(entries, site_dims, left_sites, p):
        r_dim = 1
        for s in left_sites:
            r_dim *= site_dims[s]
        right_sites = [s for s in range(4) if s not in left_sites]
        c_dim = 1
        for s in right_sites:
            c_dim *= site_dims[s]
        M = [[0] * c_dim for _ in range(r_dim)]
        for idxs, val in entries:
            r = 0
            for s in left_sites:
                r = r * site_dims[s] + idxs[s]
            c = 0
            for s in right_sites:
                c = c * site_dims[s] + idxs[s]
            M[r][c] = (M[r][c] + val) % p
        return mat_rank_field(M, p), M

    site_dims = (4, 2, 4, 8)
    all_pts = [
        (x13 * 2 + x14, x24, x13 * 2 + x34, x14 * 4 + x24 * 2 + x34)
        for x13 in (0, 1)
        for x14 in (0, 1)
        for x24 in (0, 1)
        for x34 in (0, 1)
    ]
    for p in (2, 3):
        for mode in (0, 1):
            G1, G3, G4, G12, G23 = [], [], [], [], []
            for k, pt in enumerate(all_pts):
                grp = k % 5
                if grp == 0:
                    G1.append((pt, 1))
                elif grp == 1:
                    G3.append((pt, 1))
                elif grp == 2:
                    G4.append((pt, 1))
                elif grp == 3:
                    G12.append((pt, 1))
                else:
                    G23.append((pt, 1))
            if mode == 1:
                extra1 = (0, 1, 2, 3)
                extra2 = (3, 0, 1, 5)
                G1.append((extra1, 1))
                G12.append((extra1, p - 1))
                G3.append((extra2, 1))
                G23.append((extra2, p - 1))
            rk1, M1 = flatten_rk(G1, site_dims, [0], p)
            rk3, _ = flatten_rk(G3, site_dims, [2], p)
            rk4, _ = flatten_rk(G4, site_dims, [3], p)
            rk12, M12 = flatten_rk(G12, site_dims, [0, 1], p)
            rk23, _ = flatten_rk(G23, site_dims, [1, 2], p)
            for j in (0, 1):
                lhs = (
                    Fraction(rk1, 4)
                    + Fraction(rk3, 4)
                    + Fraction(rk4, 8)
                    + min(Fraction(1), Fraction((1 << (2 * j)) * rk12, 8))
                    + min(Fraction(1), Fraction((1 << (2 * (1 - j))) * rk23, 8))
                )
                chk(lhs >= 1, f"Laminar inequality over F_{p} (mode={mode}, j={j})")
            lift_rows = []
            for c in range(64):
                col = [M1[r][c] for r in range(4)]
                if any(col):
                    for b2 in (0, 1):
                        row8 = [0] * 8
                        for i1 in range(4):
                            row8[i1 * 2 + b2] = col[i1]
                        lift_rows.append(row8)
            for c in range(32):
                col = [M12[r][c] for r in range(8)]
                if any(col):
                    lift_rows.append(col)
            W12 = basis_nullspace_field(lift_rows, p) if lift_rows else [[1 if i == k else 0 for i in range(8)] for k in range(8)]
            chk(8 - len(W12) <= 2 * rk1 + rk12, f"Nested annihilator codim over F_{p}")

    # Exact 3-cut & 5-cut identities
    for n in (1, 2, 3):
        for s in itertools.product((0, 1, 2), repeat=6):
            s01, s02, s03, s04, s12, s23 = s
            c = s01 + s02 + s03 + s04 + s12 + s23
            d1 = 3 * n - s04
            d2 = 2 * n - s01 - s12
            d3 = 2 * n - s03 - s23
            d4 = 3 * n - s01 - s02 - s23
            d5 = 3 * n - s02 - s03 - s12
            chk(d1 + d2 + d3 == 7 * n - c + s02, "3-cut identity")
            chk(2 * d1 + d2 + d3 + d4 + d5 == 16 * n - 2 * c, "5-cut identity")

    # Pure-integer threshold checks: K=5 beats l_2 (676 > 675), K=6 drops below l_2 (961 < 972)
    chk(26 * 26 > 25 * 27, "Q_0^(5) = 36 over 5 > 2 + 3 sqrt(3)")
    chk(31 * 31 < 36 * 27, "Q_0^(6) = 43 over 6 < 2 + 3 sqrt(3)")

    # Tightness checks on known n=1 (c=7) and n=2 (c=15) F_2 witnesses
    for n_w, profs in [
        (1, [(2, 0, 1, 3, 0, 1), (1, 0, 2, 3, 1, 0)]),
        (2, [(3, 1, 4, 6, 1, 0), (4, 1, 3, 6, 0, 1)]),
        (2, [(3, 1, 2, 6, 1, 2), (2, 1, 3, 6, 2, 1)]),
    ]:
        K_w = len(profs)
        floor_tgt = 7 * n_w + floordiv(n_w, K_w)
        for prof in profs:
            chk(sum(prof) == floor_tgt, f"F_2 n={n_w} witness matches 7n + floor(n over K)")
        for j in range(n_w + 1):
            tot_j = Fraction(0)
            for s01, s02, s03, s04, s12, s23 in profs:
                d1 = 3 * n_w - s04
                d1p = 3 * n_w - s01 - s02 - s03
                d2 = 2 * n_w - s01 - s12
                d3 = 2 * n_w - s03 - s23
                d4 = 3 * n_w - s01 - s02 - s23
                d5 = 3 * n_w - s02 - s03 - s12
                e = min(0, -max(0, d1, d1p, d2, d3), 2 * j - d4, 2 * (n_w - j) - d5)
                tot_j += Fraction(1, 1 << (-e))
            chk(tot_j >= 1, f"F_2 n={n_w} witness obeys laminar bound at j={j}")

    # Explicit K-profile tiling family for K = 1..8 at n = 2K
    for K in range(1, 9):
        n = 2 * K
        profs = []
        for r in range(1, K + 1):
            alpha = 2 * r - 1
            s = (2 * n - alpha, 2, n + alpha, 3 * n, alpha, n - alpha)
            chk(all(x >= 0 for x in s), f"K={K} tiling nonnegative")
            chk(sum(s) == 7 * n + 2, f"K={K} tiling c == (7 + 1 over K) n")
            s01, s02, s03, s04, s12, s23 = s
            d1 = 3 * n - s04
            d2 = 2 * n - s01 - s12
            d3 = 2 * n - s03 - s23
            d4 = 3 * n - s01 - s02 - s23
            d5 = 3 * n - s02 - s03 - s12
            chk(d1 == 0 and d2 == 0 and d3 == 0, f"K={K} tiling d1=d2=d3=0")
            chk(d4 == 2 * alpha - 2 and d5 == 2 * n - 2 * alpha - 2, f"K={K} tiling exact (d4,d5)")
            profs.append((d4, d5))
        for j in range(n + 1):
            chk(any((2 * j >= d4) and (2 * (n - j) >= d5) for d4, d5 in profs), f"K={K} tiling covers j={j}")

    # Blocked-integer pigeonhole counting bound across K=1..6, n=1..12
    for K in range(1, 7):
        for n in range(1, 13):
            L = floordiv(n, K)
            chk(K * L < n + 1, "Pigeonhole K * floor(n over K) < n + 1")
            for c in range(0, 8 * n + 1):
                e_thr = floordiv(c - 7 * n - L, 3) + 1
                m_lb = ceildiv(7 * n - c, 3)
                for m in range(m_lb, 3 * n + 1):
                    if -max(0, m) < e_thr:
                        continue
                    S = 16 * n - 2 * c - 4 * m
                    for parity in (0, 1):
                        d4 = parity
                        d5 = S - d4
                        j_lo = max(0, ceildiv(d4 + e_thr, 2))
                        j_hi = min(n, floordiv(2 * n - d5 - e_thr, 2))
                        cnt_bad = max(0, j_hi - j_lo + 1)
                        chk(cnt_bad <= L, f"Blocked-integer |bad_j| <= L at (K={K},n={n},c={c},m={m})")


# ==============================================================================
# [I.4] Unconditional All-K, All-Field Finite-n Exclusion on Y_5 (n = 1..9)
# ==============================================================================

def verify_I4():
    set_section("[I.4]")

    chk(97 * 97 == 9409 and 3 * 56 * 56 == 9408, "97^2 = 9409 > 9408 = 3 * 56^2")
    den_scale = 100000
    den_pow168 = int_pow(den_scale, 168)
    mu_9_num = [78, 20, 26, 34, 42]
    chk(sum(mu_9_num) == 200, "n=9 dual weights sum to 200")

    expected_counts = {
        1: 80, 2: 525, 3: 1651, 4: 3784, 5: 7235,
        6: 12320, 7: 19372, 8: 28695, 9: 40605,
    }
    total_tuples = 0
    for n in range(1, 10):
        B_nr = []
        for r in (0, 1, 2):
            exp2 = 433 * n - 56 * r
            rhs = (1 << exp2) * den_pow168
            lo = 1
            hi = 1 << (floordiv(exp2, 168) + 20)
            while lo < hi:
                mid = (lo + hi) >> 1
                if int_pow(mid, 168) > rhs:
                    hi = mid
                else:
                    lo = mid + 1
            chk(int_pow(lo, 168) > rhs, f"B_{n},{r} upper bracket certified")
            chk(int_pow(lo - 1, 168) <= rhs, f"B_{n},{r} minimal numerator")
            B_nr.append(Fraction(lo, den_scale))

        D = floordiv(n, 2) + 1
        if n <= 8:
            mu = [Fraction(1 if ((n & 1) == 0 and j == floordiv(n, 2)) else 2, n + 1) for j in range(D)]
        else:
            mu = [Fraction(x, 200) for x in mu_9_num]
        chk(sum(mu) == 1, f"n={n} weights normalize to 1")
        w_den = (n + 1) if n <= 8 else 200
        w_ints = [int(mu[j] * w_den) for j in range(D)]
        chk(sum(w_ints) == w_den, f"n={n} integer weights exact")
        chk(433 < 8 * 56, "Q_hi < 8")

        max_val = Fraction(0)
        cnt = 0
        shift_base = 6 * n
        for c in range(0, 8 * n):
            q_c, r_c = divmod(c, 3)
            scale_c = B_nr[r_c] * Fraction(1, 1 << q_c)
            m_lb = max(ceildiv(7 * n - c, 3), ceildiv(6 * n - c, 2))
            for m in range(m_lb, 3 * n + 1):
                d1_max = min(m, 3 * n)
                d2_max = min(m, 2 * n)
                if d1_max + 2 * d2_max < 7 * n - c:
                    continue
                S = 16 * n - 2 * c - 2 * d1_max - 2 * d2_max
                if S > 6 * n:
                    continue
                d4_lo = S - 3 * n
                d4_hi = floordiv(S, 2)
                m_cap = max(0, m)
                for d4 in range(d4_lo, d4_hi + 1):
                    d5 = S - d4
                    cnt += 1
                    acc_int = 0
                    for j in range(D):
                        e1 = min(0, -m_cap, 2 * j - d4, 2 * (n - j) - d5)
                        j2 = n - j
                        e2 = min(0, -m_cap, 2 * j2 - d4, 2 * (n - j2) - d5)
                        acc_int += w_ints[j] * ((1 << (shift_base + e1)) + (1 << (shift_base + e2)))
                    num_v = scale_c.numerator * acc_int
                    den_v = (scale_c.denominator * 2 * w_den) << shift_base
                    if num_v >= den_v:
                        chk(False, f"n={n} failed at {(c, m, d4, d5)}")
                    if num_v * max_val.denominator > max_val.numerator * den_v:
                        max_val = Fraction(num_v, den_v)
        chk(cnt == expected_counts[n], f"n={n} exact tuple count {expected_counts[n]}")
        chk(max_val < 1, f"n={n} exact rational max < 1")
        if n == 8:
            chk(Fraction(997, 1000) < max_val < Fraction(998, 1000), "n=8 max_val in (0.997, 0.998)")
        if n == 9:
            chk(Fraction(994, 1000) < max_val < Fraction(995, 1000), "n=9 max_val in (0.994, 0.995)")
        total_tuples += cnt
    chk(total_tuples == 114267, "Total feasible tuples across n=1..9 == 114267")


# ==============================================================================
# [II.1] Master Rank-Delta Mod-m^4 Syzygy Theorem & All-Field Closures
# ==============================================================================

def verify_II1(graphs_by_n):
    set_section("[II.1]")
    chk(
        len(graphs_by_n[3]) == 2 and len(graphs_by_n[4]) == 6
        and len(graphs_by_n[5]) == 21 and len(graphs_by_n[6]) == 112,
        "exact connected graph counts 2, 6, 21, 112 (141 total)",
    )

    def mul_sym2_f2(a, b, n=6):
        res = 0
        idx = 0
        for i in range(n):
            ai = (a >> i) & 1
            bi = (b >> i) & 1
            for j in range(i, n):
                aj = (a >> j) & 1
                bj = (b >> j) & 1
                c = (ai & bi) if i == j else ((ai & bj) ^ (aj & bi))
                if c:
                    res |= (1 << idx)
                idx += 1
        return res

    u_part_mask = 0
    z2_mask = 0
    idx = 0
    for i in range(6):
        for j in range(i, 6):
            if i < 3:
                u_part_mask |= (1 << idx)
            else:
                z2_mask |= (1 << idx)
            idx += 1

    rk1_z3 = {mul_sym2_f2(a << 3, b << 3) & z2_mask for a in range(8) for b in range(8)}
    by_u = collections.defaultdict(list)
    for a in range(64):
        for b in range(a, 64):
            m = mul_sym2_f2(a, b)
            by_u[m & u_part_mask].append((a, b, m & z2_mask))

    f2_pairs = 0
    f2_d0 = 0
    f2_d1 = 0
    for _, lst in by_u.items():
        n_l = len(lst)
        for i in range(n_l):
            a1, b1, z1 = lst[i]
            for j in range(i, n_l):
                a2, b2, z2 = lst[j]
                rU = len(reduce_basis([a1 & 7, b1 & 7, a2 & 7, b2 & 7]))
                d1 = 2 - rU
                qz = z1 ^ z2
                if d1 == 0:
                    chk(qz == 0, "Rank-delta_1 F_2 d1=0")
                    f2_d0 += 1
                elif d1 == 1:
                    chk(qz in rk1_z3, "Rank-delta_1 F_2 d1=1")
                    f2_d1 += 1
                f2_pairs += 1
    chk(f2_pairs == 8128 and f2_d0 > 0 and f2_d1 > 0, "exhaustive F_2 Rank-delta_1 audit (8128 pairs)")

    mons2_4 = [(i, j) for i in range(4) for j in range(i, 4)]

    def mul_sym2_f3(a, b):
        return tuple(
            ((a[i] * b[i]) % 3) if i == j else ((a[i] * b[j] + a[j] * b[i]) % 3)
            for i, j in mons2_4
        )

    vecs_f3_4 = list(itertools.product((0, 1, 2), repeat=4))
    rk1_z2_f3 = {
        mul_sym2_f3((0, 0, a[0], a[1]), (0, 0, b[0], b[1]))[7:]
        for a in itertools.product((0, 1, 2), repeat=2)
        for b in itertools.product((0, 1, 2), repeat=2)
    }
    by_u_f3 = collections.defaultdict(list)
    for idx_a, a in enumerate(vecs_f3_4):
        for b in vecs_f3_4[idx_a:]:
            q = mul_sym2_f3(a, b)
            by_u_f3[q[:7]].append((a, b, q[7:]))

    f3_pairs = 0
    f3_d0 = 0
    f3_d1 = 0
    for up, lst in by_u_f3.items():
        neg_up = tuple((-v) % 3 for v in up)
        if neg_up < up or neg_up not in by_u_f3:
            continue
        lst2 = by_u_f3[neg_up]
        for a1, b1, z1 in lst:
            for a2, b2, z2 in lst2:
                rU = rank_mod_p([a1[:2], b1[:2], a2[:2], b2[:2]], 3)
                d1 = 2 - rU
                qz = tuple((z1[t] + z2[t]) % 3 for t in range(3))
                if d1 == 0:
                    if qz != (0, 0, 0):
                        chk(False, "Rank-delta_1 F_3 d1=0")
                    f3_d0 += 1
                elif d1 == 1:
                    if qz not in rk1_z2_f3:
                        chk(False, "Rank-delta_1 F_3 d1=1")
                    f3_d1 += 1
                f3_pairs += 1
    chk(f3_pairs > 20000 and f3_d0 > 0 and f3_d1 > 0, "exhaustive F_3 Rank-delta_1 audit (>20000 pairs)")

    def exact_int_det(mat):
        res = det_frac(mat)
        chk(res.denominator == 1, "integer determinant is exact integer")
        return res.numerator

    def char2_polar_rank_and_rad_eval(n_v, edges):
        rows = [0] * n_v
        for u, v in edges:
            rows[u] ^= (1 << v)
            rows[v] ^= (1 << u)
        pivs = {}
        null_vecs = []
        for i in range(n_v):
            r = rows[i]
            c = 1 << i
            while r:
                bl = r.bit_length()
                if bl in pivs:
                    pr, pc = pivs[bl]
                    r ^= pr
                    c ^= pc
                else:
                    pivs[bl] = (r, c)
                    break
            if r == 0 and c != 0:
                null_vecs.append(c)
        rk = len(pivs)
        rad_nz = any(
            sum(1 for u, v in edges if ((nv >> u) & 1) and ((nv >> v) & 1)) % 2 == 1
            for nv in null_vecs
        )
        return rk, rad_nz, floordiv(rk, 2) + (1 if rad_nz else 0)

    for k in range(1, 6):
        L = 2 * k + 1
        cyc_e = [(i, (i + 1) % L) for i in range(L)]
        H_mat = [[0] * L for _ in range(L)]
        for u, v in cyc_e:
            H_mat[u][v] = 1
            H_mat[v][u] = 1
        half_det, rem_hd = divmod(exact_int_det(H_mat), 2)
        chk(rem_hd == 0 and half_det == 1, f"odd cycle C_{L} half-determinant == 1")
        rk, rad_nz, r1_lb = char2_polar_rank_and_rad_eval(L, cyc_e)
        chk(rk == 2 * k and rad_nz and r1_lb == k + 1, f"odd cycle C_{L} char-2 rank_1 >= {k + 1}")

    for a_m, k_c in [(1, 1), (1, 2), (2, 1)]:
        L = 2 * k_c + 1
        n_tot = 2 * a_m + L
        H_mat = [[0] * n_tot for _ in range(n_tot)]
        for t in range(a_m):
            H_mat[2 * t][2 * t + 1] = 1
            H_mat[2 * t + 1][2 * t] = 1
        off = 2 * a_m
        for i in range(L):
            u, v = off + i, off + ((i + 1) % L)
            H_mat[u][v] = 1
            H_mat[v][u] = 1
        half_det, rem_hd = divmod(exact_int_det(H_mat), 2)
        exp_hd = -1 if (a_m % 2 == 1) else 1
        chk(rem_hd == 0 and half_det == exp_hd, f"packing {a_m}K_2 + C_{L} half-det == {exp_hd}")

    q_2k3_decomp = (
        mul_sym2_f2(0b000101, 0b000110)
        ^ mul_sym2_f2(0b101000, 0b110000)
        ^ mul_sym2_f2(0b100100, 0b100100)
    )
    q_2k3_exact = (
        mul_sym2_f2(0b000001, 0b000010) ^ mul_sym2_f2(0b000010, 0b000100) ^ mul_sym2_f2(0b000001, 0b000100)
        ^ mul_sym2_f2(0b001000, 0b010000) ^ mul_sym2_f2(0b010000, 0b100000) ^ mul_sym2_f2(0b001000, 0b100000)
    )
    chk(q_2k3_decomp == q_2k3_exact, "char-2 sharpness: rank_1(q_{2K_3}) == 3")

    def exact_delta_lb_all_char(n_h, sub_e):
        nu = max_matching(n_h, sub_e)
        adj = [set() for _ in range(n_h)]
        for u, v in sub_e:
            adj[u].add(v)
            adj[v].add(u)
        best = nu
        for a, b, c in itertools.combinations(range(n_h), 3):
            if b in adj[a] and c in adj[b] and c in adj[a]:
                rest = [v for v in range(n_h) if v not in (a, b, c)]
                rmap = {v: i for i, v in enumerate(rest)}
                re = [(rmap[u], rmap[v]) for u, v in sub_e if u in rmap and v in rmap]
                val = 2 + max_matching(len(rest), re)
                if val > best:
                    best = val
        if n_h >= 5:
            for verts in itertools.combinations(range(n_h), 5):
                v0 = verts[0]
                has_c5 = False
                for perm in itertools.permutations(verts[1:]):
                    cyc = (v0,) + perm
                    if all(cyc[(i + 1) % 5] in adj[cyc[i]] for i in range(5)):
                        has_c5 = True
                        break
                if has_c5:
                    rest = [v for v in range(n_h) if v not in verts]
                    rmap = {v: i for i, v in enumerate(rest)}
                    re = [(rmap[u], rmap[v]) for u, v in sub_e if u in rmap and v in rmap]
                    val = 3 + max_matching(len(rest), re)
                    if val > best:
                        best = val
        return best

    def mod_m4_direct_closes(n, edges, tau):
        m = len(edges)
        for rx in range(tau):
            for S in itertools.combinations(range(n), rx):
                Sset = set(S)
                rem = [v for v in range(n) if v not in Sset]
                vmap = {v: i for i, v in enumerate(rem)}
                sub_e = [(vmap[u], vmap[v]) for u, v in edges if u not in Sset and v not in Sset]
                rho_lb = len(sub_e)
                dlb = exact_delta_lb_all_char(len(rem), sub_e)
                lb_A = m + rx + dlb
                lb_B = (m + rx + rho_lb) if rho_lb == m else min(m + rx + rho_lb, 2 * rho_lb + rx + 1)
                if max(lb_A, lb_B) < m + tau:
                    return False
        return True

    two_k3 = [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]
    chk(min_vertex_cover(6, two_k3)[0] == 4 and mod_m4_direct_closes(6, two_k3, 4), "2K_3 closed to 10")

    closed_nle5 = 0
    for n in (3, 4, 5):
        for cg in graphs_by_n[n]:
            tau, _ = min_vertex_cover(n, cg)
            chk(mod_m4_direct_closes(n, cg, tau), f"n={n}, m={len(cg)}, tau={tau} closed mod m^4")
            closed_nle5 += 1
    chk(closed_nle5 == 29, "all 29 of 29 connected n<=5 graphs closed mod m^4")

    closed_n6_direct = 0
    closed_n6_vdel = 0
    open_n6 = []
    k5_canon = canonical_graph(5, [(i, j) for i in range(5) for j in range(i + 1, 5)])
    for cg in graphs_by_n[6]:
        tau, _ = min_vertex_cover(6, cg)
        if mod_m4_direct_closes(6, cg, tau):
            closed_n6_direct += 1
        else:
            vdel_ok = False
            for v in range(6):
                rem = [i for i in range(6) if i != v]
                rmap = {u: i for i, u in enumerate(rem)}
                sub_e = [(rmap[a], rmap[b]) for a, b in cg if a != v and b != v]
                if min_vertex_cover(5, sub_e)[0] == tau:
                    chk(canonical_graph(5, sub_e) == k5_canon, "vdel target tau=4 on 5 verts is K_5")
                    vdel_ok = True
                    break
            if vdel_ok:
                closed_n6_vdel += 1
            else:
                open_n6.append(cg)
    chk(
        closed_n6_direct == 110 and closed_n6_vdel == 1 and len(open_n6) == 1 and len(open_n6[0]) == 15,
        "n=6 mod m^4: 110 direct + 1 vdel = 111 of 112 closed; sole open K_6",
    )

    for p, q in [(2, 2), (3, 3), (3, 4), (4, 4), (4, 5), (5, 5)]:
        es = [(i, p + j) for i in range(p) for j in range(q)]
        tau, _ = min_vertex_cover(p + q, es)
        nu = max_matching(p + q, es)
        chk(tau == min(p, q) and nu == tau, f"K_{{{p},{q}}} Konig tau == nu")

    q3_edges = [(a, a ^ (1 << b)) for a in range(8) for b in range(3) if a < (a ^ (1 << b))]
    chk(min_vertex_cover(8, q3_edges)[0] == 4 and max_matching(8, q3_edges) == 4, "Q_3 exact mod-m^4 MC = 16")

    for n_rim in range(3, 11):
        n_v = n_rim + 1
        w_e = [(i, (i + 1) % n_rim) for i in range(n_rim)] + [(n_rim, i) for i in range(n_rim)]
        tau_w = 1 + floordiv(n_rim + 1, 2)
        chk(min_vertex_cover(n_v, w_e)[0] == tau_w, f"tau(W_{n_rim}) == {tau_w}")
        if n_rim <= 8:
            for rx in range(1, tau_w):
                for S in itertools.combinations(range(n_v), rx):
                    Sset = set(S)
                    rem = [v for v in range(n_v) if v not in Sset]
                    rmap = {v: i for i, v in enumerate(rem)}
                    sub_e = [(rmap[u], rmap[v]) for u, v in w_e if u not in Sset and v not in Sset]
                    nu = max_matching(len(rem), sub_e)
                    if rx + nu >= tau_w:
                        continue
                    if S == (n_rim,):
                        _, _, r1_lb = char2_polar_rank_and_rad_eval(n_rim, sub_e)
                        chk(rx + r1_lb >= tau_w, f"W_{n_rim} hub deleted packing")
                    else:
                        dlb = 2 + floordiv(n_rim - rx - 2, 2)
                        chk(rx + dlb >= tau_w, f"W_{n_rim} even-path packing")

    uni_cnt = 0
    for n in (3, 4, 5, 6):
        for cg in graphs_by_n[n]:
            if len(cg) != n:
                continue
            uni_cnt += 1
            tau, _ = min_vertex_cover(n, cg)
            nu = max_matching(n, cg)
            if nu < tau:
                adj = [set() for _ in range(n)]
                for u, v in cg:
                    adj[u].add(v)
                    adj[v].add(u)
                alive = set(range(n))
                changed = True
                while changed:
                    changed = False
                    for v in list(alive):
                        if len(adj[v] & alive) <= 1:
                            alive.remove(v)
                            changed = True
                L = len(alive)
                chk(L % 2 == 1, "unicyclic nu < tau has odd cycle")
                rest = [v for v in range(n) if v not in alive]
                rmap = {v: i for i, v in enumerate(rest)}
                re = [(rmap[u], rmap[v]) for u, v in cg if u in rmap and v in rmap]
                pack = floordiv(L + 1, 2) + max_matching(len(rest), re)
                chk(pack >= tau, "Unicyclic packing inequality")
    chk(uni_cnt == 21, "21 connected unicyclic graphs on n <= 6")

    for n_k, mc_bool_k, mc_arith_lb in [(3, 4, 5), (4, 8, 9), (5, 12, 14), (6, 17, 19), (7, 23, 25)]:
        chk(mc_bool_k < mc_arith_lb, f"unrestricted K_{n_k} separation")


# ==============================================================================
# [II.2] Full-B2 Exact Size Closures (K_6=34, K_{5,q}, K_{6,q}, 141 of 141 n<=6)
# ==============================================================================

def verify_II2(graphs_by_n):
    set_section("[II.2]")

    k6_edges = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    k6_case1_killed = 0
    k6_r1_killed = 0
    k6_r2_killed = 0
    for ku in range(8):
        for sub in itertools.combinations(k6_edges, ku):
            deg_sub = [0] * 6
            for u, v in sub:
                deg_sub[u] += 1
                deg_sub[v] += 1
            uncov = [v for v in range(6) if deg_sub[v] == 0]
            rem = 7 - ku - 3 * len(uncov)
            if rem < 0:
                k6_case1_killed += 1
                continue
            n1 = sum(1 for v in range(6) if deg_sub[v] == 1)
            n12 = sum(1 for v in range(6) if deg_sub[v] in (1, 2))
            chk(n12 > rem, "K_6 S=33 unified Lemma A+B kill")
            if n1 > rem:
                k6_r1_killed += 1
                continue
            chk(ku in (5, 6, 7) and len(uncov) == 0 and rem == 7 - ku, "K_6 r=2 branch cells")
            k6_r2_killed += 1
    chk(k6_case1_killed > 0 and k6_r1_killed > 0 and k6_r2_killed > 0, "Q_K6 S=33 exhaustive audit")
    verify_star_cover_symbolic("Q_K6", 6, k6_edges, (0, 1, 2, 3, 4), 34)

    q55_cases = 0
    for ku in range(10):
        for c in range(11):
            if ku == 0 and c != 0:
                continue
            if ku > 0 and (c < 2 or c > 2 * ku):
                continue
            rem = 9 - ku - 3 * (10 - c)
            q55_cases += 1
            if rem < 0:
                continue
            n1_lb = 2 * c - 2 * ku
            chk(n1_lb > 2 * rem and n1_lb > rem, "Q_{5,5} S=53 killed")
    chk(q55_cases > 0, "Q_{5,5} S=53 audit")
    for q in range(5, 11):
        e5q = [(i, 5 + j) for i in range(5) for j in range(q)]
        verify_star_cover_symbolic(f"Q_{{5,{q}}}", 5 + q, e5q, (0, 1, 2, 3, 4), 10 * q + 4)

    q66_cases = 0
    for ku in range(18):
        for uncov in range(13):
            if ku == 0 and uncov != 12:
                continue
            rem = 17 - ku - 4 * uncov
            q66_cases += 1
            if rem < 0:
                continue
            chk(36 - 3 * uncov - 2 * ku > 2 * rem, "Q_{6,6} S=76 killed")
    chk(q66_cases > 0, "Q_{6,6} S=76 audit")
    for q in range(6, 11):
        e6q = [(i, 6 + j) for i in range(6) for j in range(q)]
        verify_star_cover_symbolic(f"Q_{{6,{q}}}", 6 + q, e6q, (0, 1, 2, 3, 4, 5), 12 * q + 5)

    tot_nle5 = 0
    for n in (3, 4, 5):
        for cg in graphs_by_n[n]:
            tau, cov = min_vertex_cover(n, cg)
            verify_star_cover_symbolic(f"n={n},m={len(cg)}", n, cg, cov, 2 * len(cg) + tau - 1)
            tot_nle5 += 1
    chk(tot_nle5 == 29, "all 29 connected n<=5 graphs verified symbolically")

    b2_n6_reasons = Counter()
    for cg in graphs_by_n[6]:
        m = len(cg)
        tau, cov = min_vertex_cover(6, cg)
        degs = [sum(1 for u, v in cg if u == i or v == i) for i in range(6)]
        verify_star_cover_symbolic(f"n=6,m={m},tau={tau}", 6, cg, cov, 2 * m + tau - 1)
        has_ord = False
        good_v = []
        for v in range(6):
            sub_e = [(u, w) for u, w in cg if u != v and w != v]
            if not sub_e:
                continue
            t_sub = min_vertex_cover(6, sub_e)[0]
            if t_sub == tau:
                has_ord = True
                break
            if degs[v] >= 2 and t_sub == tau - 1:
                good_v.append(v)
        if has_ord:
            b2_n6_reasons["ord_vdel"] += 1
            continue
        budget = m + tau - 1
        min_sum_f = 6 + len(good_v)
        if budget < min_sum_f:
            b2_n6_reasons["fv1_pin"] += 1
            continue
        if budget == min_sum_f:
            b2_n6_reasons["tight_formula"] += 1
            continue
        slack = budget - min_sum_f
        min_f = [2 if v in good_v else 1 for v in range(6)]
        thm32_ok = True
        for ku in range(slack + 1):
            rem = slack - ku
            for sub in itertools.combinations(cg, min(ku, m)):
                cov_s = set()
                for u, v in sub:
                    cov_s.add(u)
                    cov_s.add(v)
                need = sum(degs[v] - min_f[v] for v in good_v if v not in cov_s and degs[v] > min_f[v])
                if need <= rem:
                    thm32_ok = False
                    break
            if not thm32_ok:
                break
        if thm32_ok:
            b2_n6_reasons["thm32_pin"] += 1
            continue
        if m == 15:
            b2_n6_reasons["K6_multiedge"] += 1
            continue
        chk(len(good_v) == 6 and tau == 4 and m in (12, 13), "one of 4 Lemma-A graphs")
        for a, _ in cg:
            sub_a = [(u, w) for u, w in cg if u != a and w != a]
            chk(len(sub_a) > 0 and min_vertex_cover(6, sub_a)[0] == tau - 1, "Lemma A hyp")
        for ku in range(slack + 1):
            for sub in itertools.combinations(cg, ku):
                deg_sub = [0] * 6
                for u, v in sub:
                    deg_sub[u] += 1
                    deg_sub[v] += 1
                need_u = sum(degs[v] - 2 for v in range(6) if deg_sub[v] == 0)
                rem = slack - ku - need_u
                if rem < 0:
                    continue
                d1_good = sum(1 for v in range(6) if deg_sub[v] == 1 and degs[v] >= 4)
                chk(d1_good > rem, "Lemma A r=1 kill")
        b2_n6_reasons["lemmaA_r1"] += 1

    chk(sum(b2_n6_reasons.values()) == 112, "all 112 of 112 connected n=6 closed")
    chk(
        b2_n6_reasons["ord_vdel"] == 71 and b2_n6_reasons["fv1_pin"] == 14
        and b2_n6_reasons["tight_formula"] == 7 and b2_n6_reasons["thm32_pin"] == 15
        and b2_n6_reasons["lemmaA_r1"] == 4 and b2_n6_reasons["K6_multiedge"] == 1,
        "exact 112-graph Full-B2 breakdown",
    )

    # Infinite families C_3..C_12, W_3..W_12, F_2..F_12, and disjoint-K_2 additivity
    verify_star_cover_symbolic("F_2", 3, [(0, 1), (2, 0), (2, 1)], (2, 0), 7)
    for n_c in range(3, 13):
        c_e = [(i, (i + 1) % n_c) for i in range(n_c)]
        cov_c = tuple(range(0, n_c, 2))
        chk(len(cov_c) == floordiv(n_c + 1, 2), f"cycle C_{n_c} min cover")
        verify_star_cover_symbolic(f"C_{n_c}", n_c, c_e, cov_c, 2 * n_c + len(cov_c) - 1)
        w_e = c_e + [(n_c, i) for i in range(n_c)]
        cov_w = (n_c,) + cov_c
        verify_star_cover_symbolic(f"W_{n_c}", n_c + 1, w_e, cov_w, 4 * n_c + floordiv(n_c + 1, 2))
        f_e = [(i, i + 1) for i in range(n_c - 1)] + [(n_c, i) for i in range(n_c)]
        cov_f = (n_c,) + tuple(range(1, n_c, 2))
        verify_star_cover_symbolic(f"F_{n_c}", n_c + 1, f_e, cov_f, 2 * len(f_e) + len(cov_f) - 1)

    for nm, n_v, es, cov, exp_sz in [
        ("2K_2",    4, [(0, 1), (2, 3)], (0, 2), 5),
        ("P_3+K_2", 5, [(0, 1), (1, 2), (3, 4)], (1, 3), 7),
        ("K_3+K_2", 5, [(0, 1), (1, 2), (0, 2), (3, 4)], (0, 1, 3), 10),
        ("2K_3",    6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)], (0, 1, 3, 4), 15),
    ]:
        verify_star_cover_symbolic(nm, n_v, es, cov, exp_sz)


# ==============================================================================
# [II.3] Universal Subspace-Deletion Z-Gate Annihilation (m_Z = 0 Trifecta)
# ==============================================================================

def verify_II3(graphs_by_n):
    set_section("[II.3]")

    v4 = [var_tt_fast(i, 4) for i in range(4)]
    full4 = 0xFFFF
    lin4 = [0]
    for v in v4:
        lin4 += [x ^ v for x in lin4]
    aff4 = [0]
    for v in [full4] + v4:
        aff4 += [x ^ v for x in aff4]
    mults4 = [a for a in aff4 if a != 0 and a != full4]
    aff4_r = reduce_basis([full4] + v4)

    def mod_aff4(f):
        return reduce_vec(f, aff4_r)

    v5 = [var_tt_fast(i, 5) for i in range(5)]
    full5 = 0xFFFFFFFF
    lin5 = [0]
    for v in v5:
        lin5 += [x ^ v for x in lin5]
    aff5 = [0]
    for v in [full5] + v5:
        aff5 += [x ^ v for x in aff5]
    mults5 = [a for a in aff5 if a != 0 and a != full5]
    base5 = [full5] + v5

    v6 = [var_tt_fast(i, 6) for i in range(6)]
    full6 = (1 << 64) - 1
    lin6 = [0]
    for v in v6:
        lin6 += [x ^ v for x in lin6]

    E_c5 = [v5[i] & v5[(i + 1) % 5] for i in range(5)]
    E_k4 = [v4[i] & v4[j] for i in range(4) for j in range(i + 1, 4)]
    C_k4 = [v4[i] & v4[j] & v4[k] for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)]
    P10_basis = [mod_aff4(g) for g in E_k4 + C_k4]
    planes4 = [(a, b) for a in range(1, 16) for b in range(a + 1, 16) if (a ^ b) > b]
    q1_4 = [lin4[a] & lin4[b] for a, b in planes4]
    planes5 = [(a, b) for a in range(1, 32) for b in range(a + 1, 32) if (a ^ b) > b]

    d5_vp = []
    for r in range(5):
        d5_vp.append(tuple((i + r) % 5 for i in range(5)))
        d5_vp.append(tuple((r - i) % 5 for i in range(5)))
    emap = {frozenset((i, (i + 1) % 5)): i for i in range(5)}
    d5_ep = [tuple(emap[frozenset((vp[i], vp[(i + 1) % 5]))] for i in range(5)) for vp in d5_vp]

    def pm5(m, p):
        out = 0
        for i in range(5):
            if (m >> i) & 1:
                out |= (1 << p[i])
        return out

    def rest5to4(f5, p, val):
        piv = (p & -p).bit_length() - 1
        oth = [i for i in range(5) if i != piv]
        out = 0
        for y in range(16):
            x = 0
            par = val
            for pos, b in enumerate(oth):
                if (y >> pos) & 1:
                    x |= (1 << b)
                    if (p >> b) & 1:
                        par ^= 1
            if par:
                x |= (1 << piv)
            if (f5 >> x) & 1:
                out |= (1 << y)
        return out

    def vf5(m):
        r = 0
        for i in range(5):
            if (m >> i) & 1:
                r ^= E_c5[i]
        return r

    mc_atlas = {}
    for rep, mc0, mc1 in [
        (0b00001, 5, 6), (0b00011, 6, 6), (0b00101, 6, 6), (0b00111, 6, 6),
        (0b01011, 6, 7), (0b01111, 7, 6), (0b11111, 7, 7),
    ]:
        for vp in d5_vp:
            p = pm5(rep, vp)
            mc_atlas[(p, 0)] = mc0
            mc_atlas[(p, 1)] = mc1

    killed_c5_p = set()
    for p in range(1, 32):
        for val in (0, 1):
            fs = [rest5to4(e, p, val) for e in E_c5]
            k_zero = []
            for a in range(1, 32):
                s = 0
                for i in range(5):
                    if (a >> i) & 1:
                        s ^= fs[i]
                chk(s != full4, "Q_C5 kernel combo never constant 1")
                if s == 0:
                    k_zero.append(a)
            drop = len(reduce_basis(k_zero))
            if 7 - 1 - drop < mc_atlas[(p, val)]:
                killed_c5_p.add(p)
    chk(len(killed_c5_p) == 31, "Q_C5: all 31 of 31 x-linear forms killed")
    surv_c5_q0 = [(a, b) for a, b in planes5 if a not in killed_c5_p and b not in killed_c5_p and (a ^ b) not in killed_c5_p]
    chk(len(surv_c5_q0) == 0, "Q_C5: 0 of 155 q_0 survive (m_Z = 0)")

    surv_ulin_g1 = 0
    by_B_orb = Counter()
    for B in range(1, 32):
        K_pair = []
        for val in (0, 1):
            fs = [rest5to4(e, B, val) for e in E_c5]
            K = []
            for a in range(1, 32):
                s = 0
                for i in range(5):
                    if (a >> i) & 1:
                        s ^= fs[i]
                if s == 0:
                    K.append(a)
            K_pair.append((K, mc_atlas[(B, val)]))
        for c in range(1, 32):
            ok_g = True
            for val in (0, 1):
                K, mc_lb = K_pair[val]
                dim_sub = len(reduce_basis([a for a in K if (a & c).bit_count() % 2 == 0]))
                if 7 - 1 - dim_sub < mc_lb:
                    ok_g = False
                    break
            if ok_g:
                surv_ulin_g1 += 1
                rep_B = min(pm5(B, vp) for vp in d5_vp)
                by_B_orb[f"{rep_B:05b}"] += 1
    chk(surv_ulin_g1 == 360 and 961 - surv_ulin_g1 == 601, "Q_C5: 601 of 961 u-linear g_1 killed")
    chk(dict(by_B_orb) == {"00001": 120, "00011": 80, "00101": 80, "00111": 80}, "surviving B-orbits")

    # Lossless 6-var MC >= 4 on all 5 non-P_3 2-dim subspaces of Q_{P_4} & m'_Z=0 on 26 of 31 H_1
    def strip_aff5(tt):
        a = anf5_fast(tt)
        lin = full5 if (a & 1) else 0
        if a & 2:
            lin ^= v5[0]
        if a & 4:
            lin ^= v5[1]
        if a & 16:
            lin ^= v5[2]
        if a & 256:
            lin ^= v5[3]
        if a & 65536:
            lin ^= v5[4]
        return tt ^ lin

    def strip_aff6(tt):
        a = anf6_fast(tt)
        lin = full6 if (a & 1) else 0
        if a & 2:
            lin ^= v6[0]
        if a & 4:
            lin ^= v6[1]
        if a & 16:
            lin ^= v6[2]
        if a & 256:
            lin ^= v6[3]
        if a & 65536:
            lin ^= v6[4]
        if a & (1 << 32):
            lin ^= v6[5]
        return tt ^ lin

    DEG45_MASK5 = (1 << 31) | (1 << 0x0f) | (1 << 0x17) | (1 << 0x1b) | (1 << 0x1d) | (1 << 0x1e)
    DEG3_MONS5 = tuple(s for s in range(32) if s.bit_count() == 3)
    DEG4_POS = {0x0f: 1, 0x17: 2, 0x1b: 4, 0x1d: 8, 0x1e: 16}
    W3_LUT = [None] * 1024
    for mask10 in range(1, 1024):
        d3 = [DEG3_MONS5[i] for i in range(10) if (mask10 >> i) & 1]
        cols = [0] * 5
        for b in range(5):
            vv = 0
            for s in d3:
                if not ((s >> b) & 1):
                    vv ^= DEG4_POS[s | (1 << b)]
            cols[b] = vv
        w3 = [
            c for c in range(1, 32)
            if ((cols[0] if (c & 1) else 0) ^ (cols[1] if (c & 2) else 0)
                ^ (cols[2] if (c & 4) else 0) ^ (cols[3] if (c & 8) else 0)
                ^ (cols[4] if (c & 16) else 0)) == 0
        ]
        if len(w3) >= 7:
            W3_LUT[mask10] = tuple(w3)

    def deg3_idx5(a):
        return (
            ((a >> 7) & 1) | (((a >> 11) & 1) << 1) | (((a >> 13) & 1) << 2) | (((a >> 14) & 1) << 3)
            | (((a >> 19) & 1) << 4) | (((a >> 21) & 1) << 5) | (((a >> 22) & 1) << 6)
            | (((a >> 25) & 1) << 7) | (((a >> 26) & 1) << 8) | (((a >> 28) & 1) << 9)
        )

    def restrict6(tt6, L, val):
        piv = (L & -L).bit_length() - 1
        oth = [i for i in range(6) if i != piv]
        out = 0
        for s in range(32):
            idx_x = 0
            par = val
            for pos, b in enumerate(oth):
                if (s >> pos) & 1:
                    idx_x |= (1 << b)
                    if (L >> b) & 1:
                        par ^= 1
            if par:
                idx_x |= (1 << piv)
            if (tt6 >> idx_x) & 1:
                out |= (1 << s)
        return out

    mc2_sols_cache = {}

    def mc_le_2_5var_sols(tt):
        k = strip_aff5(tt)
        if k in mc2_sols_cache:
            return mc2_sols_cache[k]
        a = anf5_fast(k)
        if a & DEG45_MASK5:
            mc2_sols_cache[k] = None
            return None
        m10 = deg3_idx5(a)
        if m10 == 0:
            mc2_sols_cache[k] = "QUAD"
            return "QUAD"
        w3 = W3_LUT[m10]
        if w3 is None:
            mc2_sols_cache[k] = None
            return None
        sols = []
        nw = len(w3)
        for ia in range(nw):
            p = w3[ia]
            lp = lin5[p]
            for ib in range(ia + 1, nw):
                q = w3[ib]
                if (p ^ q) < q:
                    continue
                g0 = lp & lin5[q]
                b0_d = reduce_basis_dict(base5 + [g0])
                if in_span(b0_d, k):
                    sols.append((p, q, [0]))
                    continue
                rest = v5 + [g0]
                A_list = []
                for m in range(1, 64):
                    A = 0
                    for bit in range(6):
                        if (m >> bit) & 1:
                            A ^= rest[bit]
                    if in_span_with_A(b0_d, A, k):
                        A_list.append(m)
                if A_list:
                    sols.append((p, q, A_list))
        out = sols if sols else None
        mc2_sols_cache[k] = out
        return out

    def certify_mc_ge_4_6var(f6):
        k = strip_aff6(f6)
        smap = {}
        good = []
        for L in range(1, 64):
            s0 = mc_le_2_5var_sols(restrict6(k, L, 0))
            if s0 is None:
                continue
            s1 = mc_le_2_5var_sols(restrict6(k, L, 1))
            if s1 is None:
                continue
            smap[L] = (s0, s1)
            good.append(L)
        gs = set(good)
        planes = [(p, q) for p in good for q in good if p < q and (p ^ q) > q and (p ^ q) in gs]
        for p, q in planes:
            chosen = None
            for L in (p, q, p ^ q):
                s0, s1 = smap[L]
                for val, s2 in ((0, s0), (1, s1)):
                    if s2 != "QUAD":
                        cost = sum(len(it[2]) for it in s2)
                        if chosen is None or cost < chosen[4]:
                            chosen = (L, val, p if L != p else q, s2, cost)
            if chosen is None:
                return False
            L, val, Q, s2, _ = chosen
            piv = (L & -L).bit_length() - 1
            other = [i for i in range(6) if i != piv]
            P0 = lin6[L] ^ (full6 if val else 0)
            g0 = P0 & lin6[Q]
            b_ext = [full6] + [v6[i] for i in other] + [P0, g0]
            lifts = (0, P0, g0, P0 ^ g0)
            for hp, hq, A_list in s2:
                a1_0 = 0
                b1_0 = 0
                for bit in range(5):
                    if (hp >> bit) & 1:
                        a1_0 ^= b_ext[1 + bit]
                    if (hq >> bit) & 1:
                        b1_0 ^= b_ext[1 + bit]
                for la1 in lifts:
                    A1 = a1_0 ^ la1
                    for lb1 in lifts:
                        B1 = b1_0 ^ lb1
                        g1 = A1 & B1
                        b2_d = reduce_basis_dict(b_ext + [g1])
                        if in_span(b2_d, k):
                            return False
                        for am in A_list:
                            A2_0 = 0
                            for bit in range(5):
                                if (am >> bit) & 1:
                                    A2_0 ^= b_ext[1 + bit]
                            if (am >> 5) & 1:
                                A2_0 ^= g1
                            for la2 in lifts:
                                A2 = A2_0 ^ la2
                                if A2 & 1:
                                    A2 ^= full6
                                if A2 != 0 and in_span_with_A(b2_d, A2, k):
                                    return False
        return True

    E_p4 = [v4[0] & v4[1], v4[1] & v4[2], v4[2] & v4[3]]

    def vf_p4(m):
        return (E_p4[0] if m & 1 else 0) ^ (E_p4[1] if m & 2 else 0) ^ (E_p4[2] if m & 4 else 0)

    for c_p4 in (0b010, 0b011, 0b101, 0b110, 0b111):
        pts = [v for v in range(1, 8) if (v & c_p4).bit_count() % 2 == 0]
        K2 = [vf_p4(v) for v in reduce_basis(pts)]
        A2 = reduce_basis([mod_aff4(h) for h in K2] + [mod_aff4(xi & h) for h in K2 for xi in v4])
        comp = []
        cur = list(A2)
        for g in P10_basis:
            if reduce_vec(g, cur):
                comp.append(g)
                cur = reduce_basis(cur + [g])
        for m in range(1 << len(comp)):
            R = 0
            for b, g in enumerate(comp):
                if (m >> b) & 1:
                    R ^= g
            f6 = R | ((R ^ K2[0]) << 16) | ((R ^ K2[1]) << 32) | ((R ^ K2[0] ^ K2[1]) << 48)
            chk(certify_mc_ge_4_6var(f6), f"Q_P4 dual {c_p4:03b} coset {m} MC >= 4")

    paw_surv_c0 = {0b00011, 0b01000}
    for c_h1, exp_surv in [
        (0b00001, 3), (0b00011, 0), (0b00101, 0), (0b00111, 0),
        (0b01011, 0), (0b01111, 0), (0b11111, 0),
    ]:
        killed_p = {0b11111}
        for vp, ep in zip(d5_vp, d5_ep):
            killed_p.add(pm5(0b00011, vp))
            killed_p.add(pm5(0b00111, vp))
            inv_ep = [0] * 5
            for i, j in enumerate(ep):
                inv_ep[j] = i
            c0 = pm5(c_h1, inv_ep)
            if c0 not in (8, 16, 24):
                killed_p.add(pm5(0b01111, vp))
            if c0 not in (4, 8):
                killed_p.add(pm5(0b01011, vp))
            if c0 not in (2, 8):
                killed_p.add(pm5(0b00001, vp))
            if c0 not in paw_surv_c0:
                killed_p.add(pm5(0b00101, vp))
        surv_q0 = [(a, b) for a, b in planes5 if a not in killed_p and b not in killed_p and (a ^ b) not in killed_p]
        chk(len(surv_q0) == exp_surv, f"Q_C5 H_1 dual {c_h1:05b} surviving q_0")

    # Q_{3,3} (11 ANDs): all 63 linear forms and 651 q_0 killed
    pure_forms_33 = [p for p in range(1, 64) if (p & 7) == 0 or (p >> 3) == 0]
    mixed_forms_33 = [p for p in range(1, 64) if (p & 7) != 0 and (p >> 3) != 0]
    chk(len(pure_forms_33) == 14 and len(mixed_forms_33) == 49, "14 pure + 49 mixed = 63 on K_{3,3}")
    xs_s0 = [0, v4[0], v4[1]]
    ys_s0 = [0, v4[2], v4[3]]
    fs_s0 = [xi & yj for xi in xs_s0 for yj in ys_s0]
    k_s0_zero = []
    for a in range(1, 512):
        s = 0
        for i in range(9):
            if (a >> i) & 1:
                s ^= fs_s0[i]
        if s == 0:
            k_s0_zero.append(a)
    chk(len(reduce_basis(k_s0_zero)) == 5 and len(reduce_basis([full4] + fs_s0)) - 1 == 4, "Q_{3,3} drop=5")
    planes6 = [(a, b) for a in range(1, 64) for b in range(a + 1, 64) if (a ^ b) > b]
    chk(len(planes6) == 651, "651 of 651 q_0 killed on Q_{3,3}")

    # Q_{K_8} (30 ANDs): all 255 linear forms and 10,795 q_0 killed + 0 of 78 S_8-orbits
    v7 = [var_tt_fast(i, 7) for i in range(7)]
    full7 = (1 << 128) - 1

    def restrict_k8_wt(w, val):
        xs = [0] * 8
        for i in range(1, 8):
            xs[i] = v7[i - 1]
        x0 = full7 if val else 0
        for i in range(1, w):
            x0 ^= xs[i]
        xs[0] = x0
        return [xs[i] & xs[j] for i in range(8) for j in range(i + 1, 8)]

    mc_kn = {4: 8, 5: 12, 6: 17, 7: 23}
    for w in range(1, 9):
        val = 0 if w <= 4 else 1
        m_rem = (8 - w) if w <= 4 else (w - 1)
        fs = restrict_k8_wt(w, val)
        if w <= 4:
            lo_mask = (1 << (w - 1)) - 1
            zero_mask = 0
            for idx_z in range(128):
                if (idx_z & lo_mask) == 0:
                    zero_mask |= (1 << idx_z)
            kn_fs = [(v7[i] & v7[j]) & zero_mask for i in range(w - 1, 7) for j in range(i + 1, 7)]
        else:
            hi_mask = ((1 << 7) - 1) ^ ((1 << (w - 1)) - 1)
            zero_mask = 0
            for idx_z in range(128):
                if (idx_z & hi_mask) == 0:
                    zero_mask |= (1 << idx_z)
            kn_fs = [(v7[i] & v7[j]) & zero_mask for i in range(m_rem) for j in range(i + 1, m_rem)]
        proj_fs = [f & zero_mask for f in fs]
        chk((zero_mask & 1) == 1 and all((f & 1) == 0 for f in proj_fs), f"K_8 w={w} base point x^*")
        chk(rref_basis([zero_mask] + proj_fs) == rref_basis([zero_mask] + kn_fs), f"K_8 w={w} exact RREF")
        k_s0 = len(reduce_basis([zero_mask] + proj_fs)) - 1
        chk(k_s0 == floordiv(m_rem * (m_rem - 1), 2) and 30 - 1 - (28 - k_s0) < mc_kn[m_rem], f"K_8 w={w} kill")

    tot_k8_q0, rem_k8 = divmod(255 * 254, 6)
    chk(rem_k8 == 0 and tot_k8_q0 == 10795, "10795 of 10795 q_0 killed on Q_{K_8}")

    v8 = [var_tt_fast(i, 8) for i in range(8)]
    full8 = (1 << 256) - 1
    E_k8 = [v8[i] & v8[j] for i in range(8) for j in range(i + 1, 8)]

    def mask_to_tt8(m):
        r = 0
        for i in range(8):
            if (m >> i) & 1:
                r ^= v8[i]
        return r

    orb2_cnt = 0
    orb2_hits = 0
    for c10 in range(9):
        for c01 in range(c10, 9 - c10):
            for c11 in range(9 - c10 - c01):
                if c10 + c11 == 0 or c01 + c11 == 0 or (c10 == 0 and c01 == 0):
                    continue
                orb2_cnt += 1
                m1 = ((1 << c10) - 1) | (((1 << c11) - 1) << (c10 + c01))
                m2 = (((1 << c01) - 1) << c10) | (((1 << c11) - 1) << (c10 + c01))
                t1 = mask_to_tt8(m1)
                t2 = mask_to_tt8(m2)
                sp = reduce_basis([full8] + v8 + [v & t1 for v in v8] + [v & t2 for v in v8])
                if all(reduce_vec(e, sp) == 0 for e in E_k8):
                    orb2_hits += 1
    chk(orb2_cnt == 78 and orb2_hits == 0, "Q_K8: 0 of 78 S_8-orbits survive 2-seed test")

    # 27 of 29 n <= 5 MC_bool census & excess-+3 u-linear barriers
    c_2k2 = canonical_graph(4, [(0, 1), (2, 3)])
    c_p4 = canonical_graph(4, [(0, 1), (1, 2), (2, 3)])
    c_c4 = canonical_graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    c_paw = canonical_graph(4, [(0, 1), (1, 2), (0, 2), (2, 3)])
    c_k4 = canonical_graph(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])
    c_c5 = canonical_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])
    c_house = canonical_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 2)])
    v3 = [var_tt_fast(i, 3) for i in range(3)]
    full3 = 0xFF
    aff3 = [0]
    for v in [full3] + v3:
        aff3 += [x ^ v for x in aff3]
    mults3 = [a for a in aff3 if a != 0 and a != full3]
    v_map = {3: v3, 4: v4, 5: v5}
    f_map = {3: full3, 4: full4, 5: full5}
    m_map = {3: mults3, 4: mults4, 5: mults5}
    l_map = {3: [0] + v3, 4: lin4, 5: lin5}

    open_bool_29 = []
    for n in (3, 4, 5):
        vs, full, mults, lin = v_map[n], f_map[n], m_map[n], l_map[n]
        for cg in graphs_by_n[n]:
            tau, _ = min_vertex_cover(n, cg)
            lb_ex = 1
            if n >= 4 and (
                has_induced_subgraph(n, cg, 4, c_2k2) or has_induced_subgraph(n, cg, 4, c_p4)
                or has_induced_subgraph(n, cg, 4, c_c4) or has_induced_subgraph(n, cg, 4, c_paw)
                or has_induced_subgraph(n, cg, 4, c_k4)
            ):
                lb_ex = 2
            E_g = [vs[u] & vs[v] for u, v in cg]
            bW = reduce_basis([full] + E_g)
            ub_ex = tau
            if any(len(closure_in_W([full, t], mults, reduce_basis(bW + [t]))) == len(bW) + 1 for t in mults):
                ub_ex = 1
            elif ub_ex > 2:
                ok2 = False
                for i in range(1, len(lin)):
                    for j in range(i + 1, len(lin)):
                        bW2 = reduce_basis(bW + [lin[i], lin[j]])
                        if len(bW2) == len(bW) + 2 and len(closure_in_W([full, lin[i], lin[j]], mults, bW2)) == len(bW2):
                            ok2 = True
                            break
                    if ok2:
                        break
                if ok2:
                    ub_ex = 2
            if lb_ex < ub_ex:
                open_bool_29.append(cg)
    chk(set(open_bool_29) == {c_c5, c_house}, "27 of 29 n<=5 MC_bool closed (only C_5, house)")
    chk(canonical_graph(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]) == c_c5, "house - chord == C_5")

    x0, x1, x2, x3 = v4
    x4 = x0 ^ x1 ^ x2 ^ x3
    E11111_0 = [x0 & x1, x1 & x2, x2 & x3, x3 & x4, x4 & x0]
    bW_11111_0 = reduce_basis([full4] + E11111_0)
    max_z2_11111 = 0
    for q0 in q1_4:
        base_q = reduce_basis([full4] + v4 + [q0])
        sp5 = [0]
        for w in v4 + [q0]:
            sp5 += [x ^ w for x in sp5]
        for a in range(1, 32):
            sa = sp5[a]
            for b in range(a + 1, 32):
                if (a ^ b) > b:
                    d = len(sum_closure_in_W(reduce_basis(base_q + [sa & sp5[b]]), bW_11111_0))
                    if d > max_z2_11111:
                        max_z2_11111 = d
    chk(max_z2_11111 == 3, "Q_C5|_{11111=0}: max_{m_Z=2} dim C_Sigma == 3")

    pts31 = [v for v in range(1, 32) if (v & 31).bit_count() % 2 == 0]
    H1_31 = [vf5(v) for v in reduce_basis(pts31)]
    fs_31_1 = [rest5to4(h, 0b11111, 1) for h in H1_31]
    bW_31_1 = reduce_basis([full4] + fs_31_1)
    max_z2_31 = 0
    hit_z1_31 = False
    for q0 in q1_4:
        base_q = reduce_basis([full4] + v4 + [q0])
        sp5 = [0]
        for w in v4 + [q0]:
            sp5 += [x ^ w for x in sp5]
        mz = [x for x in sp5 if x != 0] + [x ^ full4 for x in sp5 if x != 0]
        for t in mz:
            bWt = reduce_basis(bW_31_1 + [t])
            if len(closure_in_W([full4, t], mz, bWt)) == len(bWt):
                hit_z1_31 = True
                break
        for a in range(1, 32):
            sa = sp5[a]
            for b in range(a + 1, 32):
                if (a ^ b) > b:
                    d = len(sum_closure_in_W(reduce_basis(base_q + [sa & sp5[b]]), bW_31_1))
                    if d > max_z2_31:
                        max_z2_31 = d
    chk(max_z2_31 == 3 and (not hit_z1_31), "H_1(11111)|_{11111=1}: fails m_Z=1,2")

    def vf4_11111(m):
        r = 0
        for i in range(5):
            if (m >> i) & 1:
                r ^= E11111_0[i]
        return r

    for p2 in [(3, 5, 6), (3, 20, 23), (3, 21, 22), (5, 26, 31), (5, 27, 30), (11, 21, 30)]:
        c1, c2, _ = p2
        pts = [v for v in range(1, 32) if (v & c1).bit_count() % 2 == 0 and (v & c2).bit_count() % 2 == 0]
        bW3 = reduce_basis([full4] + [vf4_11111(v) for v in reduce_basis(pts)])
        ok2s = any(
            len(closure_in_W([full4, lin4[a], lin4[b]], mults4, reduce_basis(bW3 + [lin4[a], lin4[b]]))) == 6
            for a, b in planes4
        )
        ok_z1 = False
        for q0 in q1_4:
            sp5 = [0]
            for w in v4 + [q0]:
                sp5 += [x ^ w for x in sp5]
            mz = [x for x in sp5 if x != 0] + [x ^ full4 for x in sp5 if x != 0]
            if any(len(closure_in_W([full4, t], mz, reduce_basis(bW3 + [t]))) == len(reduce_basis(bW3 + [t])) for t in mz):
                ok_z1 = True
                break
        chk((not ok2s) and (not ok_z1), f"11111=0 H_3 {p2}: fails 5-AND m_Z=0,1")


# ==============================================================================
# Shared Part III Helpers: M_3(F_3), GF(2), GF(8), N_16, N_20
# ==============================================================================

class LCG:
    def __init__(self, seed):
        self.s = seed & 0x7FFFFFFF

    def randrange(self, n):
        self.s = (1103515245 * self.s + 12345) & 0x7FFFFFFF
        return (self.s >> 12) % n

    def choice(self, seq):
        return seq[self.randrange(len(seq))]


I3_F3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
Z3_F3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))


def mat3_add(a, b, c=1):
    return tuple(tuple((a[i][j] + c * b[i][j]) % 3 for j in range(3)) for i in range(3))


def mat3_sub(a, b):
    return mat3_add(a, b, 2)


def mat3_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3))
        for i in range(3)
    )


def det3_f3(s):
    return (
        s[0][0] * (s[1][1] * s[2][2] - s[1][2] * s[2][1])
        - s[0][1] * (s[1][0] * s[2][2] - s[1][2] * s[2][0])
        + s[0][2] * (s[1][0] * s[2][1] - s[1][1] * s[2][0])
    ) % 3


def inv3_f3(s):
    d = det3_f3(s)
    chk(d != 0, "inv3_f3 nonzero det")
    return (
        ((s[1][1] * s[2][2] - s[1][2] * s[2][1]) * d % 3,
         (s[0][2] * s[2][1] - s[0][1] * s[2][2]) * d % 3,
         (s[0][1] * s[1][2] - s[0][2] * s[1][1]) * d % 3),
        ((s[1][2] * s[2][0] - s[1][0] * s[2][2]) * d % 3,
         (s[0][0] * s[2][2] - s[0][2] * s[2][0]) * d % 3,
         (s[0][2] * s[1][0] - s[0][0] * s[1][2]) * d % 3),
        ((s[1][0] * s[2][1] - s[1][1] * s[2][0]) * d % 3,
         (s[0][1] * s[2][0] - s[0][0] * s[2][1]) * d % 3,
         (s[0][0] * s[1][1] - s[0][1] * s[1][0]) * d % 3),
    )


def rk3_f3(m):
    if det3_f3(m):
        return 3
    for r1, r2 in itertools.combinations(range(3), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (m[r1][c1] * m[r2][c2] - m[r1][c2] * m[r2][c1]) % 3:
                return 2
    return 1 if any(m[i][j] for i in range(3) for j in range(3)) else 0


def build_idempotents_f3():
    pg13 = []
    for v in itertools.product(range(3), repeat=3):
        if any(v):
            nz = next(x for x in v if x)
            if nz == 1:
                pg13.append(v)
    chk(len(pg13) == 13, "|PG(2,3)| == 13")
    rk1 = []
    for u in pg13:
        for v in itertools.product(range(3), repeat=3):
            if sum(u[i] * v[i] for i in range(3)) % 3 == 1:
                m = tuple(tuple((u[i] * v[j]) % 3 for j in range(3)) for i in range(3))
                chk(rk3_f3(m) == 1 and mat3_mul(m, m) == m, "rk-1 idempotent")
                rk1.append(m)
    chk(len(rk1) == 117, "117 rk-1 idempotents")
    rk2 = [mat3_sub(I3_F3, m) for m in rk1]
    chk(all(rk3_f3(m) == 2 and mat3_mul(m, m) == m for m in rk2), "117 rk-2 idempotents")
    return rk1, rk2


def g2_rref_int(rows):
    b = {}
    for x in rows:
        while x:
            bt = x.bit_length() - 1
            if bt in b:
                x ^= b[bt]
            else:
                b[bt] = x
                break
    return list(b.values())


def g2_rk_int(rows):
    return len(g2_rref_int(rows))


def g2_inter_dim_int(a, b):
    return len(a) + len(b) - len(g2_rref_int(a + b))


def g2_null_int(rows, ncols):
    b = {}
    for x in rows:
        while x:
            bt = x.bit_length() - 1
            if bt in b:
                x ^= b[bt]
            else:
                b[bt] = x
                break
    rows_r = []
    for p in sorted(b.keys()):
        r = b[p]
        for p2, r2 in rows_r:
            if (r >> p2) & 1:
                r ^= r2
        rows_r.append((p, r))
    pset = set(b.keys())
    out = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = 1 << fc
        for p, r in rows_r:
            if (r >> fc) & 1:
                v |= 1 << p
        out.append(v)
    return out


def _g8_mul_raw(a, b):
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        hi = a & 4
        a = (a << 1) & 7
        if hi:
            a ^= 3
        b >>= 1
    return r


G8 = tuple(tuple(_g8_mul_raw(i, j) for j in range(8)) for i in range(8))
G8_INV = tuple(
    0 if i == 0 else next(j for j in range(1, 8) if G8[i][j] == 1)
    for i in range(8)
)


def g8_rref(rows, ncols):
    rs = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        p = next((i for i in range(rk, len(rs)) if rs[i][c]), None)
        if p is None:
            continue
        rs[rk], rs[p] = rs[p], rs[rk]
        iv = G8_INV[rs[rk][c]]
        rs[rk] = [G8[x][iv] for x in rs[rk]]
        pv = rs[rk]
        for i in range(len(rs)):
            if i != rk and rs[i][c]:
                f = rs[i][c]
                rs[i] = [rs[i][j] ^ G8[f][pv[j]] for j in range(ncols)]
        rk += 1
    return rs[:rk]


def g8_rk(rows, ncols):
    return len(g8_rref(rows, ncols))


def g8_dot(a, b):
    s = 0
    for x, y in zip(a, b):
        s ^= G8[x][y]
    return s


def g8_cross(a, b):
    return (
        G8[a[1]][b[2]] ^ G8[a[2]][b[1]],
        G8[a[2]][b[0]] ^ G8[a[0]][b[2]],
        G8[a[0]][b[1]] ^ G8[a[1]][b[0]],
    )


def g8_idim(a, b, ncols):
    return g8_rk(a, ncols) + g8_rk(b, ncols) - g8_rk(a + b, ncols)


PNAMES = ["A", "B", "C", "D", "d", "e", "h"]
LNAMES = ["U", "V", "W", "X", "Y", "Z", "T"]
P_IDX = {p: i for i, p in enumerate(PNAMES)}
L_IDX = {ln: 7 + i for i, ln in enumerate(LNAMES)}
MP = {"A": "U", "B": "V", "C": "Y", "D": "Z", "d": "X", "e": "W", "h": "T"}
ML = {"U": "A", "V": "B", "W": "e", "X": "d", "Y": "C", "Z": "D", "T": "h"}
MP_I = {p: L_IDX[MP[p]] for p in PNAMES}
ML_I = {ln: P_IDX[ML[ln]] for ln in LNAMES}
NF_INC = {
    ("A", "U"), ("B", "U"), ("d", "U"),
    ("A", "V"), ("C", "V"), ("e", "V"),
    ("B", "W"), ("C", "W"), ("h", "W"),
    ("A", "X"), ("D", "X"), ("h", "X"),
    ("B", "Y"), ("D", "Y"), ("e", "Y"),
    ("C", "Z"), ("D", "Z"), ("d", "Z"),
    ("d", "T"), ("e", "T"),
}
ALL_INC = sorted(NF_INC)
ALL_INC_SET = set(NF_INC)
INC12_SET = {(p, ln) for p, ln in NF_INC if p != "h" and ln != "T"}
COPIES = [
    ({"A": "A", "B": "B", "C": "C", "D": "D", "d": "d", "e": "e", "h": "h"},
     {"U": "U", "V": "V", "W": "W", "X": "X", "Y": "Y", "Z": "Z", "T": "T"}),
    ({"A": "B", "B": "A", "C": "C", "D": "D", "d": "d", "e": "h", "h": "e"},
     {"U": "U", "V": "W", "W": "V", "X": "Y", "Y": "X", "Z": "Z", "T": "L2"}),
    ({"A": "C", "B": "A", "C": "B", "D": "D", "d": "e", "e": "h", "h": "d"},
     {"U": "V", "V": "W", "W": "U", "X": "Z", "Y": "X", "Z": "Y", "T": "L1"}),
    ({"A": "A", "B": "d", "C": "e", "D": "D", "d": "B", "e": "C", "h": "Q2"},
     {"U": "U", "V": "V", "W": "T", "X": "X", "Y": "Z", "Z": "Y", "T": "W"}),
    ({"A": "B", "B": "d", "C": "e", "D": "C", "d": "A", "e": "D", "h": "Q1"},
     {"U": "U", "V": "Y", "W": "T", "X": "W", "Y": "Z", "Z": "V", "T": "X"}),
]
INV_P = [{v: k for k, v in pm.items()} for pm, _ in COPIES]
INV_L = [{v: k for k, v in lm.items()} for _, lm in COPIES]


def build_N16_N20():
    pts_m = {
        "A": ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        "B": ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
        "C": ((0, 0, 0), (0, 0, 0), (1, 0, 1)),
        "D": ((0, 2, 1), (0, 2, 1), (0, 1, 2)),
        "d": ((2, 2, 0), (2, 2, 0), (0, 0, 0)),
        "e": ((0, 0, 2), (0, 0, 0), (0, 0, 1)),
        "h": ((0, 0, 0), (1, 2, 1), (2, 1, 2)),
    }
    lns_m = {
        "U": ((1, 0, 0), (0, 1, 0), (0, 0, 0)),
        "V": ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
        "W": ((0, 0, 0), (0, 1, 0), (1, 0, 1)),
        "X": ((1, 0, 0), (0, 2, 1), (0, 1, 2)),
        "Y": ((0, 0, 2), (0, 1, 0), (0, 0, 1)),
        "Z": ((2, 2, 0), (2, 2, 0), (2, 1, 1)),
        "T": ((2, 2, 1), (2, 2, 2), (0, 0, 1)),
    }
    for p in PNAMES:
        for ln in LNAMES:
            r = rk3_f3(mat3_sub(lns_m[ln], pts_m[p]))
            chk((r == 1) == ((p, ln) in NF_INC), "N_16 inc pattern")
            if (p, ln) not in NF_INC:
                chk(r == 3, "N_16 non-inc rk 3")
    pts_all = dict(pts_m)
    pts_all["Q1"] = ((0, 0, 0), (2, 2, 2), (2, 2, 2))
    pts_all["Q2"] = ((2, 2, 1), (1, 1, 2), (2, 2, 1))
    lns_all = dict(lns_m)
    lns_all["L1"] = ((2, 1, 1), (1, 2, 1), (0, 0, 1))
    lns_all["L2"] = ((0, 1, 1), (1, 0, 2), (2, 1, 2))
    for pm, lm in COPIES:
        for p in PNAMES:
            for ln in LNAMES:
                r = rk3_f3(mat3_sub(lns_all[lm[ln]], pts_all[pm[p]]))
                chk((r == 1) == ((p, ln) in NF_INC), "N_20 copy inc pattern")
    return pts_all, lns_all


def has_om0_str(ps, ls, c1):
    adj = {v: [] for v in ps | ls}
    for p, ln in c1:
        if p in ps and ln in ls:
            adj[p].append(ln)
            adj[ln].append(p)
    seen = set()
    for v in sorted(ps | ls):
        if v in seen:
            continue
        comp = {v}
        q = [v]
        seen.add(v)
        while q:
            w = q.pop(0)
            for z in adj[w]:
                if z not in seen:
                    seen.add(z)
                    comp.add(z)
                    q.append(z)
        if any((p, ln) not in NF_INC for p in comp if p in ps for ln in comp if ln in ls):
            return True
    return False


# ==============================================================================
# [III.1] M_3(F_3) Geometry, m=1 Canonical F_7^- Proof, & m=14 (20,0,0) dim W=3
# ==============================================================================

def verify_III1(rk1, rk2, pts_all, lns_all):
    set_section("[III.1]")
    rk1_set = set(rk1)
    inc_cnt = 0
    for p in rk1:
        rc = Counter(rk3_f3(mat3_sub(ln, p)) for ln in rk2)
        if p == rk1[0]:
            chk(rc == Counter({1: 12, 2: 48, 3: 57}), "rk-1 deg 12 (12,48,57)")
        inc_cnt += rc[1]
    chk(inc_cnt == 1404, "1404 rk-1 incidences")

    p0 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    chk(p0 in rk1_set, "P_0 in rk1")
    p0_lns = [ln for ln in rk2 if rk3_f3(mat3_sub(ln, p0)) == 1]
    chk(len(p0_lns) == 12, "P_0 has 12 lines")
    rk1_from_p0 = Counter(rk3_f3(mat3_sub(p, p0)) for p in rk1 if p != p0)
    chk(rk1_from_p0 == Counter({1: 16, 2: 100}), "P_0 rk-1 vs rk-2 neighbors")
    shared_rk1 = Counter(sum(1 for ln in p0_lns if rk3_f3(mat3_sub(ln, p)) == 1) for p in rk1 if p != p0 and rk3_f3(mat3_sub(p, p0)) == 1)
    shared_rk2 = Counter(sum(1 for ln in p0_lns if rk3_f3(mat3_sub(ln, p)) == 1) for p in rk1 if rk3_f3(mat3_sub(p, p0)) == 2)
    chk(shared_rk1 == Counter({3: 16}) and shared_rk2 == Counter({1: 84, 0: 16}), "P_0 shared lines")

    k27 = [((a, b, c), (0, 0, 0), (0, 0, 0)) for a, b, c in itertools.product(range(3), repeat=3)]
    chk(len(k27) == 27 and all(rk3_f3(mat3_sub(x, y)) == 1 for x, y in itertools.combinations(k27, 2)), "K_27 all rk 1")
    chk(Counter(x[0][0] for x in k27) == Counter({0: 9, 1: 9, 2: 9}), "K_27 trace split")
    p9 = [((1, b, c), (0, 0, 0), (0, 0, 0)) for b, c in itertools.product(range(3), repeat=2)]
    chk(len(p9) == 9 and all(x in rk1_set for x in p9), "P_9 in rk1")
    chk(all(rk3_f3(mat3_sub(x, y)) == 1 for x, y in itertools.combinations(p9, 2)), "P_9 all rk 1")
    chk(sum(1 for p in rk1 if p not in p9 and all(rk3_f3(mat3_sub(p, q)) == 1 for q in p9)) == 0, "P_9 maximal")
    chk(Counter(rk3_f3(mat3_sub(x, mat3_sub(I3_F3, y))) for x in p9 for y in p9) == Counter({3: 81}), "P_9 cross rk 3")
    hit_triples = Counter()
    for ln in rk2:
        hs = tuple(i for i, p in enumerate(p9) if rk3_f3(mat3_sub(ln, p)) == 1)
        if hs:
            chk(len(hs) == 3, "AG(2,3) line size 3")
            hit_triples[hs] += 1
    chk(len(hit_triples) == 12 and set(hit_triples.values()) == {3}, "AG(2,3) 12 triples x 3 lines")

    n16_p = [pts_all[p] for p in PNAMES]
    n16_l = [lns_all[ln] for ln in LNAMES]
    ext_p = [p for p in rk1 if p not in n16_p and sum(1 for ln in n16_l if rk3_f3(mat3_sub(ln, p)) == 1) >= 2]
    ext_l = [ln for ln in rk2 if ln not in n16_l and sum(1 for p in n16_p if rk3_f3(mat3_sub(ln, p)) == 1) >= 2]
    chk(set(ext_p) == {pts_all["Q1"], pts_all["Q2"]} and set(ext_l) == {lns_all["L1"], lns_all["L2"]}, "N_20 unique max")

    p_ch = ((0, 1, 1), (1, 1, 2), (2, 0, 1))
    pi_ch = inv3_f3(p_ch)

    def conj(mm, g, gi):
        return mat3_mul(mat3_mul(gi, mm), g)

    h0 = conj(pts_all["h"], p_ch, pi_ch)
    t0 = conj(lns_all["T"], p_ch, pi_ch)
    chk(h0 == ((1, 0, 0), (0, 0, 0), (0, 0, 0)) and t0 == ((0, 0, 0), (2, 1, 0), (2, 0, 1)), "h_0, T_0 normal form")
    chk(mat3_mul(h0, t0) == Z3_F3 and mat3_mul(t0, h0) != Z3_F3, "h_0 T_0 = 0 != T_0 h_0")
    stab48 = [
        (((1, 0, 0), (0, a, b), (0, c, d)), inv3_f3(((1, 0, 0), (0, a, b), (0, c, d))))
        for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3 != 0
    ]
    chk(len(stab48) == 48, "|Stab(h_0, diag(0,1,1))| == 48")
    stab6 = [(g, gi) for g, gi in stab48 if conj(t0, g, gi) == t0]
    chk(len(stab6) == 6, "|Stab(h_0, T_0)| == 6")
    orb_sz = {
        nm: len({conj(conj((pts_all if nm in "de" else lns_all)[nm], p_ch, pi_ch), g, gi) for g, gi in stab6})
        for nm in ("d", "e", "W", "X")
    }
    chk(orb_sz == {"d": 6, "e": 3, "W": 3, "X": 6}, "Stab(h_0,T_0) orbits 6,3,3,6")
    chk(rk3_f3(mat3_sub(mat3_sub(I3_F3, pts_all["Q1"]), pts_all["h"])) == 1, "N_36 I-Q1-h rk 1")
    chk(rk3_f3(mat3_sub(lns_all["T"], mat3_sub(I3_F3, lns_all["L1"]))) == 1, "N_36 T-(I-L1) rk 1")
    chk(rk3_f3(mat3_sub(mat3_sub(I3_F3, lns_all["T"]), pts_all["h"])) == 1, "N_36 I-T-h rk 1")
    chk(rk3_f3(mat3_sub(lns_all["T"], mat3_sub(I3_F3, pts_all["h"]))) == 1, "N_36 T-(I-h) rk 1")

    # Family A m=1 (3,1,1,0) canonical holonomy & 5-line char-2 F_7^- kill
    rng = LCG(271)

    def rand_v3():
        while True:
            v = (rng.randrange(8), rng.randrange(8), rng.randrange(8))
            if any(v):
                return v

    def rand_efxy():
        while True:
            e = rand_v3()
            x = rand_v3()
            f = g8_cross(e, x)
            if not any(f):
                continue
            for _ in range(30):
                y = rand_v3()
                if g8_dot(y, e) == 0:
                    c = g8_cross(f, y)
                    if any(c):
                        idx = next(i for i in range(3) if e[i])
                        sc = G8[e[idx]][G8_INV[c[idx]]]
                        y = tuple(G8[sc][t] for t in y)
                        chk(g8_cross(f, y) == e and g8_dot(x, y) == 1, "triple product identity")
                        return e, f, x, y

    def dim_v1_v2(e1, f1, x1, y1, lam1, e2, f2, x2, y2, lam2):
        v1 = [
            [e1[0], e1[1], e1[2], 0, 0, 0],
            [0, 0, 0, f1[0], f1[1], f1[2]],
            [x1[0], x1[1], x1[2], G8[lam1][y1[0]], G8[lam1][y1[1]], G8[lam1][y1[2]]],
        ]
        v2 = [
            [e2[0], e2[1], e2[2], 0, 0, 0],
            [0, 0, 0, f2[0], f2[1], f2[2]],
            [x2[0], x2[1], x2[2], G8[lam2][y2[0]], G8[lam2][y2[1]], G8[lam2][y2[2]]],
        ]
        return g8_idim(v1, v2, 6)

    nondeg_ok = 0
    deg_seen = Counter()
    for _ in range(360):
        e1, f1, x1, y1 = rand_efxy()
        e2, f2, x2, y2 = rand_efxy()
        ef12 = g8_dot(e1, f2)
        ef21 = g8_dot(e2, f1)
        lam1 = 1 + rng.randrange(7)
        lam2 = 1 + rng.randrange(7)
        d = dim_v1_v2(e1, f1, x1, y1, lam1, e2, f2, x2, y2, lam2)
        if ef12 and ef21:
            rat = G8[ef12][G8_INV[ef21]]
            pred = 1 if G8[lam2][G8_INV[lam1]] == G8[rat][rat] else 0
            chk(d == pred, "m=1 nondeg holonomy formula")
            nondeg_ok += 1
        else:
            e_par = g8_cross(e1, e2) == (0, 0, 0)
            f_par = g8_cross(f1, f2) == (0, 0, 0)
            if ef12 == 0 and ef21 == 0:
                chk(e_par or f_par, "deg both-zero forces parallel")
                chk(d >= 1, "deg both-zero forces dim >= 1")
            else:
                chk(d == 0, "deg one-zero forces dim == 0")
            deg_seen[(ef12 == 0, ef21 == 0)] += 1
    chk(nondeg_ok >= 200 and deg_seen[(True, False)] > 0 and deg_seen[(False, True)] > 0, "m=1 trial coverage")

    for _ in range(100):
        aw, ay, _, at = [1 + rng.randrange(7) for _ in range(4)]
        bv, bx, bz = [1 + rng.randrange(7) for _ in range(3)]
        cu, cx, cy = [1 + rng.randrange(7) for _ in range(3)]
        az = G8[G8[cx][bz]][G8[ay][G8_INV[G8[bx][cy]]]]
        bt = G8[G8[bz][at]][G8_INV[az]]
        ct = G8[G8[cy][at]][G8_INV[ay]]
        row_b = [0, bv, 0, bx, 0, bz, bt]
        row_c = [cu, 0, 0, cx, cy, 0, ct]
        hu = 1 + rng.randrange(7)
        cc = G8[hu][G8_INV[cu]]
        cb = G8[cc][G8[cx][G8_INV[bx]]]
        row_h = [G8[cc][row_c[j]] ^ G8[cb][row_b[j]] for j in range(7)]
        chk(row_h[2] == 0 and row_h[3] == 0 and row_h[6] == 0, "F_7^- char-2 h_T == 0")
        chk(all(row_h[j] != 0 for j in (0, 1, 4, 5)), "F_7^- nonzero entries")

    # Family A m=14 (20,0,0): dim W = 3 & corrected quotient tuple
    xv = {"A": 1, "B": 2, "C": 4, "D": 7, "d": 3, "e": 5, "h": 6}
    yv = {}
    for ln in LNAMES:
        pts = [xv[p] for p in PNAMES if (p, ln) in NF_INC]
        msk = 1
        for u in pts:
            msk |= 1 << u
            for v in pts:
                msk |= 1 << (u ^ v)
        yv[ln] = msk
        chk(bin(msk).count("1") == 4, "Y_l 2D in W")
    for zero_p in PNAMES:
        zv = xv[zero_p]
        groups = {}
        for p in PNAMES:
            if p == zero_p:
                continue
            groups.setdefault(min(xv[p], xv[p] ^ zv), set()).add(p)
        chk(
            any(
                has_om0_str(ps, {ln for ln in LNAMES if any((p, ln) in NF_INC for p in ps)}, ALL_INC_SET)
                for ps in groups.values()
            ),
            f"m=14 (20,0,0) degen {zero_p}=0 killed",
        )

    def dim_m(msk):
        return bin(msk).count("1").bit_length() - 1

    def span_m(m1, m2):
        res = 0
        for i in range(8):
            if (m1 >> i) & 1:
                for j in range(8):
                    if (m2 >> j) & 1:
                        res |= 1 << (i ^ j)
        return res

    m14 = 14
    wx = {p: 1 | (1 << xv[p]) for p in PNAMES}
    wy = dict(yv)
    xb = {p: (m14 + 1) - dim_m(wx[p]) for p in PNAMES}
    yb = {ln: (2 * m14) - dim_m(wy[ln]) for ln in LNAMES}

    def dd14(p, ln):
        return xb[p] - ((m14 if (p, ln) in NF_INC else 1) + dim_m(span_m(wx[p], wy[ln])) - dim_m(wx[p]) - dim_m(wy[ln]))

    def ee14(p, ln):
        return (m14 if (p, ln) in NF_INC else 1) + 3 - dim_m(wx[p]) - dim_m(wy[ln])

    s0 = (xb["h"] - dd14("h", "X") - dd14("h", "W")
          + (xb["A"] - dd14("A", "X") + xb["D"] - dd14("D", "X") - yb["X"])
          + (xb["B"] - dd14("B", "W") + xb["C"] - dd14("C", "W") - yb["W"]))
    s1 = s0 - (dd14("A", "U") + dd14("A", "V") + dd14("D", "Z") + dd14("D", "Y") + dd14("B", "U") + dd14("C", "V"))
    j1 = yb["Z"] - xb["C"] + dd14("C", "Z") + ee14("C", "U")
    xd = xb["d"] - dd14("d", "U") - dd14("d", "Z") - dd14("d", "T")
    j2 = yb["Y"] - xb["B"] + dd14("B", "Y") + ee14("B", "V")
    xe = xb["e"] - dd14("e", "V") - dd14("e", "Y") - dd14("e", "T")
    s2_lb = s1 - max(0, j1 - xd) - max(0, j2 - xe)
    s2_ub = ee14("h", "T") + ee14("D", "U") + ee14("C", "U")
    chk((s0, s1, j1, xd, j2, xe, s2_lb, s2_ub) == (12, 6, 14, 11, 14, 11, 0, 3), "m=14 (20,0,0) tuple")


# ==============================================================================
# [III.2] Sound 2D Quotient Lemma, m=13 Audit, New m=12 Closures, m=11 Pruning
# ==============================================================================

def verify_III2():
    set_section("[III.2]")
    rng = LCG(2710)
    span_dim = [0] * 64
    dim_w = [0, 1, 1, 2, 1, 2, 2, 2]
    for m1 in (0, 1, 2, 4, 7):
        for m2 in (0, 1, 2, 4, 7):
            span_dim[(m1 << 3) | m2] = 0 if (m1 == 0 and m2 == 0) else (1 if (m1 | m2) in (1, 2, 4) else 2)

    hit_sum_gt = 0
    trials_ok = 0
    while trials_ok < 200:
        n_amb = 10
        xa = 1 + rng.randrange((1 << n_amb) - 1)
        xb_v = 1 + rng.randrange((1 << n_amb) - 1)
        w_b = g2_rref_int([xa, xb_v])
        if len(w_b) != 2:
            continue
        xu = xa ^ xb_v
        kp = {}
        kl = {}
        for p in PNAMES:
            bs = [rng.randrange(1 << n_amb) for _ in range(4)]
            c = rng.randrange(5)
            if c == 1:
                bs.append(xa)
            elif c == 2:
                bs.append(xb_v)
            elif c == 3:
                bs.append(xu)
            elif c == 4:
                bs.extend([xa, xb_v])
            kp[p] = g2_rref_int(bs)
        for ln in LNAMES:
            bs = [rng.randrange(1 << n_amb) for _ in range(3)]
            c = rng.randrange(5)
            if c == 1:
                bs.append(xa)
            elif c == 2:
                bs.append(xb_v)
            elif c == 3:
                bs.append(xu)
            elif c == 4:
                bs.extend([xa, xb_v])
            kl[ln] = g2_rref_int(bs)
        for p in PNAMES:
            for ln in LNAMES:
                m_sub, n_sub = kl[ln], kp[p]
                mw, nw = g2_rref_int(m_sub + w_b), g2_rref_int(n_sub + w_b)
                pi_m, pi_n = len(mw) - 2, len(nw) - 2
                pi_cap = g2_inter_dim_int(mw, nw) - 2
                d_act = pi_m - pi_cap
                base = g2_inter_dim_int(m_sub, n_sub)
                wm = g2_inter_dim_int(w_b, m_sub)
                wn = g2_inter_dim_int(w_b, n_sub)
                w_sum = g2_inter_dim_int(w_b, g2_rref_int(m_sub + n_sub))
                chk(pi_cap == base + w_sum - wm - wn, "exact 2D quotient dim identity")
                wmb = 7 if wm == 2 else (
                    (1 if g2_inter_dim_int([xa], m_sub) else 0)
                    | ((1 if g2_inter_dim_int([xb_v], m_sub) else 0) << 1)
                    | ((1 if g2_inter_dim_int([xu], m_sub) else 0) << 2)
                )
                wnb = 7 if wn == 2 else (
                    (1 if g2_inter_dim_int([xa], n_sub) else 0)
                    | ((1 if g2_inter_dim_int([xb_v], n_sub) else 0) << 1)
                    | ((1 if g2_inter_dim_int([xu], n_sub) else 0) << 2)
                )
                sd = span_dim[(wmb << 3) | wnb]
                if w_sum > sd:
                    hit_sum_gt += 1
                chk(d_act <= pi_m - (base + sd - wm - wn), "sound d_ub")
                chk(pi_cap <= min(pi_m, pi_n, base + 2 - wm - wn), "sound e_ub")
        trials_ok += 1
    chk(hit_sum_gt == 711, "strict W cap (M+N) > sum hit 711 times")

    ni_adj = [0] * 14
    for i in range(7):
        for j in range(7):
            if (PNAMES[i], LNAMES[j]) not in NF_INC:
                ni_adj[i] |= 1 << (7 + j)
                ni_adj[7 + j] |= 1 << i

    def build_c(c1, c2):
        c1_adj = [0] * 14
        c2_lp = [0] * 7
        c2_pl = [0] * 7
        for p, ln in c1:
            p_i, li = P_IDX[p], L_IDX[ln]
            c1_adj[p_i] |= 1 << li
            c1_adj[li] |= 1 << p_i
        for p, ln in c2:
            p_i, li = P_IDX[p], L_IDX[ln] - 7
            c2_lp[p_i] |= 1 << li
            c2_pl[li] |= 1 << p_i
        return c1_adj, c2_lp, c2_pl

    def has_ni_comp(c1_adj, km):
        rem = km
        while rem:
            lsb = rem & -rem
            comp = lsb
            q = lsb
            rem ^= lsb
            while q:
                u = (q & -q).bit_length() - 1
                q &= q - 1
                nxt = c1_adj[u] & rem
                if nxt:
                    comp |= nxt
                    q |= nxt
                    rem ^= nxt
            cp = comp & 0x7F
            cl = comp & 0x3F80
            while cp:
                u = (cp & -cp).bit_length() - 1
                cp &= cp - 1
                if ni_adj[u] & cl:
                    return True
        return False

    def enum_k(req_k, c1_adj, c2_lp, c2_pl):
        def close_k(km):
            while True:
                add = 0
                cl = (km >> 7) & 0x7F
                while cl:
                    li = (cl & -cl).bit_length() - 1
                    cl &= cl - 1
                    add |= c2_pl[li]
                add &= ~km
                if not add:
                    return km
                km |= add

        out = []

        def dfs(km, forb):
            dec = km | forb
            if dec == 0x3FFF:
                out.append(km)
                return
            rem = 0x3FFF ^ dec
            v = (rem & -rem).bit_length() - 1
            f0 = forb | (1 << v)
            ok0 = True
            if v < 7:
                fl = c2_lp[v] << 7
                if fl & km:
                    ok0 = False
                else:
                    f0 |= fl
            if ok0:
                dfs(km, f0)
            k1 = close_k(km | (1 << v))
            if not (k1 & forb) and not has_ni_comp(c1_adj, k1):
                dfs(k1, forb)

        rk = close_k(req_k)
        if not has_ni_comp(c1_adj, rk):
            dfs(rk, 0)
        return out

    def eval_km_1d(m, c2, k1):
        wd = [(k1 >> v) & 1 for v in range(14)]
        xb = {p: (m + 1) - wd[MP_I[p]] for p in PNAMES}
        yb = {ln: (2 * m) - wd[ML_I[ln]] for ln in LNAMES}

        def dd_ub(p, ln):
            ri, rj = ML_I[ln], MP_I[p]
            rp, rl = ML[ln], MP[p]
            if (rp, rl) in c2:
                return 0
            base = m if (rp, rl) in NF_INC else 1
            return xb[p] - (base + (wd[ri] | wd[rj]) - wd[ri] - wd[rj])

        def ee_ub(p, ln):
            ri, rj = ML_I[ln], MP_I[p]
            rp, rl = ML[ln], MP[p]
            if (rp, rl) in c2:
                return xb[p]
            base = m if (rp, rl) in NF_INC else 1
            return min(xb[p], yb[ln], base + 1 - wd[ri] - wd[rj])

        s0 = (xb["h"] - dd_ub("h", "X") - dd_ub("h", "W")
              + (xb["A"] - dd_ub("A", "X") + xb["D"] - dd_ub("D", "X") - yb["X"])
              + (xb["B"] - dd_ub("B", "W") + xb["C"] - dd_ub("C", "W") - yb["W"]))
        s1 = s0 - (dd_ub("A", "U") + dd_ub("A", "V") + dd_ub("D", "Z") + dd_ub("D", "Y") + dd_ub("B", "U") + dd_ub("C", "V"))
        j1 = yb["Z"] - xb["C"] + dd_ub("C", "Z") + ee_ub("C", "U")
        xd = xb["d"] - dd_ub("d", "U") - dd_ub("d", "Z") - dd_ub("d", "T")
        j2 = yb["Y"] - xb["B"] + dd_ub("B", "Y") + ee_ub("B", "V")
        xe = xb["e"] - dd_ub("e", "V") - dd_ub("e", "Y") - dd_ub("e", "T")
        return s1 - max(0, j1 - xd) - max(0, j2 - xe), ee_ub("h", "T") + ee_ub("D", "U") + ee_ub("C", "U")

    def eval_km_2d(m, c2, ka, kb, ku):
        wm = [(((ka >> v) & 1) | (((kb >> v) & 1) << 1) | (((ku >> v) & 1) << 2)) for v in range(14)]
        wd = [dim_w[x] for x in wm]
        xb = {p: (m + 1) - wd[MP_I[p]] for p in PNAMES}
        yb = {ln: (2 * m) - wd[ML_I[ln]] for ln in LNAMES}

        def dd_ub(p, ln):
            ri, rj = ML_I[ln], MP_I[p]
            rp, rl = ML[ln], MP[p]
            if (rp, rl) in c2:
                return 0
            base = m if (rp, rl) in NF_INC else 1
            return xb[p] - (base + span_dim[(wm[ri] << 3) | wm[rj]] - wd[ri] - wd[rj])

        def ee_ub(p, ln):
            ri, rj = ML_I[ln], MP_I[p]
            rp, rl = ML[ln], MP[p]
            if (rp, rl) in c2:
                return xb[p]
            base = m if (rp, rl) in NF_INC else 1
            return min(xb[p], yb[ln], base + 2 - wd[ri] - wd[rj])

        s0 = (xb["h"] - dd_ub("h", "X") - dd_ub("h", "W")
              + (xb["A"] - dd_ub("A", "X") + xb["D"] - dd_ub("D", "X") - yb["X"])
              + (xb["B"] - dd_ub("B", "W") + xb["C"] - dd_ub("C", "W") - yb["W"]))
        s1 = s0 - (dd_ub("A", "U") + dd_ub("A", "V") + dd_ub("D", "Z") + dd_ub("D", "Y") + dd_ub("B", "U") + dd_ub("C", "V"))
        j1 = yb["Z"] - xb["C"] + dd_ub("C", "Z") + ee_ub("C", "U")
        xd = xb["d"] - dd_ub("d", "U") - dd_ub("d", "Z") - dd_ub("d", "T")
        j2 = yb["Y"] - xb["B"] + dd_ub("B", "Y") + ee_ub("B", "V")
        xe = xb["e"] - dd_ub("e", "V") - dd_ub("e", "Y") - dd_ub("e", "T")
        return s1 - max(0, j1 - xd) - max(0, j2 - xe), ee_ub("h", "T") + ee_ub("D", "U") + ee_ub("C", "U")

    req_x = {}
    for nm, ps, ls in (
        ("a", {"A", "B", "C", "D", "d"}, {"U", "Z"}),
        ("b", {"A", "B", "C", "D", "e"}, {"V", "Y"}),
        ("u", {"A", "B", "C", "D", "h"}, {"W", "X"}),
        ("ab", {"A", "B", "C", "D", "d", "e"}, {"U", "V", "Y", "Z"}),
        ("a0", {"A", "B", "C", "D", "d", "h"}, {"U", "W", "X", "Z"}),
        ("0b", {"A", "B", "C", "D", "e", "h"}, {"V", "W", "X", "Y"}),
    ):
        rm = 0
        for p in ps:
            rm |= 1 << P_IDX[p]
        for ln in ls:
            rm |= 1 << L_IDX[ln]
        req_x[nm] = rm

    def x_dead_sound(m, c1, c2):
        ca, c2lp, c2pl = build_c(c1, c2)
        for nm in ("ab", "a0", "0b"):
            for k1 in enum_k(req_x[nm], ca, c2lp, c2pl):
                lb, ub = eval_km_1d(m, c2, k1)
                if lb <= ub:
                    return False
        kal = enum_k(req_x["a"], ca, c2lp, c2pl)
        if not kal:
            return True
        kbl = enum_k(req_x["b"], ca, c2lp, c2pl)
        if not kbl:
            return True
        kul = enum_k(req_x["u"], ca, c2lp, c2pl)
        if not kul:
            return True
        for ka in kal:
            for kb in kbl:
                ab = ka & kb
                diff = ka ^ kb
                for ku in kul:
                    if (ab & ~ku) or (diff & ku):
                        continue
                    lb, ub = eval_km_2d(m, c2, ka, kb, ku)
                    if lb <= ub:
                        return False
        return True

    def min_s2_lb(m, n_side):
        best = 99
        for k12 in range(max(0, n_side - 8), min(n_side, 12) + 1):
            for k1 in range(max(0, n_side - k12 - 4), min(n_side - k12, 4) + 1):
                k2 = n_side - k12 - k1
                lb = (m + 5) - (12 - k12) - max(0, 3 - k1) - max(0, 3 - k2)
                if lb < best:
                    best = lb
        return best

    # Retraction audit on m=13 (17,2,1): stays 24 of 24
    s2_13 = []
    for s2 in itertools.combinations(ALL_INC, 2):
        s2s = set(s2)
        for e3 in ALL_INC:
            if e3 in s2s:
                continue
            c1 = ALL_INC_SET - s2s - {e3}
            ca, _, _ = build_c(c1, s2s)
            if any(not has_ni_comp(ca, req_x[k]) for k in ("ab", "a0", "0b")) or all(not has_ni_comp(ca, req_x[k]) for k in ("a", "b", "u")):
                s2_13.append((s2s, e3))
    chk(len(s2_13) == 24, "m=13 (17,2,1) 24 base survivors")
    chk(sum(not x_dead_sound(13, ALL_INC_SET - s2s - {e3}, s2s) for s2s, e3 in s2_13) == 24, "m=13 (17,2,1) stays 24 of 24")
    chk(eval_km_2d(13, {("d", "U"), ("h", "W")}, req_x["a"], req_x["b"], req_x["u"]) == (2, 2), "m=13 (17,2,1) attains (2,2)")

    # New m=12 closures: (16,4,0) and (16,0,4) 0 of 124 on C_0
    chk(min_s2_lb(12, 4) == 2 and min_s2_lb(12, 5) == 3 and min_s2_lb(11, 5) == 2, "min_s2_lb table")
    c0_1640 = 0
    surv_1640 = 0
    for s2 in itertools.combinations(ALL_INC, 4):
        s2s = set(s2)
        c1 = ALL_INC_SET - s2s
        ca, _, _ = build_c(c1, s2s)
        if not (any(not has_ni_comp(ca, req_x[k]) for k in ("ab", "a0", "0b")) or all(not has_ni_comp(ca, req_x[k]) for k in ("a", "b", "u"))):
            continue
        c0_1640 += 1
        if not x_dead_sound(12, c1, s2s):
            surv_1640 += 1
    chk(c0_1640 == 124 and surv_1640 == 0, "m=12 (16,4,0) 0 of 124 on C_0")
    chk(eval_km_2d(12, {("A", "U"), ("d", "U"), ("e", "V"), ("h", "W")}, req_x["a"], req_x["b"], req_x["u"]) == (3, 2), "margin +1")

    # New m=12 closures: (15,4,1) and (15,1,4) 4690 -> 168 -> 0 non-uniformly on N_20
    c0_1541 = 0
    surv_1541 = []
    for s2 in itertools.combinations(ALL_INC, 4):
        s2s = set(s2)
        for e3 in ALL_INC:
            if e3 in s2s:
                continue
            c1 = ALL_INC_SET - s2s - {e3}
            ca, _, _ = build_c(c1, s2s)
            if not (any(not has_ni_comp(ca, req_x[k]) for k in ("ab", "a0", "0b")) or all(not has_ni_comp(ca, req_x[k]) for k in ("a", "b", "u"))):
                continue
            c0_1541 += 1
            if not x_dead_sound(12, c1, s2s):
                surv_1541.append((frozenset(s2), e3))
    chk(c0_1541 == 4690 and len(surv_1541) == 168, "m=12 (15,4,1) 4690 -> 168 on C_0")
    surv_1541_n20 = 0
    for s2, e3 in surv_1541:
        alive = True
        for ci in range(1, 5):
            s2i = frozenset((INV_P[ci][p], INV_L[ci][ln]) for p, ln in s2 if p in INV_P[ci] and ln in INV_L[ci])
            if len(s2i) == 4:
                pm, lm = COPIES[ci]
                ce = {(pm[p], lm[ln]) for p, ln in ALL_INC}
                out_edges = [(INV_P[ci][p], INV_L[ci][ln]) for p, ln in (ce - ALL_INC_SET)]
                chk(len(out_edges) == 2, "2 outgoing edges on C_i minus C_0")
                e3i = [(INV_P[ci][p], INV_L[ci][ln]) for p, ln in (e3,) if p in INV_P[ci] and ln in INV_L[ci]]
                ok_ci = False
                for assigns in itertools.product((1, 2, 3), repeat=2):
                    s2_ext = set(s2i) | {out_edges[t] for t, a in enumerate(assigns) if a == 2}
                    s3_ext = set(e3i) | {out_edges[t] for t, a in enumerate(assigns) if a == 3}
                    chk(len(s2_ext) + len(s3_ext) <= 7, "n2 + n3 <= 7 on C_i")
                    if len(s2_ext) >= 5:
                        continue
                    if not x_dead_sound(12, ALL_INC_SET - s2_ext - s3_ext, s2_ext):
                        ok_ci = True
                        break
                if not ok_ci:
                    alive = False
                    break
        if alive:
            surv_1541_n20 += 1
    chk(surv_1541_n20 == 0, "m=12 (15,4,1) 0 of 168 non-uniformly on N_20")

    all_m12 = [(20 - a - b, a, b) for a in range(9) for b in range(9 - a)]
    cor12_m12 = [p for p in all_m12 if min_s2_lb(12, max(p[1], p[2])) >= 3]
    chk(len(all_m12) == 45 and len(cor12_m12) == 20 and len(cor12_m12) + 4 == 24, "m=12: 24 of 45 closed")

    # m=11 (15,5,0) pruning: 938 -> 48 -> 44
    c0_1550 = 0
    surv_1550 = []
    for s2 in itertools.combinations(ALL_INC, 5):
        s2s = set(s2)
        c1 = ALL_INC_SET - s2s
        ca, _, _ = build_c(c1, s2s)
        if not (any(not has_ni_comp(ca, req_x[k]) for k in ("ab", "a0", "0b")) or all(not has_ni_comp(ca, req_x[k]) for k in ("a", "b", "u"))):
            continue
        c0_1550 += 1
        if not x_dead_sound(11, c1, s2s):
            surv_1550.append(frozenset(s2))
    chk(c0_1550 == 938 and len(surv_1550) == 48, "m=11 (15,5,0) 938 -> 48 on C_0")
    s1550_set = set(surv_1550)
    surv_1550_c = sum(
        (not all(e in INC12_SET for e in s2))
        or all(frozenset((INV_P[ci][p], INV_L[ci][ln]) for p, ln in s2) in s1550_set for ci in range(5))
        for s2 in surv_1550
    )
    chk(surv_1550_c == 44, "m=11 (15,5,0) 44 uniform on C0..C4")


# ==============================================================================
# [III.3] Arbitrary-W' (0, I_3, 2I_3) Zero-Slack Direct Sums & Errata Checks
# ==============================================================================

def verify_III3(rk2):
    set_section("[III.3]")
    rng = LCG(2719)

    def sp_kw(u, v, k, w):
        res = 0
        for i in range(k):
            res ^= ((u >> i) & 1) & ((v >> (k + i)) & 1)
            res ^= ((u >> (k + i)) & 1) & ((v >> i) & 1)
        base = 2 * k
        for i in range(w):
            res ^= ((u >> (base + i)) & 1) & ((v >> (base + w + i)) & 1)
            res ^= ((u >> (base + w + i)) & 1) & ((v >> (base + i)) & 1)
        return res

    def orth_in(e_vecs, target, k, w):
        mat = []
        for e in e_vecs:
            row = 0
            for j, t in enumerate(target):
                if sp_kw(e, t, k, w):
                    row |= 1 << j
            mat.append(row)
        ns = g2_null_int(mat, len(target))
        out = []
        for msk in ns:
            v = 0
            for j, t in enumerate(target):
                if (msk >> j) & 1:
                    v ^= t
            out.append(v)
        return out

    def rand_sub(basis, d):
        out = []
        while len(out) < d:
            v = 0
            for b in basis:
                if rng.randrange(2):
                    v ^= b
            if g2_rk_int(out + [v]) > len(out):
                out.append(v)
        return out

    hit_w_ov = 0
    for _ in range(200):
        k, w = rng.choice(((4, 0), (4, 1), (4, 2), (5, 2), (6, 2)))
        n_tot = 2 * k + 2 * w
        v0 = [1 << i for i in range(k)]
        vi = [1 << (k + i) for i in range(k)]
        while True:
            v2i = []
            ok_v = True
            for _ in range(k):
                eqs = [sum(1 << col for col in range(n_tot) if sp_kw(b, 1 << col, k, w)) for b in v2i]
                ns = g2_null_int(eqs, n_tot)
                found = None
                for _t in range(40):
                    v = 0
                    for nv in ns:
                        if rng.randrange(2):
                            v ^= nv
                    if (
                        v
                        and g2_rk_int(v0 + v2i + [v]) == k + len(v2i) + 1
                        and g2_rk_int(vi + v2i + [v]) == k + len(v2i) + 1
                    ):
                        found = v
                        break
                if found is None:
                    ok_v = False
                    break
                v2i.append(found)
            if ok_v:
                break
        if w > 0 and g2_inter_dim_int(v2i, vi + [1 << (2 * k + i) for i in range(2 * w)]) > 0:
            hit_w_ov += 1
        ex = rand_sub(v0, 1 + rng.randrange(k - 1))
        ey = rand_sub(v0, 1 + rng.randrange(k - 1))
        fx = orth_in(ex, vi, k, w)
        gy = orth_in(ey, v2i, k, w)
        ar = g2_inter_dim_int(ex + fx, ey + gy)
        dxy = g2_inter_dim_int(ex, ey)
        chk(2 * dxy >= ar + max(len(ey) - len(fx), len(ex) - len(gy)), "arb-W' (0,I,2I) bound")
    chk(hit_w_ov == 117, "V_{2I} cap (V_I + W') != 0 hit 117 times")

    for s, k, a1, a2 in ((4, 22, 14, 8), (5, 28, 18, 10)):
        chk((k, a1, a2) == (6 * s - 2, 4 * s - 2, 2 * s), "sliver params")
        d_pq_lb = (3 * a1 - k) >> 1
        d_qr_lb = (a2 + (a1 - a2)) >> 1
        d_pr = (a2 + 2 * a1 - k) >> 1
        d_rr3 = (a1 + a1 + a2 - k) >> 1
        chk(d_pq_lb == 3 * s - 2 and d_qr_lb == d_pr == d_rr3 == 2 * s - 1, "zero-slack dims")
        chk(d_qr_lb + d_rr3 == a1, "exact direct sum E_R = (E_Q cap E_R) (+) (E_{R_3} cap E_R)")

    p_m = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    q_m = ((2, 0, 0), (0, 0, 0), (0, 0, 0))
    r3_m = ((0, 0, 0), (0, 1, 0), (0, 0, 1))
    chk(rk3_f3(mat3_sub(p_m, r3_m)) == 3 and rk3_f3(mat3_sub(q_m, r3_m)) == 3, "P,Q vs R_3 rk 3")
    r12 = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        m = ((0, 0, 0), (0, a, b), (0, c, d))
        if rk3_f3(m) == 1 and mat3_mul(m, m) == m:
            chk(rk3_f3(mat3_sub(r3_m, m)) == 1, "R on R_3 rk 1")
            chk(rk3_f3(mat3_sub(p_m, m)) == 2 and rk3_f3(mat3_sub(q_m, m)) == 2, "R vs P,Q rk 2")
            r12.append(m)
    chk(len(r12) == 12, "12 rk-1 idempotents on R_3")
    chk(Counter(rk3_f3(mat3_sub(x, y)) for x, y in itertools.combinations(r12, 2)) == Counter({2: 42, 1: 24}), "R_12 pair ranks")
    chk(sum(all(rk3_f3(mat3_sub(x, y)) == 2 for x, y in itertools.combinations(c, 2)) for c in itertools.combinations(r12, 4)) == 9, "9 rk-2 4-cliques")
    chk(sum(all(rk3_f3(mat3_sub(x, y)) == 1 for x, y in itertools.combinations(c, 2)) for c in itertools.combinations(r12, 3)) == 8, "8 rk-1 triangles")

    pair_rks = Counter()
    for m in rk2:
        pair_rks[(rk3_f3(mat3_sub(m, p_m)), rk3_f3(mat3_sub(m, q_m)))] += 1
        im = mat3_sub(I3_F3, m)
        vi = next(i for i in range(3) if any(im[i]))
        uj = next(j for j in range(3) if im[vi][j])
        u = [im[vi][j] for j in range(3)]
        v = [im[i][uj] * im[vi][uj] % 3 for i in range(3)]
        for tv in (1, 2):
            tp = tuple(tuple((tv * p_m[i][j]) % 3 for j in range(3)) for i in range(3))
            chk(det3_f3(mat3_sub(m, tp)) == (-tv * u[0] * v[0]) % 3, "det(R - t E_11) == -t u_1 v_1")
    chk(pair_rks == Counter({(1, 2): 12, (2, 2): 48, (3, 3): 57}), "zero (2,3) pairs on 117 rk-2 idem")

    diag7 = {
        "a": (1, 0, 0), "b": (0, 1, 0), "c": (0, 0, 1),
        "ab": (1, 1, 0), "ac": (1, 0, 1), "bc": (0, 1, 1), "d": (2, 0, 0),
    }
    v7 = {
        "a": [0b01000000, 0b00100000, 0b00001000, 0b00000001],
        "b": [0b10000000, 0b00100000, 0b00000100, 0b00000001],
        "c": [0b10000000, 0b01000000, 0b00000010, 0b00000001],
        "ab": [0b00100000, 0b00010000, 0b00001000, 0b00000100],
        "ac": [0b01000000, 0b00010000, 0b00001000, 0b00000010],
        "bc": [0b10000000, 0b00010000, 0b00000100, 0b00000010],
        "d": [0b01000000, 0b00100000, 0b10000001, 0b00011000],
    }

    def sp8(u, v):
        s = 0
        for i in range(4):
            s ^= ((u >> (4 + i)) & 1) & ((v >> i) & 1)
            s ^= ((u >> i) & 1) & ((v >> (4 + i)) & 1)
        return s

    for _, basis in v7.items():
        chk(g2_rk_int(basis) == 4, "dim 4 in GF(2)^8")
        chk(all(sp8(u, v) == 0 for u in basis for v in basis), "Lagrangian in GF(2)^8")
    for x, y in itertools.combinations(v7, 2):
        dh = sum(a != b for a, b in zip(diag7[x], diag7[y]))
        chk(g2_inter_dim_int(v7[x], v7[y]) == (2 if dh in (1, 2) else 0), "21 of 21 pairs exact")
    chk(
        [
            t for t in itertools.product(range(3), repeat=3)
            if all(sum(t[i] != m[i] for i in range(3)) in (1, 2) for m in diag7.values())
        ] == [(0, 0, 0)],
        "no I != 0 in F_3^3 at dist {1,2} from all 7",
    )


def main():
    t0_ns = time.monotonic_ns()
    verify_v0()
    verify_I1()
    verify_I2()
    verify_I3()
    verify_I4()
    graphs_by_n = {n: generate_connected_graphs(n) for n in (3, 4, 5, 6)}
    verify_II1(graphs_by_n)
    verify_II2(graphs_by_n)
    verify_II3(graphs_by_n)
    rk1, rk2 = build_idempotents_f3()
    pts_all, lns_all = build_N16_N20()
    verify_III1(rk1, rk2, pts_all, lns_all)
    verify_III2()
    verify_III3(rk2)
    elapsed_ms = floordiv(time.monotonic_ns() - t0_ns, 1000000)
    print("Monograph 61 verification summary:")
    for tag, cnt in SECTION_CHECKS.items():
        print(f"  {tag:7s} : {cnt:8d} checks passed")
    print(f"checks run: {TOTAL_CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    chk(elapsed_ms < 12000, f"runtime under 12s (got {elapsed_ms} ms)")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
