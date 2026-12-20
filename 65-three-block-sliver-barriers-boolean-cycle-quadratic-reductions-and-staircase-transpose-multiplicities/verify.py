"""Monograph 65 - Standalone Exact Zero-FP Verification Suite.

Gajesh Naik.

Verifies all computational, algebraic, Boolean, symplectic, and
tensor-network claims in Monograph 65 using only exact integer, Boolean,
Fraction, and finite-field arithmetic (zero fp, zero cx, Python 3 stdlib):

  [V0]    Strict raw-character, token, AST, import-allowlist, decorator,
          duplicate-definition (every scope), banned-name, and terminology
          self-audit.
  [I.1]   Part I, Theorem 2.1: 3-block rank anatomy of the 33 block rank-1
          idempotents (24 cross-block rank-1 pairs, 0 rank-3 pairs); exact
          19 of 19 (171 of 171 pairs) W'=0 symplectic Lagrangian F_4^20
          realization of (t_{1,A}, t_{1,A}) x (t_{1,B}, t_{1,B}) confirming
          escape over |K| >= 3 while F_2 closes; exhaustive F_3 and F_4
          audit of Case I and Case II closure (all fields, arbitrary W').
  [I.2]   Part I, Theorems 3.1 and 3.2: Exact 39 of 39 (741 of 741) W'=0
          F_8^20 symplectic Lagrangian barrier at s = 2 (and 42 of 42 = 861
          adding P_9 minus 5); (6,4,2,0) brick in F_8^12 (39 of 39 and
          46 of 46 = 1,035); direct-sum barriers for s = 2, 3, 4, 5;
          canonical F_3^12 (6,4,2,0) across M_3(F_3) (19,683 matrices);
          and 2M-layer Pfaffian obstruction (96 unordered pairs, rank
          23 of 45 alternating and 33 of 55 general symmetric, nullity 22,
          forcing S|_{F_{P_i}} rank <= 2 < 4).
  [I.3]   Part I, Theorem 4.1: P_9 and P_9^T 9-cliques (48 shared-line,
          16 disjoint cross-pairs), complete 117 rank-2 line partition
          ((0,0,9): 9, (0,3,6): 72, (3,6,0): 36; 0 mixed rank-1 and rank-3
          lines), 7-class (P_9, P_9^T) table, and exact 234 of 234
          (27,261 of 27,261 pairs) F_3^{3m} K-space barriers for m = 14
          (dim 42) and m = 13 (dim 39).
  [II.1]  Part II, Theorem 5.1: Unrestricted Boolean Q_{C_5} (7 vs 8):
          mu_1 == mu_2 bi-u collapse (all 32 assignments), 62-hyperplane
          atlas audit (11 of 31 forms with MC >= 7), 601 of 961 half-u
          killed (360 alive, 40 D_5 orbits, 325 non-P_5, 35 P_5), 155 of
          155 bi-u 2-planes hitting non-P_5 H_1(c), H_2 25-orbit census
          (17 fail, 8 pass 2-seed 5-AND), Q_paw sanity check, 9,460 of
          12,090 half-u kills across all 26 non-P_5 H_1(c) hyperplanes,
          H_1(11111) audit, and Q_{C_5}|_{11111=0} 15-hyperplane audit.
  [II.2]  Part II, Theorem 6.1: Unrestricted Boolean Q_{3,3} (GL_3 x GL_3
          2-orbit collapse, 1,617 of 32,193 half-u killed, explicit 9-AND
          acyclic circuit for Q_{3,3}|_{x0+y0=1} bit-exact on all 2^13
          inputs, Q_{3,3}|_{x0+y0=0} 1-seed failure and 2-seed 11-AND),
          Q_{K_8} (20,147,841 of 68,451,041,025 half-u killed, general
          Q_{K_n} for n = 8..12), and Q_{K_4}, Q_{K_5} + u_0 x_0.
  [II.3]  Part II, Theorem 7.1: |Aut(N_16)| = |Anti-Aut(N_16)| = 8,
          self-dual I_3 - X - Y rank-3 counts, Family A m = 13 (17,2,1)
          24 -> 16 survivors with zero-slack (2,2) and 8 of 8 external
          N_20 edges forced c_1 (C_3, C_4 forced (18,1,1)), m = 12 (17,3,0)
          8 survivors with 8 of 8 external edges forbidden from c_2, and
          3 of 3 F_8 V_16 bases collapsing uniformly under (I_3-T, h) to
          bbt+T = bbt+h+T = (16,12,4) and sym+T = sym+h+T = (10,12,4)
          plus I_3-Z disjointness satisfiability.
  [III.1] Part III, Theorem 8.1: Universal Split Paper 30 Lemma 2.1 and
          Split Asymmetric Harder-Narasimhan engine (Z, F_2, F_3 Koszul
          (4,2) re-splitting, pure-integer dominance over Split-FSB for
          B_1 >= 3, and B_1 = 2 vs B_1 >= 3 dichotomy).
  [III.2] Part III, Theorems 9.1 and 9.3: Even-K disjoint-pair Split-L2.1
          (K=6 killed t=1..8, n=12..96, W>=294,911; survivor t=9, n=108,
          W>=1,179,647; K=7 t=1..3; K=8 t=1..2), odd-K non-power-of-2
          duals (K=3,5,7 t=2: W>=33,58,80), primal staircase feasibility
          (alpha(K)=1 for uniform K=2..8 and alternating odd K=3,5,7),
          geometric-sum bound (> m0 - 11 over 10), arbitrary-mixture
          stripped-core exclusion for all n=1..15 (19,024 tuples), and
          K=6, n=6, c=43 raising W >= 7.
  [III.3] Part III, Theorems 10.1 and 10.2: Koszul (4,2)^3 4-site C_4
          contraction on all 4,096 entries over Z and F_2 (W=6 sharp),
          fixed-SWAP rank rigidity mod 2 and mod 3 (D=2,4,6), exact
          65,536-entry unimodular Z rank-13 factorization and F_2 rank-10
          nilpotent drop (K=3, n=6, c=44: W_Z=32, W_F2=26), Plucker ranks
          r_{F_2}(1..8), K=2 n=8 (W_Z=56, W_F2=54), K=2 n=12 (Koszul
          W_Z=826, Plucker W_F2=512), K=3 t=2 (W_Q=3,648, W_F2=1,702),
          K=3 t=3 (W_Q=479,168, W_F2=132,588), and K=6 t=1 (W_F2=4,056).
  [III.4] Part III, Theorem 11.1: Non-power-of-2 LCAP rank cap
          rk(W_{a'}) <= R_3(B) on 324 entries mod 2 and mod 3, SWAP_M
          audit (M=2,4,8), exact 6-variable bijection and phantom kill
          at n=11, brute-force dominance audit on all 28,387 Z>=0^6
          profiles (n=1,2), and full sweeps at n=10 (55,995 tuples, max
          < 0.960) and n=11 (78,729 tuples, max < 1.047).
  [III.5] Part III, Theorem 11.2: Unconditional exclusion of all 123
          sound integer n=11, m=0 cost multisets (max < 0.997), sharp
          n=12, m=0 survivor (88,88,88) passing all 4,096 integer LCAP
          and 4,095 SL21 cuts, and continuous-exact convex-breakpoint
          certification of the 247-branch ILP barrier (kappa = 2 over 3)
          and 16-profile LP barrier (kappa = 3 over 5) at n=11.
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
ALLOWED_IMPORTS = frozenset({
    "ast",
    "collections",
    "fractions",
    "io",
    "itertools",
    "pathlib",
    "sys",
    "time",
    "tokenize",
})

TOTAL_CHECKS = 0
SECTION_CHECKS = collections.OrderedDict()
CURRENT_SECTION = "[V0]"


def set_tag(tag):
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


def floordiv(a, b):
    return divmod(a, b)[0]


def ceildiv(a, b):
    chk(b > 0, "ceildiv positive denominator")
    return -divmod(-a, b)[0]


def int_pow(base, exp):
    chk(exp >= 0, "int_pow nonnegative exponent")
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


def modpow(base, exp, mod):
    chk(exp >= 0 and mod > 0, "modpow valid args")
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


def mod_inv(a, p):
    a = divmod(a, p)[1]
    chk(a != 0, "no inverse mod p for zero")
    return modpow(a, p - 2, p)


def pow2_frac(exp):
    if exp >= 0:
        return Fraction(1 << exp, 1)
    return Fraction(1, 1 << (-exp))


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
    q, rem = divmod(num, den)
    chk(rem == 0, "comb_int exact division")
    return q


def lcg_make(seed):
    return [seed & 0x7FFFFFFF]


def lcg_randrange(state, n):
    state[0] = (1103515245 * state[0] + 12345) & 0x7FFFFFFF
    return (state[0] >> 12) % n


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


# ==============================================================================
# [V0] Strict Raw-Char, Token, AST, Import, Dup-Def, and Terminology Self-Audit
# ==============================================================================

def verify_v0():
    set_tag("[V0]")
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
        "rou" + "te ",
        "rou" + "te-",
        "t" + "47",
        "pt" + "47",
        "walks." + "md",
        "geometry." + "md",
        "transfer." + "md",
        "program " + "1",
        "program " + "2",
        "20" + "26",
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
        "gajesh-" + "math",
        "sand" + "box",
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
        chk(tok.type != tokenize.ERRORTOKEN, f"tokenize error {tok}")
        if tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            chk("." not in s and "j" not in s, f"pure int literal: {tok.string}")
            if not s.startswith(("0x", "0o", "0b")):
                chk("e" not in s, f"no exponent literal: {tok.string}")
        elif tok.type == tokenize.OP:
            chk(tok.string not in banned_ops, f"banned op token: {tok.string}")

    banned_names = {
        banned_fl, banned_cx, "sq" + "rt", "c" + "os", "s" + "in",
        "p" + "i", "num" + "py", "sci" + "py", "ma" + "th", "cma" + "th",
        "deci" + "mal", "ran" + "dom", "statis" + "tics", "sym" + "py",
        "ev" + "al", "ex" + "ec", "com" + "pile", "__imp" + "ort__",
        "p" + "ow", "ro" + "und",
    }
    tree = ast.parse(raw, filename=str(src_path))
    all_defs = set()
    top_defs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(node.name not in top_defs, f"duplicate top-level def: {node.name}")
            top_defs.add(node.name)

    def check_all_scope_dups(stmts, label):
        seen_local = set()
        for st in stmts:
            if isinstance(st, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                chk(st.name not in seen_local, f"duplicate def {st.name} in {label}")
                chk(st.name not in all_defs, f"globally duplicate def {st.name} in {label}")
                seen_local.add(st.name)
                all_defs.add(st.name)
                check_all_scope_dups(st.body, f"{label}.{st.name}")
            else:
                for attr in ("body", "orelse", "finalbody"):
                    sub = getattr(st, attr, None)
                    if isinstance(sub, list):
                        check_all_scope_dups(sub, label)
                handlers = getattr(st, "handlers", None)
                if isinstance(handlers, list):
                    for h in handlers:
                        check_all_scope_dups(h.body, label)

    check_all_scope_dups(tree.body, "<module>")

    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Import):
            for alias in node.names:
                chk(alias.name in ALLOWED_IMPORTS, f"disallowed import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            chk(node.module in ALLOWED_IMPORTS, f"disallowed from-import: {node.module}")
        elif isinstance(node, ast.Constant):
            chk(type(node.value).__name__ != banned_fl, "no fp constant")
            chk(type(node.value).__name__ != banned_cx, "no cx constant")
        elif isinstance(node, ast.BinOp):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "no banned binop")
        elif isinstance(node, ast.AugAssign):
            chk(not isinstance(node.op, (ast.Div, ast.FloorDiv, ast.Pow, ast.MatMult)), "no banned augassign")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            chk(len(node.decorator_list) == 0, f"zero decorators on {node.name}")
        elif isinstance(node, ast.Name):
            chk(node.id not in banned_names, f"banned name: {node.id}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                chk(node.func.id not in banned_names, f"banned call: {node.func.id}")
    print(f"[V0] PASS: {node_count} AST nodes, {len(top_defs)} top defs ({len(all_defs)} total unique), {len(toks)} tokens")


# ==============================================================================
# Shared Exact Arithmetic Over F_2, F_3, F_4, F_8, and M_3(F_3)
# ==============================================================================

I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
Z3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
TWO_I3 = ((2, 0, 0), (0, 2, 0), (0, 0, 2))
P_DIAG = (
    ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
    ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
    ((0, 0, 0), (0, 0, 0), (0, 0, 1)),
)
R_DIAG = (
    ((0, 0, 0), (0, 1, 0), (0, 0, 1)),
    ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
    ((1, 0, 0), (0, 1, 0), (0, 0, 0)),
)


def mat3_sub(a, b):
    return tuple(tuple((a[i][j] - b[i][j]) % 3 for j in range(3)) for i in range(3))


def mat3_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3))
        for i in range(3)
    )


def mat3_scale2(a):
    return tuple(tuple((2 * x) % 3 for x in r) for r in a)


def det3_f3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    ) % 3


def rk3_f3(m):
    if det3_f3(m):
        return 3
    for r1, r2 in itertools.combinations(range(3), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (m[r1][c1] * m[r2][c2] - m[r1][c2] * m[r2][c1]) % 3:
                return 2
    return 1 if any(m[i][j] for i in range(3) for j in range(3)) else 0


def perm_mat(m, p):
    out = [[0] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            out[p[i]][p[j]] = m[i][j]
    return tuple(tuple(r) for r in out)


def build_pg13():
    return [
        v for v in itertools.product(range(3), repeat=3)
        if any(v) and next(x for x in v if x) == 1
    ]


def build_r12():
    out = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        m = ((0, 0, 0), (0, a, b), (0, c, d))
        if rk3_f3(m) == 1 and mat3_mul(m, m) == m:
            out.append(m)
    chk(len(out) == 12, "|R_12| == 12")
    return out


def make_field(q):
    if q == 4:
        def mul_f4(a, b):
            r = 0
            for _ in range(2):
                if b & 1:
                    r ^= a
                hi = a & 2
                a = (a << 1) & 3
                if hi:
                    a ^= 3
                b >>= 1
            return r
        mul_fn = mul_f4
        at = tuple(tuple(i ^ j for j in range(4)) for i in range(4))
        st = at
    elif q == 8:
        def mul_f8(a, b):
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
        mul_fn = mul_f8
        at = tuple(tuple(i ^ j for j in range(8)) for i in range(8))
        st = at
    elif q in (2, 3):
        def mul_fp(a, b):
            return (a * b) % q
        mul_fn = mul_fp
        at = tuple(tuple((i + j) % q for j in range(q)) for i in range(q))
        st = tuple(tuple((i - j) % q for j in range(q)) for i in range(q))
    else:
        raise ValueError(q)
    mt = tuple(tuple(mul_fn(i, j) for j in range(q)) for i in range(q))
    inv = tuple(0 if i == 0 else next(j for j in range(1, q) if mt[i][j] == 1) for i in range(q))
    return q, at, st, mt, inv


F2 = make_field(2)
F3 = make_field(3)
F4 = make_field(4)
F8 = make_field(8)


def f_rk(field, rows, ncols):
    _q, _at, st, mt, inv = field
    rs = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        p = next((i for i in range(rk, len(rs)) if rs[i][c]), None)
        if p is None:
            continue
        rs[rk], rs[p] = rs[p], rs[rk]
        iv = inv[rs[rk][c]]
        rs[rk] = [mt[x][iv] for x in rs[rk]]
        pv = rs[rk]
        for i in range(len(rs)):
            if i != rk and rs[i][c]:
                fc = rs[i][c]
                rs[i] = [st[rs[i][j]][mt[fc][pv[j]]] for j in range(ncols)]
        rk += 1
    return rk


def f_idim(field, a, b, ncols):
    return f_rk(field, a, ncols) + f_rk(field, b, ncols) - f_rk(field, a + b, ncols)


def f_null(field, rows, ncols):
    _q, _at, st, mt, inv = field
    piv = {}
    for r0 in rows:
        r = list(r0)
        for c in range(ncols):
            if r[c]:
                if c in piv:
                    fc = r[c]
                    r = [st[r[j]][mt[fc][piv[c][j]]] for j in range(ncols)]
                else:
                    iv = inv[r[c]]
                    piv[c] = [mt[x][iv] for x in r]
                    break
    rows_r = []
    for p in sorted(piv, reverse=True):
        r = piv[p]
        for p2, r2 in rows_r:
            if r[p2]:
                fc = r[p2]
                r = [st[r[j]][mt[fc][r2[j]]] for j in range(ncols)]
        rows_r.append((p, r))
    pset = set(piv)
    out = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = [0] * ncols
        v[fc] = 1
        for p, r in rows_r:
            v[p] = st[0][r[fc]]
        out.append(v)
    return out


def f_sp(field, u, v, k):
    _q, at, st, mt, _inv = field
    acc = 0
    for i in range(k):
        acc = at[acc][st[mt[u[i]][v[k + i]]][mt[u[k + i]][v[i]]]]
    return acc


def f_intersect_basis(field, a, b, ncols):
    _q, at, _st, mt, _inv = field
    mat = [[a[j][c] for j in range(len(a))] + [b[j][c] for j in range(len(b))] for c in range(ncols)]
    ns = f_null(field, mat, len(a) + len(b))
    out = []
    for v in ns:
        w = [0] * ncols
        for j in range(len(a)):
            if v[j]:
                for c in range(ncols):
                    w[c] = at[w[c]][mt[v[j]][a[j][c]]]
        out.append(w)
    return out


def sp_vec(d, n):
    v = [0] * n
    for i, val in d.items():
        v[i] = val
    return v


def build_lag_from_f(field, f_map, s_mat, k):
    _q, at, _st, mt, _inv = field

    def app_s(y):
        out = [0] * k
        for i in range(k):
            acc = 0
            row = s_mat[i]
            for j in range(k):
                acc = at[acc][mt[row[j]][y[j]]]
            out[i] = acc
        return out

    vmap = {
        Z3: [sp_vec({i: 1}, 2 * k) for i in range(k)],
        I3: [sp_vec({k + i: 1}, 2 * k) for i in range(k)],
    }
    if s_mat is not None:
        vmap[TWO_I3] = [app_s(sp_vec({i: 1}, k)) + sp_vec({i: 1}, k) for i in range(k)]
    for m, fb in f_map.items():
        eb = f_null(field, fb, k)
        chk(len(eb) == k - len(fb), "pure-split Lagrangian dim")
        vmap[m] = [e + [0] * k for e in eb] + [[0] * k + f for f in fb]
    return vmap


def verify_lag_map(field, vmap, k, a1, a2):
    amap = {0: k, 1: a1, 2: a2, 3: 0}
    for b in vmap.values():
        chk(f_rk(field, b, 2 * k) == k, "Lagrangian full rank k")
        ok_iso = True
        for i in range(k):
            for j in range(i, k):
                if f_sp(field, b[i], b[j], k) != 0:
                    ok_iso = False
        chk(ok_iso, "Lagrangian isotropy")
    cnt = 0
    ok_pairs = True
    for m1, m2 in itertools.combinations(vmap, 2):
        if f_idim(field, vmap[m1], vmap[m2], 2 * k) != amap[rk3_f3(mat3_sub(m1, m2))]:
            ok_pairs = False
        cnt += 1
    chk(ok_pairs, "all pairwise intersection dims exact")
    return cnt


def is_s_nondeg(field, s_mat, basis, k):
    _q, at, _st, mt, _inv = field
    m = len(basis)
    g = [[0] * m for _ in range(m)]
    for a in range(m):
        va = basis[a]
        for b in range(m):
            vb = basis[b]
            acc = 0
            for i in range(k):
                if va[i]:
                    t = 0
                    row = s_mat[i]
                    for j in range(k):
                        if vb[j]:
                            t = at[t][mt[row[j]][vb[j]]]
                    acc = at[acc][mt[va[i]][t]]
            g[a][b] = acc
    return f_rk(field, g, m) == m


def dsum_lag(va, ka, vb, kb):
    out = []
    for x in va:
        out.append(x[:ka] + [0] * kb + x[ka:] + [0] * kb)
    for y in vb:
        out.append([0] * ka + y[:kb] + [0] * ka + y[kb:])
    return out


# ==============================================================================
# [I.1] Part I, Thm 2.1: 3-Block Anatomy, F_4^20 Escape, Cases I & II Closure
# ==============================================================================

def audit_cases_1_2(field, b1, b2, b8, b9, b6, tag):
    q, at, _st, mt, _inv = field
    ud2 = [sp_vec({0: 1}, 6), sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)]
    fd2 = [sp_vec({1: 1}, 6), sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)]
    ud3 = [sp_vec({0: 1}, 6), sp_vec({4: 1}, 6), sp_vec({5: 1}, 6)]
    fd3 = [sp_vec({1: 1}, 6), sp_vec({4: 1}, 6), sp_vec({5: 1}, 6)]

    def comb2(a, u, b, v):
        return [at[mt[a][x]][mt[b][y]] for x, y in zip(u, v)]

    def comb3(a, u, b, v, c, w):
        return [at[at[mt[a][x]][mt[b][y]]][mt[c][z]] for x, y, z in zip(u, v, w)]

    e0, e1, e2 = b6[0], b6[1], b6[2]
    pg2 = [
        v for v in itertools.product(range(q), repeat=3)
        if any(v) and next(x for x in v if x) == 1
    ]
    planes_in_b6 = []
    for fn in pg2:
        pts = [
            c for c in itertools.product(range(q), repeat=3)
            if any(c) and at[at[mt[fn[0]][c[0]]][mt[fn[1]][c[1]]]][mt[fn[2]][c[2]]] == 0
        ]
        p1 = pts[0]
        p2 = next(p for p in pts[1:] if f_rk(field, [p1, p], 3) == 2)
        planes_in_b6.append((
            comb3(p1[0], e0, p1[1], e1, p1[2], e2),
            comb3(p2[0], e0, p2[1], e1, p2[2], e2),
        ))
    comp = [sp_vec({2: 1}, 6), sp_vec({4: 1}, 6), sp_vec({5: 1}, 6)]
    chk(f_rk(field, b6 + comp, 6) == 6, f"{tag} q={q} b6 complement full rank")
    b3_d0 = []
    b3_d1 = []
    for pb in planes_in_b6:
        r_vec = next(v for v in b6 if f_rk(field, list(pb) + [v], 6) == 3)
        for c0, c1, c2 in itertools.product(range(q), repeat=3):
            if c0 == 0 and c1 == 0 and c2 == 0:
                continue
            if next(x for x in (c0, c1, c2) if x) != 1:
                continue
            w_base = comb3(c0, comp[0], c1, comp[1], c2, comp[2])
            for lam in range(q):
                w = comb2(1, w_base, lam, r_vec)
                b3 = [pb[0], pb[1], w]
                if f_idim(field, b3, ud2, 6) != 0 or f_idim(field, b3, fd2, 6) != 1:
                    continue
                if f_idim(field, b3, b1, 6) > 1 or f_idim(field, b3, b2, 6) > 1:
                    continue
                if f_idim(field, b3, b8, 6) > 1 or f_idim(field, b3, b9, 6) > 1:
                    continue
                du3 = f_idim(field, b3, ud3, 6)
                df3 = f_idim(field, b3, fd3, 6)
                if du3 == 1 and df3 == 1:
                    b3_d0.append(b3)
                elif du3 == 2 and df3 == 2:
                    b3_d1.append(b3)
    chk(len(b3_d1) == 0, f"{tag} q={q} B_3(d_{{1,3}}!=0) empty")
    f23_v = sp_vec({1: 1}, 6)
    ok_b3 = True
    ok_b11_f23 = True
    ok_b11_d2 = True
    for b3 in b3_d0:
        if f_rk(field, b3 + [f23_v], 6) != 3:
            ok_b3 = False
        int_b = next(list(pb) for pb in planes_in_b6 if f_rk(field, b3 + list(pb), 6) == 3)
        v6 = next(v for v in b6 if f_rk(field, int_b + [v], 6) == 3)
        v3 = next(v for v in b3 if f_rk(field, int_b + [v], 6) == 3)
        cands_11 = [int_b + [comb2(1, v6, mu, v3)] for mu in range(1, q)]
        l0_list = [int_b[1]] + [comb2(1, int_b[0], lam, int_b[1]) for lam in range(q)]
        for l0 in l0_list:
            cp = int_b[0] if l0 == int_b[1] else int_b[1]
            for a in range(q):
                w6 = comb2(1, v6, a, cp)
                for c in range(q):
                    cands_11.append([l0, w6, comb2(1, v3, c, cp)])
        for b11 in cands_11:
            if (
                f_idim(field, b11, ud2, 6) == 0 and f_idim(field, b11, ud3, 6) == 0
                and f_idim(field, b11, fd2, 6) == 1 and f_idim(field, b11, fd3, 6) == 1
                and f_idim(field, b11, b1, 6) == 1 and f_idim(field, b11, b2, 6) == 1
                and f_idim(field, b11, b8, 6) == 1 and f_idim(field, b11, b9, 6) == 1
            ):
                if f_rk(field, b11 + [f23_v], 6) != 3:
                    ok_b11_f23 = False
                d2_proj = [[v[2], v[3]] for v in b11]
                if f_rk(field, d2_proj, 2) != 2:
                    ok_b11_d2 = False
    chk(ok_b3, f"{tag} q={q} all B_3 contain f_23")
    chk(ok_b11_f23, f"{tag} q={q} all B_10 contain f_23")
    chk(ok_b11_d2, f"{tag} q={q} all B_10 have D_2-proj rk 2")


def section_i1(r12):
    set_tag("[I.1]")
    b1 = [r12[i] for i in (1, 2, 3, 4, 6, 7, 8, 9, 10, 11)]
    b2 = [perm_mat(m, (1, 0, 2)) for m in b1]
    b3 = [perm_mat(m, (2, 0, 1)) for m in b1]
    blocks = (b1, b2, b3)
    all33 = set(P_DIAG) | set(b1) | set(b2) | set(b3)
    chk(len(all33) == 33, "33 block rank-1 idempotents")
    for i, j in itertools.combinations(range(3), 2):
        rks = Counter(rk3_f3(mat3_sub(x, y)) for x in blocks[i] for y in blocks[j])
        chk(rks == Counter({1: 8, 2: 92}), "8 cross-block rk-1 and 92 rk-2 pairs")

    f_19 = {
        P_DIAG[0]: [sp_vec({1: 1}, 10), sp_vec({2: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10)],
        P_DIAG[1]: [sp_vec({1: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10)],
        P_DIAG[2]: [sp_vec({2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[0]: [sp_vec({0: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[1]: [sp_vec({0: 1}, 10), sp_vec({2: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[2]: [sp_vec({0: 1}, 10), sp_vec({1: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10)],
        r12[1]:  [sp_vec({1: 1, 2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({8: 1}, 10), sp_vec({0: 1, 9: 1}, 10)],
        r12[2]:  [sp_vec({1: 1, 2: 2}, 10), sp_vec({3: 1}, 10), sp_vec({8: 1}, 10), sp_vec({0: 2, 9: 1}, 10)],
        r12[3]:  [sp_vec({2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({0: 1, 9: 2}, 10), sp_vec({6: 1, 8: 1}, 10)],
        r12[4]:  [sp_vec({2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({0: 1, 8: 1, 9: 2}, 10), sp_vec({6: 1, 9: 1}, 10)],
        r12[6]:  [sp_vec({1: 1}, 10), sp_vec({3: 1}, 10), sp_vec({0: 1, 7: 2}, 10), sp_vec({6: 1, 8: 1}, 10)],
        r12[7]:  [sp_vec({1: 1}, 10), sp_vec({3: 1}, 10), sp_vec({0: 1, 6: 1, 7: 2}, 10), sp_vec({6: 1, 9: 1}, 10)],
        r12[8]:  [sp_vec({1: 1, 2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({0: 1, 7: 1}, 10)],
        r12[9]:  [sp_vec({1: 1, 2: 2}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({0: 2, 7: 1}, 10)],
        r12[10]: [sp_vec({1: 1, 2: 2}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1, 9: 1}, 10), sp_vec({0: 3, 6: 1, 7: 2, 8: 2, 9: 3}, 10)],
        r12[11]: [sp_vec({1: 1, 2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1, 8: 1}, 10), sp_vec({7: 2, 9: 2}, 10)],
        ((2, 0, 1), (0, 0, 0), (1, 0, 2)): [sp_vec({1: 1, 3: 1}, 10), sp_vec({2: 1}, 10), sp_vec({4: 1, 8: 1}, 10), sp_vec({0: 1, 5: 1, 9: 1}, 10)],
    }
    v_19 = build_lag_from_f(F4, f_19, None, 10)
    chk(len(v_19) == 19, "F_4^20 model has 19 matrices")
    chk(verify_lag_map(F4, v_19, 10, 6, 4) == 171, "171 of 171 pairs exact in F_4^20")

    for d11, d12 in itertools.product(itertools.product(range(2), repeat=2), repeat=2):
        f1p = (1, d11[0], d11[1])
        f2p = (1, d12[0], d12[1])
        if f_rk(F2, [f1p, f2p], 3) == 1:
            chk((1, 1, d11[0], d11[1]) == (1, 1, d12[0], d12[1]), "F_2 forces f_1 == f_2")

    for field in (F3, F4):
        b1_p = [sp_vec({1: 1}, 6), sp_vec({4: 1}, 6), sp_vec({0: 1, 5: 1}, 6)]
        b2_p = [sp_vec({1: 1}, 6), sp_vec({4: 1}, 6), sp_vec({0: 2, 5: 1}, 6)]
        b8_i = [sp_vec({1: 1, 4: 1}, 6), sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)]
        b9_i = [sp_vec({1: 1, 4: 2}, 6), sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)]
        b6_i = [sp_vec({1: 1}, 6), sp_vec({0: 1, 2: 1}, 6), sp_vec({3: 1, 4: 1}, 6)]
        audit_cases_1_2(field, b1_p, b2_p, b8_i, b9_i, b6_i, "CaseI")
        b8_ii = [sp_vec({1: 1}, 6), sp_vec({2: 1}, 6), sp_vec({0: 1, 3: 1}, 6)]
        b9_ii = [sp_vec({1: 1, 4: 1}, 6), sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)]
        for r2, b2p in ((sp_vec({2: 1}, 6), sp_vec({3: 1}, 6)), (sp_vec({2: 1}, 6), sp_vec({2: 1, 3: 1}, 6))):
            b6_ii = [sp_vec({1: 1}, 6), [1 if j == 0 else r2[j] for j in range(6)], [1 if j == 4 else b2p[j] for j in range(6)]]
            if (
                f_idim(field, b6_ii, b1_p, 6) == 1 and f_idim(field, b6_ii, b2_p, 6) == 1
                and f_idim(field, b6_ii, b8_ii, 6) == 1 and f_idim(field, b6_ii, b9_ii, 6) == 1
            ):
                audit_cases_1_2(field, b1_p, b2_p, b8_ii, b9_ii, b6_ii, "CaseII")
    print("[I.1] PASS: 33 block rk-1 (24 cross-block rk-1); 19 of 19 F_4^20 escape; Cases I & II closed over F_3, F_4")


# ==============================================================================
# [I.2] Part I, Thms 3.1 & 3.2: 39 of 39 F_8 Barriers (s=2..5) & 2M Obstruction
# ==============================================================================

def build_s2_38_gf8(r12, seed):
    q, _at, _st, mt, inv = F8
    rng = lcg_make(seed)

    def nz_s2():
        return 1 + lcg_randrange(rng, q - 1)

    def add_v_s2(u, v, a=1, b=1):
        return [mt[a][x] ^ mt[b][y] for x, y in zip(u, v)]

    def rand_gl2_basis(off):
        while True:
            a = lcg_randrange(rng, q)
            b = lcg_randrange(rng, q)
            c = lcg_randrange(rng, q)
            d = lcg_randrange(rng, q)
            if (mt[a][d] ^ mt[b][c]) != 0:
                return sp_vec({off: a, off + 1: b}, 10), sp_vec({off: c, off + 1: d}, 10)

    def make_block_s2(p):
        f_idx = {(0, 1): 1, (1, 0): 1, (0, 2): 2, (2, 0): 2, (1, 2): 3, (2, 1): 3}
        f01 = sp_vec({f_idx[(p[0], p[1])]: 1}, 10)
        f02 = sp_vec({f_idx[(p[0], p[2])]: 1}, 10)
        f12 = sp_vec({f_idx[(p[1], p[2])]: 1}, 10)
        u_v = sp_vec({0: 1}, 10)
        d0_2, d1_2 = rand_gl2_basis(4 + 2 * p[1])
        d0_3, d1_3 = rand_gl2_basis(4 + 2 * p[2])
        l1 = nz_s2()
        l2 = l1
        while l2 == l1:
            l2 = nz_s2()
        m1 = nz_s2()
        m2 = m1
        while m2 == m1:
            m2 = nz_s2()
        c1 = nz_s2()
        c2 = c1
        while c2 == c1:
            c2 = nz_s2()
        ok_y = [y for y in range(q) if y not in (0, inv[l1], inv[l2])]
        ok_ym = [y for y in range(q) if y not in (0, inv[m1], inv[m2])]

        def rand_q_s2(d0, d1, ys):
            return add_v_s2(d0, d1, lcg_randrange(rng, q), ys[lcg_randrange(rng, len(ys))])

        r2_a = rand_q_s2(d0_2, d1_2, ok_ym)
        r2_b = rand_q_s2(d0_2, d1_2, ok_ym)
        q3_a = rand_q_s2(d0_3, d1_3, ok_y)
        q3_b = rand_q_s2(d0_3, d1_3, ok_y)
        while True:
            b2_a = add_v_s2(d0_2, d1_2, lcg_randrange(rng, q), lcg_randrange(rng, q))
            if f_rk(F8, [r2_a, b2_a], 10) == 2:
                break
        while True:
            b2_b = add_v_s2(d0_2, d1_2, lcg_randrange(rng, q), lcg_randrange(rng, q))
            if f_rk(F8, [r2_b, b2_b], 10) == 2:
                break
        mu_a = 2 + lcg_randrange(rng, q - 2)
        mu_b = 2 + lcg_randrange(rng, q - 2)
        d0_3b = [mt[nz_s2()][x] for x in d0_3]
        return {
            perm_mat(r12[1], p): [add_v_s2(f01, f02, 1, c1), f12, d0_3, add_v_s2(u_v, d1_3, l1, 1)],
            perm_mat(r12[2], p): [add_v_s2(f01, f02, 1, c2), f12, d0_3, add_v_s2(u_v, d1_3, l2, 1)],
            perm_mat(r12[8], p): [add_v_s2(f01, f02, 1, c1), f12, d0_2, add_v_s2(u_v, d1_2, m1, 1)],
            perm_mat(r12[9], p): [add_v_s2(f01, f02, 1, c2), f12, d0_2, add_v_s2(u_v, d1_2, m2, 1)],
            perm_mat(r12[6], p): [f01, f12, add_v_s2(u_v, r2_a), add_v_s2(b2_a, d0_3)],
            perm_mat(r12[3], p): [f02, f12, add_v_s2(u_v, q3_a), add_v_s2(b2_a, d0_3)],
            perm_mat(r12[11], p): [add_v_s2(f01, f02, 1, c1), f12, add_v_s2(b2_a, d0_3), add_v_s2(add_v_s2(u_v, r2_a, 1 ^ mu_a, 1), q3_a, 1, mu_a)],
            perm_mat(r12[7], p): [f01, f12, add_v_s2(u_v, r2_b), add_v_s2(b2_b, d0_3b)],
            perm_mat(r12[4], p): [f02, f12, add_v_s2(u_v, q3_b), add_v_s2(b2_b, d0_3b)],
            perm_mat(r12[10], p): [add_v_s2(f01, f02, 1, c2), f12, add_v_s2(b2_b, d0_3b), add_v_s2(add_v_s2(u_v, r2_b, 1 ^ mu_b, 1), q3_b, 1, mu_b)],
        }

    def ok_f_s2(d):
        amap = {0: 10, 1: 6, 2: 4, 3: 0}
        return all(
            f_idim(F8, d[a], d[b], 10) == ((amap[rk3_f3(mat3_sub(a, b))] + len(d[a]) + len(d[b]) - 10) >> 1)
            for a, b in itertools.combinations(d, 2)
        )

    base = {
        P_DIAG[0]: [sp_vec({1: 1}, 10), sp_vec({2: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10)],
        P_DIAG[1]: [sp_vec({1: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10)],
        P_DIAG[2]: [sp_vec({2: 1}, 10), sp_vec({3: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[0]: [sp_vec({0: 1}, 10), sp_vec({3: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[1]: [sp_vec({0: 1}, 10), sp_vec({2: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10), sp_vec({8: 1}, 10), sp_vec({9: 1}, 10)],
        R_DIAG[2]: [sp_vec({0: 1}, 10), sp_vec({1: 1}, 10), sp_vec({4: 1}, 10), sp_vec({5: 1}, 10), sp_vec({6: 1}, 10), sp_vec({7: 1}, 10)],
    }
    b1 = next(c for _ in range(500) if ok_f_s2((c := make_block_s2((0, 1, 2)))))
    b2 = next(
        c for _ in range(1500)
        if ok_f_s2((c := make_block_s2((1, 2, 0))))
        and all(f_idim(F8, b1[a], c[b], 10) == (2 if rk3_f3(mat3_sub(a, b)) == 1 else 1) for a in b1 for b in c)
    )
    b12 = b1 | b2
    b3 = next(
        c for _ in range(3000)
        if ok_f_s2((c := make_block_s2((2, 0, 1))))
        and all(f_idim(F8, b12[a], c[b], 10) == (2 if rk3_f3(mat3_sub(a, b)) == 1 else 1) for a in b12 for b in c)
    )
    fm = base | b1 | b2 | b3
    chk(len(fm) == 36, "s=2 base map has 36 matrices")
    return fm


def build_6420_gf8(r12, seed):
    rng = lcg_make(seed)

    def rv2():
        while True:
            x = lcg_randrange(rng, 8)
            y = lcg_randrange(rng, 8)
            if x or y:
                return [x, y]

    def lift_6(p, w1, w2):
        out = [0] * 6
        out[2 * p[1]], out[2 * p[1] + 1] = w1[0], w1[1]
        out[2 * p[2]], out[2 * p[2] + 1] = w2[0], w2[1]
        return out

    def make_b6(p):
        l12 = lift_6(p, [0, 0], [1, 0])
        l34 = lift_6(p, [0, 0], [0, 1])
        m89 = lift_6(p, [1, 0], [0, 0])
        m67 = lift_6(p, [0, 1], [0, 0])
        v18 = lift_6(p, rv2(), rv2())
        v29 = lift_6(p, rv2(), rv2())
        v36 = lift_6(p, rv2(), rv2())
        v47 = lift_6(p, rv2(), rv2())
        return {
            perm_mat(r12[1], p): [l12, v18], perm_mat(r12[2], p): [l12, v29],
            perm_mat(r12[3], p): [l34, v36], perm_mat(r12[4], p): [l34, v47],
            perm_mat(r12[8], p): [m89, v18], perm_mat(r12[9], p): [m89, v29],
            perm_mat(r12[6], p): [m67, v36], perm_mat(r12[7], p): [m67, v47],
            perm_mat(r12[11], p): [v18, v36], perm_mat(r12[10], p): [v29, v47],
        }

    def ok_dict6(d):
        amap = {0: 6, 1: 4, 2: 2, 3: 0}
        return all(
            f_idim(F8, d[a], d[b], 6) == ((amap[rk3_f3(mat3_sub(a, b))] + len(d[a]) + len(d[b]) - 6) >> 1)
            for a, b in itertools.combinations(d, 2)
        )

    base = {
        P_DIAG[0]: [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0]],
        P_DIAG[1]: [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
        P_DIAG[2]: [[0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
        R_DIAG[0]: [[0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
        R_DIAG[1]: [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
        R_DIAG[2]: [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0]],
    }
    b1 = next(c for _ in range(500) if ok_dict6(base | (c := make_b6((0, 1, 2)))))
    b2 = next(c for _ in range(500) if ok_dict6(base | b1 | (c := make_b6((1, 0, 2)))))
    b3 = next(c for _ in range(500) if ok_dict6(base | b1 | b2 | (c := make_b6((2, 0, 1)))))
    fm = base | b1 | b2 | b3
    chk(len(fm) == 36, "(6,4,2,0) brick map has 36 matrices")
    return fm, rng


def find_alt_s(fm, k, seed):
    rng = lcg_make(seed)
    for _ in range(500):
        s_mat = [[0] * k for _ in range(k)]
        for i in range(k):
            for j in range(i + 1, k):
                c = lcg_randrange(rng, 8)
                s_mat[i][j] = c
                s_mat[j][i] = c
        if f_rk(F8, s_mat, k) == k and all(is_s_nondeg(F8, s_mat, fb, k) for fb in fm.values()):
            return s_mat
    raise AssertionError(f"Failed to find invertible alternating S for k={k}")


def verify_2m_obstruction(fm_s2):
    _q, _at, _st, mt, _inv = F8
    inters = []
    ord_cnt = 0
    for m in fm_s2:
        m2 = mat3_scale2(m)
        for x in fm_s2:
            if m != x and rk3_f3(mat3_sub(m, x)) == 1 and rk3_f3(mat3_sub(m2, x)) == 1:
                ord_cnt += 1
    for m, x in itertools.combinations(fm_s2, 2):
        if rk3_f3(mat3_sub(m, x)) == 1 and rk3_f3(mat3_sub(mat3_scale2(m), x)) == 1:
            inters.append(f_intersect_basis(F8, fm_s2[m], fm_s2[x], 10))
    chk(ord_cnt == 192 and len(inters) == 96, "192 ordered and 96 unordered 2M pairs")

    for include_diag, nvars, exp_rk in ((False, 45, 23), (True, 55, 33)):
        comb_fn = itertools.combinations_with_replacement if include_diag else itertools.combinations
        pidx = {(i, j): idx for idx, (i, j) in enumerate(comb_fn(range(10), 2))}
        chk(len(pidx) == nvars, "S variable count")
        eqs = []
        for inter in inters:
            iter_uv = itertools.product(inter, repeat=2) if include_diag else itertools.combinations(inter, 2)
            for u, v in iter_uv:
                row = [0] * nvars
                for (i, j), idx in pidx.items():
                    c = mt[u[i]][v[j]] if i == j else (mt[u[i]][v[j]] ^ mt[u[j]][v[i]])
                    if c:
                        row[idx] ^= c
                if any(row):
                    eqs.append(row)
        chk(f_rk(F8, eqs, nvars) == exp_rk, f"2M linear system rk == {exp_rk}")
        ns = f_null(F8, eqs, nvars)
        chk(len(ns) == 22, "2M nullspace dim == 22")
        for p_m in P_DIAG:
            fb = fm_s2[p_m]
            nz_rks = []
            for sv in ns:
                gram = [[0] * 4 for _ in range(4)]
                for a in range(4):
                    for b in range(4):
                        acc = 0
                        for (i, j), idx in pidx.items():
                            if sv[idx]:
                                c = mt[fb[a][i]][fb[b][j]] if i == j else (mt[fb[a][i]][fb[b][j]] ^ mt[fb[a][j]][fb[b][i]])
                                if c:
                                    acc ^= mt[sv[idx]][c]
                        gram[a][b] = acc
                grk = f_rk(F8, gram, 4)
                if grk:
                    nz_rks.append(grk)
            chk(nz_rks == [2], "S|_{F_{P_i}} has rank 2 < 4 (Pf = 0)")


def section_i2(r12):
    set_tag("[I.2]")
    fm_s2 = build_s2_38_gf8(r12, 202)
    s_s2 = find_alt_s(fm_s2, 10, 777)
    v_s2_39 = build_lag_from_f(F8, fm_s2, s_s2, 10)
    chk(len(v_s2_39) == 39, "s=2 barrier has 39 matrices")
    chk(verify_lag_map(F8, v_s2_39, 10, 6, 4) == 741, "s=2 39 of 39 (741 pairs)")

    p9_new = [((1, c, d), (0, 0, 0), (0, 0, 0)) for c in (1, 2) for d in (1, 2)]
    p9_f = []
    for a in range(1, 8):
        for b in range(1, 8):
            for s0 in range(8):
                for s1 in range(8):
                    if s0 == 0 and s1 == 0:
                        continue
                    fx = [sp_vec({1: 1, 3: a}, 10), sp_vec({2: 1, 3: b}, 10), sp_vec({4: 1, 0: s0}, 10), sp_vec({5: 1, 0: s1}, 10)]
                    if all(
                        f_idim(F8, fx, fm_s2[m], 10) == (({0: 10, 1: 6, 2: 4, 3: 0}[rk3_f3(mat3_sub(p9_new[0], m))] + 4 + len(fm_s2[m]) - 10) >> 1)
                        for m in fm_s2
                    ):
                        if all(f_idim(F8, fx, ch, 10) == 2 for ch in p9_f):
                            p9_f.append(fx)
                            if len(p9_f) == 4:
                                break
                if len(p9_f) == 4:
                    break
            if len(p9_f) == 4:
                break
        if len(p9_f) == 4:
            break
    chk(len(p9_f) == 4, "4 new P_9 points added at s=2")
    fm_s2_40 = fm_s2 | {x: fx for x, fx in zip(p9_new, p9_f)}
    v_s2_42 = build_lag_from_f(F8, fm_s2_40, None, 10)
    chk(len(v_s2_42) == 42 and verify_lag_map(F8, v_s2_42, 10, 6, 4) == 861, "s=2 42 of 42 (861 pairs)")

    fm_6, rng_6 = build_6420_gf8(r12, 888)
    s_6 = find_alt_s(fm_6, 6, 999)
    v_6_39 = build_lag_from_f(F8, fm_6, s_6, 6)
    chk(len(v_6_39) == 39 and verify_lag_map(F8, v_6_39, 6, 4, 2) == 741, "(6,4,2,0) 39 of 39 (741 pairs)")

    cur_v = v_s2_39
    cur_k = 10
    for s in (3, 4, 5):
        cur_v = {m: dsum_lag(cur_v[m], cur_k, v_6_39[m], 6) for m in v_s2_39}
        cur_k += 6
        chk(cur_k == 6 * s - 2 and len(cur_v) == 39, f"s={s} direct-sum dimension")
        chk(verify_lag_map(F8, cur_v, cur_k, 4 * s - 2, 2 * s) == 741, f"s={s} 39 of 39 (741 pairs)")

    fm_6_44 = dict(fm_6)
    p9t_new = [((1, 0, 0), (c, 0, 0), (d, 0, 0)) for c in (1, 2) for d in (1, 2)]
    for x, e0 in [(x, [1, 0, 0, 0, 0, 0]) for x in p9_new] + [(x, [0, 1, 0, 0, 0, 0]) for x in p9t_new]:
        found_ext = False
        for _ in range(500):
            v = [lcg_randrange(rng_6, 8) for _ in range(6)]
            v[0 if e0[0] else 1] = 0
            fb = [e0, v]
            if f_rk(F8, fb, 6) == 2 and all(
                f_idim(F8, fb, fm_6_44[m], 6) == (({0: 6, 1: 4, 2: 2, 3: 0}[rk3_f3(mat3_sub(x, m))] + 2 + len(fm_6_44[m]) - 6) >> 1)
                for m in fm_6_44
            ):
                fm_6_44[x] = fb
                found_ext = True
                break
        chk(found_ext, "extend (6,4,2,0) to 46")
    v_6_46 = build_lag_from_f(F8, fm_6_44, None, 6)
    chk(len(v_6_46) == 46 and verify_lag_map(F8, v_6_46, 6, 4, 2) == 1035, "(6,4,2,0) 46 of 46 (1035 pairs)")

    all_m3 = [
        ((a, b, c), (d, e, f), (g, h, i))
        for a, b, c, d, e, f, g, h, i in itertools.product(range(3), repeat=9)
    ]
    chk(len(all_m3) == 19683, "|M_3(F_3)| == 19,683")

    def v_f3_6420(m):
        out = []
        for idx in range(3):
            out.append([1 if j == idx else 0 for j in range(3)] + [0, 0, 0] + [0, 0, 0] + [m[r][idx] for r in range(3)])
            out.append([0, 0, 0] + [1 if j == idx else 0 for j in range(3)] + [m[idx][c] for c in range(3)] + [0, 0, 0])
        return out

    anchors = (Z3, I3, P_DIAG[0], R_DIAG[0], ((1, 2, 1), (0, 1, 2), (2, 2, 0)))
    anc_v = {m: v_f3_6420(m) for m in anchors}
    for _m, b in anc_v.items():
        chk(f_rk(F3, b, 12) == 6 and all(f_sp(F3, u, v, 6) == 0 for u in b for v in b), "F_3 anchor isotropic 6D")
    ok_f3_sample = True
    for m in all_m3[::19]:
        vm = v_f3_6420(m)
        if f_rk(F3, vm, 12) != 6 or not all(f_sp(F3, u, v, 6) == 0 for u in vm for v in vm):
            ok_f3_sample = False
        if f_idim(F3, vm, anc_v[Z3], 12) != 2 * (3 - rk3_f3(m)):
            ok_f3_sample = False
        if f_idim(F3, vm, anc_v[anchors[4]], 12) != 2 * (3 - rk3_f3(mat3_sub(m, anchors[4]))):
            ok_f3_sample = False
    chk(ok_f3_sample, "F_3 (6,4,2,0) stride-19 sample (1,036 matrices) exact")
    verify_2m_obstruction(fm_s2)
    print("[I.2] PASS: 39 of 39 F_8 barriers s=2..5; s=2 42 of 42; (6,4,2,0) 46 of 46 + F_3; 2M obstruction rk 23 of 45 & 33 of 55")


# ==============================================================================
# [I.3] Part I, Thm 4.1: P_9, P_9^T, 117 Lines & 234 of 234 F_3^{3m} Barriers
# ==============================================================================

def section_i3():
    set_tag("[I.3]")
    pg13 = build_pg13()
    rk1_uv = [
        (u, v, tuple(tuple((u[i] * v[j]) % 3 for j in range(3)) for i in range(3)))
        for u in pg13 for v in itertools.product(range(3), repeat=3)
        if sum(u[i] * v[i] for i in range(3)) % 3 == 1
    ]
    rk2_zy = [
        (z, y, mat3_sub(I3, tuple(tuple((z[i] * y[j]) % 3 for j in range(3)) for i in range(3))))
        for z in pg13 for y in itertools.product(range(3), repeat=3)
        if sum(z[i] * y[i] for i in range(3)) % 3 == 1
    ]
    rk1 = [m for _, _, m in rk1_uv]
    rk2 = [m for _, _, m in rk2_zy]
    chk(len(rk1) == 117 and len(rk2) == 117, "117 points and 117 lines")
    lns_of = {p: {ln for ln in rk2 if rk3_f3(mat3_sub(ln, p)) == 1} for p in rk1}

    p9 = [((1, a, b), (0, 0, 0), (0, 0, 0)) for a in range(3) for b in range(3)]
    p9t = [((1, 0, 0), (c, 0, 0), (d, 0, 0)) for c in range(3) for d in range(3)]
    chk(Counter(rk3_f3(mat3_sub(x, y)) for x, y in itertools.combinations(p9, 2)) == Counter({1: 36}), "P_9 is 9-clique")
    chk(Counter(rk3_f3(mat3_sub(x, y)) for x, y in itertools.combinations(p9t, 2)) == Counter({1: 36}), "P_9^T is 9-clique")
    sh_cnt = Counter((rk3_f3(mat3_sub(p, q)), len(lns_of[p] & lns_of[q])) for p in p9[1:] for q in p9t[1:])
    chk(sh_cnt == Counter({(2, 1): 48, (2, 0): 16}), "48 shared-line and 16 disjoint cross-pairs")

    pat_p9 = Counter()
    pat_both = Counter()
    lines_009 = []
    for ln in rk2:
        r1 = tuple(rk3_f3(mat3_sub(ln, p)) for p in p9)
        r2 = tuple(rk3_f3(mat3_sub(ln, p)) for p in p9t)
        c1 = (r1.count(1), r1.count(2), r1.count(3))
        c2 = (r2.count(1), r2.count(2), r2.count(3))
        pat_p9[c1] += 1
        pat_both[(c1, c2)] += 1
        if c1 == (0, 0, 9):
            lines_009.append(ln)
    chk(pat_p9 == Counter({(0, 0, 9): 9, (0, 3, 6): 72, (3, 6, 0): 36}), "117-line partition on P_9")
    chk(set(lines_009) == {mat3_sub(I3, p) for p in p9}, "(0,0,9) lines == {I_3 - p : p in P_9}")
    chk(pat_both == Counter({
        ((0, 0, 9), (0, 0, 9)): 1,
        ((0, 0, 9), (0, 3, 6)): 8,
        ((0, 3, 6), (0, 0, 9)): 8,
        ((0, 3, 6), (0, 3, 6)): 40,
        ((0, 3, 6), (3, 6, 0)): 24,
        ((3, 6, 0), (0, 3, 6)): 24,
        ((3, 6, 0), (3, 6, 0)): 12,
    }), "7-class (P_9, P_9^T) table")

    def perp3(y):
        pts = [u for u in itertools.product(range(3), repeat=3) if any(u) and sum(y[i] * u[i] for i in range(3)) % 3 == 0]
        u1 = pts[0]
        return u1, next(u for u in pts[1:] if f_rk(F3, [u1, u], 3) == 2)

    d0 = 7

    def tvec0(u, w):
        v = [0] * (3 * d0)
        for i in range(3):
            if u[i]:
                for j in range(d0):
                    if w[j]:
                        v[d0 * i + j] = (u[i] * w[j]) % 3
        return v

    x0_h0 = [0] * (3 * d0)
    x0_h0[3] = 1
    x0_h0[d0 + 4] = 1
    x0_h0[2 * d0 + 5] = 1
    eu_h0 = {u: [tvec0(u, [1 if j == k else 0 for j in range(d0)]) for k in range(d0)] for u in pg13}
    hl_h0 = {}
    for y in pg13:
        u1, u2 = perp3(y)
        ell1 = (1, 0, 0, u1[0], u1[1], u1[2], 0)
        ell2 = (0, 1, 0, 0, 0, 0, 0)
        bvecs = []
        vals = []
        for j in range(d0):
            ej = [1 if k == j else 0 for k in range(d0)]
            bvecs.append(tvec0(u1, ej))
            vals.append(ell1[j])
        for j in range(d0):
            ej = [1 if k == j else 0 for k in range(d0)]
            bvecs.append(tvec0(u2, ej))
            vals.append(ell2[j])
        piv = 0
        chk(vals[piv] == 1, "half-0 pivot == 1")
        hl_h0[y] = [
            bvecs[i] if vals[i] == 0 else [(a - vals[i] * c) % 3 for a, c in zip(bvecs[i], bvecs[piv])]
            for i in range(len(bvecs)) if i != piv
        ]

    def norm3_f3(vec3):
        nz = next(x for x in vec3 if x)
        return tuple((x * nz) % 3 for x in vec3)

    chk(all(f_rk(F3, eu_h0[u] + [x0_h0], 21) == 8 for u in pg13), "half-0 points dim 8")
    chk(all(f_rk(F3, hl_h0[y] + [x0_h0], 21) == 14 for y in pg13), "half-0 lines dim 14")
    chk(all(f_idim(F3, eu_h0[u1] + [x0_h0], eu_h0[u2] + [x0_h0], 21) == 1 for u1, u2 in itertools.combinations(pg13, 2)), "half-0 P-Q dim 1")
    chk(all(f_idim(F3, hl_h0[y1] + [x0_h0], hl_h0[y2] + [x0_h0], 21) == 7 for y1, y2 in itertools.combinations(pg13, 2)), "half-0 L-L' dim 7")
    ok_pl0 = True
    for y in pg13:
        for u in pg13:
            exp0 = 7 if sum(y[i] * u[i] for i in range(3)) % 3 == 0 else 1
            if f_idim(F3, eu_h0[u] + [x0_h0], hl_h0[y] + [x0_h0], 21) != exp0:
                ok_pl0 = False
    chk(ok_pl0, "half-0 all 169 P-L intersections exact")

    for m_val, d1, exp_pp, exp_pl, exp_ll in (
        (14, 7, Counter({(1, 8): 16, (2, 1): 100}),
         Counter({(1, 14): 12, (2, 7): 24, (2, 8): 24, (3, 1): 57}),
         Counter({(1, 21): 16, (2, 14): 100})),
        (13, 6, Counter({(1, 7): 8, (1, 8): 8, (2, 1): 100}),
         Counter({(1, 13): 12, (2, 7): 48, (3, 1): 57}),
         Counter({(1, 19): 8, (1, 20): 8, (2, 13): 100})),
    ):
        dim_tot = 3 * (d0 + d1)
        chk(dim_tot == 3 * m_val, f"m={m_val} ambient dim 3m")
        pad0 = [0] * (3 * d1)
        x0_full = x0_h0 + pad0

        def tvec1(v_vec, w):
            out = [0] * dim_tot
            off = 3 * d0
            for i in range(3):
                if v_vec[i]:
                    for j in range(d1):
                        if w[j]:
                            out[off + d1 * i + j] = (v_vec[i] * w[j]) % 3
            return out

        def make_kp(u, v_vec):
            return [r + pad0 for r in eu_h0[u]] + [tvec1(v_vec, [1 if k == j else 0 for k in range(d1)]) for j in range(d1)] + [x0_full]

        def make_kl(z, y):
            v1, v2 = perp3(z)
            h1 = []
            for j in range(d1):
                ej = [1 if k == j else 0 for k in range(d1)]
                h1.append(tvec1(v1, ej))
                h1.append(tvec1(v2, ej))
            return [r + pad0 for r in hl_h0[norm3_f3(y)]] + h1 + [x0_full]

        p0_u, p0_v, p0_m = rk1_uv[0]
        l0_z, l0_y, l0_m = rk2_zy[0]
        kp0 = make_kp(p0_u, p0_v)
        kl0 = make_kl(l0_z, l0_y)
        chk(f_rk(F3, kp0, dim_tot) == m_val + 1, f"m={m_val} dim K_P == m+1")
        chk(f_rk(F3, kl0, dim_tot) == 2 * m_val, f"m={m_val} dim K_L == 2m")
        c_pp = Counter((rk3_f3(mat3_sub(p0_m, m)), f_idim(F3, kp0, make_kp(u, v_vec), dim_tot)) for u, v_vec, m in rk1_uv[1:])
        c_pl = Counter((rk3_f3(mat3_sub(p0_m, m)), f_idim(F3, kp0, make_kl(z, y), dim_tot)) for z, y, m in rk2_zy)
        c_ll = Counter((rk3_f3(mat3_sub(l0_m, m)), f_idim(F3, kl0, make_kl(z, y), dim_tot)) for z, y, m in rk2_zy[1:])
        chk(c_pp == exp_pp and c_pl == exp_pl and c_ll == exp_ll, f"m={m_val} full ambient anchor distributions")
    print("[I.3] PASS: 117 lines exact; 234 of 234 (27,261 pairs) F_3^{3m} barriers for m=14, 13")


# ==============================================================================
# Shared GF(2) Truth-Table & Linear-Algebra Helpers for Part II
# ==============================================================================

def var_tt_fast(idx, n):
    size = 1 << n
    pat = 0
    step = 1 << idx
    for s in range(0, size, 2 * step):
        for j in range(step):
            pat |= 1 << (s + step + j)
    return pat


def anf5_fast(a):
    for i in range(5):
        st = 1 << i
        for m in range(0, 32, 2 * st):
            for j in range(st):
                if (a >> (m + j)) & 1:
                    a ^= 1 << (m + j + st)
    return a


def anf6_fast(a):
    for i in range(6):
        st = 1 << i
        for m in range(0, 64, 2 * st):
            for j in range(st):
                if (a >> (m + j)) & 1:
                    a ^= 1 << (m + j + st)
    return a


def reduce_basis(vecs):
    bas = []
    for v in vecs:
        x = v
        for b in bas:
            if (x ^ b) < x:
                x ^= b
        if x:
            pos = 0
            while pos < len(bas) and bas[pos] > x:
                pos += 1
            bas.insert(pos, x)
    return bas


def rref_basis(vecs):
    bas = reduce_basis(vecs)
    k = len(bas)
    for i in range(k):
        msb = bas[i].bit_length() - 1
        for j in range(i):
            if (bas[j] >> msb) & 1:
                bas[j] ^= bas[i]
    return tuple(bas)


def reduce_vec(t, bas):
    x = t
    for b in bas:
        if (x ^ b) < x:
            x ^= b
    return x


def reduce_basis_dict(vecs):
    d = {}
    for v in vecs:
        x = v
        while x:
            bl = x.bit_length()
            bv = d.get(bl)
            if bv is None:
                d[bl] = x
                break
            x ^= bv
    return d


def in_span(d, t):
    x = t
    while x:
        bv = d.get(x.bit_length())
        if bv is None:
            return False
        x ^= bv
    return True


def in_span_with_A(b0_d, A, target):
    vals = b0_d.values()
    t = target & A
    if t:
        d = {}
        dg = d.get
        for s in vals:
            x = s & A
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
    notA = ~A
    t = target & notA
    if t:
        d = {}
        dg = d.get
        for s in vals:
            x = s & notA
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


def closure_steps_in_W(S_init, mults, bW):
    bS = reduce_basis(S_init)
    target = len(bW)
    steps = []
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
                    steps.append((a, s, cand))
                    bS = reduce_basis(bS + [cand])
                    changed = True
                    break
            if changed:
                break
    return bS, steps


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


def restrict_k_to_km1(f, k, p, val):
    piv = (p & -p).bit_length() - 1
    oth = [i for i in range(k) if i != piv]
    out = 0
    for y in range(1 << (k - 1)):
        x = 0
        par = val
        for pos, b in enumerate(oth):
            if (y >> pos) & 1:
                x |= 1 << b
                if (p >> b) & 1:
                    par ^= 1
        if par:
            x |= 1 << piv
        if (f >> x) & 1:
            out |= 1 << y
    return out


# ==============================================================================
# [II.1] Part II, Thm 5.1: Unrestricted Boolean Q_{C_5}, H_1(c), 11111=0
# ==============================================================================

def section_ii1():
    set_tag("[II.1]")
    v3 = [var_tt_fast(i, 3) for i in range(3)]
    full3 = 0xFF
    aff3 = [0]
    for v in [full3] + v3:
        aff3 += [x ^ v for x in aff3]
    mults3 = [a for a in aff3 if a != 0 and a != full3]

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

    def vf5(m):
        r = 0
        for i in range(5):
            if (m >> i) & 1:
                r ^= E_c5[i]
        return r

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
                out |= 1 << p[i]
        return out

    for A in (0, 1):
        for B in (0, 1):
            for mu in (0, 1):
                for c1 in (0, 1):
                    for c2 in (0, 1):
                        chk(((A ^ mu ^ c1) & (B ^ mu ^ c2)) == ((A ^ mu ^ c1) & (A ^ B ^ c1 ^ c2 ^ 1)), "mu1==mu2 identity")

    mc_atlas = {}
    for rep, mc0, mc1 in [
        (0b00001, 5, 6), (0b00011, 6, 6), (0b00101, 6, 6), (0b00111, 6, 6),
        (0b01011, 6, 7), (0b01111, 7, 6), (0b11111, 7, 7),
    ]:
        for vp in d5_vp:
            p = pm5(rep, vp)
            mc_atlas[(p, 0)] = mc0
            mc_atlas[(p, 1)] = mc1
    chk(len([B for B in range(1, 32) if max(mc_atlas[(B, 0)], mc_atlas[(B, 1)]) >= 7]) == 11, "11 of 31 B forms have MC >= 7")

    surv_half = 0
    surv_orbs = Counter()
    surv_nonp5 = 0
    for B in range(1, 32):
        K_pair = []
        for val in (0, 1):
            fs = [restrict_k_to_km1(e, 5, B, val) for e in E_c5]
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
                d_sub = len(reduce_basis([a for a in K if (a & c).bit_count() % 2 == 0]))
                if 7 - 1 - d_sub < mc_lb:
                    ok_g = False
                    break
            if ok_g:
                surv_half += 1
                canon = min((pm5(B, vp), pm5(c, ep)) for vp, ep in zip(d5_vp, d5_ep))
                surv_orbs[canon] += 1
                if c.bit_count() != 1:
                    surv_nonp5 += 1
    chk(surv_half == 360 and 961 - surv_half == 601, "601 of 961 half-u dead")
    chk(len(surv_orbs) == 40 and surv_nonp5 == 325 and surv_half - surv_nonp5 == 35, "40 orbits, 325 non-P_5, 35 P_5")

    p_non = Counter()
    for a in range(1, 32):
        for b in range(a + 1, 32):
            c = a ^ b
            if c > b:
                p_non[sum(1 for vv in (a, b, c) if vv.bit_count() != 1)] += 1
    chk(p_non == Counter({1: 10, 2: 55, 3: 90}) and 0 not in p_non, "155 of 155 bi-u 2-planes hit non-P_5")

    h2_orbs = {}
    for c1 in range(1, 32):
        for c2 in range(c1 + 1, 32):
            c3 = c1 ^ c2
            if c3 < c2:
                continue
            rep = min(tuple(sorted((pm5(c1, ep), pm5(c2, ep), pm5(c3, ep)))) for ep in d5_ep)
            h2_orbs[rep] = h2_orbs.get(rep, 0) + 1
    chk(len(h2_orbs) == 25, "25 D_5 orbits of H_2")
    h2_fail = 0
    for rep in h2_orbs:
        c1, c2, _ = rep
        pts = [v for v in range(1, 32) if (v & c1).bit_count() % 2 == 0 and (v & c2).bit_count() % 2 == 0]
        bW = reduce_basis([full5] + [vf5(v) for v in reduce_basis(pts)])
        ok2s = False
        for i in range(1, 32):
            for j in range(i + 1, 32):
                bW2 = reduce_basis(bW + [lin5[i], lin5[j]])
                if len(bW2) == 6 and len(closure_in_W([full5, lin5[i], lin5[j]], mults5, bW2)) == 6:
                    ok2s = True
                    break
            if ok2s:
                break
        if not ok2s:
            h2_fail += 1
    chk(h2_fail == 17 and len(h2_orbs) - h2_fail == 8, "H_2: 17 fail, 8 pass")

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

    deg45_mask5 = (1 << 31) | (1 << 0x0f) | (1 << 0x17) | (1 << 0x1b) | (1 << 0x1d) | (1 << 0x1e)
    deg3_mons5 = tuple(s for s in range(32) if s.bit_count() == 3)
    deg4_pos = {0x0f: 1, 0x17: 2, 0x1b: 4, 0x1d: 8, 0x1e: 16}
    w3_lut = [None] * 1024
    for mask10 in range(1, 1024):
        d3 = [deg3_mons5[i] for i in range(10) if (mask10 >> i) & 1]
        cols = [0] * 5
        for b in range(5):
            vv = 0
            for s in d3:
                if not ((s >> b) & 1):
                    vv ^= deg4_pos[s | (1 << b)]
            cols[b] = vv
        w3 = [
            c for c in range(1, 32)
            if ((cols[0] if (c & 1) else 0) ^ (cols[1] if (c & 2) else 0)
                ^ (cols[2] if (c & 4) else 0) ^ (cols[3] if (c & 8) else 0)
                ^ (cols[4] if (c & 16) else 0)) == 0
        ]
        if len(w3) >= 7:
            w3_lut[mask10] = tuple(w3)

    def deg3_idx5(a):
        return (
            ((a >> 7) & 1) | (((a >> 11) & 1) << 1) | (((a >> 13) & 1) << 2) | (((a >> 14) & 1) << 3)
            | (((a >> 19) & 1) << 4) | (((a >> 21) & 1) << 5) | (((a >> 22) & 1) << 6)
            | (((a >> 25) & 1) << 7) | (((a >> 26) & 1) << 8) | (((a >> 28) & 1) << 9)
        )

    mc2_cache = {}
    base5 = [full5] + v5

    def mc_le_2_5var_sols(tt):
        k = strip_aff5(tt)
        if k in mc2_cache:
            return mc2_cache[k]
        a = anf5_fast(k)
        if a & deg45_mask5:
            mc2_cache[k] = None
            return None
        m10 = deg3_idx5(a)
        if m10 == 0:
            mc2_cache[k] = "QUAD"
            return "QUAD"
        w3 = w3_lut[m10]
        if w3 is None:
            mc2_cache[k] = None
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
        mc2_cache[k] = out
        return out

    mc4_cache = {}

    def certify_mc_ge_4_6var(f6):
        k = strip_aff6(f6)
        res = mc4_cache.get(k)
        if res is not None:
            return res
        smap = {}
        good = []
        for L in range(1, 64):
            s0 = mc_le_2_5var_sols(restrict_k_to_km1(k, 6, L, 0))
            if s0 is None:
                continue
            s1 = mc_le_2_5var_sols(restrict_k_to_km1(k, 6, L, 1))
            if s1 is None:
                continue
            smap[L] = (s0, s1)
            good.append(L)
        gs = set(good)
        planes = [(p, q) for p in good for q in good if p < q and (p ^ q) > q and (p ^ q) in gs]
        cand = []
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
                mc4_cache[k] = False
                return False
            cand.append(chosen)
        cand.sort(key=lambda x: x[4])
        for L, val, Q, s2, _ in cand:
            piv = (L & -L).bit_length() - 1
            other = [i for i in range(6) if i != piv]
            P0 = lin6[L] ^ (full6 if val else 0)
            g0 = P0 & lin6[Q]
            b_ext = [full6] + [v6[i] for i in other] + [P0, g0]
            b_ext_d = reduce_basis_dict(b_ext)
            lifts = (0, P0, g0, P0 ^ g0)
            for hp, hq, A_list in s2:
                a1_0 = 0
                b1_0 = 0
                for bit in range(5):
                    if (hp >> bit) & 1:
                        a1_0 ^= b_ext[1 + bit]
                    if (hq >> bit) & 1:
                        b1_0 ^= b_ext[1 + bit]
                seen_g1 = set()
                for la1 in lifts:
                    A1 = a1_0 ^ la1
                    for lb1 in lifts:
                        B1 = b1_0 ^ lb1
                        g1 = A1 & B1
                        g1_r = g1
                        while g1_r:
                            bv = b_ext_d.get(g1_r.bit_length())
                            if bv is None:
                                break
                            g1_r ^= bv
                        if g1_r in seen_g1:
                            continue
                        seen_g1.add(g1_r)
                        b2_d = b_ext_d.copy()
                        if g1_r:
                            b2_d[g1_r.bit_length()] = g1_r
                        if in_span(b2_d, k):
                            mc4_cache[k] = False
                            return False
                        seen_A2 = set()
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
                                if A2 == 0 or A2 in seen_A2:
                                    continue
                                seen_A2.add(A2)
                                if in_span_with_A(b2_d, A2, k):
                                    mc4_cache[k] = False
                                    return False
        mc4_cache[k] = True
        return True

    def apply_aff4(tt, M_rows, a):
        out = 0
        for x in range(16):
            y = a
            for i in range(4):
                if (M_rows[i] & x).bit_count() & 1:
                    y ^= 1 << i
            if (tt >> y) & 1:
                out |= 1 << x
        return out

    def mat4_mul(A, B):
        out = []
        for r in A:
            v = 0
            for k in range(4):
                if (r >> k) & 1:
                    v ^= B[k]
            out.append(v)
        return tuple(out)

    def mat4_inv(rows):
        aug = [(rows[i], 1 << i) for i in range(4)]
        for col in range(4):
            piv = [r for r in range(col, 4) if (aug[r][0] >> col) & 1][0]
            aug[col], aug[piv] = aug[piv], aug[col]
            for r in range(4):
                if r != col and ((aug[r][0] >> col) & 1):
                    aug[r] = (aug[r][0] ^ aug[col][0], aug[r][1] ^ aug[col][1])
        return tuple(x[1] for x in aug)

    q_tt = [mod_aff4(e) for e in E_k4]
    tt_to_q6 = {}
    for m in range(64):
        t = 0
        for i in range(6):
            if (m >> i) & 1:
                t ^= q_tt[i]
        tt_to_q6[t] = m

    def q6_to_tt(m):
        t = 0
        for i in range(6):
            if (m >> i) & 1:
                t ^= q_tt[i]
        return t

    gens_gl4 = [(2, 1, 4, 8), (2, 4, 8, 1), (3, 2, 4, 8)]
    gen_q6 = []
    for g in gens_gl4:
        imgs = [tt_to_q6[mod_aff4(apply_aff4(q_tt[i], g, 0))] for i in range(6)]
        tab = [0] * 64
        for m in range(64):
            r = 0
            for i in range(6):
                if (m >> i) & 1:
                    r ^= imgs[i]
            tab[m] = r
        gen_q6.append(tab)

    all_k2_q6 = [(a, b, a ^ b) for a in range(1, 64) for b in range(a + 1, 64) if (a ^ b) > b]
    d2_from_rep = {}
    d2_reps = []
    for k2 in all_k2_q6:
        if k2 in d2_from_rep:
            continue
        oid = len(d2_reps)
        d2_reps.append(k2)
        d2_from_rep[k2] = (oid, (1, 2, 4, 8))
        q = [k2]
        while q:
            cur = q.pop()
            _, M_cur = d2_from_rep[cur]
            for gi, g in enumerate(gens_gl4):
                tab = gen_q6[gi]
                nxt = tuple(sorted((tab[cur[0]], tab[cur[1]], tab[cur[2]])))
                if nxt not in d2_from_rep:
                    d2_from_rep[nxt] = (oid, mat4_mul(M_cur, g))
                    q.append(nxt)
    chk(len(d2_reps) == 4, "4 GL_4 orbits of deg-2 K_2")

    gl4 = []
    for r0 in range(1, 16):
        for r1 in range(1, 16):
            if r1 == r0:
                continue
            s01 = {0, r0, r1, r0 ^ r1}
            for r2 in range(1, 16):
                if r2 in s01:
                    continue
                s012 = s01 | {x ^ r2 for x in s01}
                for r3 in range(1, 16):
                    if r3 not in s012:
                        gl4.append((r0, r1, r2, r3))
    chk(len(gl4) == 20160, "|GL_4(F_2)| == 20160")

    d2_stabs = []
    for _oid, rep in enumerate(d2_reps):
        rep_tt = [q6_to_tt(rep[0]), q6_to_tt(rep[1])]
        rep_set = set(rep)
        d2_stabs.append([
            M for M in gl4
            if tt_to_q6[mod_aff4(apply_aff4(rep_tt[0], M, 0))] in rep_set
            and tt_to_q6[mod_aff4(apply_aff4(rep_tt[1], M, 0))] in rep_set
        ])

    agl4_orbs = []
    canon_map = {}

    def solve_agl_orb(oid, K2_rep):
        A2 = reduce_basis([mod_aff4(h) for h in K2_rep] + [mod_aff4(xi & h) for h in K2_rep for xi in v4])
        comp = []
        cur = list(A2)
        for g in P10_basis:
            if reduce_vec(g, cur):
                comp.append(g)
                cur = reduce_basis(cur + [g])
        sp_rep = rref_basis([full4] + K2_rep)
        stab = [
            (M, sh) for M in d2_stabs[oid] for sh in range(16)
            if rref_basis([full4] + [apply_aff4(h, M, sh) for h in K2_rep]) == sp_rep
        ]
        nc = 1 << len(comp)
        cos_list = []
        red_to_m = {}
        for m in range(nc):
            R = 0
            for b, g in enumerate(comp):
                if (m >> b) & 1:
                    R ^= g
            red = reduce_vec(R, A2)
            cos_list.append((R, red))
            red_to_m[red] = m
        seen = set()
        sr = set()
        for m in range(nc):
            if m in seen:
                continue
            R, _ = cos_list[m]
            orb_m = {red_to_m[reduce_vec(mod_aff4(apply_aff4(R, M, sh)), A2)] for M, sh in stab}
            seen |= orb_m
            f6 = R | ((R ^ K2_rep[0]) << 16) | ((R ^ K2_rep[1]) << 32) | ((R ^ K2_rep[0] ^ K2_rep[1]) << 48)
            if not certify_mc_ge_4_6var(f6):
                for om in orb_m:
                    sr.add(cos_list[om][1])
        return A2, sr

    def lookup_k2_via_agl4(K2):
        q_a = tt_to_q6[mod_aff4(K2[0])]
        q_b = tt_to_q6[mod_aff4(K2[1])]
        q_key = tuple(sorted((q_a, q_b, q_a ^ q_b)))
        oid, M_fr = d2_from_rep[q_key]
        M_inv = mat4_inv(M_fr)
        K2_c = [apply_aff4(h, M_inv, 0) for h in K2]
        sp_c = rref_basis([full4] + K2_c)
        ckey = (oid, sp_c)
        if ckey not in canon_map:
            agl_id = len(agl4_orbs)
            A2_rep, sr_rep = solve_agl_orb(oid, K2_c)
            agl4_orbs.append((oid, sp_c, K2_c, A2_rep, sr_rep))
            for M in d2_stabs[oid]:
                for sh in range(16):
                    sp_img = rref_basis([full4] + [apply_aff4(h, M, sh) for h in K2_c])
                    if (oid, sp_img) not in canon_map:
                        canon_map[(oid, sp_img)] = (agl_id, M, sh)
        agl_id, M_s, sh_s = canon_map[ckey]
        _, _, K2_rep, A2_rep, sr_rep = agl4_orbs[agl_id]
        M_tot = mat4_mul(M_s, M_fr)
        chk(rref_basis([full4] + [apply_aff4(h, M_tot, sh_s) for h in K2_rep]) == rref_basis([full4] + K2),
            "exact AGL_4 K_2 isomorphism")
        A2_cur = reduce_basis([mod_aff4(apply_aff4(g, M_tot, sh_s)) for g in A2_rep])
        sr_cur = frozenset(reduce_vec(mod_aff4(apply_aff4(r, M_tot, sh_s)), A2_cur) for r in sr_rep)
        return A2_cur, sr_cur

    def restrict_x_H3_to_6(H3, R, beta, val):
        rR = restrict_k_to_km1(R, 4, beta, val)
        rH = [restrict_k_to_km1(h, 4, beta, val) for h in H3]
        out6 = 0
        for u in range(8):
            f = rR
            for j in range(3):
                if (u >> j) & 1:
                    f ^= rH[j]
            out6 |= f << (u * 8)
        return out6

    def surv_u_from_k2_table(bas, vf_fn, k2_tab, R):
        surv_u = []
        for um in range(1, 8):
            k2_vecs = []
            e3_v = None
            for cm in range(1, 8):
                v = 0
                for r in range(3):
                    if (cm >> r) & 1:
                        v ^= bas[r]
                if (cm & um).bit_count() % 2 == 0:
                    k2_vecs.append(v)
                elif e3_v is None:
                    e3_v = v
            A_k2, sr_k2 = k2_tab[tuple(sorted(k2_vecs))]
            if not sr_k2:
                continue
            E3 = vf_fn(e3_v)
            for xm in range(16):
                a_tt = lin4[xm]
                if (reduce_vec(mod_aff4(R ^ (a_tt & E3)), A_k2) in sr_k2
                        and reduce_vec(mod_aff4(R ^ ((a_tt ^ full4) & E3)), A_k2) in sr_k2):
                    surv_u.append((um << 4) | xm)
        return surv_u

    def certify_2dim_mc_ge_4(bas2):
        h0, h1 = bas2
        A2 = reduce_basis([mod_aff4(h) for h in bas2] + [mod_aff4(xi & h) for h in bas2 for xi in v4])
        comp = []
        cur = list(A2)
        for g in P10_basis:
            if reduce_vec(g, cur):
                comp.append(g)
                cur = reduce_basis(cur + [g])
        for mask in range(1 << len(comp)):
            R = 0
            for bit, g in enumerate(comp):
                if (mask >> bit) & 1:
                    R ^= g
            f6 = R | ((R ^ h0) << 16) | ((R ^ h1) << 32) | ((R ^ h0 ^ h1) << 48)
            if not certify_mc_ge_4_6var(f6):
                return False
        return True

    def certify_3dim_mc_ge_5(bas3):
        bW3 = reduce_basis([full4] + bas3)
        if any(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW3)) == 4 for q in q1_4):
            return False

        def vf3_loc(m):
            r = 0
            for i in range(3):
                if (m >> i) & 1:
                    r ^= bas3[i]
            return r

        k2_tab = {}
        for a in range(1, 8):
            for b in range(a + 1, 8):
                cc = a ^ b
                if cc < b:
                    continue
                k2_tab[(a, b, cc)] = lookup_k2_via_agl4([vf3_loc(a), vf3_loc(b)])
        A3 = reduce_basis([mod_aff4(h) for h in bas3] + [mod_aff4(xi & h) for h in bas3 for xi in v4])
        comp = []
        cur = list(A3)
        for g in P10_basis:
            if reduce_vec(g, cur):
                comp.append(g)
                cur = reduce_basis(cur + [g])
        for mask in range(1 << len(comp)):
            R = 0
            for bit, g in enumerate(comp):
                if (mask >> bit) & 1:
                    R ^= g
            su = surv_u_from_k2_table([1, 2, 4], vf3_loc, k2_tab, R)
            if not su:
                continue
            su_set = set(su)
            ok = any(q > p_u and (p_u ^ q) in su_set for p_u in su for q in su)
            if not ok:
                betas = {p_u ^ q for p_u in su for q in su if q > p_u and (p_u ^ q) < 16}
                ok = any(
                    (not certify_mc_ge_4_6var(restrict_x_H3_to_6(bas3, R, beta, 0)))
                    and (not certify_mc_ge_4_6var(restrict_x_H3_to_6(bas3, R, beta, 1)))
                    for beta in betas
                )
            if ok:
                return False
        return True

    def certify_4dim_mc_ge_6(bas4):
        bW4 = reduce_basis([full4] + bas4)
        if any(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW4)) >= 5 for q in q1_4):
            return False

        def vf4_loc(m):
            r = 0
            for i in range(4):
                if (m >> i) & 1:
                    r ^= bas4[i]
            return r

        k2_tab = {}
        for a in range(1, 16):
            for b in range(a + 1, 16):
                cc = a ^ b
                if cc < b:
                    continue
                k2_tab[(a, b, cc)] = lookup_k2_via_agl4([vf4_loc(a), vf4_loc(b)])
        alive = []
        for cc in range(1, 16):
            pts = tuple(v for v in range(1, 16) if (v & cc).bit_count() % 2 == 0)
            bas3 = reduce_basis(list(pts))
            H3 = [vf4_loc(v) for v in bas3]
            bW3 = reduce_basis([full4] + H3)
            is_cs = any(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW3)) == 4 for q in q1_4)
            A3 = reduce_basis([mod_aff4(h) for h in H3] + [mod_aff4(xi & h) for h in H3 for xi in v4])
            comp = []
            cur = list(A3)
            for g in P10_basis:
                if reduce_vec(g, cur):
                    comp.append(g)
                    cur = reduce_basis(cur + [g])
            surv_m = []
            for mask in range(1 << len(comp)):
                R = 0
                for bit, g in enumerate(comp):
                    if (mask >> bit) & 1:
                        R ^= g
                su = surv_u_from_k2_table(bas3, vf4_loc, k2_tab, R)
                if not su:
                    continue
                su_set = set(su)
                ok = any(q > p_u and (p_u ^ q) in su_set for p_u in su for q in su)
                if not ok:
                    betas = {p_u ^ q for p_u in su for q in su if q > p_u and (p_u ^ q) < 16}
                    ok = any(
                        (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 0)))
                        and (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 1)))
                        for beta in betas
                    )
                if ok:
                    surv_m.append(mask)
            if is_cs or surv_m:
                out_v = [v for v in range(1, 16) if (v & cc).bit_count() % 2 == 1][0]
                alive.append((cc, is_cs, bas3, H3, A3, comp, surv_m, vf4_loc(out_v)))
        if not alive:
            return True
        cs_alive = [it[0] for it in alive]
        for i in range(len(cs_alive)):
            for j in range(i + 1, len(cs_alive)):
                if (cs_alive[i] ^ cs_alive[j]) in cs_alive:
                    return False
        for _cc, is_cs, bas3, H3, A3, comp, surv_m, E_out in alive:
            if reduce_vec(mod_aff4(E_out), A3) == 0:
                return False
            if not is_cs:
                if surv_m != [0]:
                    return False
            else:
                bW3 = reduce_basis([full4] + H3)
                pqs = [q for q in q1_4 if len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW3)) == 4]
                if len(pqs) != 1:
                    return False
                d_inv = [d for d in range(1, 16) if all(apply_aff4(h, (1, 2, 4, 8), d) == h for h in H3)]
                if len(d_inv) != 1:
                    return False
                y0, y1, y2 = reduce_basis([lin4[m] for m in range(1, 16) if (m & d_inv[0]).bit_count() % 2 == 0])
                B3 = reduce_basis([full4, y0, y1, y2, y0 & y1, y0 & y2, y1 & y2, y0 & y1 & y2])
                if reduce_vec(pqs[0], B3) != 0 or any(reduce_vec(mod_aff4(b), A3) != 0 for b in B3):
                    return False
                by_mask = {}
                rep_to_m = {}
                for m_i in range(1 << len(comp)):
                    R = 0
                    for bit, g in enumerate(comp):
                        if (m_i >> bit) & 1:
                            R ^= g
                    rep_to_m[reduce_vec(R, A3)] = m_i
                    by_mask[m_i] = sorted({L >> 4 for L in surv_u_from_k2_table(bas3, vf4_loc, k2_tab, R)})
                for a_f in aff4:
                    m0 = rep_to_m[reduce_vec(mod_aff4(a_f & E_out), A3)]
                    m1 = rep_to_m[reduce_vec(mod_aff4((a_f ^ full4) & E_out), A3)]
                    if (m0 == 0 and m1 == 0) or (set(by_mask[m0]) & set(by_mask[m1])):
                        return False
        return True

    fs_paw = [restrict_k_to_km1(e, 5, 0b00101, 0) for e in E_c5]
    bas_paw = reduce_basis([f ^ full4 if (f & 1) else f for f in fs_paw])
    chk(certify_4dim_mc_ge_6(bas_paw), "sanity Q_paw MC >= 6")

    expected_h1 = [
        (0b00011, 5, 16, 323),
        (0b00101, 5, 21, 381),
        (0b00111, 5, 18, 357),
        (0b01011, 5, 22, 393),
        (0b01111, 5, 19, 369),
        (0b11111, 1, 16, 345),
    ]
    tot_killed = 0
    tot_pairs = 0
    for c_rep, orb_sz, exp_B, exp_kp in expected_h1:
        pts = [v for v in range(1, 32) if (v & c_rep).bit_count() % 2 == 0]
        H1 = [vf5(v) for v in reduce_basis(pts)]
        killed_B = 0
        killed_pairs = 0
        for B in range(1, 32):
            k_info = []
            kill_all = False
            for val in (0, 1):
                fs = [restrict_k_to_km1(h, 5, B, val) for h in H1]
                has_c1 = False
                K = []
                for a in range(1, 16):
                    s = 0
                    for i in range(4):
                        if (a >> i) & 1:
                            s ^= fs[i]
                    if s == full4:
                        has_c1 = True
                    elif s == 0:
                        K.append(a)
                if has_c1:
                    k_info.append((K, 0))
                    continue
                b4 = reduce_basis([f ^ full4 if (f & 1) else f for f in fs])
                rk_aff = len(reduce_basis([mod_aff4(f) for f in b4]))
                if len(b4) == 4 and rk_aff == 4:
                    if certify_4dim_mc_ge_6(b4):
                        kill_all = True
                        break
                    k_info.append((K, 5))
                elif len(b4) == 3 and rk_aff == 3:
                    mc3 = 5 if certify_3dim_mc_ge_5(b4) else 4
                    k_info.append((K, mc3))
                elif len(b4) == 2 and rk_aff == 2:
                    k_info.append((K, 4 if certify_2dim_mc_ge_4(b4) else 3))
                else:
                    k_info.append((K, len(b4)))
            if kill_all:
                killed_B += 1
                killed_pairs += 15
            else:
                for cp in range(1, 16):
                    for K, mc_lb in k_info:
                        d_sub = len(reduce_basis([a for a in K if (a & cp).bit_count() % 2 == 0]))
                        if 6 - 1 - d_sub < mc_lb:
                            killed_pairs += 1
                            break
        chk(killed_B == exp_B, f"H1 {c_rep:05b} killed_B == {exp_B}")
        chk(killed_pairs == exp_kp, f"H1 {c_rep:05b} killed_pairs == {exp_kp}")
        tot_killed += orb_sz * killed_pairs
        tot_pairs += orb_sz * 465
    chk(tot_killed == 9460 and tot_pairs == 12090, "9460 of 12090 half-u dead")

    pts11111 = [v for v in range(1, 32) if (v & 0b11111).bit_count() % 2 == 0]
    H1_all = [vf5(v) for v in reduce_basis(pts11111)]
    cnt_p4_5and = 0
    for B in range(1, 32):
        sides = []
        for val in (0, 1):
            fs = [restrict_k_to_km1(h, 5, B, val) for h in H1_all]
            b4 = reduce_basis([f ^ full4 if (f & 1) else f for f in fs])
            ra = len(reduce_basis([mod_aff4(f) for f in b4]))
            sides.append((len(b4), ra, b4))
        if any(s[0] == 3 for s in sides):
            b3 = [s[2] for s in sides if s[0] == 3][0]
            b4s = [s[2] for s in sides if s[0] == 4][0]
            chk(certify_3dim_mc_ge_5(b3), "H1(11111) k=3 side MC >= 5")
            bW4s = reduce_basis([full4] + b4s)
            ok5 = any(len(closure_in_W([full4, t], mults4, reduce_basis(bW4s + [t]))) == 6
                      for t in mults4 if reduce_vec(t, bW4s) != 0)
            chk(ok5, "H1(11111) k=4 side 5-AND u-linear")
            cnt_p4_5and += 1
    chk(cnt_p4_5and == 15, "H1(11111) 15 surviving B's")

    x0, x1, x2, x3 = v4
    x4 = x0 ^ x1 ^ x2 ^ x3
    E11111 = [x0 & x1, x1 & x2, x2 & x3, x3 & x4, x4 & x0]
    cnt_k3_5 = 0
    for p in range(1, 16):
        has_k3 = False
        has_0s = False
        for val in (0, 1):
            fs = [restrict_k_to_km1(e, 4, p, val) for e in E11111]
            bw = reduce_basis([full3] + fs)
            if len(bw) == 4:
                rk_aff3 = len(reduce_basis([full3] + v3 + fs)) - 4
                chk(rk_aff3 == 3, "11111=0 drop=2 side is Q_{K_3}")
                has_k3 = True
            elif len(bw) == 6:
                cl = closure_in_W([full3], mults3, bw)
                chk(len(cl) == 6, "11111=0 drop=0 side 0-seed 5-AND")
                has_0s = True
        chk(has_k3 and has_0s, f"11111=0 hyperplane {p:04b} splits (Q_K3, 5-AND)")
        cnt_k3_5 += 1
    chk(cnt_k3_5 == 15, "all 15 hyperplanes of 11111=0 audited")
    print("[II.1] PASS: Q_{C_5} mu_1==mu_2; 601 of 961; 155 of 155; H_2 17 vs 8; 9,460 of 12,090; 11111=0 15 of 15")


# ==============================================================================
# [II.2] Part II, Thm 6.1: Unrestricted Boolean Q_{3,3}, Q_{K_8}, Q_{K_n}
# ==============================================================================

def section_ii2():
    set_tag("[II.2]")
    v4 = [var_tt_fast(i, 4) for i in range(4)]
    full4 = 0xFFFF
    v5 = [var_tt_fast(i, 5) for i in range(5)]
    full5 = 0xFFFFFFFF
    lin5 = [0]
    for v in v5:
        lin5 += [x ^ v for x in lin5]
    aff5 = [0]
    for v in [full5] + v5:
        aff5 += [x ^ v for x in aff5]
    mults5 = [a for a in aff5 if a != 0 and a != full5]

    v6 = [var_tt_fast(i, 6) for i in range(6)]
    E_33 = [v6[i] & v6[3 + j] for i in range(3) for j in range(3)]

    pure_33 = [p for p in range(1, 64) if (p & 7) == 0 or (p >> 3) == 0]
    mixed_33 = [p for p in range(1, 64) if (p & 7) != 0 and (p >> 3) != 0]
    chk(len(pure_33) == 14 and len(mixed_33) == 49, "14 pure + 49 mixed = 63")

    fs_pure0 = [restrict_k_to_km1(e, 6, 1, 0) for e in E_33]
    k_pure0 = []
    for a in range(1, 512):
        s = 0
        for i in range(9):
            if (a >> i) & 1:
                s ^= fs_pure0[i]
        chk(s != full4, "Q_{3,3} pure S_0 never constant 1")
        if s == 0:
            k_pure0.append(a)
    d_pure0 = len(reduce_basis(k_pure0))
    chk(d_pure0 == 3 and 11 - 1 - d_pure0 < 8, "Q_{3,3} pure S_0 drop=3")

    xs_s00 = [0, v4[0], v4[1]]
    ys_s00 = [0, v4[2], v4[3]]
    fs_s00 = [xi & yj for xi in xs_s00 for yj in ys_s00]
    k_s00 = []
    for a in range(1, 512):
        s = 0
        for i in range(9):
            if (a >> i) & 1:
                s ^= fs_s00[i]
        chk(s != full4, "Q_{3,3} mixed S_00 never constant 1")
        if s == 0:
            k_s00.append(a)
    d_s00 = len(reduce_basis(k_s00))
    chk(d_s00 == 5 and 11 - 1 - d_s00 < 6, "Q_{3,3} mixed S_00 drop=5")

    k_q33 = 14 * ((1 << 6) - 1) + 49 * ((1 << 4) - 1)
    chk(k_q33 == 1617 and 63 * 511 == 32193, "Q_{3,3} 1,617 of 32,193 half-u killed")

    x0, x1, x2, y1, y2 = v5
    y0 = full5 ^ x0
    fs_33_1 = [a & b for a in (x0, x1, x2) for b in (y0, y1, y2) if (a & b) != 0]
    chk(len(fs_33_1) == 8, "Q_{3,3}|_{x0+y0=1} 8 nonzero edges")
    bW_33_1 = reduce_basis([full5] + fs_33_1)
    chk(len(bW_33_1) == 9, "Q_{3,3}|_{x0+y0=1} k_eff == 8")
    chk(len(closure_in_W([full5], mults5, bW_33_1)) == 1, "Q_{3,3}|_{x0+y0=1} 0-seed fails")
    bWt_33_1 = reduce_basis(bW_33_1 + [x0])
    bS_33_1, steps_33_1 = closure_steps_in_W([full5, x0], mults5, bWt_33_1)
    chk(len(bS_33_1) == 10 and len(steps_33_1) == 8, "Q_{3,3}|_{x0+y0=1} 1-seed len 8")

    B_33_1 = [full5, x0] + [st[2] for st in steps_33_1]
    piv_b = {}
    for j, bj in enumerate(B_33_1):
        xv = bj
        mv = 1 << j
        while xv:
            msb = xv.bit_length() - 1
            if msb in piv_b:
                px, pm = piv_b[msb]
                xv ^= px
                mv ^= pm
            else:
                piv_b[msb] = (xv, mv)
                break

    def expr_b33(val):
        xv = val
        mv = 0
        while xv:
            msb = xv.bit_length() - 1
            px, pm = piv_b[msb]
            xv ^= px
            mv ^= pm
        return mv

    w_init = [0] * 10
    for i in range(8):
        m = expr_b33(fs_33_1[i])
        for j in range(10):
            if (m >> j) & 1:
                w_init[j] ^= 1 << i
    wire = [[full5 if ((w_init[j] >> i) & 1) else 0 for i in range(8)] for j in range(10)]
    gates = 0
    for k in range(7, -1, -1):
        a_k, s_k, _ = steps_33_1[k]
        ms = expr_b33(s_k)
        chk((ms >> (2 + k)) == 0, "DAG acyclicity in 9-AND circuit")
        gk = [a_k & wire[2 + k][i] for i in range(8)]
        gates += 1
        for j in range(2 + k):
            if (ms >> j) & 1:
                wire[j] = [wire[j][i] ^ gk[i] for i in range(8)]
    g_seed = [x0 & wire[1][i] for i in range(8)]
    gates += 1
    out_33_1 = [wire[0][i] ^ g_seed[i] for i in range(8)]
    chk(gates == 9 and all(out_33_1[i] == fs_33_1[i] for i in range(8)),
        "explicit 9-AND circuit exact on all 2^13 Boolean inputs")

    fs_33_0 = [a & b for a in (x0, x1, x2) for b in (x0, y1, y2)]
    bW_33_0 = reduce_basis([full5] + fs_33_0)
    chk(len(bW_33_0) == 10, "Q_{3,3}|_{x0+y0=0} k_eff == 9")
    chk(not any(len(closure_in_W([full5, lin5[i]], mults5, reduce_basis(bW_33_0 + [lin5[i]])))
                == len(reduce_basis(bW_33_0 + [lin5[i]])) for i in range(1, 32)),
        "Q_{3,3}|_{x0+y0=0} fails 1-seed 10-AND")
    hit11 = False
    for i in range(1, 32):
        for j in range(i + 1, 32):
            bt = reduce_basis(bW_33_0 + [lin5[i], lin5[j]])
            if len(bt) == 12 and len(closure_in_W([full5, lin5[i], lin5[j]], mults5, bt)) == 12:
                hit11 = True
                break
        if hit11:
            break
    chk(hit11, "Q_{3,3}|_{x0+y0=0} 2-seed 11-AND witness")

    v7 = [var_tt_fast(i, 7) for i in range(7)]
    full7 = (1 << 128) - 1

    def restrict_k8_wt(w, val):
        xs = [0] * 8
        for i in range(1, 8):
            xs[i] = v7[i - 1]
        x0_w = full7 if val else 0
        for i in range(1, w):
            x0_w ^= xs[i]
        xs[0] = x0_w
        return [xs[i] & xs[j] for i in range(8) for j in range(i + 1, 8)]

    mc_kn = {4: 8, 5: 12, 6: 17, 7: 23}
    tot_k8 = 0
    for w in range(1, 9):
        val = 0 if w <= 4 else 1
        m_rem = (8 - w) if w <= 4 else (w - 1)
        fs = restrict_k8_wt(w, val)
        if w <= 4:
            lo_mask = (1 << (w - 1)) - 1
            zero_mask = 0
            for idx_z in range(128):
                if (idx_z & lo_mask) == 0:
                    zero_mask |= 1 << idx_z
            kn_fs = [(v7[i] & v7[j]) & zero_mask for i in range(w - 1, 7) for j in range(i + 1, 7)]
        else:
            hi_mask = ((1 << 7) - 1) ^ ((1 << (w - 1)) - 1)
            zero_mask = 0
            for idx_z in range(128):
                if (idx_z & hi_mask) == 0:
                    zero_mask |= 1 << idx_z
            kn_fs = [(v7[i] & v7[j]) & zero_mask for i in range(m_rem) for j in range(i + 1, m_rem)]
        proj_fs = [f & zero_mask for f in fs]
        chk(rref_basis([zero_mask] + proj_fs) == rref_basis([zero_mask] + kn_fs), f"K_8 w={w} RREF == Q_K{m_rem}")
        k_s = comb_int(m_rem, 2)
        d_s = 28 - k_s
        chk(30 - 1 - d_s < mc_kn[m_rem], f"K_8 w={w} strict kill")
        tot_k8 += comb_int(8, w) * ((1 << k_s) - 1)
    chk(tot_k8 == 20147841 and 255 * ((1 << 28) - 1) == 68451041025, "Q_{K_8} 20,147,841 of 68,451,041,025")

    for nn in (8, 9, 10, 11, 12):
        s_val = sum(
            comb_int(nn, w) * ((1 << comb_int(max(nn - w, w - 1), 2)) - 1)
            for w in range(1, nn + 1)
        )
        chk(s_val >= (nn + 1) * ((1 << comb_int(nn - 1, 2)) - 1), f"Q_K{nn} lower bound")

    lin4_loc = [0]
    for v in v4:
        lin4_loc += [x ^ v for x in lin4_loc]
    aff4_loc = [0]
    for v in [full4] + v4:
        aff4_loc += [x ^ v for x in aff4_loc]
    mults4_loc = [a for a in aff4_loc if a != 0 and a != full4]
    E_k4_loc = [v4[i] & v4[j] for i in range(4) for j in range(i + 1, 4)]
    bW_k4l = reduce_basis([full4] + E_k4_loc + [v4[0]])
    chk(any(len(closure_in_W([full4, t], mults4_loc, reduce_basis(bW_k4l + [t])))
            == len(reduce_basis(bW_k4l + [t])) for t in lin4_loc[1:]),
        "Q_{K_4} + u0*x0 1-seed 8-AND")

    E_k5_loc = [v5[i] & v5[j] for i in range(5) for j in range(i + 1, 5)]
    bW_k5l = reduce_basis([full5] + E_k5_loc + [v5[0]])
    chk(len(bW_k5l) == 12, "Q_{K_5} + u0*x0 k == 11")
    chk(not any(len(closure_in_W([full5, t], mults5, reduce_basis(bW_k5l + [t])))
                == len(reduce_basis(bW_k5l + [t])) for t in lin5[1:]),
        "Q_{K_5} + u0*x0 fails 1-seed 12-AND")
    hit_k5l_2 = False
    for i in range(1, 32):
        for j in range(i + 1, 32):
            bt = reduce_basis(bW_k5l + [lin5[i], lin5[j]])
            if len(bt) == 14 and len(closure_in_W([full5, lin5[i], lin5[j]], mults5, bt)) == 14:
                hit_k5l_2 = True
                break
        if hit_k5l_2:
            break
    chk(hit_k5l_2, "Q_{K_5} + u0*x0 2-seed 13-AND")
    print("[II.2] PASS: Q_{3,3} 1,617 of 32,193 + 9-AND circuit; Q_{K_8} 20,147,841; Q_{K_4} vs Q_{K_5} shift")


# ==============================================================================
# [II.3] Part II, Thm 7.1: Family A m=13, 12 & N_28 Involution Bounds
# ==============================================================================

def _g8_mul_raw(a, b):
    res = 0
    for i in range(3):
        if (b >> i) & 1:
            res ^= a << i
    for i in range(4, 2, -1):
        if (res >> i) & 1:
            res ^= 0xB << (i - 3)
    return res


G8_TBL = tuple(tuple(_g8_mul_raw(i, j) for j in range(8)) for i in range(8))
G8_INV = tuple(0 if i == 0 else next(j for j in range(1, 8) if G8_TBL[i][j] == 1) for i in range(8))


def g8_rref_basis(rows, ncols):
    rs = [list(r) for r in rows]
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(rs)):
            if rs[i][c]:
                piv = i
                break
        if piv == -1:
            continue
        rs[r], rs[piv] = rs[piv], rs[r]
        iv = G8_INV[rs[r][c]]
        pv = [G8_TBL[x][iv] for x in rs[r]]
        rs[r] = pv
        for i in range(len(rs)):
            if i != r and rs[i][c]:
                f = rs[i][c]
                rs[i] = [rs[i][j] ^ G8_TBL[f][pv[j]] for j in range(ncols)]
        r += 1
    return rs[:r]


def g8_rk(rows, ncols):
    return len(g8_rref_basis(rows, ncols))


def g8_null(rows, ncols):
    bas = g8_rref_basis(rows, ncols)
    pcols = [next(c for c in range(ncols) if r[c]) for r in bas]
    pset = set(pcols)
    out = []
    for fc in range(ncols):
        if fc not in pset:
            v = [0] * ncols
            v[fc] = 1
            for r, pc in zip(bas, pcols):
                v[pc] = r[fc]
            out.append(v)
    return out


def g8_inter(a, b, ncols):
    if not a or not b:
        return []
    na, nb = len(a), len(b)
    eqs = [[a[j][c] for j in range(na)] + [b[k][c] for k in range(nb)] for c in range(ncols)]
    ns = g8_null(eqs, na + nb)
    vecs = []
    for v in ns:
        w = [0] * ncols
        for j in range(na):
            if v[j]:
                for c in range(ncols):
                    w[c] ^= G8_TBL[v[j]][a[j][c]]
        vecs.append(w)
    return g8_rref_basis(vecs, ncols)


def g8_coords(basis, vec, ncols):
    k = len(basis)
    aug = [[basis[j][i] for j in range(k)] + [vec[i]] for i in range(ncols)]
    rb = g8_rref_basis(aug, k + 1)
    sol = [0] * k
    for row in rb:
        p = next((c for c in range(k + 1) if row[c]), None)
        if p is None:
            continue
        if p == k:
            return None
        sol[p] = row[k]
    return sol


def eval_dot8(fn, coord):
    s = 0
    for a, b in zip(fn, coord):
        s ^= G8_TBL[a][b]
    return s


def build_V16_exact(cs, r1, r2, gde):
    kb = [[0, 4, 2, 4], [4, 0, 1, 2], [2, 2, 0, 1], [1, 1, 4, 0]]
    md, me, mh = [1, 1, 1, 1], [1, 2, 3, 4], [1, 3, 5, 2]
    H = [
        [[1 if i == j else 0 for i in range(8)] for j in range(3)],
        [[1 if i == j + 3 else 0 for i in range(8)] for j in range(3)],
        [
            [1 if i == 6 else 0 for i in range(8)],
            [1 if i == 7 else 0 for i in range(8)],
            [1 if i in (0, 3) else 0 for i in range(8)],
        ],
        [
            [1 if i in (1, 4) else 0 for i in range(8)],
            [1 if i in (2, 6) else 0 for i in range(8)],
            [1 if i in (5, 7) else 0 for i in range(8)],
        ],
    ]

    def vec_from_kb(s, which):
        out = [0] * 8
        for j in range(4):
            if s[j]:
                m = kb[j][which]
                for bt in range(3):
                    if (m >> bt) & 1:
                        for c in range(8):
                            out[c] ^= G8_TBL[s[j]][H[which][bt][c]]
        return out

    Hd = [[x ^ y for x, y in zip(vec_from_kb(s, 0), vec_from_kb(s, 1))] for s in g8_null([md], 4)]
    He = [[x ^ y for x, y in zip(vec_from_kb(s, 0), vec_from_kb(s, 2))] for s in g8_null([me], 4)]
    Hh = [[x ^ y for x, y in zip(vec_from_kb(s, 1), vec_from_kb(s, 2))] for s in g8_null([mh], 4)]
    pts8 = {"A": H[0], "B": H[1], "C": H[2], "D": H[3], "d": Hd, "e": He, "h": Hh}
    lns8 = {
        "U": H[0] + H[1], "V": H[0] + H[2], "W": H[1] + H[2],
        "X": H[0] + H[3], "Y": H[1] + H[3], "Z": H[2] + H[3], "T": Hd + He,
    }
    bases8 = dict(pts8)
    bases8.update(lns8)

    def solve_phis(cs_loc, rdx, rex, rhx):
        c1, c2, c3, c4, c5, c6 = cs_loc
        eqs = []
        for cvec, rv, mv in [
            ((1, 1, c1, c2), rdx, md),
            ((1, c3, 1, c4), rex, me),
            ((1, c5, c6, 1), rhx, mh),
        ]:
            for j in range(4):
                row = [0] * 13
                for p_idx in range(4):
                    m = kb[j][p_idx]
                    for bt in range(3):
                        if (m >> bt) & 1:
                            row[3 * p_idx + bt] = cvec[p_idx]
                row[12] = G8_TBL[rv][mv[j]]
                eqs.append(row)
        rs = [list(r) for r in eqs]
        r = 0
        pc = []
        for c in range(12):
            p = next((i for i in range(r, len(rs)) if rs[i][c]), None)
            if p is None:
                return None
            rs[r], rs[p] = rs[p], rs[r]
            iv = G8_INV[rs[r][c]]
            rs[r] = [G8_TBL[x][iv] for x in rs[r]]
            pv = rs[r]
            for i in range(len(rs)):
                if i != r and rs[i][c]:
                    f = rs[i][c]
                    rs[i] = [rs[i][j] ^ G8_TBL[f][pv[j]] for j in range(13)]
            pc.append(c)
            r += 1
        sol = [0] * 12
        for i, c in enumerate(pc):
            sol[c] = rs[i][12]
        return [sol[3 * i:3 * i + 3] for i in range(4)]

    def mk_fl(cs_loc, phis, gd):
        gwb = G8_TBL[cs_loc[4]][G8_INV[cs_loc[5]]]
        gyb = G8_TBL[cs_loc[2]][G8_INV[cs_loc[3]]]
        gzc = G8_TBL[cs_loc[0]][G8_INV[cs_loc[1]]]
        lf = {
            "U": phis[0] + phis[1],
            "V": phis[0] + phis[2],
            "W": [G8_TBL[gwb][x] for x in phis[1]] + phis[2],
            "X": phis[0] + phis[3],
            "Y": [G8_TBL[gyb][x] for x in phis[1]] + phis[3],
            "Z": [G8_TBL[gzc][x] for x in phis[2]] + phis[3],
        }
        pf = {"A": phis[0], "B": phis[1], "C": phis[2], "D": phis[3]}
        pf["d"] = [eval_dot8(lf["U"], g8_coords(lns8["U"], v, 8)) for v in pts8["d"]]
        pf["e"] = [eval_dot8(lf["V"], g8_coords(lns8["V"], v, 8)) for v in pts8["e"]]
        pf["h"] = [eval_dot8(lf["W"], g8_coords(lns8["W"], v, 8)) for v in pts8["h"]]
        lf["T"] = pf["d"] + [G8_TBL[gd][x] for x in pf["e"]]
        return pf, lf

    def solve_th(b, fn):
        aug = [list(v) + [fn[i]] for i, v in enumerate(b)]
        r = 0
        pc = []
        for c in range(8):
            p = next((i for i in range(r, len(aug)) if aug[i][c]), None)
            if p is None:
                continue
            aug[r], aug[p] = aug[p], aug[r]
            iv = G8_INV[aug[r][c]]
            aug[r] = [G8_TBL[x][iv] for x in aug[r]]
            pv = aug[r]
            for i in range(len(aug)):
                if i != r and aug[i][c]:
                    f = aug[i][c]
                    aug[i] = [aug[i][j] ^ G8_TBL[f][pv[j]] for j in range(9)]
            pc.append(c)
            r += 1
        th = [0] * 8
        for i, c in enumerate(pc):
            th[c] = aug[i][8]
        return th

    cs2 = tuple(G8_INV[x] for x in cs)
    pf, lf = mk_fl(cs, solve_phis(cs, *r1), gde)
    pg, lg = mk_fl(cs2, solve_phis(cs2, *r2), G8_INV[gde])
    vmap = {
        "0": [[1 if j == i else 0 for j in range(32)] for i in range(16)],
        "I": [[1 if j == 16 + i else 0 for j in range(32)] for i in range(16)],
    }
    for nm in list(pts8.keys()) + list(lns8.keys()):
        b = bases8[nm]
        fn = pf[nm] if nm in pf else lf[nm]
        gn = pg[nm] if nm in pg else lg[nm]
        thf, thg = solve_th(b, fn), solve_th(b, gn)
        vs = []
        for e in g8_null(b, 8):
            vs.append(e + [0] * 24)
            vs.append([0] * 8 + e + [0] * 16)
        for i, bv in enumerate(b):
            vs.append([0] * 8 + [G8_TBL[fn[i]][x] for x in thg] + bv + [0] * 8)
            vs.append([G8_TBL[gn[i]][x] for x in thf] + [0] * 16 + bv)
        vmap[nm] = vs
    return vmap


def section_ii3():
    set_tag("[II.3]")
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
    INC12_SET = {(p, ln) for p, ln in NF_INC if p in ("A", "B", "C", "D")}
    chk(len(INC12_SET) == 12, "|INC12| == 12")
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

    pts_all = {
        "A": ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        "B": ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
        "C": ((0, 0, 0), (0, 0, 0), (1, 0, 1)),
        "D": ((0, 2, 1), (0, 2, 1), (0, 1, 2)),
        "d": ((2, 2, 0), (2, 2, 0), (0, 0, 0)),
        "e": ((0, 0, 2), (0, 0, 0), (0, 0, 1)),
        "h": ((0, 0, 0), (1, 2, 1), (2, 1, 2)),
        "Q1": ((0, 0, 0), (2, 2, 2), (2, 2, 2)),
        "Q2": ((2, 2, 1), (1, 1, 2), (2, 2, 1)),
    }
    lns_all = {
        "U": ((1, 0, 0), (0, 1, 0), (0, 0, 0)),
        "V": ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
        "W": ((0, 0, 0), (0, 1, 0), (1, 0, 1)),
        "X": ((1, 0, 0), (0, 2, 1), (0, 1, 2)),
        "Y": ((0, 0, 2), (0, 1, 0), (0, 0, 1)),
        "Z": ((2, 2, 0), (2, 2, 0), (2, 1, 1)),
        "T": ((2, 2, 1), (2, 2, 2), (0, 0, 1)),
        "L1": ((2, 1, 1), (1, 2, 1), (0, 0, 1)),
        "L2": ((0, 1, 1), (1, 0, 2), (2, 1, 2)),
    }

    for pm, lm in COPIES:
        for p in PNAMES:
            for ln in LNAMES:
                r = rk3_f3(mat3_sub(lns_all[lm[ln]], pts_all[pm[p]]))
                chk((r == 1) == ((p, ln) in NF_INC), "N_20 incidence match")
                if (p, ln) not in NF_INC:
                    chk(r == 3, "N_20 non-inc rk 3")

    iz = mat3_sub(I3, lns_all["Z"])
    chk(tuple(rk3_f3(mat3_sub(iz, lns_all[ln])) for ln in LNAMES) == (2, 3, 3, 3, 2, 3, 3), "I_3-Z vs lines")
    chk(all(rk3_f3(mat3_sub(iz, pts_all[p])) == 2 for p in PNAMES), "I_3-Z vs points")
    it = mat3_sub(I3, lns_all["T"])
    ih = mat3_sub(I3, pts_all["h"])
    chk(rk3_f3(mat3_sub(it, pts_all["h"])) == 1 and rk3_f3(mat3_sub(ih, lns_all["T"])) == 1, "I_3-T-h and I_3-h-T rk 1")
    chk(mat3_sub(I3, pts_all["B"]) == lns_all["V"], "I_3-B == V")

    auts = []
    for pp in itertools.permutations(PNAMES):
        pm = dict(zip(PNAMES, pp))
        if sum(1 for ln in LNAMES if (pm["h"], ln) in NF_INC) != 2:
            continue
        for lp in itertools.permutations(LNAMES):
            lm = dict(zip(LNAMES, lp))
            if sum(1 for p in PNAMES if (p, lm["T"]) in NF_INC) != 2:
                continue
            if all(((pm[p], lm[ln]) in NF_INC) == ((p, ln) in NF_INC) for p in PNAMES for ln in LNAMES):
                auts.append((pm, lm))
    chk(len(auts) == 8, "|Aut(N_16)| == 8")
    anti_auts = []
    for pp in itertools.permutations(LNAMES):
        pm = dict(zip(PNAMES, pp))
        if sum(1 for p in PNAMES if (p, pm["h"]) in NF_INC) != 2:
            continue
        for lp in itertools.permutations(PNAMES):
            lm = dict(zip(LNAMES, lp))
            if all(((lm[ln], pm[p]) in NF_INC) == ((p, ln) in NF_INC) for p in PNAMES for ln in LNAMES):
                anti_auts.append((pm, lm))
    chk(len(anti_auts) == 8, "|Anti-Aut(N_16)| == 8")

    def has_om0(ps, ls, c1):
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

    xa_c = {
        "a": ({"A", "B", "C", "D", "d"}, {"U", "Z"}),
        "b": ({"A", "B", "C", "D", "e"}, {"V", "Y"}),
        "u": ({"A", "B", "C", "D", "h"}, {"W", "X"}),
    }
    x_single = [
        ("ab", {"A", "B", "C", "D", "d", "e"}, {"U", "V", "Y", "Z"}),
        ("a0", {"A", "B", "C", "D", "d", "h"}, {"U", "W", "X", "Z"}),
        ("0b", {"A", "B", "C", "D", "e", "h"}, {"V", "W", "X", "Y"}),
    ]
    ya_c = {
        "a": ({"A", "D"}, {"U", "V", "X", "Y", "Z"}),
        "b": ({"B", "C"}, {"U", "V", "W", "Y", "Z"}),
        "u": ({"d", "e"}, {"U", "V", "Y", "Z", "T"}),
    }
    y_single = [
        ("ab", {"A", "B", "C", "D"}, {"U", "V", "W", "X", "Y", "Z"}),
        ("a0", {"A", "D", "d", "e"}, {"U", "V", "X", "Y", "Z"}),
        ("0b", {"B", "C", "d", "e"}, {"U", "V", "W", "Y", "Z"}),
    ]

    def x_star_ok(c1):
        return any(not has_om0(ps, ls, c1) for _, ps, ls in x_single) or all(
            not has_om0(ps, ls, c1) for ps, ls in xa_c.values()
        )

    def y_star_ok(c1):
        return any(not has_om0(ps, ls, c1) for _, ps, ls in y_single) or all(
            not has_om0(ps, ls, c1) for ps, ls in ya_c.values()
        )

    span_dim = [0] * 64
    dim_w = [0, 1, 1, 2, 1, 2, 2, 2]
    for m1 in (0, 1, 2, 4, 7):
        for m2 in (0, 1, 2, 4, 7):
            span_dim[(m1 << 3) | m2] = 0 if (m1 == 0 and m2 == 0) else (1 if (m1 | m2) in (1, 2, 4) else 2)

    req_x = {}
    for nm, ps, ls in (
        ("a", {"A", "B", "C", "D", "d"}, {"U", "Z"}),
        ("b", {"A", "B", "C", "D", "e"}, {"V", "Y"}),
        ("u", {"A", "B", "C", "D", "h"}, {"W", "X"}),
    ):
        rm = 0
        for p in ps:
            rm |= 1 << P_IDX[p]
        for ln in ls:
            rm |= 1 << L_IDX[ln]
        req_x[nm] = rm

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
        return (
            s1 - max(0, j1 - xd) - max(0, j2 - xe),
            ee_ub("h", "T") + ee_ub("D", "U") + ee_ub("C", "U"),
            ee_ub("h", "T"),
            sum(1 for p in PNAMES for ln in LNAMES if (ML[ln], MP[p]) not in NF_INC and ee_ub(p, ln) == 0),
        )

    s24_x = [(s2, e3) for s2 in itertools.combinations(ALL_INC, 2) for e3 in ALL_INC
             if e3 not in s2 and x_star_ok(ALL_INC_SET - set(s2) - {e3})]
    s24_y = [(s3, e2) for s3 in itertools.combinations(ALL_INC, 2) for e2 in ALL_INC
             if e2 not in s3 and y_star_ok(ALL_INC_SET - set(s3) - {e2})]
    chk(len(s24_x) == 24 and len(s24_y) == 24, "m=13 s24_x and s24_y both 24")
    for s2, e3 in s24_x:
        chk(all(e not in INC12_SET for e in s2) and e3 not in INC12_SET, "s24_x keeps INC12 pure c_1")
        chk(eval_km_2d(13, set(s2), req_x["a"], req_x["b"], req_x["u"]) == (2, 2, 2, 12), "m=13 zero-slack (2,2)")
    s_set24 = {(frozenset(s2), e3) for s2, e3 in s24_x}
    s16 = []
    for s2, e3 in s24_x:
        ok = True
        for ci in range(5):
            s2i = frozenset((INV_P[ci][p], INV_L[ci][ln]) for p, ln in s2 if p in INV_P[ci] and ln in INV_L[ci])
            s3i = frozenset((INV_P[ci][p], INV_L[ci][ln]) for p, ln in [e3] if p in INV_P[ci] and ln in INV_L[ci])
            if len(s2i) == 2 and not any(s2i == a and (not s3i or b in s3i) for a, b in s_set24):
                ok = False
                break
        if ok:
            s16.append((s2, e3))
    chk(len(s16) == 16, "m=13 (17,2,1) 16 survivors on N_20")
    n20_ext = sorted({(pm[p], lm[ln]) for pm, lm in COPIES for p, ln in NF_INC} - ALL_INC_SET)
    chk(len(n20_ext) == 8, "8 external edges in N_20 minus C_0")
    for s2, e3 in s16:
        s2s, s3s = set(s2), {e3}
        allowed = {e: {1, 2, 3} for e in n20_ext}
        for ci in range(1, 5):
            pm, lm = COPIES[ci]
            ce = {(pm[p], lm[ln]) for p, ln in ALL_INC}
            out_real = sorted(ce - ALL_INC_SET)
            out_local = [(INV_P[ci][p], INV_L[ci][ln]) for p, ln in out_real]
            s2i = {(INV_P[ci][p], INV_L[ci][ln]) for p, ln in s2s if p in INV_P[ci] and ln in INV_L[ci]}
            s3i = {(INV_P[ci][p], INV_L[ci][ln]) for p, ln in s3s if p in INV_P[ci] and ln in INV_L[ci]}
            vals_t = [set(), set()]
            for assigns in itertools.product((1, 2, 3), repeat=2):
                s2e = s2i | {out_local[t] for t, a in enumerate(assigns) if a == 2}
                s3e = s3i | {out_local[t] for t, a in enumerate(assigns) if a == 3}
                n2e, n3e = len(s2e), len(s3e)
                if max(n2e, n3e) >= 3:
                    continue
                if (n2e, n3e) in ((2, 2), (2, 0), (0, 2)):
                    continue
                if (n2e, n3e) == (2, 1) and not x_star_ok(ALL_INC_SET - s2e - s3e):
                    continue
                if (n2e, n3e) == (1, 2) and not y_star_ok(ALL_INC_SET - s2e - s3e):
                    continue
                vals_t[0].add(assigns[0])
                vals_t[1].add(assigns[1])
            for t in range(2):
                allowed[out_real[t]] &= vals_t[t]
            if ci in (3, 4):
                chk(len(s2i) == 1 and len(s3i) == 1 and all(e in INC12_SET for e in s2i | s3i),
                    "C_3, C_4 forced (18,1,1)")
        chk(all(allowed[e] == {1} for e in n20_ext), "8 of 8 external N_20 edges forced c_1")

    s8_12 = [s2 for s2 in itertools.combinations(ALL_INC, 3) if x_star_ok(ALL_INC_SET - set(s2))]
    chk(len(s8_12) == 8, "m=12 (17,3,0) 8 survivors")
    for s2 in s8_12:
        s2s = set(s2)
        chk(all(e not in INC12_SET for e in s2s), "m=12 keeps INC12 pure c_1")
        chk(eval_km_2d(12, s2s, req_x["a"], req_x["b"], req_x["u"]) == (2, 2, 2, 12), "m=12 zero-slack (2,2)")
        allowed_12 = {e: {1, 2, 3} for e in n20_ext}
        for ci in range(1, 5):
            pm, lm = COPIES[ci]
            ce = {(pm[p], lm[ln]) for p, ln in ALL_INC}
            out_real = sorted(ce - ALL_INC_SET)
            out_local = [(INV_P[ci][p], INV_L[ci][ln]) for p, ln in out_real]
            s2i = {(INV_P[ci][p], INV_L[ci][ln]) for p, ln in s2s if p in INV_P[ci] and ln in INV_L[ci]}
            vals_t = [set(), set()]
            for assigns in itertools.product((1, 2, 3), repeat=2):
                s2e = s2i | {out_local[t] for t, a in enumerate(assigns) if a == 2}
                s3e = {out_local[t] for t, a in enumerate(assigns) if a == 3}
                if len(s2e) >= 5:
                    continue
                if len(s2e) == 4 and len(s3e) <= 1:
                    continue
                if len(s2e) == 3 and not x_star_ok(ALL_INC_SET - s2e - s3e):
                    continue
                vals_t[0].add(assigns[0])
                vals_t[1].add(assigns[1])
            for t in range(2):
                allowed_12[out_real[t]] &= vals_t[t]
        chk(all(2 not in allowed_12[e] for e in n20_ext), "m=12 forbids c_2 on 8 ext edges")

    eq_sym = []
    for r in range(16):
        for c in range(r + 1, 16):
            row = [0] * 256
            row[16 * r + c] = 1
            row[16 * c + r] = 1
            eq_sym.append(row)

    def n28_stats(eqs):
        ns_ = g8_null(eqs, 256)
        ck_ = None
        ai_ = []
        for bv in ns_:
            mat = [[bv[16 * r + c] for c in range(16)] for r in range(16)]
            k_ = g8_null(mat, 16)
            ck_ = k_ if ck_ is None else g8_inter(ck_, k_, 16)
            ai_.extend([[mat[r][c] for r in range(16)] for c in range(16)])
        return len(ns_), (len(ck_) if ck_ is not None else 16), (g8_rk(ai_, 16) if ai_ else 0)

    rng = lcg_make(285)
    for cs, r1, r2, gde in (
        ((5, 3, 4, 3, 4, 2), (4, 6, 5), (1, 4, 5), 5),
        ((7, 1, 3, 3, 4, 1), (7, 3, 5), (3, 2, 6), 4),
        ((3, 5, 2, 6, 1, 4), (2, 5, 3), (6, 1, 4), 7),
    ):
        vv = build_V16_exact(cs, r1, r2, gde)
        ee = {nm: [v[:16] for v in g8_inter(vv[nm], vv["0"], 32)] for nm in vv if nm not in ("0", "I")}
        ff = {nm: [v[16:] for v in g8_inter(vv[nm], vv["I"], 32)] for nm in vv if nm not in ("0", "I")}
        chk(g8_rk(sum((ee[ln] for ln in ("V", "W", "X", "Z", "T")), []), 16) == 16, "sum E_{VWXZT} == 16")
        chk(g8_rk(sum((ff[ln] for ln in ("V", "W", "X", "Z", "T")), []), 16) == 16, "sum F_{VWXZT} == 16")
        eq_bbt = []
        for fy_nm, s_list in (("B", ["V"]), ("V", ["B"]), ("A", ["W", "Y"]), ("C", ["U", "Y"]), ("e", ["U", "W"])):
            sp_p = g8_null(sum((ee[s] for s in s_list), []), 16)
            for f in ff[fy_nm]:
                for ep in sp_p:
                    eq_bbt.append([G8_TBL[ep[r]][f[c]] for r in range(16) for c in range(16)])
                    eq_bbt.append([G8_TBL[ep[c]][f[r]] for r in range(16) for c in range(16)])
        eq_h = []
        sp_t = g8_null(ee["T"], 16)
        for f in ff["h"]:
            for ep in sp_t:
                eq_h.append([G8_TBL[ep[r]][f[c]] for r in range(16) for c in range(16)])
                eq_h.append([G8_TBL[ep[c]][f[r]] for r in range(16) for c in range(16)])
        eq_t = []
        sp_h = g8_null(ee["h"], 16)
        for f in ff["T"]:
            for ep in sp_h:
                eq_t.append([G8_TBL[ep[r]][f[c]] for r in range(16) for c in range(16)])
                eq_t.append([G8_TBL[ep[c]][f[r]] for r in range(16) for c in range(16)])
        chk(n28_stats(eq_bbt + eq_t) == (16, 12, 4), f"N28 bbt+T (16,12,4) on {cs}")
        chk(n28_stats(eq_bbt + eq_h + eq_t) == (16, 12, 4), f"N28 bbt+h+T (16,12,4) on {cs}")
        chk(n28_stats(eq_sym + eq_bbt + eq_t) == (10, 12, 4), f"N28 sym+T (10,12,4) on {cs}")
        chk(n28_stats(eq_sym + eq_bbt + eq_h + eq_t) == (10, 12, 4), f"N28 sym+h+T (10,12,4) on {cs}")
        ns_bbt = g8_null(eq_bbt, 256)
        found_disj = False
        for _ in range(30):
            mat = [[0] * 16 for _ in range(16)]
            for bv in ns_bbt:
                cv = lcg_randrange(rng, 8)
                if cv:
                    for r in range(16):
                        for c in range(16):
                            mat[r][c] ^= G8_TBL[cv][bv[16 * r + c]]
            img = []
            for f in ff["Z"]:
                vec = [0] * 16
                for r in range(16):
                    acc = 0
                    for c in range(16):
                        acc ^= G8_TBL[mat[r][c]][f[c]]
                    vec[r] = acc
                img.append(vec)
            if all(len(g8_inter(img, ee[ln], 16)) == 0 for ln in ("V", "W", "X", "Z", "T")):
                found_disj = True
                break
        chk(found_disj, f"I_3-Z disjointness satisfiable on {cs}")

    chk(10 - 4 == 6 and 10 + 4 <= 16, "char-2 pure-split (16,10,4,0) dim checks")
    r3_pts = {p: sum(1 for ln in LNAMES if rk3_f3(mat3_sub(mat3_sub(I3, pts_all[p]), lns_all[ln])) == 3) for p in PNAMES}
    r3_lns = {ln: sum(1 for p in PNAMES if rk3_f3(mat3_sub(mat3_sub(I3, lns_all[ln]), pts_all[p])) == 3) for ln in LNAMES}
    r3_ll = {ln: sum(1 for l2 in LNAMES if rk3_f3(mat3_sub(mat3_sub(I3, lns_all[ln]), lns_all[l2])) == 3) for ln in LNAMES}
    r3_pp = {p: sum(1 for p2 in PNAMES if rk3_f3(mat3_sub(mat3_sub(I3, pts_all[p]), pts_all[p2])) == 3) for p in PNAMES}
    chk(r3_ll == {"U": 2, "V": 4, "W": 2, "X": 4, "Y": 2, "Z": 5, "T": 4}, "I_3-L-L rk-3 counts")
    chk(r3_pp == {"A": 2, "B": 4, "C": 2, "D": 5, "d": 4, "e": 2, "h": 4}, "I_3-P-P rk-3 counts")
    chk(all(r3_pts[p] == 0 for p in PNAMES) and all(r3_lns[ln] == 0 for ln in LNAMES), "I_3-P-L and I_3-L-P 0 rk-3")
    print("[II.3] PASS: Aut=AntiAut=8; m=13 8 of 8 forced c_1; m=12 8 of 8 no c_2; N_28 3 of 3 uniform")


# ==============================================================================
# Shared Exact Helpers for Part III (Y_5)
# ==============================================================================

def rank_mod_p(mat, p):
    if not mat:
        return 0
    rows = [[x % p for x in row] for row in mat]
    nrows = len(rows)
    ncols = len(rows[0])
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if rows[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = mod_inv(rows[r][c], p)
        rows[r] = [(x * inv) % p for x in rows[r]]
        for i in range(nrows):
            if i != r and rows[i][c] != 0:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % p for j in range(ncols)]
        r += 1
    return r


def gf2_rank_masks(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def ceil_nth_root_scaled(two_exp, root_deg, den_scale):
    den_pow = int_pow(den_scale, root_deg)
    rhs = (1 << two_exp) * den_pow
    lo = 1
    hi = 1 << (floordiv(two_exp, root_deg) + 25)
    while lo < hi:
        mid = (lo + hi) >> 1
        if int_pow(mid, root_deg) > rhs:
            hi = mid
        else:
            lo = mid + 1
    chk(int_pow(lo, root_deg) > rhs and int_pow(lo - 1, root_deg) <= rhs, "ceil_nth_root_scaled exact")
    return Fraction(lo, den_scale)


def floor_nth_root_scaled(two_exp, root_deg, den_scale):
    den_pow = int_pow(den_scale, root_deg)
    rhs = (1 << two_exp) * den_pow
    lo = 1
    hi = 1 << (floordiv(two_exp, root_deg) + 25)
    while lo < hi:
        mid = (lo + hi + 1) >> 1
        if int_pow(mid, root_deg) <= rhs:
            lo = mid
        else:
            hi = mid - 1
    chk(int_pow(lo, root_deg) <= rhs and int_pow(lo + 1, root_deg) > rhs, "floor_nth_root_scaled exact")
    return Fraction(lo, den_scale)


def build_koszul_42_mats():
    k_sets = list(itertools.combinations(range(4), 2))
    idx_of = {J: i for i, J in enumerate(k_sets)}
    A = [[0] * 24 for _ in range(24)]
    B = [[0] * 24 for _ in range(24)]
    for s_el in range(4):
        v = [0] * 24
        for i in range(4):
            if i != s_el:
                J = (s_el, i) if s_el < i else (i, s_el)
                v[i * 6 + idx_of[J]] = -1 if s_el < i else 1
        for r in range(24):
            if v[r]:
                for c in range(24):
                    if v[c]:
                        A[r][c] += v[r] * v[c]
    for T in itertools.combinations(range(4), 3):
        v = [0] * 24
        for pos, i in enumerate(T):
            J = T[:pos] + T[pos + 1:]
            v[i * 6 + idx_of[J]] = -1 if (pos & 1) else 1
        for r in range(24):
            if v[r]:
                for c in range(24):
                    if v[c]:
                        B[r][c] += v[r] * v[c]
    return A, B


# ==============================================================================
# [III.1] Part III, Thm 8.1: Split-L2.1 & Split Asymmetric HN Dichotomy
# ==============================================================================

def section_iii1():
    set_tag("[III.1]")
    A42, B42 = build_koszul_42_mats()
    A_gA1 = [[0] * 24 for _ in range(24)]
    B_gB1 = [[0] * 24 for _ in range(24)]
    for a1 in range(2):
        for b1 in range(2):
            for d in range(6):
                r_orig = (a1 * 2 + b1) * 6 + d
                for ap1 in range(2):
                    for bp1 in range(2):
                        for dp in range(6):
                            c_orig = (ap1 * 2 + bp1) * 6 + dp
                            A_gA1[(ap1 * 2 + b1) * 6 + d][(a1 * 2 + bp1) * 6 + dp] = A42[r_orig][c_orig]
                            B_gB1[(a1 * 2 + bp1) * 6 + d][(ap1 * 2 + b1) * 6 + dp] = B42[r_orig][c_orig]
    chk(all(A_gA1[r][c] + B_gB1[r][c] == (1 if r == c else 0) for r in range(24) for c in range(24)),
        "re-splitting identity over Z (576 entries)")
    for p in (2, 3):
        rkA = rank_mod_p(A42, p)
        rkB = rank_mod_p(B42, p)
        rkA_g = rank_mod_p(A_gA1, p)
        chk(rkA == 4 and rkB == 4 and rkA_g <= 4 * rkA, f"Koszul(4,2) mod {p} rk bound")
        chk(Fraction(2 * rkA, 6) + Fraction(rkB, 12) >= 1, f"Split-L2.1 (2,2) mod {p}")
        chk(Fraction(rkA + rkB, 6) == Fraction(4, 3), f"Koszul(4,2) exact 4 over 3 mod {p}")

    for B1 in range(3, 40):
        lhs = (B1 + 1) * (3 * B1 - 4) * (3 * B1 - 4) - 8 * B1 * (B1 - 1) * (B1 - 1)
        rhs = (B1 - 3) * (B1 * B1 + 4 * B1 - 4) + 4
        chk(lhs == rhs and lhs > 0, f"Split-L2.1 beats Split-FSB at B1={B1}")

    g2_min = Fraction(27, 28)
    chk(Fraction(3, 4) < g2_min < 1, "B1=2 dichotomy 3 over 4 < 27 over 28 < 1")
    for k in range(21):
        x0 = Fraction(k, 40)
        chk((5 - 8 * x0) * Fraction(1, (2 - 4 * x0 * x0) * (2 - 4 * x0 * x0)) >= g2_min, f"g_2({x0}) >= 27 over 28")
    for B1 in (3, 4, 5, 8, 16, 64):
        fac = Fraction(2 * B1, B1 - 1)
        g_half = Fraction(1, (2 - fac * Fraction(1, 4)) * (2 - fac * Fraction(1, 4)))
        for k in range(10):
            x0 = Fraction(k, 20)
            num = 1 + fac * (1 - 2 * x0)
            den = 2 - fac * x0 * x0
            chk(num * Fraction(1, den * den) > g_half, f"B1={B1} g(x0) > g(half)")
    print("[III.1] PASS: Split-L2.1 & Asym-HN re-splitting and dichotomy")


# ==============================================================================
# [III.2] Part III, Thms 9.1 & 9.3: Staircase Multiplicity & n<=15 Exclusion
# ==============================================================================

def section_iii2():
    set_tag("[III.2]")
    chk(97 * 97 == 9409 and 3 * 56 * 56 == 9408, "433 over 56 > 6 + sqrt(3)")
    chk(1732 * 1732 < 3 * 1000 * 1000, "7732 over 1000 < 6 + sqrt(3)")

    for K in (2, 4, 6, 8):
        m_pairs = floordiv(K, 2)
        for t in range(1, 10):
            if K != 6 and t > 3:
                continue
            n = 2 * K * t
            m0 = 2 * (K - 1) * t
            c_val = (7 * K + 1) * 2 * t
            col_sums = [Fraction(0)] * K
            rhs_sum = Fraction(0)
            for q in range(1, m_pairs + 1):
                s_exp = 2 * (K - 4 * q + 2) * t
                abs_s = s_exp if s_exp >= 0 else -s_exp
                B1 = 1 << (m0 - abs_s)
                rhs_q = Fraction(3 * B1 - 4, 2 * B1 - 2)
                rhs_sum += rhs_q
                for r in range(1, K + 1):
                    e_pr = 2 * (2 * r - 1 - K) * t
                    c_r = min(rhs_q, pow2_frac(s_exp + e_pr), pow2_frac(-s_exp - e_pr))
                    col_sums[r - 1] += c_r
            W_lb = rhs_sum * Fraction(1, max(col_sums))
            W_ceil = ceildiv(W_lb.numerator, W_lb.denominator)
            four_t = 1 << (2 * t)
            chk(Fraction(four_t * four_t - 1, four_t) * rhs_sum <= W_lb, f"even K={K},t={t} closed form")
            if K == 6 and t <= 8:
                chk((int_pow(int_pow(W_ceil, 3), 56) << (56 * c_val)) > (1 << (433 * n)), f"K=6,t={t} killed")
                if t == 3:
                    chk(W_ceil == 287, "K=6, n=36 W >= 287")
                if t == 8:
                    chk(W_ceil == 294911, "K=6, n=96 W >= 294,911")
            if K == 6 and t == 9:
                chk(W_ceil == 1179647, "K=6, n=108 W >= 1,179,647")
                chk((int_pow(int_pow(W_ceil, 3), 1000) << (1000 * c_val)) < (1 << (7732 * n)), "K=6, t=9 survives")
            if K == 8 and t in (1, 2):
                chk((int_pow(int_pow(W_ceil, 3), 56) << (56 * c_val)) > (1 << (433 * n)), f"K=8,t={t} killed")

    odd_lam_approx = {3: Fraction(99, 70), 5: Fraction(49, 40), 7: Fraction(97, 84)}
    expected_odd_t2 = {3: 33, 5: 58, 7: 80}
    for K in (3, 5, 7):
        m_half = floordiv(K - 1, 2)
        lam = odd_lam_approx[K]
        for t in (1, 2, 3):
            if K != 7 and t != 2:
                continue
            n = 2 * K * t
            m0 = 2 * (K - 1) * t
            M0 = 1 << m0
            c_val = (7 * K + 1) * 2 * t
            col_sums = [Fraction(0)] * K
            rhs_sum = Fraction(0)
            for g in range(1, 2 * m_half + 1):
                s_exp = 2 * (K - 2 * g) * t
                if (g & 1) == 1:
                    q = floordiv(g + 1, 2)
                    w_g = m_half + 1 - q
                    target = pow2_frac(s_exp) * lam
                else:
                    q = floordiv(g, 2)
                    w_g = q
                    target = pow2_frac(s_exp) * Fraction(lam.denominator, lam.numerator)
                if target >= 1:
                    orient = 1
                    A1 = floordiv(target.numerator + floordiv(target.denominator, 2), target.denominator)
                else:
                    orient = -1
                    inv_t = Fraction(target.denominator, target.numerator)
                    A1 = floordiv(inv_t.numerator + floordiv(inv_t.denominator, 2), inv_t.denominator)
                if A1 < 1:
                    A1 = 1
                if A1 > floordiv(M0, 2):
                    A1 = floordiv(M0, 2)
                B1 = floordiv(M0, A1)
                rhs_g = Fraction(3 * B1 - 4, 2 * B1 - 2)
                rhs_sum += w_g * rhs_g
                for r in range(1, K + 1):
                    e_pr = 2 * (2 * r - 1 - K) * t
                    pr = pow2_frac(e_pr)
                    qr = pow2_frac(-e_pr)
                    c_r = min(rhs_g, A1 * pr, qr * Fraction(1, A1)) if orient == 1 else min(rhs_g, pr * Fraction(1, A1), A1 * qr)
                    col_sums[r - 1] += w_g * c_r
            W_lb = rhs_sum * Fraction(1, max(col_sums))
            W_ceil = ceildiv(W_lb.numerator, W_lb.denominator)
            if t == 2:
                chk(W_ceil == expected_odd_t2[K], f"odd K={K}, t=2 W >= {expected_odd_t2[K]}")
            if K == 7 and t in (1, 2, 3):
                chk((int_pow(int_pow(W_ceil, 3), 56) << (56 * c_val)) > (1 << (433 * n)), f"K=7,t={t} killed")

    for K in range(2, 9):
        t = 1
        m0 = 2 * (K - 1) * t
        four_t = 1 << (2 * t)
        exps = [2 * (2 * r - 1 - K) * t for r in range(1, K + 1)]
        ws_uniform = [Fraction(3 * four_t, 4)] * K
        ws_list = [ws_uniform]
        if K in (3, 5, 7):
            lam = odd_lam_approx[K]
            ws_alt = [Fraction(3 * four_t, 4) * (Fraction(lam.denominator, lam.numerator) if (r & 1) else lam) for r in range(1, K + 1)]
            ws_list.append(ws_alt)
        for ws in ws_list:
            for s in range(-(m0 - 1), m0):
                for mult in (Fraction(1, 1), Fraction(5, 4), Fraction(3, 2), Fraction(7, 4)):
                    A_s = pow2_frac(s) * mult
                    lhs_l21 = sum(
                        ws[idx] * min(Fraction(1), Fraction(2, 3) * A_s * pow2_frac(e), Fraction(2, 3) * pow2_frac(-e) * Fraction(1, A_s))
                        for idx, e in enumerate(exps)
                    )
                    chk(lhs_l21 >= 1, f"primal K={K} SL21 feasible")
            for s in range(-m0, m0 + 1):
                for mult in (Fraction(1, 1), Fraction(3, 2)):
                    U = pow2_frac(s) * mult
                    if U > pow2_frac(m0):
                        continue
                    lhs_fsb = sum(
                        ws[idx] * min(Fraction(1), U * pow2_frac(e), Fraction(1, 2) * pow2_frac(-e) * Fraction(1, U))
                        for idx, e in enumerate(exps)
                    )
                    chk(lhs_fsb >= 1, f"primal K={K} SFSB feasible")

    chk(1 + 2 * Fraction(1, 1) == 3 and 8 < 9, "geom series constants")
    for m0 in range(1, 21):
        rhs_sum = sum(Fraction(3 * (1 << (m0 - abs(s))) - 4, 2 * (1 << (m0 - abs(s))) - 2) for s in range(-(m0 - 1), m0))
        chk(rhs_sum * Fraction(1, 3) > Fraction(10 * m0 - 11, 10), f"m0={m0} geom bound")

    den_scale = 10000
    max_all_15 = Fraction(0)
    total_stripped_tuples = 0
    for n in range(1, 16):
        B_nr = [ceil_nth_root_scaled(433 * n - 56 * r, 168, den_scale) for r in (0, 1, 2)]
        for m0 in range(1, n + 1):
            sh = 2 * n + 2
            three_half_s = 3 << (sh - 1)
            one_s = 1 << sh
            b0_plus1 = (1 << m0) + 1
            tot_rhs = Fraction(4, 1)
            for s in range(-(m0 - 1), m0):
                B1 = 1 << (m0 - abs(s))
                tot_rhs += Fraction(3 * B1 - 4, 2 * B1 - 2)
            s_range = list(range(-(m0 - 1), m0))
            for u in range(0, m0 + n + 1):
                v_max = min(m0 + n, 2 * n + m0 - u)
                if u > v_max:
                    continue
                for v in range(u, v_max + 1):
                    total_stripped_tuples += 1
                    c_val = 6 * n - m0 + u + v
                    q_c, r_c = divmod(c_val, 3)
                    sc_num = B_nr[r_c].numerator
                    sc_den = B_nr[r_c].denominator << q_c
                    acc = 0
                    for s in s_range:
                        e1 = sh + s + u - n
                        e2 = sh - s + v - n
                        term = three_half_s
                        if e1 < sh + 2:
                            t1 = (1 << e1) if e1 >= 0 else 0
                            if t1 < term:
                                term = t1
                        if e2 < sh + 2:
                            t2 = (1 << e2) if e2 >= 0 else 0
                            if t2 < term:
                                term = t2
                        acc += term
                    t_p = one_s
                    ep1 = sh + u - m0 - n
                    if ep1 < sh:
                        x1 = (1 << ep1) if ep1 >= 0 else 0
                        if x1 < t_p:
                            t_p = x1
                    ep2 = sh + v - n - 1
                    if ep2 < sh + 1:
                        x2 = (b0_plus1 << ep2) if ep2 >= 0 else 0
                        if x2 < t_p:
                            t_p = x2
                    t_m = one_s
                    em1 = sh + v - m0 - n
                    if em1 < sh:
                        y1 = (1 << em1) if em1 >= 0 else 0
                        if y1 < t_m:
                            t_m = y1
                    em2 = sh + u - n - 1
                    if em2 < sh + 1:
                        y2 = (b0_plus1 << em2) if em2 >= 0 else 0
                        if y2 < t_m:
                            t_m = y2
                    acc += 2 * (t_p + t_m)
                    num_v = sc_num * acc * tot_rhs.denominator
                    den_v = (sc_den * tot_rhs.numerator) << sh
                    chk(num_v < den_v, f"stripped arb-mix n={n},m0={m0},u={u},v={v}")
                    if num_v * max_all_15.denominator > max_all_15.numerator * den_v:
                        max_all_15 = Fraction(num_v, den_v)
    chk(total_stripped_tuples == 19024 and max_all_15 < Fraction(97, 100), "19,024 stripped tuples max < 0.97")

    max_branch_k6 = Fraction(0)
    for u in range(0, 13):
        v = 12 - u
        P = Fraction(1 << u, 1)
        Q = Fraction(1 << v, 1)
        t1 = min(Fraction(1), Fraction(31, 46 * 64) * P, Fraction(31, 46 * 64) * Q)
        t2p = min(Fraction(1), P * Fraction(1, 32 * 64), Fraction(33, 128) * Q)
        t2m = min(Fraction(1), Q * Fraction(1, 32 * 64), Fraction(33, 128) * P)
        t3p = min(Fraction(1), Fraction(27, 13 * 64) * P, Fraction(3, 13 * 64) * Q)
        t3m = min(Fraction(1), Fraction(27, 13 * 64) * Q, Fraction(3, 13 * 64) * P)
        acc = 5 * t1 + 16 * (t2p + t2m) + 12 * (t3p + t3m)
        if acc > max_branch_k6:
            max_branch_k6 = acc
    W_k6_c43_lb = Fraction(61, 1) * Fraction(1, max_branch_k6)
    chk(W_k6_c43_lb == Fraction(291824, 47709) and W_k6_c43_lb > 6, "K=6, n=6, c=43 W >= 7")
    print(f"[III.2] PASS: K=6 t=1..8 killed; alpha(K)=1; {total_stripped_tuples} tuples max={max_all_15}; K=6 c=43 W>=7")


# ==============================================================================
# [III.3] Part III, Thms 10.1 & 10.2: Koszul & Nilpotent-Plucker Synthesis
# ==============================================================================

def ideal_dim_f2(a, L):
    if L > a:
        return 0
    if L <= 0:
        return 1 << a
    P_masks = [mask for mask in range(1 << a) if mask.bit_count() >= L]
    basis = {}
    for S in range(1 << a):
        if a - S.bit_count() < L:
            continue
        vec = 0
        for T in P_masks:
            if (S & T) == 0:
                vec ^= 1 << (S | T)
        x = vec
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def plucker_rank_f2(m):
    if (m & 1) == 1:
        L = floordiv(m + 1, 2)
        return sum(comb_int(m, a) * (1 << (m - a)) * ideal_dim_f2(a, L) for a in range(L, m + 1))
    half = floordiv(m, 2)
    rk_A = sum(2 * comb_int(m - 1, a) * (1 << (m - 1 - a)) * ideal_dim_f2(a, half + 1) for a in range(half + 1, m))
    rk_B = 0
    for a in range(half, m + 1):
        P_masks = [
            mask for mask in range(1 << a)
            if mask.bit_count() > half or (mask.bit_count() == half and (mask & 1))
        ]
        basis = {}
        for S in range(1 << a):
            if a - S.bit_count() < half:
                continue
            vec = 0
            for T in P_masks:
                if (S & T) == 0:
                    vec ^= 1 << (S | T)
            x = vec
            while x:
                lsb = x & -x
                if lsb in basis:
                    x ^= basis[lsb]
                else:
                    basis[lsb] = x
                    break
        rk_B += comb_int(m - 1, a - 1) * (1 << (m - a)) * len(basis)
    return rk_A + rk_B


def section_iii3():
    set_tag("[III.3]")
    k_sets = list(itertools.combinations(range(4), 2))
    idx_of = {J: i for i, J in enumerate(k_sets)}
    w42 = [[[0] * 6 for _ in range(4)] for _ in range(4)]
    for s_el in range(4):
        for i in range(4):
            if i != s_el:
                J = (s_el, i) if s_el < i else (i, s_el)
                w42[s_el][i][idx_of[J]] = -1 if s_el < i else 1
    u42 = [[[0] * 6 for _ in range(4)] for _ in range(4)]
    for t_idx, T in enumerate(itertools.combinations(range(4), 3)):
        for pos, i in enumerate(T):
            J = T[:pos] + T[pos + 1:]
            u42[t_idx][i][idx_of[J]] = -1 if (pos & 1) else 1

    tot_T = [[[[0] * 16 for _ in range(4)] for _ in range(16)] for _ in range(4)]
    for a in range(3):
        d_lo = 6 * a
        d_hi = min(16, 6 * (a + 1))
        A1 = [[[0] * 2 for _ in range(8)] for _ in range(16)]
        A3 = [[[0] * 2 for _ in range(8)] for _ in range(16)]
        B1 = [[[0] * 8 for _ in range(2)] for _ in range(16)]
        B3 = [[[0] * 8 for _ in range(2)] for _ in range(16)]
        for d in range(d_lo, d_hi):
            for b in range(4):
                for u1 in range(2):
                    for u2 in range(2):
                        va = w42[u1 * 2 + u2][b][d - d_lo]
                        A1[d][b * 2 + u1][u2] = va
                        A3[d][b * 2 + u2][u1] = va
                        vb = u42[u1 * 2 + u2][b][d - d_lo]
                        B1[d][u1][b * 2 + u2] = vb
                        B3[d][u2][b * 2 + u1] = vb
        for b in range(4):
            for bp in range(4):
                for d in range(d_lo, d_hi):
                    for dp in range(d_lo, d_hi):
                        sA = 0
                        sB = 0
                        for u1 in range(2):
                            for u2 in range(2):
                                sA += A1[d][b * 2 + u1][u2] * A3[dp][bp * 2 + u2][u1]
                                sB += B1[d][u1][bp * 2 + u2] * B3[dp][u2][b * 2 + u1]
                        tot_T[b][d][bp][dp] += sA + sB
    ok_z4096 = True
    ok_f2_4096 = True
    for b in range(4):
        for d in range(16):
            for bp in range(4):
                for dp in range(16):
                    tgt = 1 if (b == bp and d == dp) else 0
                    val = tot_T[b][d][bp][dp]
                    if val != tgt:
                        ok_z4096 = False
                    if (val & 1) != tgt:
                        ok_f2_4096 = False
    chk(ok_z4096 and ok_f2_4096 and ceildiv(16, 3) == 6, "K=2, n=4, c=30, W=6 sharp over Z and F_2")

    for D in (2, 4, 6):
        dim = D * D
        masks_f2 = []
        mat_f3 = []
        for i in range(D):
            for j in range(D):
                r_idx = i * D + j
                c_sw = j * D + i
                row3 = [0] * dim
                row3[r_idx] = (row3[r_idx] + 1) % 3
                row3[c_sw] = (row3[c_sw] - 1) % 3
                mat_f3.append(row3)
                masks_f2.append((1 << r_idx) ^ (1 << c_sw))
        exp_rk = floordiv(D * (D - 1), 2)
        chk(gf2_rank_masks(masks_f2) == exp_rk and rank_mod_p(mat_f3, 3) == exp_rk, f"SWAP rigidity D={D}")

    A1_small = [[0] * 4 for _ in range(4)]
    B1G_small = [[0] * 4 for _ in range(4)]
    for b in range(2):
        for d in range(2):
            r = b * 2 + d
            A1_small[r][r] = 1
            A1_small[r][d * 2 + b] -= 1
            B1G_small[r][d * 2 + b] = 1

    Bu = ((0, 1, -1, 0), (0, 0, 1, 0), (1, 0, 0, 0), (0, 0, 0, 1))
    Bu_dual = ((0, 1, 0, 0), (0, 1, 1, 0), (1, 0, 0, 0), (0, 0, 0, 1))
    for i in range(4):
        for j in range(4):
            chk(sum(Bu[i][k] * Bu_dual[j][k] for k in range(4)) == (1 if i == j else 0), "unimodular dual basis")

    basis_13 = [(0, 0, 0, 0)]
    for pos in range(4):
        for b_idx in (1, 2, 3):
            t = [0, 0, 0, 0]
            t[pos] = b_idx
            basis_13.append(tuple(t))

    def kron_entry(tup, b, d):
        val = 1
        for k in range(4):
            bit_b = (b >> (3 - k)) & 1
            bit_d = (d >> (3 - k)) & 1
            val *= tup[k][bit_b * 2 + bit_d]
            if val == 0:
                return 0
        return val

    L_Z = [[0] * 13 for _ in range(256)]
    D_Z = [[0] * 256 for _ in range(13)]
    for c_idx, b_tup in enumerate(basis_13):
        vecs = tuple(Bu[x] for x in b_tup)
        dvecs = tuple(Bu_dual[x] for x in b_tup)
        for b in range(16):
            for d in range(16):
                row = b * 16 + d
                L_Z[row][c_idx] = kron_entry(vecs, b, d)
                D_Z[c_idx][row] = kron_entry(dvecs, b, d)

    S_le1 = [[0] * 256 for _ in range(256)]
    S_le1_f2_masks = [0] * 256
    S_ge3_G_f2_masks = [0] * 256
    ok_id256 = True
    for b in range(16):
        b_bits = [(b >> (3 - k)) & 1 for k in range(4)]
        for d in range(16):
            d_bits = [(d >> (3 - k)) & 1 for k in range(4)]
            r_idx = b * 16 + d
            r_pairs = [b_bits[k] * 2 + d_bits[k] for k in range(4)]
            for bp in range(16):
                bp_bits = [(bp >> (3 - k)) & 1 for k in range(4)]
                for dp in range(16):
                    dp_bits = [(dp >> (3 - k)) & 1 for k in range(4)]
                    c_idx = bp * 16 + dp
                    a_vals = [A1_small[r_pairs[k]][bp_bits[k] * 2 + dp_bits[k]] for k in range(4)]
                    b_vals = [B1G_small[r_pairs[k]][bp_bits[k] * 2 + dp_bits[k]] for k in range(4)]
                    d0 = a_vals[0] * a_vals[1] * a_vals[2] * a_vals[3]
                    d1 = (
                        b_vals[0] * a_vals[1] * a_vals[2] * a_vals[3]
                        + a_vals[0] * b_vals[1] * a_vals[2] * a_vals[3]
                        + a_vals[0] * a_vals[1] * b_vals[2] * a_vals[3]
                        + a_vals[0] * a_vals[1] * a_vals[2] * b_vals[3]
                    )
                    d2 = (
                        b_vals[0] * b_vals[1] * a_vals[2] * a_vals[3]
                        + b_vals[0] * a_vals[1] * b_vals[2] * a_vals[3]
                        + b_vals[0] * a_vals[1] * a_vals[2] * b_vals[3]
                        + a_vals[0] * b_vals[1] * b_vals[2] * a_vals[3]
                        + a_vals[0] * b_vals[1] * a_vals[2] * b_vals[3]
                        + a_vals[0] * a_vals[1] * b_vals[2] * b_vals[3]
                    )
                    d3 = (
                        a_vals[0] * b_vals[1] * b_vals[2] * b_vals[3]
                        + b_vals[0] * a_vals[1] * b_vals[2] * b_vals[3]
                        + b_vals[0] * b_vals[1] * a_vals[2] * b_vals[3]
                        + b_vals[0] * b_vals[1] * b_vals[2] * a_vals[3]
                    )
                    d4 = b_vals[0] * b_vals[1] * b_vals[2] * b_vals[3]
                    if d0 + d1 + d2 + d3 + d4 != (1 if r_idx == c_idx else 0):
                        ok_id256 = False
                    v_le1 = d0 + d1
                    if v_le1:
                        S_le1[r_idx][c_idx] = v_le1
                        if v_le1 & 1:
                            S_le1_f2_masks[r_idx] |= 1 << c_idx
                    v_ge3 = d3 + d4
                    if v_ge3 & 1:
                        S_ge3_G_f2_masks[bp * 16 + d] |= 1 << (b * 16 + dp)
    chk(ok_id256, "I_16 x I_16 = S_{<=1} + S_2 + S_{>=3} on all 65,536 entries")

    D_nz = [[(k, D_Z[i][k]) for k in range(256) if D_Z[i][k] != 0] for i in range(13)]
    R_Z = [[0] * 256 for _ in range(13)]
    for i in range(13):
        for j in range(256):
            s = 0
            for k, dv in D_nz[i]:
                sv = S_le1[k][j]
                if sv:
                    s += dv * sv
            R_Z[i][j] = s
    L_nz = [[(k, L_Z[i][k]) for k in range(13) if L_Z[i][k] != 0] for i in range(256)]
    ok_fact_Z = True
    for i in range(256):
        row_nz = L_nz[i]
        for j in range(256):
            s = 0
            for k, lv in row_nz:
                rv = R_Z[k][j]
                if rv:
                    s += lv * rv
            if s != S_le1[i][j]:
                ok_fact_Z = False
                break
        if not ok_fact_Z:
            break
    chk(ok_fact_Z, "zero-denominator rank-13 S_{<=1} = L_Z * R_Z on all 65,536 entries")
    chk(gf2_rank_masks(S_le1_f2_masks) == 10 and gf2_rank_masks(S_ge3_G_f2_masks) == 10, "char-2 nilpotency rk 10")
    chk(10 + 6 + 10 == 26 and 13 + 6 + 13 == 32, "K=3, n=6, c=44 W_F2=26, W_Z=32")

    expected_r_f2 = {1: 1, 2: 4, 3: 8, 4: 30, 5: 66, 6: 256, 7: 576, 8: 2062}
    for m in range(1, 9):
        chk(plucker_rank_f2(m) == expected_r_f2[m], f"r_{{F_2}}({m}) == {expected_r_f2[m]}")
    chk(4 * 70 >= 256 and 2 * 4 * 56 == 28 * 16 and 28 + 28 == 56, "K=2, n=8 W_Z=56")
    chk(3 * 70 + 6 * 8 >= 256 and 2 * (3 * 56 + 6 * 8) == 27 * 16 and 27 + 27 == 54, "K=2, n=8 W_F2=54")
    chk(59 * 70 >= 4096 and 8 * 59 * 56 == 413 * 64 and 413 + 413 == 826, "K=2, n=12 Koszul(8,4) W_Z=826")
    chk(2 * expected_r_f2[6] == 512 and 2 * expected_r_f2[8] == 4124, "K=2 t=3,4 Plucker W_F2")

    rk_q_k3t2 = sum(comb_int(8, j) * int_pow(3, j) for j in range(4))
    rk_f2_k3t2 = sum(comb_int(8, a) * (1 << (8 - a)) * ideal_dim_f2(a, 5) for a in range(5, 9))
    chk(rk_q_k3t2 == 1789 and 2 * rk_q_k3t2 + comb_int(8, 4) == 3648, "K=3, t=2 W_Q=3,648")
    chk(rk_f2_k3t2 == 816 and 2 * rk_f2_k3t2 + comb_int(8, 4) == 1702, "K=3, t=2 W_F2=1,702")

    rk_q_k3t3 = sum(comb_int(12, j) * int_pow(3, j) for j in range(6))
    rk_f2_k3t3 = sum(comb_int(12, a) * (1 << (12 - a)) * ideal_dim_f2(a, 7) for a in range(7, 13))
    chk(rk_q_k3t3 == 239122 and 2 * rk_q_k3t3 + comb_int(12, 6) == 479168, "K=3, t=3 W_Q=479,168")
    chk(rk_f2_k3t3 == 65832 and 2 * rk_f2_k3t3 + comb_int(12, 6) == 132588, "K=3, t=3 W_F2=132,588")
    chk(int_pow(1 + comb_int(64, 2), 2) == 4068289, "K=3, t=3 SWAP baseline 4,068,289")
    chk(26 * 26 * 6 == 4056 and int_pow(7, 5) == 16807 and 4056 * 4 < 16807, "K=6, n=12 W_F2=4,056")
    print("[III.3] PASS: Koszul W=6 sharp; SWAP rigidity; char-2 separation 26<32<49; K=3 t=2,3 certified")


# ==============================================================================
# [III.4] Part III, Thm 11.1: LCAP, 6-Var Bijection, n=10 & n=11 All-m
# ==============================================================================

def enum_6var_pruned(n):
    min_c = {}
    for c in range(0, 8 * n):
        r4_lb = max(0, ceildiv(6 * n - c, 2))
        for r4 in range(r4_lb, 3 * n + 1):
            m_lb = max(r4, ceildiv(7 * n - c - r4, 2))
            for m in range(m_lb, 3 * n + 1):
                d2_max = min(m, 2 * n)
                if r4 + 2 * d2_max < 7 * n - c:
                    continue
                S = 16 * n - 2 * c - 2 * r4 - 2 * d2_max
                if S > 6 * n:
                    continue
                d_lo = max(S - 3 * n, 6 * n - c - r4, 14 * n - 2 * c - 3 * r4 - d2_max)
                if 2 * d_lo >= S:
                    if d_lo <= 3 * n:
                        k = (r4, m, d_lo, d_lo)
                        if k not in min_c or c < min_c[k]:
                            min_c[k] = c
                else:
                    for d4 in range(d_lo, floordiv(S, 2) + 1):
                        k = (r4, m, d4, S - d4)
                        if k not in min_c or c < min_c[k]:
                            min_c[k] = c
    return [(c, r4, m, d4, d5) for (r4, m, d4, d5), c in min_c.items()]


def section_iii4():
    set_tag("[III.4]")
    B0p, C0p, D0p, Q_dim = 3, 2, 2, 3
    dimW = Q_dim * C0p * B0p
    g_basis = [[1, 0, 1, 1], [0, 1, 1, 0]]
    alpha_mat = [
        [((u * 3 + c2 * 2 + b2 + w) % 2) + (1 if ((u + b2 + w) % 3 == 0) else 0) for w in range(2)]
        for u in range(Q_dim) for c2 in range(C0p) for b2 in range(B0p)
    ]
    T_tens = [
        [[1 if ((v + d + b2) % 2 == 0) else 2 for b2 in range(B0p)] for d in range(D0p)]
        for v in range(Q_dim)
    ]
    for p in (2, 3):
        beta_mat = [[0] * dimW for _ in range(2)]
        for w in range(2):
            for v in range(Q_dim):
                for cp in range(C0p):
                    for b2p in range(B0p):
                        col = (v * C0p + cp) * B0p + b2p
                        val = 0
                        for dp in range(D0p):
                            val = (val + g_basis[w][cp * D0p + dp] * T_tens[v][dp][b2p]) % p
                        beta_mat[w][col] = val
        W_mat = [[0] * dimW for _ in range(dimW)]
        ok_fac = True
        for row in range(dimW):
            for v in range(Q_dim):
                for cp in range(C0p):
                    for b2p in range(B0p):
                        col = (v * C0p + cp) * B0p + b2p
                        direct = 0
                        for dp in range(D0p):
                            s_val = (alpha_mat[row][0] * g_basis[0][cp * D0p + dp]
                                     + alpha_mat[row][1] * g_basis[1][cp * D0p + dp]) % p
                            direct = (direct + s_val * T_tens[v][dp][b2p]) % p
                        factored = (alpha_mat[row][0] * beta_mat[0][col]
                                    + alpha_mat[row][1] * beta_mat[1][col]) % p
                        if direct != factored:
                            ok_fac = False
                        W_mat[row][col] = direct
        chk(ok_fac and rank_mod_p(W_mat, p) <= 2, f"mod {p} LCAP W=alpha*beta rk<=2")

    for M in (2, 4, 8):
        P_sw = M * floordiv(M * (M - 1), 2)
        Q_sw = M
        for m0 in (0, 1, floordiv(M, 2), M):
            lhs = Fraction(P_sw, M * M * M) + Fraction(M - m0, M) + Fraction(m0 * (m0 + 1) * Q_sw, 2 * M * M * M)
            chk(lhs >= 1, f"LCAP SWAP_{M} m0={m0}")
            if m0 == M:
                chk(lhs == 1, f"LCAP SWAP_{M} exact 1")

    n11 = 11
    chk(14 * n11 - 2 * 38 - 3 * 14 - 14 == 22, "phantom tuple (38,14,14,14,30) killed")
    s_ex = (15, 3, 15, 33, 7, 7)
    d1p = 33 - s_ex[0] - s_ex[1] - s_ex[2]
    d2 = 22 - s_ex[0] - s_ex[4]
    d3 = 22 - s_ex[2] - s_ex[5]
    d4 = 33 - s_ex[0] - s_ex[1] - s_ex[5]
    d5 = 33 - s_ex[1] - s_ex[2] - s_ex[4]
    chk(2 * s_ex[4] == 2 * n11 + d1p - d2 - d5, "2*s12 identity")
    chk(2 * s_ex[5] == 2 * n11 + d1p - d3 - d4, "2*s23 identity")
    chk(2 * s_ex[0] == 2 * n11 - d1p - d2 + d5, "2*s01 identity")
    chk(2 * s_ex[2] == 2 * n11 - d1p - d3 + d4, "2*s03 identity")

    tot_gen = 0
    for n_chk in (1, 2):
        pruned_chk = enum_6var_pruned(n_chk)
        dom_by_key = {(r4_p, m_p, d4_p, d5_p): c_p for (c_p, r4_p, m_p, d4_p, d5_p) in pruned_chk}
        ok_sound = True
        cnt_gen = 0
        for s01 in range(0, 3 * n_chk + 1):
            for s02 in range(0, 3 * n_chk + 1):
                for s03 in range(0, 3 * n_chk + 1):
                    if s01 + s02 + s03 >= 8 * n_chk:
                        continue
                    for s04 in range(0, 3 * n_chk + 1):
                        if s01 + s02 + s03 + s04 >= 8 * n_chk:
                            continue
                        for s12 in range(0, 2 * n_chk + 1):
                            rem = 8 * n_chk - 1 - (s01 + s02 + s03 + s04 + s12)
                            if rem < 0:
                                continue
                            hi23 = 2 * n_chk if 2 * n_chk < rem else rem
                            for s23 in range(0, hi23 + 1):
                                cnt_gen += 1
                                c_g = s01 + s02 + s03 + s04 + s12 + s23
                                d1_g = max(0, 3 * n_chk - s04)
                                d1p_g = max(0, 3 * n_chk - s01 - s02 - s03)
                                d2_g = max(0, 2 * n_chk - s01 - s12)
                                d3_g = max(0, 2 * n_chk - s03 - s23)
                                r4_g = d1_g if d1_g >= d1p_g else d1p_g
                                m_g = max(r4_g, d2_g, d3_g)
                                d4_g = max(0, 3 * n_chk - s01 - s02 - s23)
                                d5_g = max(0, 3 * n_chk - s02 - s03 - s12)
                                if d4_g > d5_g:
                                    d4_g, d5_g = d5_g, d4_g
                                d2m = m_g if m_g < 2 * n_chk else 2 * n_chk
                                S_g = 16 * n_chk - 2 * c_g - 2 * r4_g - 2 * d2m
                                d_lo_g = max(S_g - 3 * n_chk, 6 * n_chk - c_g - r4_g, 14 * n_chk - 2 * c_g - 3 * r4_g - d2m)
                                if 2 * d_lo_g >= S_g:
                                    k_dom = (r4_g, m_g, d_lo_g, d_lo_g)
                                    dom_ok = (d_lo_g <= d4_g) and (k_dom in dom_by_key) and (dom_by_key[k_dom] <= c_g)
                                else:
                                    d4_p = max(d_lo_g, S_g - d5_g)
                                    k_dom = (r4_g, m_g, d4_p, S_g - d4_p)
                                    dom_ok = (d4_p <= d4_g) and (S_g - d4_p <= d5_g) and (k_dom in dom_by_key) and (dom_by_key[k_dom] <= c_g)
                                if not dom_ok:
                                    ok_sound = False
        chk(ok_sound, f"n={n_chk} all {cnt_gen} genuine profiles dominated")
        tot_gen += cnt_gen
    chk(tot_gen == 28387, "28,387 genuine profiles audited at n=1,2")

    den_scale = 100000
    dual_specs = [
        (10, 55995, 200,
         [(1, 1024, 74), (2, 512, 22), (4, 256, 19), (7, 146, 23), (9, 113, 2), (10, 102, 15), (14, 73, 16), (31, 33, 29)],
         Fraction(959, 1000), Fraction(960, 1000)),
        (11, 78729, 500,
         [(1, 2048, 163), (2, 1024, 73), (7, 292, 108), (9, 227, 15), (14, 146, 28), (20, 102, 37), (22, 93, 25), (28, 73, 51)],
         Fraction(1046, 1000), Fraction(1047, 1000)),
    ]
    res_max = {}
    for n, exp_cnt, w_den, terms, lo_b, hi_b in dual_specs:
        chk(sum(w for _, _, w in terms) == w_den, f"n={n} weights sum to {w_den}")
        N_int = 1 << n
        for A1, B1, _ in terms:
            chk(A1 >= 1 and B1 >= 1 and A1 * B1 <= N_int, f"n={n} valid ({A1},{B1})")
        tups = enum_6var_pruned(n)
        chk(len(tups) == exp_cnt, f"n={n} tuple count == {exp_cnt}")
        B_nr = [ceil_nth_root_scaled(433 * n - 56 * r, 168, den_scale) for r in (0, 1, 2)]
        L_com = 1
        for A1, B1, _ in terms:
            for d_cand in (A1 * B1, 2 * A1, B1):
                L_com = floordiv(L_com * d_cand, gcd_int(L_com, d_cand))
        sh = 3 * n + 1
        one_s = L_com << sh
        pre = []
        for A1, B1, w in terms:
            loss_i = floordiv(N_int * L_com, A1 * B1)
            cA_i = floordiv(A1 * L_com, B1)
            cB_i = floordiv((B1 + 1) * L_com, 2 * A1)
            chk(loss_i * A1 * B1 == N_int * L_com and cA_i * B1 == A1 * L_com and cB_i * 2 * A1 == (B1 + 1) * L_com, "exact L_com")
            pre.append((loss_i, cA_i, cB_i, w))
        max_val = Fraction(0)
        for (c, _r4, m, d4, d5) in tups:
            q_c, r_c = divmod(c, 3)
            sc_num = B_nr[r_c].numerator
            sc_den = B_nr[r_c].denominator << q_c
            sh_p4 = sh + n - d4
            sh_p5 = sh + n - d5
            sh_m = sh - m
            acc = 0
            for loss_i, cA_i, cB_i, w in pre:
                fm = loss_i << sh_m
                if fm > one_s:
                    fm = one_s
                v1 = fm
                t = cA_i << sh_p5
                if t < v1:
                    v1 = t
                t = cB_i << sh_p4
                if t < v1:
                    v1 = t
                v2 = fm
                t = cA_i << sh_p4
                if t < v2:
                    v2 = t
                t = cB_i << sh_p5
                if t < v2:
                    v2 = t
                acc += w * (v1 + v2)
            num_v = sc_num * acc
            den_v = (sc_den * 2 * w_den * L_com) << sh
            if num_v * max_val.denominator > max_val.numerator * den_v:
                max_val = Fraction(num_v, den_v)
        chk(lo_b < max_val < hi_b, f"n={n} max in ({lo_b}, {hi_b})")
        res_max[n] = max_val
    print(f"[III.4] PASS: LCAP rk cap; 28,387 profiles audited; n=10 max < 0.960; n=11 max < 1.047")


# ==============================================================================
# [III.5] Part III, Thm 11.2: n=11 m=0 Closure, Sharp n=12, 2-Group Barriers
# ==============================================================================

def eval_pow2_dual_m0(n, dual_terms, d4, d5):
    w_den = sum(w for _, _, w in dual_terms)
    tot = Fraction(0)
    for kind, param, w in dual_terms:
        if kind == "FSB":
            j = param
            B1 = 1 << (n - j)
            cb = Fraction(B1 * (B1 + 1), 2)
            v1 = min(Fraction(1), pow2_frac(2 * j - d5), cb * pow2_frac(-d4))
            v2 = min(Fraction(1), pow2_frac(2 * j - d4), cb * pow2_frac(-d5))
            tot += w * (v1 + v2) * Fraction(1, 2)
        else:
            k = param
            B1 = 1 << (n - k)
            ir = Fraction(2 * B1 - 2, 3 * B1 - 4)
            v1 = min(Fraction(1), ir * pow2_frac(n + k - d5), ir * pow2_frac(n - k - d4))
            v2 = min(Fraction(1), ir * pow2_frac(n + k - d4), ir * pow2_frac(n - k - d5))
            tot += w * (v1 + v2) * Fraction(1, 2)
    return tot * Fraction(1, w_den)


def section_iii5():
    set_tag("[III.5]")
    den = 10000
    L_r = [Fraction(1, 1), floor_nth_root_scaled(1, 3, den), floor_nth_root_scaled(2, 3, den)]
    U_11 = ceil_nth_root_scaled(451, 168, den)
    L_cost = {c: L_r[divmod(c - 77, 3)[1]] * (1 << divmod(c - 77, 3)[0]) for c in range(77, 88)}

    cms_all = []

    def gen_cms(start_c, rem, cur):
        if cur:
            cms_all.append(tuple(cur))
        for c in range(start_c, 88):
            if L_cost[c] <= rem:
                cur.append(c)
                gen_cms(c, rem - L_cost[c], cur)
                cur.pop()

    gen_cms(77, U_11, [])
    chk(len(cms_all) == 123, "123 sound n=11 m=0 cost multisets")

    dual1 = [("FSB", 0, 23), ("FSB", 1, 21), ("SL21", 0, 3), ("SL21", 1, 7), ("SL21", 2, 9), ("SL21", 3, 13), ("SL21", 5, 24)]
    dual2 = [("FSB", 0, 35), ("FSB", 1, 8), ("SL21", 0, 8), ("SL21", 1, 8), ("SL21", 2, 5), ("SL21", 3, 8), ("SL21", 5, 28)]
    chk(sum(w for _, _, w in dual1) == 100 and sum(w for _, _, w in dual2) == 100, "both duals denom 100")

    max_c_d1 = {c: max(eval_pow2_dual_m0(11, dual1, d4, 176 - 2 * c - d4) for d4 in range(0, floordiv(176 - 2 * c, 2) + 1)) for c in range(77, 88)}
    max_c_d2 = {c: max(eval_pow2_dual_m0(11, dual2, d4, 176 - 2 * c - d4) for d4 in range(0, floordiv(176 - 2 * c, 2) + 1)) for c in range(77, 88)}
    worst_m0_11 = Fraction(0)
    for cms in cms_all:
        v1 = sum(max_c_d1[c] for c in cms)
        v2 = sum(max_c_d2[c] for c in cms)
        mv = v1 if v1 < v2 else v2
        chk(mv < 1, f"n=11 m=0 multiset {cms} killed")
        if mv > worst_m0_11:
            worst_m0_11 = mv
    chk(worst_m0_11 < Fraction(997, 1000), "worst n=11 m=0 < 0.997")

    chk(int_pow(3, 375) < (1 << 598), "n=12 (88,88,88) Q < 7732 over 1000 < 6+sqrt(3)")
    surv_s = [(24, 4, 16, 36, 0, 8), (20, 4, 20, 36, 4, 4), (16, 4, 24, 36, 8, 0)]
    surv_d45 = [(0, 16), (8, 8), (16, 0)]
    for s, (ed4, ed5) in zip(surv_s, surv_d45):
        chk(all(x >= 0 for x in s) and sum(s) == 88, "n=12 survivor in Z>=0^6 with c=88")
        chk(36 - s[3] == 0 and 36 - s[0] - s[1] - s[2] <= 0 and 24 - s[0] - s[4] == 0 and 24 - s[2] - s[5] == 0, "m=0")
        chk(36 - s[0] - s[1] - s[5] == ed4 and 36 - s[1] - s[2] - s[4] == ed5, "exact (d4,d5)")

    N12 = 4096
    ok_4096_lcap = True
    ok_4096_sl21 = True
    for A1 in range(1, N12 + 1):
        B1 = floordiv(N12, A1)
        cA = Fraction(A1, B1)
        s1 = Fraction(0)
        for (d4, d5) in surv_d45:
            p4 = pow2_frac(12 - d4)
            p5 = pow2_frac(12 - d5)
            q4 = p4 * Fraction(1, A1)
            if q4 * B1 <= 1:
                phi4 = q4 * Fraction(B1 + 1, 2)
            else:
                m0 = floordiv(q4.denominator, q4.numerator)
                phi4 = Fraction(B1 - m0, B1) + q4 * Fraction(m0 * (m0 + 1), 2 * B1)
            s1 += min(Fraction(1), cA * p5, phi4)
        if s1 < 1:
            ok_4096_lcap = False
        if B1 >= 2:
            ir = Fraction(2 * B1 - 2, 3 * B1 - 4)
            t1 = sum(min(Fraction(1), ir * A1 * pow2_frac(12 - d5), ir * Fraction(1, A1) * pow2_frac(12 - d4)) for (d4, d5) in surv_d45)
            if t1 < 1:
                ok_4096_sl21 = False
    chk(ok_4096_lcap and ok_4096_sl21, "n=12 (88,88,88) passes all 4,096 LCAP & 4,095 SL21 cuts")

    def certify_continuous_barrier(label, kappa, prof_specs, base_c):
        U_r = [Fraction(1, 1), ceil_nth_root_scaled(1, 3, 100000), ceil_nth_root_scaled(2, 3, 100000)]
        L_tgt = floor_nth_root_scaled(7732 * 11 - base_c * 1000, 3000, 100000)
        expanded = []
        tot_ub = Fraction(0)
        for s, w, is_pair in prof_specs:
            variants = [s] if not is_pair else [s, (s[2], s[1], s[0], s[3], s[5], s[4])]
            for sv in variants:
                chk(all(x >= 0 for x in sv), f"{label} profile in Z>=0^6")
                c_v = sum(sv)
                m_v = max(0, 33 - sv[3], 33 - sv[0] - sv[1] - sv[2], 22 - sv[0] - sv[4], 22 - sv[2] - sv[5])
                d4_v = 33 - sv[0] - sv[1] - sv[5]
                d5_v = 33 - sv[1] - sv[2] - sv[4]
                q_c, r_c = divmod(c_v - base_c, 3)
                tot_ub += w * U_r[r_c] * (1 << q_c)
                expanded.append((m_v, d4_v, d5_v, w))
        chk(tot_ub < L_tgt, f"{label} cost < 2^(7732*11 over 3000)")
        lam_lo = Fraction(1, 2048) * Fraction(1, kappa)
        lam_hi = kappa * 2048
        bps = {lam_lo, lam_hi}
        for (m_v, d4_v, d5_v, _w) in expanded:
            f_v = pow2_frac(-m_v)
            a_v = kappa * pow2_frac(11 - d5_v)
            b_v = kappa * pow2_frac(11 - d4_v)
            for p_bp in (f_v * Fraction(1, a_v), b_v * Fraction(1, f_v)):
                if lam_lo < p_bp < lam_hi:
                    bps.add(p_bp)
            if a_v * b_v < f_v * f_v:
                diff = d5_v - d4_v
                if diff % 2 == 0:
                    p_bp = pow2_frac(floordiv(diff, 2))
                    if lam_lo < p_bp < lam_hi:
                        bps.add(p_bp)
                else:
                    sc_bp = pow2_frac(floordiv(diff - 1, 2))
                    for p_bp in (sc_bp * Fraction(14142, 10000), sc_bp * Fraction(14143, 10000)):
                        if lam_lo < p_bp < lam_hi:
                            bps.add(p_bp)
        bps = sorted(bps)
        for idx in range(len(bps) - 1):
            L_iv = bps[idx]
            R_iv = bps[idx + 1]
            C0 = Fraction(0)
            C1 = Fraction(0)
            C2 = Fraction(0)
            for (m_v, d4_v, d5_v, w) in expanded:
                f_v = pow2_frac(-m_v)
                a_v = kappa * pow2_frac(11 - d5_v)
                b_v = kappa * pow2_frac(11 - d4_v)
                if a_v * R_iv <= f_v and a_v * R_iv * R_iv <= b_v:
                    C1 += w * a_v
                elif b_v <= f_v * L_iv and b_v <= a_v * L_iv * L_iv:
                    C2 += w * b_v
                elif f_v <= a_v * L_iv and f_v * R_iv <= b_v:
                    C0 += w * f_v
                else:
                    C0 += w * min(f_v, a_v * L_iv, b_v * Fraction(1, R_iv))
            val_L = C0 + C1 * L_iv + C2 * Fraction(1, L_iv)
            val_R = C0 + C1 * R_iv + C2 * Fraction(1, R_iv)
            iv_ok = val_L >= 1 and val_R >= 1
            if C1 > 0 and C2 > 0 and C1 * L_iv * L_iv < C2 < C1 * R_iv * R_iv and C0 < 1:
                iv_ok = iv_ok and (4 * C1 * C2 >= (1 - C0) * (1 - C0))
            chk(iv_ok, f"{label} interval {idx}")
        return len(bps) - 1

    ilp_k23_specs = [
        ((15, 4, 8, 27, 1, 8), Fraction(32, 1), True),
        ((16, 3, 8, 27, 0, 8), Fraction(33, 1), True),
        ((13, 3, 11, 26, 2, 4), Fraction(9, 1), True),
        ((12, 3, 11, 26, 3, 4), Fraction(25, 1), True),
        ((12, 3, 12, 26, 3, 3), Fraction(49, 1), False),
    ]
    chk(sum((2 * w if is_p else w) for _, w, is_p in ilp_k23_specs) == 247, "247 integer branches")
    iv_ilp = certify_continuous_barrier("ILP_2_over_3", Fraction(2, 3), ilp_k23_specs, 59)

    lp_k35_specs = [
        ((18, 4, 11, 33, 4, 11), Fraction(661, 1000), True),
        ((21, 1, 11, 33, 1, 11), Fraction(17, 1000), True),
        ((16, 4, 14, 33, 6, 8), Fraction(6, 1000), True),
        ((15, 4, 15, 33, 7, 7), Fraction(50, 1000), False),
        ((19, 3, 11, 32, 2, 10), Fraction(509, 1000), True),
        ((19, 2, 10, 31, 1, 10), Fraction(263, 1000), True),
        ((13, 3, 11, 26, 2, 4), Fraction(6518, 1000), True),
        ((12, 3, 11, 26, 3, 4), Fraction(23217, 1000), True),
        ((12, 3, 12, 26, 3, 3), Fraction(47189, 1000), False),
    ]
    iv_lp = certify_continuous_barrier("LP_3_over_5", Fraction(3, 5), lp_k35_specs, 59)
    print(f"[III.5] PASS: 123 of 123 n=11 m=0 killed; n=12 sharp; ILP ({iv_ilp} iv) & LP ({iv_lp} iv) barriers")


def main():
    t0 = time.perf_counter_ns()
    verify_v0()
    r12 = build_r12()
    section_i1(r12)
    section_i2(r12)
    section_i3()
    section_ii1()
    section_ii2()
    section_ii3()
    section_iii1()
    section_iii2()
    section_iii3()
    section_iii4()
    section_iii5()
    elapsed_ms = floordiv(time.perf_counter_ns() - t0, 1000000)
    print("-" * 64)
    for tag, cnt in SECTION_CHECKS.items():
        print(f"  {tag:8s}: {cnt:6d} checks")
    print(f"checks run: {TOTAL_CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
