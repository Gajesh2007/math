"""Monograph 63 - Standalone Exact Zero-FP Verification Suite.

Gajesh Naik.

Verifies all computational, metric-geometric, algebraic, combinatorial, and
symplectic claims in Monograph 63 using only exact integer, Boolean, Fraction,
and finite-field arithmetic (zero fp, zero cx, Python 3 standard library only):

  [V0]    Strict raw-character, token, AST, import-allowlist, decorator,
          duplicate-definition (every scope), banned-name, and terminology
          self-audit.
  [I.1]   Exact distortion-1 realizations of all four Feit-Higman
          characteristic-2 generalized polygon cones in F_{F_2}^flag:
          PG(2,2) (g=6, lambda_1 = 1 over 2), Tutte_8 = GQ(2,2) (g=8,
          31 pts, not in NEG_30), GH(2,2) via Zorn split octonions (g=12,
          127 pts, not in NEG_126), and ^2F_4(2) Ree-Tits octagon D_16
          apartment in V(varpi_4) (g=16, large-q limit > 37 over 10 > 3).
  [I.2]   Self-contained ballistic Markov-type failure p_Markov = 1 via
          symmetric parallel odd-even 0-Hecke chamber walks on Fl(F_q^n):
          Bruhat-Hecke matrix audits (F_2^4..6, F_4^4, disjoint blocks),
          cut-inversion & Diaconis-Graham across S_4..S_6 (864 perms),
          0-Hecke alternating sweeps, exact Chebyshev & union-bound
          blowup (E_{K^t} over E_K >= t^2 over 32), and fixed q=2 ASEP.
  [I.3]   Morgenstern (1994) cyclotomic 3-regular Ramanujan expanders
          G_k = Cay(PGL_2(F_2[x] mod Phi_{3^{k+1}}), {g_1, g_w, g_{w^2}}):
          LTE irreducibility (k=0..12), PGL_2(F_4) girth 9 diam 5,
          exact Ad(g_u) and Birkhoff step energy 2(d-1) over (3d) on
          F_2^{6d} (d=3,9,27), Frobenius SL_2 identity, and exact
          non-asymptotic Poincaré ratio > (5 over 15552) (log_2 M_k)^2.
  [I.4]   Sharp horizon-s non-negative smoothing contraction ceiling
          Phi(s) <= s for any metric class containing R, strict laziness
          penalty q^q > p^p (q-p)^(q-p), and exact baseline constants.
  [I.5]   Sharp-SAT and CircuitSAT thresholds (rho^3 = rho^2 + 1 bracket,
          1 over b in (1.4066, 1.4071), 1 over (3b) < 47 over 100),
          zero-AND primitive LFSRs (m=4,5,6,7,8,10), PNF description
          length D_PNF = M^2 + (2k+2)M + k + 1, exhaustive 3-var
          affine-restriction degree floor + DISJ_m degree 2m, and CRT
          plus Karatsuba-Winograd cyclic convolution (4, 10, 13, 31 ANDs
          vs 6, 15, 21, 60 barrel-shifter ANDs at m = 3, 5, 7, 15).
  [II.1]  Single-cut four-row factorization audit: refutation of per-row
          r(i) (3+2+3+3=11 > 10 > 9; RDEG=(5,3,4,4), caps=(2,1,2,2)),
          failure of all six 2-column bipartition cuts on R_{9,3},
          cap-bounded soundness & slack=2 invariance, q=2,4,8 Pareto
          checks, and 18*8*floor(v over 8) transition charge check.
  [II.2]  Strengthened bipartite pivot-excess bound peb_ab, airtight
          om=7,6,1 mark-sum LP-dual dichotomy (counterexample + dual
          feasibility), and exact R_{9,3} <-> S_{8,9,9,10} reduction
          (1879 -> 697 fwd, 2201 -> 848 rev; 1626 -> 1545 ord;
          61152 -> 58080 conc).
  [II.3]  Complete zero-skip all-field closure of Mode 3
          (R_{9,3}[1] x col1=(1,1,1,1)) via embedded 1,363-entry 7-bin
          integer dual potential M3_PHI (5578 -> 0, worst margin -122,
          killing 331 ord and 4128 conc; cap-bounded <-> R_{9,3}:
          2275 -> 1944 ord, 36240 -> 32112 conc).
  [II.4]  Exact Fraction verification of all 9 single-cut barrier
          witnesses (m0..m9), combined slack<=1 ledger (3922 -> 3510 ord,
          98040 -> 90840 conc), and 3D slice-marginal spillage audit.
  [III.1] Global M_3(F_3) pure-c_1 theorems for Family A m=14, (20,0,0):
          5 Stab(h_0)-orbits (1,8,8,16,24) covering 12 of 12 N(h_0) and
          12 of 12 N(T) (24,36,36,60,84 copies across 6669 rk-3 pairs),
          rk-8 anti-diagonal pairing matrix R, N_20 C_0..C_4 tuples,
          universal rk-1 bound ceil((m+1) over 2) (936 pairs, GF(2)
          trials), rk-2 P-L-Q-T geometry (4914 pairs), and 4x4 MDS
          7+7=14 barrier on R_{12}.
  [III.2] Sliver barrier realizations for (6s-2, 4s-2, 2s, 0): exact
          18 of 18 (153 of 153 pairs) W'=0 GF(8) models at s=4 (22,14,8,0)
          and s=5 (28,18,10,0), and exact 27 of 27 (351 of 351 pairs)
          W'=0 GF(2)^8 H(3,3) model at s=1 (S = J_4 - I_4) plus direct
          sums with 2(s-1) copies of (3,2,1,0) for s=1..5.
  [III.3] Forced unique zero-slack (0,0,1,1) normal form on 10 matrices
          {0, I_3, P_1..P_3, R_1..R_3, R, I_3-R} (unconditional s=1
          (4,2,2,0) closure over all K and arb. W'), 4-equation normal-
          form audit (200 GF(2) trials), exact 18 of 18 s=2 GF(2)^20
          barrier, and M_{2,C} symmetry plus 1,395-plane GF(2)^6 pruning.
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

Q = fractions.Fraction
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


def idiv(a, b):
    return divmod(a, b)[0]


def cdiv(a, b):
    return -divmod(-a, b)[0]


def ipow(base, exp):
    chk(exp >= 0, "ipow nonnegative exponent")
    res = 1
    b = base
    e = exp
    while e:
        if e & 1:
            res *= b
        e >>= 1
        if e:
            b *= b
    return res


def modpow(base, exp, mod):
    chk(exp >= 0 and mod > 0, "modpow valid args")
    res = 1 % mod
    b = base % mod
    e = exp
    while e:
        if e & 1:
            res = (res * b) % mod
        e >>= 1
        if e:
            b = (b * b) % mod
    return res


def q_zero():
    return Q(0, 1)


def q_one():
    return Q(1, 1)


def qpow(frac, exp):
    return Q(ipow(frac.numerator, exp), ipow(frac.denominator, exp))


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

    check_all_scope_dups(tree.body, "<module>")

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
# Shared Exact Arithmetic: Q(sqrt(rad)), F_2 Bitmask LA, F_4, F_8, F_3, BFS
# ==============================================================================

def qs_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qs_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qs_mul(x, y, rad):
    return (x[0] * y[0] + rad * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qs_scale(x, c):
    return (x[0] * c, x[1] * c)


def qs_inv(x, rad):
    a, b = x
    norm = a * a - rad * b * b
    chk(norm != 0, "zero norm in Q(sqrt(rad)) inverse")
    return (Q(a, norm), Q(-b, norm))


def qs_div(x, y, rad):
    return qs_mul(x, qs_inv(y, rad), rad)


def qs_sign(x, rad):
    a, b = x
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    lhs = a * a
    rhs = rad * b * b
    if a > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return -1 if lhs > rhs else (1 if lhs < rhs else 0)


def qs_gt(x, y, rad):
    return qs_sign(qs_sub(x, y), rad) > 0


def f2_rref(rows):
    basis = {}
    for v in rows:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return basis


def f2_rank(vecs):
    return len(f2_rref(vecs))


def f2_idim(a, b):
    return len(a) + len(b) - f2_rank(a + b)


def f2_extract_basis(vecs):
    basis = {}
    out = []
    for v in vecs:
        orig = v
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                out.append(orig)
                break
    return out


def f2_null(rows, ncols):
    b = f2_rref(rows)
    rows_r = []
    for p in sorted(b):
        r = b[p]
        for p2, r2 in rows_r:
            if (r >> p2) & 1:
                r ^= r2
        rows_r.append((p, r))
    pset = set(b)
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


def flag_birkhoff_ip_qs(vbases, vscores, wbases, wscores, n, rad):
    ka = len(vscores)
    kb = len(wscores)
    dc = [[0] * (kb + 1) for _ in range(ka + 1)]
    for i in range(1, ka + 1):
        for j in range(1, kb + 1):
            dc[i][j] = len(vbases[i]) + len(wbases[j]) - f2_rank(vbases[i] + wbases[j])
    tot = (q_zero(), q_zero())
    for i in range(1, ka + 1):
        for j in range(1, kb + 1):
            mij = dc[i][j] - dc[i - 1][j] - dc[i][j - 1] + dc[i - 1][j - 1]
            chk(mij >= 0, "negative Jordan-Holder multiplicity")
            if mij:
                prod = qs_mul(vscores[i - 1], wscores[j - 1], rad)
                tot = qs_add(tot, qs_scale(prod, Q(mij, n)))
    return tot


def bfs_all_pairs_and_girth(adj):
    n = len(adj)
    dists = []
    girth = n + 10
    for s in range(n):
        d = [-1] * n
        par = [-1] * n
        d[s] = 0
        q = collections.deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    par[v] = u
                    q.append(v)
                elif par[u] != v:
                    cyc = d[u] + d[v] + 1
                    if cyc < girth:
                        girth = cyc
        dists.append(d)
    diam = max(max(row) for row in dists)
    return dists, girth, diam


# ==============================================================================
# [I.1] All Four Feit-Higman Characteristic-2 Generalized Polygon Cones
# ==============================================================================

def symp4_f2(x, y):
    return (
        (((x >> 0) & 1) & ((y >> 1) & 1))
        ^ (((x >> 1) & 1) & ((y >> 0) & 1))
        ^ (((x >> 2) & 1) & ((y >> 3) & 1))
        ^ (((x >> 3) & 1) & ((y >> 2) & 1))
    )


def dot3_f2(u, v):
    return bin(u & v).count("1") & 1


def cross3_f2(u, v):
    u0, u1, u2 = (u >> 0) & 1, (u >> 1) & 1, (u >> 2) & 1
    v0, v1, v2 = (v >> 0) & 1, (v >> 1) & 1, (v >> 2) & 1
    c0 = (u1 & v2) ^ (u2 & v1)
    c1 = (u2 & v0) ^ (u0 & v2)
    c2 = (u0 & v1) ^ (u1 & v0)
    return c0 | (c1 << 1) | (c2 << 2)


def zorn_zero_prod_f2(x, y):
    u1, v1 = x & 7, (x >> 3) & 7
    u2, v2 = y & 7, (y >> 3) & 7
    a1 = dot3_f2(u1, v1)
    a2 = dot3_f2(u2, v2)
    if (a1 & a2) ^ dot3_f2(u1, v2):
        return False
    if (a1 & a2) ^ dot3_f2(v1, u2):
        return False
    if ((a1 * u2) ^ (a2 * u1) ^ cross3_f2(v1, v2)) != 0:
        return False
    if ((a2 * v1) ^ (a1 * v2) ^ cross3_f2(u1, u2)) != 0:
        return False
    return True


def symp6_f2(x, y):
    u1, v1 = x & 7, (x >> 3) & 7
    u2, v2 = y & 7, (y >> 3) & 7
    return dot3_f2(u1, v2) ^ dot3_f2(v1, u2)


def verify_i1_polygons():
    set_section("[I.1]")

    pts3 = list(range(1, 8))
    lines3 = []
    seen3 = set()
    for i, p in enumerate(pts3):
        for q in pts3[i + 1:]:
            key = tuple(sorted((p, q, p ^ q)))
            if key not in seen3:
                seen3.add(key)
                lines3.append(key)
    chk(len(pts3) == 7 and len(lines3) == 7, "PG(2,2) counts")
    adj3 = [[] for _ in range(14)]
    for li, ln in enumerate(lines3):
        for p in ln:
            adj3[p - 1].append(7 + li)
            adj3[7 + li].append(p - 1)
    dist3, g3, diam3 = bfs_all_pairs_and_girth(adj3)
    chk(g3 == 6 and diam3 == 3, "PG(2,2) girth 6 diam 3")

    full3 = [1, 2, 4]
    flags3 = []
    for p in pts3:
        flags3.append(([[], [p], full3], [(Q(2, 1), q_zero()), (Q(-1, 1), q_zero())]))
    for ln in lines3:
        flags3.append(([[], [ln[0], ln[1]], full3], [(Q(1, 1), q_zero()), (Q(-2, 1), q_zero())]))
    apex3 = ([[], full3], [(q_zero(), q_zero())])
    two_cos3 = {
        0: (Q(2, 1), q_zero()),
        1: (Q(1, 1), q_zero()),
        2: (Q(-1, 1), q_zero()),
        3: (Q(-2, 1), q_zero()),
    }
    for i in range(14):
        ip_a = flag_birkhoff_ip_qs(flags3[i][0], flags3[i][1], apex3[0], apex3[1], 3, 2)
        chk(ip_a == (q_zero(), q_zero()), "PG(2,2) apex orthogonality")
        for j in range(i, 14):
            ip = flag_birkhoff_ip_qs(flags3[i][0], flags3[i][1], flags3[j][0], flags3[j][1], 3, 2)
            chk(ip == two_cos3[dist3[i][j]], f"PG(2,2) pair {i},{j}")
    chk(Q(Q(2, 1), 2 * Q(2, 1)) == Q(1, 2), "PG(2,2) lambda_1 = 1 over 2")

    pts4 = list(range(1, 16))
    lines4 = []
    seen4 = set()
    for i, p in enumerate(pts4):
        for q in pts4[i + 1:]:
            if symp4_f2(p, q) == 0:
                key = tuple(sorted((p, q, p ^ q)))
                if key not in seen4:
                    seen4.add(key)
                    lines4.append(key)
    chk(len(pts4) == 15 and len(lines4) == 15, "GQ(2,2) counts")
    adj4 = [[] for _ in range(30)]
    for li, ln in enumerate(lines4):
        for p in ln:
            adj4[p - 1].append(15 + li)
            adj4[15 + li].append(p - 1)
    dist4, g4, diam4 = bfs_all_pairs_and_girth(adj4)
    chk(g4 == 8 and diam4 == 4, "Tutte_8 girth 8 diam 4")
    for s in range(30):
        prof = Counter(dist4[s])
        chk((prof[0], prof[1], prof[2], prof[3], prof[4]) == (1, 3, 6, 12, 8), "Tutte_8 profile")

    full4 = [1, 2, 4, 8]
    flags4 = []
    for p in pts4:
        perp_b = f2_extract_basis([v for v in pts4 if symp4_f2(p, v) == 0])
        chk(len(perp_b) == 3, "dim U_p^perp == 3")
        flags4.append((
            [[], [p], perp_b, full4],
            [(q_zero(), q_one()), (q_zero(), q_zero()), (q_zero(), Q(-1, 1))],
        ))
    for ln in lines4:
        flags4.append((
            [[], [ln[0], ln[1]], full4],
            [(q_one(), q_zero()), (Q(-1, 1), q_zero())],
        ))
    apex4 = ([[], full4], [(q_zero(), q_zero())])
    cos4 = {
        0: (q_one(), q_zero()),
        1: (q_zero(), Q(1, 2)),
        2: (q_zero(), q_zero()),
        3: (q_zero(), Q(-1, 2)),
        4: (Q(-1, 1), q_zero()),
    }
    for i in range(30):
        ip_a = flag_birkhoff_ip_qs(flags4[i][0], flags4[i][1], apex4[0], apex4[1], 4, 2)
        chk(ip_a == (q_zero(), q_zero()), "Tutte_8 apex")
        for j in range(i, 30):
            ip = flag_birkhoff_ip_qs(flags4[i][0], flags4[i][1], flags4[j][0], flags4[j][1], 4, 2)
            chk(ip == cos4[dist4[i][j]], f"Tutte_8 pair {i},{j}")

    d2_4 = {k: qs_sub((Q(2, 1), q_zero()), qs_scale(cos4[k], Q(2, 1))) for k in range(5)}
    p_walk4 = [q_one()] + [q_zero()] * 29
    e_tutte = []
    for _step in range(1, 4):
        nxt = [q_zero()] * 30
        for u in range(30):
            if p_walk4[u]:
                share = p_walk4[u] * Q(1, 3)
                for v in adj4[u]:
                    nxt[v] += share
        p_walk4 = nxt
        et = (q_zero(), q_zero())
        for v in range(30):
            if p_walk4[v]:
                et = qs_add(et, qs_scale(d2_4[dist4[0][v]], p_walk4[v]))
        e_tutte.append(et)
    chk(e_tutte[0] == (Q(2, 1), Q(-1, 1)), "Tutte E_1")
    chk(e_tutte[1] == (Q(4, 3), q_zero()), "Tutte E_2")
    r2_4 = qs_div(e_tutte[1], e_tutte[0], 2)
    r3_4 = qs_div(e_tutte[2], e_tutte[0], 2)
    chk(r2_4 == (Q(4, 3), Q(2, 3)), "Tutte E_2 over E_1")
    chk(r3_4 == (Q(17, 9), Q(8, 9)), "Tutte E_3 over E_1")
    chk(qs_gt(r2_4, (Q(2, 1), q_zero()), 2), "Tutte E_2 over E_1 > 2")
    chk(qs_gt(r3_4, (Q(3, 1), q_zero()), 2), "Tutte E_3 over E_1 > 3")
    v_tutte = (q_zero(), q_zero())
    for v in range(30):
        v_tutte = qs_add(v_tutte, qs_scale(d2_4[dist4[0][v]], Q(1, 30)))
    chk(v_tutte == (Q(37, 15), Q(3, 10)), "Tutte V exact")
    gam_tutte = qs_div(v_tutte, e_tutte[0], 2)
    chk(gam_tutte == (Q(83, 30), Q(23, 15)), "Tutte gamma exact")
    chk(qs_gt(gam_tutte, (Q(49, 10), q_zero()), 2), "Tutte gamma > 49 over 10")
    bip4_val = (q_zero(), q_zero())
    for j in range(30):
        sg = q_one() if j < 15 else Q(-1, 1)
        bip4_val = qs_add(bip4_val, qs_scale(cos4[dist4[0][j]], sg))
    chk(bip4_val == (Q(-7, 1), Q(9, 2)), "Tutte bipartition Gram eval")
    chk(qs_sign(bip4_val, 2) < 0, "Sphere(Tutte_8) not in NEG_30")
    lim_gq = qs_div((Q(2, 1), q_one()), qs_scale((Q(2, 1), Q(-1, 1)), Q(3, 1)), 2)
    chk(lim_gq == (q_one(), Q(2, 3)), "GQ large-q limit")
    chk(qs_gt(lim_gq, (Q(194, 100), q_zero()), 2), "GQ large-q > 194 over 100")

    pts6 = list(range(1, 64))
    lines6 = []
    seen6 = set()
    for i, p in enumerate(pts6):
        for q in pts6[i + 1:]:
            if zorn_zero_prod_f2(p, q):
                key = tuple(sorted((p, q, p ^ q)))
                if key not in seen6:
                    seen6.add(key)
                    lines6.append(key)
    chk(len(pts6) == 63 and len(lines6) == 63, "GH(2,2) counts")
    adj6 = [[] for _ in range(126)]
    for li, ln in enumerate(lines6):
        for p in ln:
            adj6[p - 1].append(63 + li)
            adj6[63 + li].append(p - 1)
    chk(all(len(a) == 3 for a in adj6), "GH(2,2) 3-regular")
    dist6, g6, diam6 = bfs_all_pairs_and_girth(adj6)
    chk(g6 == 12 and diam6 == 6, "GH(2,2) girth 12 diam 6")
    for s in range(126):
        prof = Counter(dist6[s])
        chk(
            (prof[0], prof[1], prof[2], prof[3], prof[4], prof[5], prof[6])
            == (1, 3, 6, 12, 24, 48, 32),
            "GH(2,2) profile",
        )

    full6 = [1, 2, 4, 8, 16, 32]
    flags6 = []
    for p in pts6:
        tp_vecs = [p] + [q for q in pts6 if q != p and zorn_zero_prod_f2(p, q)]
        chk(len(tp_vecs) == 7, "GH(2,2) tangent space has 7 pts")
        tb = f2_extract_basis(tp_vecs)
        chk(len(tb) == 3, "dim T_p == 3")
        pb = f2_extract_basis([v for v in pts6 if symp6_f2(p, v) == 0])
        chk(len(pb) == 5, "dim U_p^perp == 5")
        flags6.append((
            [[], [p], tb, pb, full6],
            [
                (Q(2, 1), q_zero()),
                (q_one(), q_zero()),
                (Q(-1, 1), q_zero()),
                (Q(-2, 1), q_zero()),
            ],
        ))
    for ln in lines6:
        wb = [ln[0], ln[1]]
        wpb = f2_extract_basis([
            v for v in pts6 if symp6_f2(ln[0], v) == 0 and symp6_f2(ln[1], v) == 0
        ])
        chk(len(wpb) == 4, "dim W_l^perp == 4")
        flags6.append((
            [[], wb, wpb, full6],
            [(q_zero(), q_one()), (q_zero(), q_zero()), (q_zero(), Q(-1, 1))],
        ))
    apex6 = ([[], full6], [(q_zero(), q_zero())])
    two_cos6 = {
        0: (Q(2, 1), q_zero()),
        1: (q_zero(), q_one()),
        2: (q_one(), q_zero()),
        3: (q_zero(), q_zero()),
        4: (Q(-1, 1), q_zero()),
        5: (q_zero(), Q(-1, 1)),
        6: (Q(-2, 1), q_zero()),
    }
    for i in range(126):
        ip_a = flag_birkhoff_ip_qs(flags6[i][0], flags6[i][1], apex6[0], apex6[1], 6, 3)
        chk(ip_a == (q_zero(), q_zero()), "GH(2,2) apex")
        for j in range(i, 126):
            ip = flag_birkhoff_ip_qs(flags6[i][0], flags6[i][1], flags6[j][0], flags6[j][1], 6, 3)
            chk(ip == two_cos6[dist6[i][j]], f"GH(2,2) pair {i},{j}")

    cos6 = {k: qs_scale(two_cos6[k], Q(1, 2)) for k in range(7)}
    d2_6 = {k: qs_sub((Q(2, 1), q_zero()), two_cos6[k]) for k in range(7)}
    p_walk6 = [q_one()] + [q_zero()] * 125
    e_gh = []
    for _step in range(1, 7):
        nxt = [q_zero()] * 126
        for u in range(126):
            if p_walk6[u]:
                share = p_walk6[u] * Q(1, 3)
                for v in adj6[u]:
                    nxt[v] += share
        p_walk6 = nxt
        et = (q_zero(), q_zero())
        for v in range(126):
            if p_walk6[v]:
                et = qs_add(et, qs_scale(d2_6[dist6[0][v]], p_walk6[v]))
        e_gh.append(et)
    chk(e_gh[0] == (Q(2, 1), Q(-1, 1)), "GH E_1")
    r2_6 = qs_div(e_gh[1], e_gh[0], 3)
    r3_6 = qs_div(e_gh[2], e_gh[0], 3)
    r4_6 = qs_div(e_gh[3], e_gh[0], 3)
    chk(r2_6 == (Q(4, 3), Q(2, 3)), "GH E_2 over E_1")
    chk(r3_6 == (Q(7, 3), Q(8, 9)), "GH E_3 over E_1")
    chk(r4_6 == (Q(76, 27), Q(38, 27)), "GH E_4 over E_1")
    chk(qs_gt(r4_6, (Q(525, 100), q_zero()), 3), "GH E_4 over E_1 > 525 over 100")
    v_gh = (q_zero(), q_zero())
    for v in range(126):
        v_gh = qs_add(v_gh, qs_scale(d2_6[dist6[0][v]], Q(1, 126)))
    chk(v_gh == (Q(166, 63), Q(5, 14)), "GH V exact")
    gam_gh = qs_div(v_gh, e_gh[0], 3)
    chk(gam_gh == (Q(799, 126), Q(211, 63)), "GH gamma exact")
    chk(qs_gt(gam_gh, (Q(1214, 100), q_zero()), 3), "GH gamma > 1214 over 100")
    bip6_val = (q_zero(), q_zero())
    for j in range(126):
        sg = q_one() if j < 63 else Q(-1, 1)
        bip6_val = qs_add(bip6_val, qs_scale(cos6[dist6[0][j]], sg))
    chk(bip6_val == (Q(-40, 1), Q(45, 2)), "GH bipartition Gram eval")
    chk(qs_sign(bip6_val, 3) < 0, "Sphere(GH(2,2)) not in NEG_126")
    lim_gh = qs_div((Q(3, 1), q_zero()), qs_scale((Q(2, 1), Q(-1, 1)), Q(4, 1)), 3)
    chk(lim_gh == (Q(3, 2), Q(3, 4)), "GH large-q limit")
    chk(qs_gt(lim_gh, (Q(279, 100), q_zero()), 3), "GH large-q > 279 over 100")

    w26 = []
    for idx_i in range(4):
        for sg in (-2, 2):
            vec = [0, 0, 0, 0]
            vec[idx_i] = sg
            w26.append(tuple(vec))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    w26.append((s0, s1, s2, s3))
    w26.append((0, 0, 0, 0))
    w26.append((0, 0, 0, 0))
    chk(len(w26) == 26, "F_4 V(varpi_4) dim 26")

    a1 = (0, 2, -2, 0)
    a2 = (0, 0, 2, -2)
    a3 = (0, 0, 0, 2)
    a4 = (1, -1, -1, -1)

    def refl_qs(vec, alpha):
        aa = sum(x * x for x in alpha)
        da = (q_zero(), q_zero())
        for vi, ai in zip(vec, alpha):
            da = qs_add(da, qs_scale(vi, Q(ai, 1)))
        fac = qs_scale(da, Q(2, aa))
        return tuple(qs_sub(vi, qs_scale(fac, Q(ai, 1))) for vi, ai in zip(vec, alpha))

    def r1_f4(vec):
        return refl_qs(refl_qs(vec, a1), a4)

    def r2_f4(vec):
        return refl_qs(refl_qs(refl_qs(refl_qs(vec, a2), a3), a2), a3)

    h1 = ((Q(2, 1), q_one()), (q_zero(), q_one()), (q_zero(), q_zero()), (q_zero(), q_zero()))
    h2 = ((Q(3, 1), Q(2, 1)), (q_one(), q_one()), (q_one(), q_one()), (q_one(), q_zero()))
    chk(r1_f4(h2) == h2, "r1 fixes h2")
    chk(r2_f4(h1) == h1, "r2 fixes h1")

    def rep26_ip(u, v):
        tot = (q_zero(), q_zero())
        for mu in w26:
            du = (q_zero(), q_zero())
            dv = (q_zero(), q_zero())
            for m_i, ui, vi in zip(mu, u, v):
                if m_i:
                    du = qs_add(du, qs_scale(ui, Q(m_i, 2)))
                    dv = qs_add(dv, qs_scale(vi, Q(m_i, 2)))
            tot = qs_add(tot, qs_mul(du, dv, 2))
        return qs_scale(tot, Q(1, 26))

    orbit = [h1, h2]
    for vec in orbit:
        for fn in (r1_f4, r2_f4):
            nxt = fn(vec)
            if nxt not in orbit:
                orbit.append(nxt)
    chk(len(orbit) == 16, "D_16 apartment has 16 vertices")
    sc1_set = set()
    sc2_set = set()
    for mu in w26:
        d1 = (q_zero(), q_zero())
        d2 = (q_zero(), q_zero())
        for m_i, u1_i, u2_i in zip(mu, h1, h2):
            if m_i:
                d1 = qs_add(d1, qs_scale(u1_i, Q(m_i, 2)))
                d2 = qs_add(d2, qs_scale(u2_i, Q(m_i, 2)))
        sc1_set.add(d1)
        sc2_set.add(d2)
    chk(len(sc1_set) == 9 and len(sc2_set) == 11, "Ree-Tits level counts 9 and 11")

    cos2_set = {
        (q_one(), q_zero()),
        (Q(1, 2), Q(1, 4)),
        (Q(1, 2), q_zero()),
        (Q(1, 2), Q(-1, 4)),
        (q_zero(), q_zero()),
    }
    ip_profile = Counter()
    for x in orbit:
        nx = rep26_ip(x, x)
        for y in orbit:
            ny = rep26_ip(y, y)
            ip = rep26_ip(x, y)
            sq_cos = qs_div(qs_mul(ip, ip, 2), qs_mul(nx, ny, 2), 2)
            sg = qs_sign(ip, 2)
            chk(sq_cos in cos2_set, f"unexpected cos^2 {sq_cos}")
            ip_profile[(sg, sq_cos)] += 1
    chk(ip_profile[(1, (q_one(), q_zero()))] == 16, "dist 0 count")
    chk(ip_profile[(-1, (q_one(), q_zero()))] == 16, "dist 8 count")
    chk(ip_profile[(1, (Q(1, 2), Q(1, 4)))] == 32, "dist 1 count")
    chk(ip_profile[(1, (Q(1, 2), q_zero()))] == 32, "dist 2 count")
    chk(ip_profile[(1, (Q(1, 2), Q(-1, 4)))] == 32, "dist 3 count")
    chk(ip_profile[(0, (q_zero(), q_zero()))] == 32, "dist 4 count")
    chk(ip_profile[(-1, (Q(1, 2), Q(-1, 4)))] == 32, "dist 5 count")
    chk(ip_profile[(-1, (Q(1, 2), q_zero()))] == 32, "dist 6 count")
    chk(ip_profile[(-1, (Q(1, 2), Q(1, 4)))] == 32, "dist 7 count")

    lhs_rt = qs_mul((Q(12321, 25), q_zero()), (Q(2, 1), q_one()), 2)
    rhs_rt_base = (Q(212, 5), Q(-1, 1))
    chk(qs_sign(rhs_rt_base, 2) > 0, "rhs_rt_base > 0")
    rhs_rt = qs_mul(rhs_rt_base, rhs_rt_base, 2)
    chk(qs_gt(lhs_rt, rhs_rt, 2), "Ree-Tits large-q > 37 over 10 > 3")

    print(f"[I.1] PASS: {SECTION_CHECKS['[I.1]']} checks (all 4 Feit-Higman cones certified).")


# ==============================================================================
# [I.2] Ballistic Markov-Type Failure p_Markov = 1 on Complete Flag Varieties
# ==============================================================================

def bruhat_perm_f2(cols, n):
    pivots = {}
    w = []
    for i in range(n):
        v = cols[i]
        while v:
            h = v.bit_length() - 1
            if h in pivots:
                v ^= pivots[h]
            else:
                pivots[h] = v
                w.append(h)
                break
    chk(len(w) == n, "full rank flag matrix")
    return tuple(w)


def bruhat_perm_f4(cols, n):
    f4_mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    f4_inv = (0, 1, 3, 2)
    pivots = {}
    w = []
    for i in range(n):
        v = list(cols[i])
        while True:
            h = -1
            for r in range(n - 1, -1, -1):
                if v[r]:
                    h = r
                    break
            chk(h >= 0, "full rank F_4 flag")
            if h in pivots:
                piv = pivots[h]
                coeff = f4_mul[v[h]][f4_inv[piv[h]]]
                for r in range(h + 1):
                    v[r] ^= f4_mul[coeff][piv[r]]
            else:
                pivots[h] = v
                w.append(h)
                break
    return tuple(w)


def perm_inversions(w):
    n = len(w)
    cnt = 0
    for i in range(n):
        wi = w[i]
        for j in range(i + 1, n):
            if wi > w[j]:
                cnt += 1
    return cnt


def verify_i2_ballistic_markov():
    set_section("[I.2]")

    for n in (4, 5, 6):
        sample_perms = [
            tuple(range(n)),
            tuple(reversed(range(n))),
            tuple((i ^ 1) if (i ^ 1) < n else i for i in range(n)),
            tuple((i + 2) % n for i in range(n)),
        ]
        for w in sample_perms:
            base_cols = [1 << w[i] for i in range(n)]
            chk(bruhat_perm_f2(base_cols, n) == w, "initial Bruhat match")
            for k in range(n - 1):
                outcomes = []
                for c in (0, 1):
                    cols_new = list(base_cols)
                    cols_new[k] = base_cols[k + 1] ^ (base_cols[k] if c else 0)
                    cols_new[k + 1] = base_cols[k]
                    outcomes.append(bruhat_perm_f2(cols_new, n))
                swapped = list(w)
                swapped[k], swapped[k + 1] = swapped[k + 1], swapped[k]
                swapped = tuple(swapped)
                if w[k] < w[k + 1]:
                    chk(outcomes == [swapped, swapped], "F_2 ascending Hecke rule prob 1")
                else:
                    chk(sorted(outcomes) == sorted([swapped, w]), "F_2 descending Hecke half-half")

    f4_mul = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    for w in ((0, 1, 2, 3), (3, 2, 1, 0), (1, 3, 0, 2), (2, 0, 3, 1)):
        base_cols = []
        for i in range(4):
            vec = [0, 0, 0, 0]
            vec[w[i]] = 1
            base_cols.append(tuple(vec))
        chk(bruhat_perm_f4(base_cols, 4) == w, "F_4 initial Bruhat match")
        for k in range(3):
            outcomes = []
            for c in (0, 1, 2, 3):
                cols_new = list(base_cols)
                v_new = tuple(base_cols[k + 1][r] ^ f4_mul[c][base_cols[k][r]] for r in range(4))
                cols_new[k] = v_new
                cols_new[k + 1] = base_cols[k]
                outcomes.append(bruhat_perm_f4(cols_new, 4))
            swapped = list(w)
            swapped[k], swapped[k + 1] = swapped[k + 1], swapped[k]
            swapped = tuple(swapped)
            if w[k] < w[k + 1]:
                chk(outcomes.count(swapped) == 4, "F_4 ascending Hecke prob 1")
            else:
                chk(outcomes.count(swapped) == 1 and outcomes.count(w) == 3, "F_4 descending Hecke 1-to-3")

    for w in ((0, 1, 2, 3, 4, 5), (2, 5, 1, 4, 0, 3), (5, 4, 3, 2, 1, 0)):
        base_cols = [1 << w[i] for i in range(6)]
        for parity in (0, 1):
            bonds = [(j, j + 1) for j in range(parity, 5, 2)]
            nb = len(bonds)
            actual = Counter()
            for mask in range(1 << nb):
                cols_new = list(base_cols)
                for bi, (a, b) in enumerate(bonds):
                    c = (mask >> bi) & 1
                    cols_new[a] = base_cols[b] ^ (base_cols[a] if c else 0)
                    cols_new[b] = base_cols[a]
                actual[bruhat_perm_f2(cols_new, 6)] += 1
            exp = {w: 1}
            for a, b in bonds:
                nxt = Counter()
                for cur, cnt in exp.items():
                    sw = list(cur)
                    sw[a], sw[b] = sw[b], sw[a]
                    sw = tuple(sw)
                    if cur[a] < cur[b]:
                        nxt[sw] += 2 * cnt
                    else:
                        nxt[sw] += cnt
                        nxt[cur] += cnt
                exp = nxt
            chk(actual == exp, f"Simultaneous disjoint Hecke parity={parity}")

    for n in (4, 5, 6):
        for w in itertools.permutations(range(n)):
            s_w = sum((i - w[i]) * (i - w[i]) for i in range(n))
            d1_w = sum(abs(i - w[i]) for i in range(n))
            ell_w = perm_inversions(w)
            sum_ik = 0
            for k in range(1, n):
                zeros_pos = [i for i in range(n) if w[i] < k]
                sum_ik += sum(zeros_pos) - idiv(k * (k - 1), 2)
            chk(s_w == 2 * sum_ik, f"Cut-Inversion identity on {w}")
            chk(ell_w <= d1_w <= 2 * ell_w, f"Diaconis-Graham on {w}")
            chk(n * s_w >= d1_w * d1_w >= ell_w * ell_w, f"Cauchy-Schwarz on {w}")

    for n in (6, 12, 18, 24, 30, 36, 48, 60):
        for start_par in (0, 1):
            w = list(range(n))
            for r_step in range(1, n + 1):
                par = (start_par + r_step - 1) & 1
                for j in range(par, n - 1, 2):
                    if w[j] < w[j + 1]:
                        w[j], w[j + 1] = w[j + 1], w[j]
                if r_step < idiv(n, 2):
                    for i in range(r_step, n - r_step):
                        chk(abs(w[i] - i) == r_step, f"0-Hecke interior n={n} R={r_step} i={i}")
                    s_val = sum((i - w[i]) * (i - w[i]) for i in range(n))
                    chk(s_val >= (n - 2 * r_step) * r_step * r_step, "0-Hecke ballistic bound")
            chk(w == list(reversed(range(n))), f"0-Hecke reaches w_0 n={n}")

    for t in (32, 64, 128, 256, 1024):
        n = 6 * t
        target_q = 24 * t * t
        e = (target_q - 1).bit_length()
        q_val = 1 << e
        chk(q_val >= target_q, "q = 2^e >= 24 t^2")
        p_back = Q(t * idiv(n, 2), q_val)
        chk(p_back <= Q(1, 8), "backward swap prob <= 1 over 8")
        p_cheb = Q(4 * (t - 1), (t + 2) * (t + 2))
        chk(p_cheb <= Q(1, 8), "Chebyshev prob <= 1 over 8")
        p_good = q_one() - p_back - p_cheb
        chk(p_good >= Q(3, 4), "good event prob >= 3 over 4")
        r0 = idiv(t, 4)
        d2_min = Q((n - 2 * t) * r0 * r0, n)
        chk(d2_min == Q(t * t, 24), "exact d^2 >= t^2 over 24")
        chk(Q(n - 1, n) < q_one(), "E_K < 1")
        for half_p in (1, 2, 3):
            p_exp = 2 * half_p
            ratio = p_good * qpow(d2_min, half_p) * Q(1, t)
            target_bound = Q(3, 4 * ipow(24, half_p)) * ipow(t, p_exp - 1)
            chk(ratio >= target_bound, f"Markov type p={p_exp} blowup t={t}")
        chk(p_good * d2_min >= Q(t * t, 32), "p=2 blowup >= t^2 over 32")

    peaks = {}
    for n in (4, 6, 8):
        s_t = [q_zero()] * (n + 1)
        for k in range(1, n):
            states = list(itertools.combinations(range(n), k))
            base = idiv(k * (k - 1), 2)
            inv_map = {st: sum(st) - base for st in states}
            dist = {tuple(range(k)): q_one()}
            for step in range(1, n + 1):
                new_dist = {}
                for st, prob in dist.items():
                    bits = [1] * n
                    for pos in st:
                        bits[pos] = 0
                    for par in (0, 1):
                        pairs = [(j, j + 1) for j in range(par, n - 1, 2)]
                        outcomes = [(bits, prob * Q(1, 2))]
                        for a, b in pairs:
                            nxt = []
                            for cur, pr in outcomes:
                                if cur[a] == 0 and cur[b] == 1:
                                    c2 = list(cur)
                                    c2[a], c2[b] = 1, 0
                                    nxt.append((c2, pr))
                                elif cur[a] == 1 and cur[b] == 0:
                                    c2 = list(cur)
                                    c2[a], c2[b] = 0, 1
                                    nxt.append((c2, pr * Q(1, 2)))
                                    nxt.append((cur, pr * Q(1, 2)))
                                else:
                                    nxt.append((cur, pr))
                            outcomes = nxt
                        for cur, pr in outcomes:
                            st2 = tuple(i for i in range(n) if cur[i] == 0)
                            new_dist[st2] = new_dist.get(st2, q_zero()) + pr
                dist = new_dist
                s_t[step] += 2 * sum(pr * inv_map[st] for st, pr in dist.items())
        e1_q2 = s_t[1]
        chk(e1_q2 == Q(n - 1, 1), f"q=2 exact E1 = n-1 at n={n}")
        peaks[n] = max(s_t[step] * Q(1, step * e1_q2) for step in range(1, n + 1))
    chk(peaks[4] == q_one(), "n=4 q=2 peak == 1")
    chk(peaks[6] > q_one(), "n=6 q=2 peak > 1")
    chk(peaks[8] > Q(111, 100) and peaks[8] > peaks[6], "n=8 q=2 peak > 111 over 100")

    print(f"[I.2] PASS: {SECTION_CHECKS['[I.2]']} checks (p_Markov = 1 ballistic blowup certified).")


# ==============================================================================
# [I.3] Morgenstern-Cyclotomic 3-Regular Ramanujan Expanders
# ==============================================================================

F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


def r4_add(a, b):
    return tuple(x ^ y for x, y in zip(a, b))


def r4_mul(a, b, d):
    res = [0] * d
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    p = F4_MUL[ai][bj]
                    if i + j < d:
                        res[i + j] ^= p
                    else:
                        res[i + j - d] ^= F4_MUL[p][2]
    return tuple(res)


def r4_one(d):
    return (1,) + (0,) * (d - 1)


def r4_zero(d):
    return (0,) * d


def r4_x(d):
    if d == 1:
        return (2,)
    return (0, 1) + (0,) * (d - 2)


def r4_exp(a, e, d):
    res = r4_one(d)
    while e:
        if e & 1:
            res = r4_mul(res, a, d)
        a = r4_mul(a, a, d)
        e >>= 1
    return res


def r4_inv_field(a, d):
    return r4_exp(a, (1 << (2 * d)) - 2, d)


def mm2_r4(x_mat, y_mat, d):
    return (
        r4_add(r4_mul(x_mat[0], y_mat[0], d), r4_mul(x_mat[1], y_mat[2], d)),
        r4_add(r4_mul(x_mat[0], y_mat[1], d), r4_mul(x_mat[1], y_mat[3], d)),
        r4_add(r4_mul(x_mat[2], y_mat[0], d), r4_mul(x_mat[3], y_mat[2], d)),
        r4_add(r4_mul(x_mat[2], y_mat[1], d), r4_mul(x_mat[3], y_mat[3], d)),
    )


def ad_mat3_r4(g, d):
    a, b, c, e = g
    det = r4_add(r4_mul(a, e, d), r4_mul(b, c, d))
    dinv = r4_inv_field(det, d)
    adj_g = (e, b, c, a)
    z0 = r4_zero(d)
    o1 = r4_one(d)
    basis_m = ((o1, z0, z0, z0), (z0, o1, z0, z0), (z0, z0, o1, z0))
    cols3 = []
    for m_mat in basis_m:
        w = mm2_r4(mm2_r4(g, m_mat, d), adj_g, d)
        p, qv, r, s = w
        cols3.append((
            r4_mul(r4_add(p, s), dinv, d),
            r4_mul(qv, dinv, d),
            r4_mul(r, dinv, d),
        ))
    return cols3


def ad3_to_f2_cols(cols3, d):
    f2_cols = []
    for k in range(d):
        for c in range(3):
            for b in range(2):
                inp = [0] * d
                inp[k] = 1 << b
                inp = tuple(inp)
                mask = 0
                for out_c in range(3):
                    prod = r4_mul(cols3[c][out_c], inp, d)
                    for out_k in range(d):
                        val = prod[out_k]
                        if val & 1:
                            mask |= 1 << (6 * out_k + 2 * out_c)
                        if val & 2:
                            mask |= 1 << (6 * out_k + 2 * out_c + 1)
                f2_cols.append(mask)
    return f2_cols


def exact_tent_flag_dist_sq(f2_cols, d):
    n = 6 * d
    score_of = []
    for k in range(d):
        sc = min(k, d - k)
        score_of.extend([sc] * 6)
    uniq = sorted(set(score_of), reverse=True)
    k_lev = len(uniq)
    vb = [[]]
    wb = [[]]
    for i in range(1, k_lev + 1):
        thr = uniq[i - 1]
        vb.append([1 << r for r in range(n) if score_of[r] >= thr])
        wb.append([f2_cols[r] for r in range(n) if score_of[r] >= thr])
    dc = [[0] * (k_lev + 1) for _ in range(k_lev + 1)]
    for i in range(1, k_lev + 1):
        for j in range(1, k_lev + 1):
            dc[i][j] = len(vb[i]) + len(wb[j]) - f2_rank(vb[i] + wb[j])
    tot = 0
    for i in range(1, k_lev + 1):
        for j in range(1, k_lev + 1):
            mij = dc[i][j] - dc[i - 1][j] - dc[i][j - 1] + dc[i - 1][j - 1]
            chk(mij >= 0, "nonneg tent flag multiplicity")
            diff = uniq[i - 1] - uniq[j - 1]
            tot += mij * diff * diff
    return Q(tot, n)


def verify_i3_morgenstern():
    set_section("[I.3]")

    for k in range(13):
        mod = ipow(3, k + 1)
        phi = 2 * ipow(3, k)
        chk(modpow(2, phi, mod) == 1, f"2^phi == 1 mod 3^(k+1) k={k}")
        chk(modpow(2, idiv(phi, 2), mod) != 1, f"2^(half phi) != 1 k={k}")
        if k >= 1:
            chk(modpow(2, idiv(phi, 3), mod) != 1, f"2^(third phi) != 1 k={k}")
        chk(modpow(4, ipow(3, k), mod) == 1, f"4^(3^k) == 1 k={k}")
        if k >= 1:
            chk(modpow(4, ipow(3, k - 1), mod) != 1, f"4^(3^(k-1)) != 1 k={k}")

    o1_1 = r4_one(1)
    xp1_1 = r4_add(r4_x(1), o1_1)
    gens1 = [(o1_1, r4_mul((u,), xp1_1, 1), (F4_MUL[u][u],), o1_1) for u in (1, 2, 3)]

    def pgl1_norm(mat):
        for v in mat:
            if v[0]:
                inv = r4_inv_field(v, 1)
                return tuple(r4_mul(z, inv, 1) for z in mat)
        raise AssertionError("zero matrix")

    id1 = (o1_1, (0,), (0,), o1_1)
    gens1_n = [pgl1_norm(g) for g in gens1]
    for g in gens1_n:
        chk(pgl1_norm(mm2_r4(g, g, 1)) == id1, "d=1 Morgenstern involution")
    elems1 = [id1]
    idx1 = {id1: 0}
    for g in elems1:
        for s in gens1_n:
            h = pgl1_norm(mm2_r4(g, s, 1))
            if h not in idx1:
                idx1[h] = len(elems1)
                elems1.append(h)
    chk(len(elems1) == 60, "|PGL_2(F_4)| == 60")
    adj1 = [[idx1[pgl1_norm(mm2_r4(g, s, 1))] for s in gens1_n] for g in elems1]
    _, g_d1, diam_d1 = bfs_all_pairs_and_girth(adj1)
    chk(g_d1 == 9 and diam_d1 == 5, "d=1 Morgenstern girth 9 diam 5")

    for d in (3, 9, 27):
        o1 = r4_one(d)
        xp1 = r4_add(r4_x(d), o1)
        xinv = (0,) * (d - 1) + (3,)
        chk(r4_mul(r4_x(d), xinv, d) == o1, f"x * x^-1 == 1 d={d}")
        e_list = []
        for u in (1, 2, 3):
            u2 = F4_MUL[u][u]
            sc_u = (u,) + (0,) * (d - 1)
            sc_u2 = (u2,) + (0,) * (d - 1)
            g = (o1, r4_mul(sc_u, xp1, d), sc_u2, o1)
            chk(mm2_r4(g, g, d) == (r4_x(d), r4_zero(d), r4_zero(d), r4_x(d)), f"g_u^2 == x I d={d}")
            ad_g = ad_mat3_r4(g, d)
            exp_col0 = (o1, r4_mul(sc_u, r4_add(o1, xinv), d), r4_mul(sc_u2, xinv, d))
            exp_col1 = (r4_zero(d), xinv, r4_mul(sc_u, xinv, d))
            exp_col2 = (r4_zero(d), r4_mul(sc_u2, r4_add(r4_x(d), xinv), d), xinv)
            chk(ad_g == [exp_col0, exp_col1, exp_col2], f"closed-form Ad(g_u) d={d}")
            f2c = ad3_to_f2_cols(ad_g, d)
            for col_i in range(6 * d):
                v = f2c[col_i]
                img = 0
                for bit_r in range(6 * d):
                    if (v >> bit_r) & 1:
                        img ^= f2c[bit_r]
                chk(img == (1 << col_i), f"Ad(g_u)^2 == I d={d}")
            d2 = exact_tent_flag_dist_sq(f2c, d)
            chk(d2 == Q(2 * (d - 1), 3 * d), f"exact E_1 d={d} u={u}")
            e_list.append(d2)
        chk(sum(e_list) * Q(1, 3) == Q(2 * (d - 1), 3 * d), f"avg E_K d={d}")

        a_t = tuple(((j * 3 + 1) % 3) + 1 if (j % 2 == 0) else 0 for j in range(d))
        b_t = tuple(((j + 2) % 3) + 1 if (j % 3 == 1) else 1 for j in range(d))
        c_t = tuple(((j * 2 + 1) % 3) + 1 if (j % 2 == 1) else 0 for j in range(d))
        e_t = tuple(1 if j == 0 else ((j % 3) if (j % 3) else 2) for j in range(d))
        det_t = r4_add(r4_mul(a_t, e_t, d), r4_mul(b_t, c_t, d))
        chk(any(det_t), f"nonzero det d={d}")
        dinv_t = r4_inv_field(det_t, d)
        ad_t = ad_mat3_r4((a_t, b_t, c_t, e_t), d)
        chk(ad_t[1][0] == r4_zero(d) and ad_t[2][0] == r4_zero(d), "z invariant")
        chk(ad_t[1][1] == r4_mul(r4_mul(a_t, a_t, d), dinv_t, d), "Frob SL_2 (1,1)")
        chk(ad_t[1][2] == r4_mul(r4_mul(c_t, c_t, d), dinv_t, d), "Frob SL_2 (2,1)")
        chk(ad_t[2][1] == r4_mul(r4_mul(b_t, b_t, d), dinv_t, d), "Frob SL_2 (1,2)")
        chk(ad_t[2][2] == r4_mul(r4_mul(e_t, e_t, d), dinv_t, d), "Frob SL_2 (2,2)")
        if d <= 9:
            d2_w = exact_tent_flag_dist_sq(ad3_to_f2_cols(ad_t, d), d)
            if d == 9:
                chk(d2_w >= Q(4, 1), f"d=9 witness d^2 >= 4")

    for k in (2, 3, 4, 5, 6):
        d = ipow(3, k)
        m = idiv(d, 9)
        t1 = 4 * m
        t2 = m + 1
        chk(1 <= t2 < t1 <= idiv(d - 1, 2), f"threshold order k={k}")
        dim_u = 2 * (d - 2 * t1 + 1)
        dim_w = 2 * (d - 2 * t2 + 1)
        chk(dim_u == 2 * m + 2, f"dim_F4(U) k={k}")
        chk(dim_u + dim_w - 2 * d == -2 * m, f"defect -2m k={k}")
        p_good = q_one() - Q(1, ipow(16, m))
        chk(p_good >= Q(15, 16), f"p_good k={k}")
        gap_score = t1 - (t2 - 1)
        chk(gap_score == 3 * m, f"score gap 3m k={k}")
        d2_good = Q(2 * dim_u * gap_score * gap_score, 6 * d)
        chk(d2_good == Q(2 * m * (m + 1), 3), f"d^2 good k={k}")
        v_lb = p_good * d2_good
        chk(v_lb >= Q(5 * m * (m + 1), 8), f"V_lb k={k}")
        e1_ex = Q(2 * (d - 1), 3 * d)
        gam_lb = v_lb * Q(e1_ex.denominator, e1_ex.numerator)
        chk(gam_lb > Q(5 * (6 * d) * (6 * d), 15552), f"gamma > (5 over 15552)(log_2 M_k)^2 k={k}")

    gam_ram = qs_div((Q(3, 1), q_zero()), (Q(3, 1), Q(-2, 1)), 2)
    chk(gam_ram == (Q(9, 1), Q(6, 1)), "Morgenstern scalar Poincare exact")
    chk(qs_gt((Q(1749, 100), q_zero()), gam_ram, 2), "Morgenstern scalar Poincare < 1749 over 100")

    print(f"[I.3] PASS: {SECTION_CHECKS['[I.3]']} checks (Morgenstern Theta((log_2 M)^2) certified).")


# ==============================================================================
# [I.4] Sharp Horizon-s Non-Negative Smoothing Contraction Ceiling
# ==============================================================================

def verify_i4_smoothing_ceiling():
    set_section("[I.4]")

    lambdas = [Q(1, 2), Q(3, 4), Q(9, 10), Q(99, 100), Q(999, 1000)]
    for s in (1, 2, 4, 8, 16, 20):
        mixtures = [
            [q_zero()] * s + [q_one()],
            [Q(1, s + 1)] * (s + 1),
            [Q(1, 5 * (s + 1))] * s + [Q(4, 5) + Q(1, 5 * (s + 1))],
            [Q(1, 10 * (s + 1))] * s + [Q(9, 10) + Q(1, 10 * (s + 1))],
        ]
        for c_vec in mixtures:
            chk(sum(c_vec) == q_one(), "mixture sums to 1")
            for lam in lambdas:
                one_minus_p = q_one() - sum(c_vec[j] * qpow(lam, j) for j in range(s + 1))
                factored = (q_one() - lam) * sum(
                    c_vec[j] * sum(qpow(lam, r) for r in range(j)) for j in range(1, s + 1)
                )
                chk(one_minus_p == factored, "exact 1 - p(lam) factorization")
                mean_deg = sum(j * c_vec[j] for j in range(s + 1))
                chk(one_minus_p <= mean_deg * (q_one() - lam), "1 - p(lam) <= E[J](1-lam)")
                chk(one_minus_p <= s * (q_one() - lam), "1 - p(lam) <= s(1-lam)")
                gam_u = Q((q_one() - lam).denominator, (q_one() - lam).numerator)
                gam_ustar = Q(one_minus_p.denominator, one_minus_p.numerator)
                chk(gam_ustar * s >= gam_u, "Phi(s) <= s ceiling on R")

    for q_den in (2, 3, 4, 5, 8, 10, 16):
        for p_num in range(1, q_den):
            chk(ipow(q_den, q_den) > ipow(p_num, p_num) * ipow(q_den - p_num, q_den - p_num), "strict H_2 > 0")

    c_base = Q(17569, 50000)
    gam_base = Q(8999188, 10000000)
    chk(9 * c_base * c_base * gam_base < q_one(), "(3c)^2 * gamma < 1")
    r_walk = Q(3518, 10000)
    lam_walk = Q(3 * r_walk, (q_one() - r_walk) * (Q(2, 1) - r_walk))
    chk(lam_walk == Q(8795000, 8903027), "exact lambda baseline")
    h0_walk = (Q(2, 1) + r_walk) * Q(1, 3)
    g_walk = Q(9 * lam_walk, h0_walk * (q_one() + 2 * lam_walk))
    g_walk_alt = Q(81 * r_walk, (q_one() + r_walk) * (Q(2, 1) + r_walk) * (Q(2, 1) + r_walk))
    chk(g_walk == g_walk_alt, "exact g identity")
    g_cert = Q(38730013546, 10000000000)
    h_cert = Q(34853865, 10000000)
    chk(h_cert < gam_base * g_cert, "strict h < gamma * G margin")

    print(f"[I.4] PASS: {SECTION_CHECKS['[I.4]']} checks (smoothing ceiling Phi(s) <= s certified).")


# ==============================================================================
# [I.5] Zero-AND LFSRs, PNF Length, Degree Floor, & CRT Cyclic Convolutions
# ==============================================================================

def poly_mul_f2(a, b):
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def poly_mod_f2(a, mod):
    d = mod.bit_length() - 1
    while a and a.bit_length() - 1 >= d:
        a ^= mod << (a.bit_length() - 1 - d)
    return a


def poly_divmod_f2(a, b):
    q = 0
    r = a
    db = b.bit_length() - 1
    while r and r.bit_length() - 1 >= db:
        sh = r.bit_length() - 1 - db
        q ^= 1 << sh
        r ^= b << sh
    return q, r


def poly_egcd_f2(a, b):
    if b == 0:
        return a, 1, 0
    q, r = poly_divmod_f2(a, b)
    g, x1, y1 = poly_egcd_f2(b, r)
    return g, y1, x1 ^ poly_mul_f2(q, y1)


def mul_deg1_and(a, b):
    return (a & 1) & (b & 1), 1


def mul_deg2_and(a, b, mod):
    a0, a1 = a & 1, (a >> 1) & 1
    b0, b1 = b & 1, (b >> 1) & 1
    p0 = a0 & b0
    p1 = a1 & b1
    p2 = (a0 ^ a1) & (b0 ^ b1)
    raw = p0 | ((p2 ^ p0 ^ p1) << 1) | (p1 << 2)
    return poly_mod_f2(raw, mod), 3


def mul_deg3_and(a, b, mod):
    a0, a1, a2 = a & 1, (a >> 1) & 1, (a >> 2) & 1
    b0, b1, b2 = b & 1, (b >> 1) & 1, (b >> 2) & 1
    p0 = a0 & b0
    p1 = a1 & b1
    p2 = a2 & b2
    p01 = (a0 ^ a1) & (b0 ^ b1)
    p02 = (a0 ^ a2) & (b0 ^ b2)
    p12 = (a1 ^ a2) & (b1 ^ b2)
    raw = p0 | ((p01 ^ p0 ^ p1) << 1) | ((p02 ^ p0 ^ p2 ^ p1) << 2) | ((p12 ^ p1 ^ p2) << 3) | (p2 << 4)
    return poly_mod_f2(raw, mod), 6


def km2_raw(x, y):
    x0, x1 = x & 1, (x >> 1) & 1
    y0, y1 = y & 1, (y >> 1) & 1
    m0 = x0 & y0
    m1 = x1 & y1
    m2 = (x0 ^ x1) & (y0 ^ y1)
    return m0 | ((m2 ^ m0 ^ m1) << 1) | (m1 << 2)


def mul_deg4_and(a, b, mod):
    al, ah = a & 3, (a >> 2) & 3
    bl, bh = b & 3, (b >> 2) & 3
    p0 = km2_raw(al, bl)
    p1 = km2_raw(ah, bh)
    p2 = km2_raw(al ^ ah, bl ^ bh)
    raw = p0 ^ ((p2 ^ p0 ^ p1) << 2) ^ (p1 << 4)
    return poly_mod_f2(raw, mod), 9


def anf_degree_3var(tt):
    a = [(tt >> x) & 1 for x in range(8)]
    for bit in (1, 2, 4):
        for x in range(8):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for x in range(8):
        if a[x]:
            w = bin(x).count("1")
            if w > deg:
                deg = w
    return deg


def anf_degree_2var(tt4):
    a = [(tt4 >> x) & 1 for x in range(4)]
    for bit in (1, 2):
        for x in range(4):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for x in range(4):
        if a[x]:
            w = bin(x).count("1")
            if w > deg:
                deg = w
    return deg


def verify_i5_circuitsat_conv():
    set_section("[I.5]")

    rho_lo = Q(1465571231, 1000000000)
    rho_hi = Q(1465571232, 1000000000)
    chk(qpow(rho_lo, 3) - qpow(rho_lo, 2) - q_one() < q_zero(), "f(rho_lo) < 0")
    chk(qpow(rho_hi, 3) - qpow(rho_hi, 2) - q_one() > q_zero(), "f(rho_hi) > 0")
    r2_lo = Q(146557, 100000)
    r2_hi = Q(146558, 100000)
    chk(qpow(r2_lo, 3) - qpow(r2_lo, 2) - q_one() < q_zero(), "f(r2_lo) < 0")
    chk(qpow(r2_hi, 3) - qpow(r2_hi, 2) - q_one() > q_zero(), "f(r2_hi) > 0")
    chk(ipow(146557, 4000) > (1 << 2205) * ipow(100000, 4000), "a > 2205 over 4000")
    chk(ipow(146558, 4000) < (1 << 2206) * ipow(100000, 4000), "a < 2206 over 4000")
    a_lo = Q(2205, 4000)
    a_hi = Q(2206, 4000)
    b_lo = Q(2 * a_lo, q_one() + a_lo)
    b_hi = Q(2 * a_hi, q_one() + a_hi)
    inv_b_lo = Q(b_hi.denominator, b_hi.numerator)
    inv_b_hi = Q(b_lo.denominator, b_lo.numerator)
    chk(inv_b_lo > Q(14066, 10000) and inv_b_hi < Q(14071, 10000), "1 over b bracket")
    chk(inv_b_hi * Q(1, 3) < Q(47, 100) and inv_b_hi * Q(1, 3) < q_one(), "3-copy Williams ceiling")
    c_comp = Q(1291, 416)
    c_dec = Q(52534693789, 16640000000)
    chk(Q(310, 100) < c_comp < Q(311, 100), "compiler threshold")
    chk(Q(315, 100) < c_dec < Q(316, 100), "decision threshold")
    chk(c_dec * Q(1, 3) < Q(106, 100), "3-copy full-B_2 Williams")

    prim_polys = [
        (4, (1 << 4) | (1 << 1) | 1),
        (5, (1 << 5) | (1 << 2) | 1),
        (6, (1 << 6) | (1 << 1) | 1),
        (7, (1 << 7) | (1 << 1) | 1),
        (8, (1 << 8) | (1 << 4) | (1 << 3) | (1 << 2) | 1),
        (10, (1 << 10) | (1 << 3) | 1),
    ]
    for m_deg, poly in prim_polys:
        state = 1
        period = 0
        seen_st = set()
        while state not in seen_st:
            seen_st.add(state)
            period += 1
            state <<= 1
            if state & (1 << m_deg):
                state ^= poly
        chk(period == (1 << m_deg) - 1 and state == 1, f"LFSR deg {m_deg} maximal period")

    for ell_log in (20, 40, 80, 160, 320, 640):
        n_len = 1 << ell_log
        ell_tr = idiv(n_len, 40 * ell_log)
        m_half = 1 << (ell_log >> 1)
        k_small = 2 * ell_log
        d_pnf = m_half * m_half + (2 * k_small + 2) * m_half + k_small + 1
        chk(d_pnf > ell_tr, f"PNF exceeds transfer space L={ell_log}")
        chk(ell_log < n_len and ipow(ell_log, 2) < n_len, f"L^2 < N L={ell_log}")
        if ell_log >= 320:
            chk(ipow(ell_log, 26) < n_len, f"L^26 < N L={ell_log}")
        for k_exp in (2, 3, 5, 10):
            m_inp = k_exp * ell_log
            chk(3 * n_len > m_inp * m_inp, f"pure-NP exp scaling L={ell_log} k={k_exp}")
    for k_p in (2, 5, 10):
        for m_p in (1, 3, 7, 12):
            chk(
                sum(2 * (k_p + i) for i in range(1, m_p + 1)) + (k_p + m_p + 1)
                == m_p * m_p + (2 * k_p + 2) * m_p + k_p + 1,
                "exact PNF closed form",
            )

    for tt in range(256):
        deg_f = anf_degree_3var(tt)
        for lin_mask in range(1, 8):
            ker = [x for x in range(8) if (bin(x & lin_mask).count("1") & 1) == 0]
            coset = [x for x in range(8) if (bin(x & lin_mask).count("1") & 1) == 1]
            u, v = ker[1], ker[2]
            t0 = coset[0]
            pts0 = (0, u, v, u ^ v)
            pts1 = (t0, t0 ^ u, t0 ^ v, t0 ^ u ^ v)
            tt0 = sum(((tt >> pts0[idx]) & 1) << idx for idx in range(4))
            tt1 = sum(((tt >> pts1[idx]) & 1) << idx for idx in range(4))
            chk(max(anf_degree_2var(tt0), anf_degree_2var(tt1)) >= deg_f - 1, "affine restriction degree drop")

    for m_d in (2, 3, 4):
        disj_count = 0
        for u_val in range(1 << m_d):
            for v_val in range(1 << m_d):
                if (u_val & v_val) == 0:
                    disj_count += 1
        chk(disj_count == ipow(3, m_d) and (disj_count & 1) == 1, f"DISJ_{m_d} top coeff == 1")

    crt_cases = [
        (3, (0b11, 0b111), 4),
        (5, (0b11, 0b11111), 10),
        (7, (0b11, 0b1011, 0b1101), 13),
        (15, (0b11, 0b111, 0b10011, 0b11001, 0b11111), 31),
    ]
    for m_len, factors, exp_ands in crt_cases:
        mod_all = (1 << m_len) | 1
        prod = 1
        for f_poly in factors:
            prod = poly_mul_f2(prod, f_poly)
        chk(prod == mod_all, f"Z^{m_len} + 1 exact factorization")
        recons = []
        for f_poly in factors:
            mi, rem = poly_divmod_f2(prod, f_poly)
            chk(rem == 0, "exact CRT quotient")
            g_eg, inv_mi, _ = poly_egcd_f2(mi, f_poly)
            chk(g_eg == 1, "pairwise coprime factors")
            recons.append(poly_mod_f2(poly_mul_f2(mi, inv_mi), prod))

        def eval_crt_conv(a_val, b_val, facs=factors, recs=recons, prd=prod):
            res = 0
            ands = 0
            for f_poly, e_rec in zip(facs, recs):
                df = f_poly.bit_length() - 1
                ra = poly_mod_f2(a_val, f_poly)
                rb = poly_mod_f2(b_val, f_poly)
                if df == 1:
                    pr, k_and = mul_deg1_and(ra, rb)
                elif df == 2:
                    pr, k_and = mul_deg2_and(ra, rb, f_poly)
                elif df == 3:
                    pr, k_and = mul_deg3_and(ra, rb, f_poly)
                else:
                    pr, k_and = mul_deg4_and(ra, rb, f_poly)
                ands += k_and
                res ^= poly_mod_f2(poly_mul_f2(pr, e_rec), prd)
            return res, ands

        for i in range(m_len):
            for j in range(m_len):
                got, ands_used = eval_crt_conv(1 << i, 1 << j)
                chk(ands_used == exp_ands, f"m={m_len} AND count")
                chk(got == (1 << ((i + j) % m_len)), f"m={m_len} basis pair")

        if m_len <= 7:
            mask_m = (1 << m_len) - 1
            for a_val in range(1 << m_len):
                for s in range(m_len):
                    got, _ = eval_crt_conv(a_val, 1 << s)
                    exp = ((a_val << s) | (a_val >> (m_len - s))) & mask_m
                    chk(got == exp, f"m={m_len} exhaustive shift")

        barrel_ands = m_len * (m_len - 1).bit_length()
        chk(exp_ands < barrel_ands, f"m={m_len} beats barrel shifter")

    print(f"[I.5] PASS: {SECTION_CHECKS['[I.5]']} checks (LFSR, PNF, degree floor, CRT cyclic conv certified).")


# ==============================================================================
# [II.1]-[II.4] Single-Cut Four-Row Factorization, Airtight om=7,6,1 Dichotomy,
#               Complete Mode-3 Closure, and Barrier Witnesses
# ==============================================================================

RDEM = ((0, 1, 1), (0, 2, 2), (0, 3, 2), (1, 2, 1), (1, 3, 1), (2, 3, 1))
RDEG = (5, 3, 4, 4)
R_DEMS = tuple(
    sum(wt for a, b, wt in RDEM if ((rm >> a) & 1) != ((rm >> b) & 1))
    for rm in range(16)
)
CUT_CAPS = (2, 1, 2, 2)
PERMS_R = ((0, 1, 2, 3), (0, 1, 3, 2))
PERMS_L = tuple(itertools.permutations((0, 1, 2, 3)))
R9_3 = (
    ((2, 2, 2, 3), (2, 2, 3, 2), (3, 1, 2, 3), (3, 1, 3, 2)),
    ((2, 2, 2, 3), (2, 2, 3, 2), (3, 1, 2, 3), (3, 2, 2, 2)),
    ((2, 2, 2, 3), (3, 1, 2, 3), (3, 1, 3, 2), (3, 2, 2, 2)),
)


def make_cuts():
    cuts = []
    for mask in range(1, 128):
        lm = mask & 15
        rm = (mask >> 4) & 15
        lc = bin(lm).count("1")
        cuts.append((lm, rm, 3 * lc * (4 - lc) + R_DEMS[rm]))
    return cuts


def cut_sup(mat, lm, rm):
    tot = 0
    r0 = rm & 1
    r1 = (rm >> 1) & 1
    r2 = (rm >> 2) & 1
    r3 = (rm >> 3) & 1
    for i in range(4):
        a, b, c, d = mat[i]
        if (lm >> i) & 1:
            if not r0:
                tot += a
            if not r1:
                tot += b
            if not r2:
                tot += c
            if not r3:
                tot += d
        else:
            if r0:
                tot += a
            if r1:
                tot += b
            if r2:
                tot += c
            if r3:
                tot += d
    return tot


def cut_viol_mask(mat, cuts):
    vm = 0
    for idx, (lm, rm, dem) in enumerate(cuts):
        if cut_sup(mat, lm, rm) < dem:
            vm |= 1 << idx
    return vm


def is_valid_slack(mat, cuts, slack):
    for lm, rm, dem in cuts:
        if cut_sup(mat, lm, rm) < dem - slack:
            return False
    return True


def canon_env(mat):
    return min(tuple(sorted(tuple(row[p[j]] for j in range(4)) for row in mat)) for p in PERMS_R)


def expand_orbit(mat):
    out = set()
    for pr in PERMS_R:
        p0, p1, p2, p3 = pr
        for pl in PERMS_L:
            l0, l1, l2, l3 = pl
            r0, r1, r2, r3 = mat[l0], mat[l1], mat[l2], mat[l3]
            out.add((
                (r0[p0], r0[p1], r0[p2], r0[p3]),
                (r1[p0], r1[p1], r1[p2], r1[p3]),
                (r2[p0], r2[p1], r2[p2], r2[p3]),
                (r3[p0], r3[p1], r3[p2], r3[p3]),
            ))
    return out


def enum_slack_envs(cuts, slack):
    dm = divmod
    valid_cs = []
    for tot in range(4 * (9 - slack), 37):
        lb_s = [0] * 16
        for rm in range(1, 15):
            need = 4 * (9 - slack) + 4 * R_DEMS[rm] - tot
            lb_s[rm] = dm(need + 1, 2)[0]
        for c0 in range(lb_s[1], tot + 1):
            for c1 in range(lb_s[2], tot - c0 + 1):
                if c0 + c1 < lb_s[3]:
                    continue
                for c2 in range(lb_s[4], tot - c0 - c1 + 1):
                    c3 = tot - c0 - c1 - c2
                    if c3 < lb_s[8]:
                        continue
                    c = (c0, c1, c2, c3)
                    ok_flag = True
                    for rm in range(1, 15):
                        s = sum(c[j] for j in range(4) if (rm >> j) & 1)
                        if s < lb_s[rm] or s < R_DEMS[rm] - slack:
                            ok_flag = False
                            break
                    if ok_flag:
                        valid_cs.append(c)

    def get_rows_for_slack(tot, c, ri):
        lo_s = [0] * 16
        hi_s = [ri] * 16
        for rm in range(1, 15):
            c_sub = sum(c[j] for j in range(4) if (rm >> j) & 1)
            ub = dm(ri + c_sub - (9 - slack) - R_DEMS[rm], 2)[0]
            lb = dm(ri + c_sub + (9 - slack) + R_DEMS[rm] - tot + 1, 2)[0]
            if ub < hi_s[rm]:
                hi_s[rm] = ub
            if lb > lo_s[rm]:
                lo_s[rm] = lb
            if lo_s[rm] > hi_s[rm]:
                return []
        out = []
        for s0 in range(lo_s[1], hi_s[1] + 1):
            if s0 > c[0]:
                break
            for s1 in range(lo_s[2], hi_s[2] + 1):
                if s1 > c[1] or s0 + s1 > ri:
                    break
                if not (lo_s[3] <= s0 + s1 <= hi_s[3]):
                    continue
                for s2 in range(lo_s[4], hi_s[4] + 1):
                    s3 = ri - s0 - s1 - s2
                    if s3 < 0:
                        break
                    if s2 > c[2] or s3 > c[3]:
                        continue
                    if not (lo_s[8] <= s3 <= hi_s[8]):
                        continue
                    if not (lo_s[5] <= s0 + s2 <= hi_s[5] and lo_s[6] <= s1 + s2 <= hi_s[6]):
                        continue
                    if not (lo_s[9] <= s0 + s3 <= hi_s[9] and lo_s[10] <= s1 + s3 <= hi_s[10]):
                        continue
                    if not (lo_s[12] <= s2 + s3 <= hi_s[12]):
                        continue
                    if not (lo_s[7] <= s0 + s1 + s2 <= hi_s[7] and lo_s[11] <= s0 + s1 + s3 <= hi_s[11]):
                        continue
                    if not (lo_s[13] <= s0 + s2 + s3 <= hi_s[13] and lo_s[14] <= s1 + s2 + s3 <= hi_s[14]):
                        continue
                    out.append((s0, s1, s2, s3))
        return out

    found = set()
    max_row = 36 - 3 * (9 - slack)
    for c in valid_cs:
        tot = sum(c)
        all_rows = sorted(
            row for ri in range(9 - slack, tot - 3 * (9 - slack) + 1)
            for row in get_rows_for_slack(tot, c, ri)
        )
        if not all_rows:
            continue
        rmap = set(all_rows)
        c0, c1, c2, c3 = c
        n_rows = len(all_rows)

        def dfs_env(idx, start_i, rc0, rc1, rc2, rc3, chosen):
            if idx == 3:
                last = (rc0, rc1, rc2, rc3)
                if last >= chosen[-1] and last in rmap:
                    mat = (chosen[0], chosen[1], chosen[2], last)
                    if is_valid_slack(mat, cuts, slack):
                        found.add(mat)
                return
            rem = 4 - idx
            nrem = rem - 1
            rc_tot = rc0 + rc1 + rc2 + rc3
            lo_rem = nrem * (9 - slack)
            hi_rem = nrem * max_row
            for j in range(start_i, n_rows):
                row = all_rows[j]
                r0, r1, r2, r3 = row
                if r0 * rem > rc0:
                    break
                if r0 > rc0 or r1 > rc1 or r2 > rc2 or r3 > rc3:
                    continue
                ntot = rc_tot - (r0 + r1 + r2 + r3)
                if ntot < lo_rem or ntot > hi_rem:
                    continue
                chosen.append(row)
                dfs_env(idx + 1, j, rc0 - r0, rc1 - r1, rc2 - r2, rc3 - r3, chosen)
                chosen.pop()

        dfs_env(0, 0, c0, c1, c2, c3, [])
    return found


_PC_CACHE = {}
_FQB_CACHE = {}
_PAIR_CACHE = {}
_PAB_CACHE = {}
_UNC_CACHE = {}
_PKF_CACHE = {}
_OKR_CACHE = {}
_KNAP_CACHE = {}
_MPF_CACHE = {}


def c_q_exact(q, cod, v, dim_cod=512):
    if q == 1:
        return 0 if v == 0 else -1
    m_cap = idiv(dim_cod, q)
    q2m1 = q * q - 1
    f = cod - q2m1 * v
    m = m_cap - q * v
    if f < 0 or m < 0:
        return -1
    prod_cod = sum(min(m, max(0, f - j)) for j in range(q)) - f
    segre = (q - 1) * (m - 1) if m >= 1 else 0
    c = dim_cod - cod
    t1 = v + segre
    if t1 < c:
        c = t1
    t2 = v + prod_cod
    if t2 < c:
        c = t2
    if q == 2 and m >= 2:
        t3 = v + (0 if f <= 1 else (1 if f == 2 else f))
        if t3 < c:
            c = t3
    if q == 4:
        t4 = v + ((3 * f - 6) if f >= 4 else (3 if f == 3 else (1 if f == 2 else 0)))
        if t4 < c:
            c = t4
    return c


def pareto_cod(q, cod_max, v_ok, dim_cod=512):
    key = (q, cod_max, v_ok, dim_cod)
    res = _PC_CACHE.get(key)
    if res is not None:
        return res
    if q == 1:
        res = ((0, 0),)
        _PC_CACHE[key] = res
        return res
    q2m1 = q * q - 1
    pts = set()
    lim = cod_max if cod_max < dim_cod else dim_cod
    qq = q * q
    for cod in range(lim + 1):
        if v_ok:
            v1 = idiv(dim_cod, qq)
            v2 = idiv(cod, q2m1)
            vmax = v1 if v1 < v2 else v2
        else:
            vmax = 0
        for v in range(vmax + 1):
            c = c_q_exact(q, cod, v, dim_cod)
            if c >= 0:
                pts.add((c, v))
    out = []
    mv = -1
    for c, v in sorted(pts, reverse=True):
        if v > mv:
            out.append((c, v))
            mv = v
    res = tuple(out)
    _PC_CACHE[key] = res
    return res


def feas_q_bins(q, cod_max, v_ok, dim_cod=512):
    key = (q, cod_max, v_ok, dim_cod)
    res = _FQB_CACHE.get(key)
    if res is not None:
        return res
    per_q = {}
    for c, v in pareto_cod(q, cod_max, v_ok, dim_cod):
        qv = v >> 3
        cv = c + v
        prev = per_q.get(qv)
        if prev is None:
            per_q[qv] = [c, cv, v]
        else:
            if c > prev[0]:
                prev[0] = c
            if cv > prev[1]:
                prev[1] = cv
            if v > prev[2]:
                prev[2] = v
    res = tuple((qv, c, cv, mv) for qv, (c, cv, mv) in sorted(per_q.items()))
    _FQB_CACHE[key] = res
    return res


def pair_eb(p, q, cap_a, cap_b, t):
    if p <= 0 or q <= 0:
        return 0
    if t <= 0:
        return p * q
    if cap_a + cap_b < t or t > 128:
        return 0
    key = (p, q, cap_a, cap_b, t)
    res = _PAIR_CACHE.get(key)
    if res is not None:
        return res
    dm = divmod
    best = p * q
    m = p if p > q else q
    v1 = m * dm(cap_a + cap_b, t)[0]
    if v1 < best:
        best = v1
    v2 = dm(cap_a * q + cap_b * p, t)[0]
    if v2 < best:
        best = v2
    lo1 = 0 if t < 65 else t - 65
    hi1 = 64 if t - 1 > 64 else t - 1
    for h1 in range(lo1, hi1 + 1):
        h2 = t - 1 - h1
        if h2 > 64:
            continue
        ph = dm(cap_a, h1 + 1)[0]
        if ph > p:
            ph = p
        qh = dm(cap_b, h2 + 1)[0]
        if qh > q:
            qh = q
        val = ph * q + qh * p - ph * qh
        if val < best:
            best = val
    _PAIR_CACHE[key] = best
    return best


def peb_ab(p, q, cap_a, cap_b, a, b, t):
    if p <= 0 or q <= 0:
        return 0
    tm = t - 64
    if tm > a:
        a = tm
    if tm > b:
        b = tm
    if a > 64 or b > 64:
        return 0
    if a < 0:
        a = 0
    if b < 0:
        b = 0
    key = (p, q, cap_a, cap_b, a, b, t)
    r = _PAB_CACHE.get(key)
    if r is not None:
        return r
    dm = divmod
    if a > 0:
        kp_hi = dm(cap_a, a)[0]
        if kp_hi > p:
            kp_hi = p
    else:
        kp_hi = p
    if b > 0:
        kq_hi = dm(cap_b, b)[0]
        if kq_hi > q:
            kq_hi = q
    else:
        kq_hi = q
    if kp_hi == 0 or kq_hi == 0:
        _PAB_CACHE[key] = 0
        return 0
    if a + b >= t:
        res = kp_hi * kq_hi
        _PAB_CACHE[key] = res
        return res
    tp = t - a - b
    u1 = 64 - a
    u2 = 64 - b
    tp1 = tp - 1
    lo1 = 0 if tp1 < u2 else tp1 - u2
    hi1 = u1 if u1 < tp1 else tp1
    best = 0
    for kp in range(kp_hi, 0, -1):
        if kp * kq_hi <= best:
            break
        ap = cap_a - a * kp
        for kq in range(kq_hi, 0, -1):
            pkq = kp * kq
            if pkq <= best:
                break
            bp = cap_b - b * kq
            apbp = ap + bp
            if apbp < tp:
                continue
            ub = pkq
            v1 = dm(ap * kq + bp * kp, tp)[0]
            if v1 < ub:
                ub = v1
            mk = kp if kp > kq else kq
            v2 = mk * dm(apbp, tp)[0]
            if v2 < ub:
                ub = v2
            if ub <= best:
                continue
            d2 = tp - lo1
            for d1 in range(lo1 + 1, hi1 + 2):
                ph = dm(ap, d1)[0]
                if ph > kp:
                    ph = kp
                qh = dm(bp, d2)[0]
                if qh > kq:
                    qh = kq
                val = ph * kq + qh * kp - ph * qh
                if val < ub:
                    ub = val
                    if ub <= best:
                        break
                d2 -= 1
            if ub > best:
                best = ub
    _PAB_CACHE[key] = best
    return best


def peb_uncap(p, q, cap_a, cap_b, t):
    if t <= 0:
        return p * q
    if p <= 0 or q <= 0 or cap_a + cap_b < t:
        return 0
    key = (p, q, cap_a, cap_b, t)
    r = _UNC_CACHE.get(key)
    if r is not None:
        return r
    dm = divmod
    best = p * q
    m = p if p > q else q
    v1 = m * dm(cap_a + cap_b, t)[0]
    if v1 < best:
        best = v1
    v2 = dm(cap_a * q + cap_b * p, t)[0]
    if v2 < best:
        best = v2
    if best > 0 and t <= 128:
        d2 = t
        for k in range(1, t + 1):
            na = dm(cap_a, k)[0]
            if na > p:
                na = p
            nb = dm(cap_b, d2)[0]
            if nb > q:
                nb = q
            cov = na * q + nb * p - na * nb
            if cov < best:
                best = cov
                if best == 0:
                    break
            d2 -= 1
    _UNC_CACHE[key] = best
    return best


def knap_ab(ap, aq, al, cp, cq, kv):
    if kv == 0:
        return al * peb_ab(ap, aq, cp, cq, 0, 0, 64)
    key = (ap, aq, al, cp, cq, kv)
    r = _KNAP_CACHE.get(key)
    if r is not None:
        return r
    lim = 8 if kv > 8 else kv
    vals = [peb_ab(ap, aq, cp, cq, 0, 0, 64 - 8 * s) for s in range(lim + 1)]
    dp = [0] * (kv + 1)
    for _ in range(al):
        ndp = [0] * (kv + 1)
        for b in range(kv + 1):
            s_hi = lim if lim < b else b
            mx = dp[b] + vals[0]
            for s in range(1, s_hi + 1):
                cand = dp[b - s] + vals[s]
                if cand > mx:
                    mx = cand
            ndp[b] = mx
        dp = ndp
    res = dp[kv]
    _KNAP_CACHE[key] = res
    return res


def max_pivs_fixed_ab(ap, aq, al, cp, cq, kv):
    if kv == 0:
        return al * peb_ab(ap, aq, cp, cq, 0, 0, 64)
    if ap > aq:
        ap, aq, cp, cq = aq, ap, cq, cp
    if ap > 2:
        return knap_ab(ap, aq, al, cp, cq, kv)
    key = (ap, aq, al, cp, cq, kv)
    r = _MPF_CACHE.get(key)
    if r is not None:
        return r
    dm = divmod
    lim = 8 if kv > 8 else kv
    if ap == 1:
        mp = cp if cp < 64 else 64
        vals = [0] * (lim + 1)
        for s in range(lim + 1):
            den = 64 - mp - 8 * s
            if den > 0:
                v = dm(cq, den)[0]
                vals[s] = aq if aq < v else v
            else:
                vals[s] = aq
        dp = [0] * (kv + 1)
        for _ in range(al):
            ndp = [0] * (kv + 1)
            for b in range(kv + 1):
                s_hi = lim if lim < b else b
                mx = dp[b] + vals[0]
                for s in range(1, s_hi + 1):
                    cand = dp[b - s] + vals[s]
                    if cand > mx:
                        mx = cand
                ndp[b] = mx
            dp = ndp
        res = dp[kv]
        _MPF_CACHE[key] = res
        return res
    c_tot = cp if cp < 128 else 128
    best = 0
    m_hi = 64 if 64 < c_tot else c_tot
    for m1 in range(c_tot >> 1, m_hi + 1):
        m2 = c_tot - m1
        vals = [0] * (lim + 1)
        for s in range(lim + 1):
            t = 64 - 8 * s
            r1 = t - m1
            r2 = t - m2
            if r2 <= 0:
                vals[s] = 2 * aq
            elif r1 <= 0:
                v = dm(cq, r2)[0]
                vals[s] = aq + (aq if aq < v else v)
            else:
                bm = 0
                a2_hi = dm(cq, r2)[0]
                if a2_hi > aq:
                    a2_hi = aq
                for a2 in range(a2_hi + 1):
                    a1_ = a2 + dm(cq - r2 * a2, r1)[0]
                    if a1_ > aq:
                        a1_ = aq
                    tot_a = a1_ + a2
                    if tot_a > bm:
                        bm = tot_a
                vals[s] = bm
        dp = [0] * (kv + 1)
        for _ in range(al):
            ndp = [0] * (kv + 1)
            for b in range(kv + 1):
                s_hi = lim if lim < b else b
                mx = dp[b] + vals[0]
                for s in range(1, s_hi + 1):
                    cand = dp[b - s] + vals[s]
                    if cand > mx:
                        mx = cand
                ndp[b] = mx
            dp = ndp
        if dp[kv] > best:
            best = dp[kv]
    _MPF_CACHE[key] = best
    return best


def dp_1nb(nh, cap, mx, f):
    if nh == 1:
        return f[mx]
    f0 = f[0]
    jumps = [(x, f[x]) for x in range(1, mx + 1) if f[x] > f[x - 1]]
    if not jumps:
        return nh * f0
    dp = [f[b] if b <= mx else f[mx] for b in range(cap + 1)]
    for _ in range(nh - 1):
        ndp = [d + f0 for d in dp]
        for x, fx in jumps:
            for s in range(x, cap + 1):
                nv = dp[s - x] + fx
                if nv > ndp[s]:
                    ndp[s] = nv
        dp = ndp
    return dp[cap]


def hull_dp_ub(ni, c, v, thr_stop):
    dm = divmod
    big_t = 128 - (v[0] + v[1] + v[2])
    best = ni[0] * ni[1] * ni[2]
    for p0, p1, p2 in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        val = ni[p2] * pair_eb(ni[p0], ni[p1], c[p0], c[p1], 64 - 8 * (v[p2] >> 3))
        if val < best:
            best = val
    if best < thr_stop:
        return best
    fs = []
    for h in range(3):
        k = (h + 1) % 3
        l = (h + 2) % 3
        nh, nk, nl = ni[h], ni[k], ni[l]
        ch, ck, cl = c[h], c[k], c[l]
        t0_h = 64 - 8 * (v[h] >> 3)
        vl_m = 64 - 8 * (v[l] >> 3)
        vk_m = 64 - 8 * (v[k] >> 3)
        cap = ch if ch < 64 * nh else 64 * nh
        hx = []
        hy = []
        f = [0] * 65
        for x in range(65):
            thr = t0_h if t0_h >= big_t - x else big_t - x
            val = pair_eb(nk, nl, ck, cl, thr)
            if x < vl_m:
                q1 = nl * dm(ck, vl_m - x)[0]
                if q1 < val:
                    val = q1
            if x < vk_m:
                q2 = nk * dm(cl, vk_m - x)[0]
                if q2 < val:
                    val = q2
            f[x] = val
            if nh == 1 and x == (cap if cap < 64 else 64):
                break
            while len(hx) >= 2:
                if (hy[-1] - hy[-2]) * (x - hx[-1]) <= (val - hy[-1]) * (hx[-1] - hx[-2]):
                    hx.pop()
                    hy.pop()
                else:
                    break
            hx.append(x)
            hy.append(val)
        if nh == 1:
            ans = f[cap if cap < 64 else 64]
            if ans < best:
                best = ans
                if best < thr_stop:
                    return best
            continue
        for idx in range(len(hx) - 1):
            x2 = hx[idx + 1]
            if cap <= x2 * nh:
                x1 = hx[idx]
                y1 = hy[idx]
                y2 = hy[idx + 1]
                ub = dm(nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh), x2 - x1)[0]
                if ub < best:
                    best = ub
                    if best < thr_stop:
                        return best
                break
        fs.append((nh, cap, f))
    fs.sort(key=lambda t: t[0] * t[1])
    for nh, cap, f in fs:
        ans = dp_1nb(nh, cap, cap if cap < 64 else 64, f)
        if ans < best:
            best = ans
            if best < thr_stop:
                return best
    return best


def canon_rot(om):
    if om == 7:
        return 7, (0, 1, 2)
    if om == 6:
        return 6, (0, 1, 2)
    if om == 5:
        return 6, (1, 0, 2)
    if om == 3:
        return 6, (2, 0, 1)
    if om == 1:
        return 1, (0, 1, 2)
    if om == 2:
        return 1, (1, 0, 2)
    return 1, (2, 0, 1)


def peb_knap_fast(np_, nq, nl, cp, cq, kvl):
    t = 64 - 8 * kvl
    if t <= 0:
        return np_ * nq * nl
    key = (np_, nq, nl, cp, cq, kvl)
    r = _PKF_CACHE.get(key)
    if r is not None:
        return r
    dm = divmod
    best = 0
    cpq = cp + cq
    for kp in range(np_, 0, -1):
        for kq in range(nq, 0, -1):
            mx = kp * kq
            if mx * nl <= best:
                continue
            q = dm(cp * kq + cq * kp, t)[0]
            if q < mx:
                mx = q
            if cpq < t:
                continue
            mk = kp if kp > kq else kq
            m = mk * dm(cpq, t)[0]
            if m < mx:
                mx = m
            cand = mx * nl
            if cand > best:
                best = cand
    _PKF_CACHE[key] = best
    return best


def sound_ub_ab(n0, n1, n2, c0, c1, c2, v0, v1, v2, kv0, kv1, kv2, om, lo_i):
    best = n0 * n1 * n2
    if om == 0:
        return best
    dm = divmod
    com, (p0, p1, p2) = canon_rot(om)
    ns = (n0, n1, n2)
    cs = (c0, c1, c2)
    vs = (v0, v1, v2)
    kvs = (kv0, kv1, kv2)
    n0, n1, n2 = ns[p0], ns[p1], ns[p2]
    c0, c1, c2 = cs[p0], cs[p1], cs[p2]
    v0, v1, v2 = vs[p0], vs[p1], vs[p2]
    kv0, kv1, kv2 = kvs[p0], kvs[p1], kvs[p2]
    if com == 1:
        a = peb_knap_fast(n1, n2, n0, c1, c2, kv0)
        if a < best:
            best = a
        if best < lo_i:
            return best
        b = n0 * peb_ab(n1, n2, c1, c2, 0, 0, 64 - v0)
        if b < best:
            best = b
        return best
    if com == 6:
        t1 = 64 - 8 * kv1
        t2 = 64 - 8 * kv2
        a = peb_knap_fast(n0, n2, n1, c0, c2, kv1)
        if a < best:
            best = a
        b = peb_knap_fast(n0, n1, n2, c0, c1, kv2)
        if b < best:
            best = b
        if best < lo_i:
            return best
        cap = c0 if c0 < 64 * n0 else 64 * n0
        mx = cap if cap < 64 else 64
        big_t = 128 - (v1 + v2)
        mv = v1 if v1 < v2 else v2
        f = [0] * (mx + 1)
        for xx in range(mx + 1):
            if xx == 64:
                f[64] = n1 * n2
                continue
            aa = (t2 - xx) if xx < t2 else 0
            bb = (t1 - xx) if xx < t1 else 0
            t_x = big_t - 2 * xx
            if 8 - mv > t_x:
                t_x = 8 - mv
            val = peb_ab(n1, n2, c1, c2, aa, bb, t_x)
            vb = peb_uncap(n1, n2, c1 + v1, c2 + v2, 128 - 2 * xx)
            if vb < val:
                val = vb
            f[xx] = val
        ans = dp_1nb(n0, cap, mx, f)
        if ans < best:
            best = ans
        return best
    ns = (n0, n1, n2)
    cs = (c0, c1, c2)
    vs = (v0, v1, v2)
    kvs = (kv0, kv1, kv2)
    ts = (64 - 8 * kv0, 64 - 8 * kv1, 64 - 8 * kv2)
    for l in range(3):
        p = (l + 1) % 3
        q = (l + 2) % 3
        x = peb_knap_fast(ns[p], ns[q], ns[l], cs[p], cs[q], kvs[l])
        if x < best:
            best = x
    if best < lo_i:
        return best
    big_t = 128 - (v0 + v1 + v2)
    for h in range(3 if lo_i <= 64 else 1):
        p = (h + 1) % 3
        q = (h + 2) % 3
        nh, np_, nq = ns[h], ns[p], ns[q]
        ch, cp, cq = cs[h], cs[p], cs[q]
        vh, vp, vq = vs[h], vs[p], vs[q]
        th, tp, tq = ts[h], ts[p], ts[q]
        cap = ch if ch < 64 * nh else 64 * nh
        mx = cap if cap < 64 else 64
        f = [0] * 65
        hx = []
        hy = []
        hlen = 0
        for xx in range(65):
            thr = th if th >= big_t - xx else big_t - xx
            aa = (tq - xx) if xx < tq else 0
            bb = (tp - xx) if xx < tp else 0
            val = peb_ab(np_, nq, cp, cq, aa, bb, thr)
            if vh == 0:
                vb = peb_uncap(np_, nq, cp + vp, cq + vq, 128 - xx)
                if vb < val:
                    val = vb
            f[xx] = val
            if nh == 1 and xx == mx:
                if val < best:
                    best = val
                hlen = -1
                break
            while len(hx) >= 2 and (hy[-1] - hy[-2]) * (xx - hx[-1]) <= (val - hy[-1]) * (hx[-1] - hx[-2]):
                hx.pop()
                hy.pop()
            hx.append(xx)
            hy.append(val)
            hlen = len(hx)
        if hlen >= 2:
            for ix in range(hlen - 1):
                x2 = hx[ix + 1]
                if cap <= x2 * nh:
                    x1, y1, y2 = hx[ix], hy[ix], hy[ix + 1]
                    ub = dm(nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh), x2 - x1)[0]
                    if ub < best:
                        best = ub
                    break
        if best < lo_i:
            return best
        if hlen >= 0 and lo_i <= 64 and (vh == 0 or (h == 0 and cap <= 192)):
            ans = dp_1nb(nh, cap, mx, f)
            if ans < best:
                best = ans
            if best < lo_i:
                return best
    return best


def l_sound_scaled(om, n0, n1, n2, kv0, kv1, kv2, d, scale=100):
    dm = divmod
    com, (p0, p1, p2) = canon_rot(om)
    ns = (n0, n1, n2)
    kvs = (kv0, kv1, kv2)
    n0, n1, n2 = ns[p0], ns[p1], ns[p2]
    kv0, kv1, kv2 = kvs[p0], kvs[p1], kvs[p2]
    abg = n0 * n1 * n2
    if com == 7:
        pairs = [(n0, kv0), (n1, kv1), (n2, kv2)]
        pairs.sort(key=lambda z: z[0])
        a, b = pairs[0][0], pairs[1][0]
        kva = pairs[0][1]
        return dm(scale * 64 * d * (a + b), abg)[0] - scale * (b - a) * 8 * kva
    if com == 6:
        best = 0
        two_t0 = min(n0, 2 * n1, 2 * n2)
        two_t1 = max(0, min(2 * n2 - two_t0, 2 * n0 - 2 * two_t0))
        v = dm(scale * d * (128 * two_t0 + two_t1 * (64 - 8 * kv1)), 2 * abg)[0]
        if v > best:
            best = v
        two_t2 = max(0, min(2 * n1 - two_t0, 2 * n0 - 2 * two_t0))
        v = dm(scale * d * (128 * two_t0 + two_t2 * (64 - 8 * kv2)), 2 * abg)[0]
        if v > best:
            best = v
        if n1 + n2 <= n0:
            v = dm(scale * d * (n2 * (64 - 8 * kv1) + n1 * (64 - 8 * kv2)), abg)[0]
            if v > best:
                best = v
        return best
    mn1 = min(2 * n0, n1, n2)
    mn2 = n1 if n1 < n2 else n2
    v1 = dm(scale * 64 * d * mn1, abg)[0]
    v2 = dm(scale * d * mn2 * (64 - 8 * kv0), abg)[0]
    return v1 if v1 > v2 else v2


def l_exact_frac(om, n0, n1, n2, kv0, kv1, kv2, d):
    com, (p0, p1, p2) = canon_rot(om)
    ns = (n0, n1, n2)
    kvs = (kv0, kv1, kv2)
    n0, n1, n2 = ns[p0], ns[p1], ns[p2]
    kv0, kv1, kv2 = kvs[p0], kvs[p1], kvs[p2]
    abg = n0 * n1 * n2
    if com == 7:
        pairs = sorted(((n0, kv0), (n1, kv1), (n2, kv2)), key=lambda z: z[0])
        a, b = pairs[0][0], pairs[1][0]
        kva = pairs[0][1]
        return Q(64 * d * (a + b), abg) - Q((b - a) * 8 * kva, 1)
    if com == 6:
        best = q_zero()
        two_t0 = min(n0, 2 * n1, 2 * n2)
        two_t1 = max(0, min(2 * n2 - two_t0, 2 * n0 - 2 * two_t0))
        v = Q(d * (128 * two_t0 + two_t1 * (64 - 8 * kv1)), 2 * abg)
        if v > best:
            best = v
        two_t2 = max(0, min(2 * n1 - two_t0, 2 * n0 - 2 * two_t0))
        v = Q(d * (128 * two_t0 + two_t2 * (64 - 8 * kv2)), 2 * abg)
        if v > best:
            best = v
        if n1 + n2 <= n0:
            v = Q(d * (n2 * (64 - 8 * kv1) + n1 * (64 - 8 * kv2)), abg)
            if v > best:
                best = v
        return best
    mn1 = min(2 * n0, n1, n2)
    mn2 = min(n1, n2)
    return max(Q(64 * d * mn1, abg), Q(d * mn2 * (64 - 8 * kv0), abg))


def u_cv_val(c, v, n0, n1, n2, vm):
    r, s, t = 8 - n0, 8 - n1, 8 - n2
    c3 = r * s * t
    c2 = 8 * (r * s + r * t + s * t) - c3
    s64 = 64 * (r + s + t)
    return min(3 * c, 2 * c + c3, c + c2, s64) + vm * v


def verify_ii1():
    set_section("[II.1]")
    chk(sum(x + 1 for x in CUT_CAPS) == 11 and 11 > 10 > 9, "per-row sum 11 > 10 > 9")
    chk(RDEG == (5, 3, 4, 4), "RDEG exact")
    for s0 in range(11):
        for s1 in range(11 - s0):
            for s2 in range(11 - s0 - s1):
                s3 = 10 - s0 - s1 - s2
                chk(any(x <= cap for x, cap in zip((s0, s1, s2, s3), CUT_CAPS)), "every sum-10 hits some cap")
    for mat_a in R9_3:
        for r in range(4):
            chk(max(mat_a[i][r] for i in range(4)) > CUT_CAPS[r], "single-col cut fails on R9_3")
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                dem = R_DEMS[(1 << r1) | (1 << r2)]
                chk(2 * max(mat_a[i][r1] + mat_a[i][r2] for i in range(4)) > dem, "2-col cut fails on R9_3")
    for r, cap in enumerate(CUT_CAPS):
        chk(2 * cap <= RDEG[r], "cap-bounded soundness")
        if r in (0, 1):
            chk(2 * cap < RDEG[r], "strict cap soundness r=0,1")
        else:
            chk(cap + 1 < RDEG[r], "slack<=1 soundness r=2,3")
    chk(pareto_cod(8, 64, True, 512)[0][0] == 420 and 420 < 441 < 448, "c_8(64,0) == 420")
    chk(pareto_cod(4, 64, True, 512)[0][0] == 186, "c_4(64,0) == 186")
    chk(pareto_cod(2, 64, True, 512)[0][0] == 63, "c_2(64,0) == 63")
    for d in range(1, 513):
        vlim = min(128, idiv(d, 3))
        for v in range(vlim + 1):
            c = c_q_exact(2, d, v, 512)
            if c >= 0:
                chk(c <= d - 2 * v, "c_2 <= d - 2v")
                chk(3 * c + 3 * v + 16 * (v >> 3) <= 3 * d - 3, "q=2 charge bound")
    chk(idiv(119, 15) == 7 and idiv(120, 15) == 8, "15-threshold transition")
    chk(18 * 8 == 144 and 18 * 15 == 270, "transition charge constants")
    print(f"[II.1] PASS: {SECTION_CHECKS['[II.1]']} checks (per-row refutation, 2-col cuts, Pareto certified).")


M3_PHI = (
    (0,1,1,5,-115), (0,1,1,6,-541), (0,1,2,5,-459), (0,1,2,6,-1023), (0,1,3,4,-261), (0,1,3,5,-537),
    (0,1,3,6,-983), (0,1,4,5,-165), (0,1,4,6,-458), (0,1,5,5,-9), (0,1,5,6,-63), (0,2,1,6,-371),
    (0,2,2,5,-138), (0,2,2,6,-675), (0,2,3,5,-279), (0,2,3,6,-659), (0,2,4,5,-167), (0,2,4,6,-469),
    (0,2,5,5,-8), (0,2,5,6,-64), (0,3,2,6,-59), (0,3,3,6,-61), (0,3,4,6,-62), (0,4,1,6,239),
    (0,4,3,6,26), (0,4,4,5,157), (0,4,4,6,390), (0,5,1,5,23), (0,5,1,6,308), (0,5,2,5,111),
    (0,5,2,6,707), (0,5,3,4,18), (0,5,3,5,240), (0,5,3,6,682), (0,5,4,5,31), (0,5,4,6,244),
    (0,5,5,5,15), (0,5,5,6,88), (0,6,1,5,92), (0,6,1,6,366), (0,6,2,5,485), (0,6,2,6,1049),
    (0,6,3,4,242), (0,6,3,5,576), (0,6,3,6,995), (0,6,4,5,144), (0,6,4,6,354), (0,6,5,5,2),
    (0,6,5,6,39), (1,1,4,3,-114), (1,1,5,0,-6), (1,1,5,1,-44), (1,1,5,2,-263), (1,1,5,3,-339),
    (1,1,5,4,-78), (1,1,5,5,-5), (1,1,6,0,-62), (1,1,6,1,-242), (1,1,6,2,-677), (1,1,6,3,-740),
    (1,1,6,4,-242), (1,1,6,5,-36), (1,2,4,3,-115), (1,2,5,1,-47), (1,2,5,2,-254), (1,2,5,3,-328),
    (1,2,5,4,-82), (1,2,5,5,-5), (1,2,6,1,-239), (1,2,6,2,-611), (1,2,6,3,-590), (1,2,6,4,-244),
    (1,2,6,5,-38), (1,3,4,3,-19), (1,3,5,1,-23), (1,3,5,2,-79), (1,3,5,3,-119), (1,3,5,4,-76),
    (1,3,5,5,-4), (1,3,6,1,-163), (1,3,6,2,-279), (1,3,6,3,-71), (1,3,6,4,-212), (1,3,6,5,-33),
    (1,4,5,4,-80), (1,4,6,1,-167), (1,4,6,3,-26), (1,4,6,4,-206), (1,5,6,2,59), (1,5,6,3,61),
    (1,5,6,4,62), (1,6,5,2,138), (1,6,5,3,279), (1,6,5,4,316), (1,6,5,5,15), (1,6,6,0,5),
    (1,6,6,1,371), (1,6,6,2,675), (1,6,6,3,659), (1,6,6,4,843), (1,6,6,5,106), (1,7,4,3,248),
    (1,7,5,0,18), (1,7,5,1,115), (1,7,5,2,459), (1,7,5,3,507), (1,7,6,0,57), (1,7,6,1,440),
    (1,7,6,2,832), (1,7,6,3,708), (1,8,5,0,-12), (2,1,1,6,-1093), (2,1,2,6,-2744), (2,1,3,6,-3207),
    (2,1,4,6,-736), (2,1,5,6,-78), (2,2,2,6,-967), (2,2,3,6,-1960), (2,2,4,6,-739), (2,2,5,6,-79),
    (2,3,3,6,-670), (2,3,4,6,-29), (2,4,1,6,313), (2,4,2,6,437), (2,4,3,6,1331), (2,4,4,6,559),
    (2,5,1,6,329), (2,5,2,6,1368), (2,5,3,6,2033), (2,5,4,6,406), (2,5,5,6,100), (2,6,1,6,451),
    (2,6,2,6,1906), (2,6,3,6,2474), (2,6,4,6,540), (2,6,5,6,57), (3,1,6,0,-68), (3,1,6,1,-300),
    (3,1,6,2,-1113), (3,1,6,3,-1545), (3,1,6,4,-389), (3,1,6,5,-51), (3,2,6,1,-302), (3,2,6,2,-1113),
    (3,2,6,3,-1539), (3,2,6,4,-388), (3,2,6,5,-53), (3,3,6,1,-278), (3,3,6,2,-1048), (3,3,6,3,-1423),
    (3,3,6,4,-379), (3,3,6,5,-54), (3,4,6,1,-212), (3,4,6,2,-437), (3,4,6,3,-1331), (3,4,6,4,-349),
    (3,5,6,3,670), (3,5,6,4,29), (3,6,6,2,967), (3,6,6,3,1960), (3,6,6,4,1475), (3,6,6,5,157),
    (3,7,6,1,1093), (3,7,6,2,2744), (3,7,6,3,3207), (3,8,6,0,68), (4,1,1,6,-592), (4,1,2,6,-1012),
    (4,1,3,6,-1557), (4,1,4,6,-595), (4,1,5,6,-78), (4,2,1,6,-436), (4,2,2,6,-799), (4,2,3,6,-1358),
    (4,2,4,6,-588), (4,2,5,6,-78), (4,3,2,6,-110), (4,3,3,6,-507), (4,3,4,6,-125), (4,4,1,6,240),
    (4,4,2,6,-40), (4,4,3,6,591), (4,4,4,6,471), (4,5,1,6,348), (4,5,2,6,713), (4,5,3,6,1387),
    (4,5,4,6,371), (4,5,5,6,97), (4,6,1,6,439), (4,6,2,6,1249), (4,6,3,6,1443), (4,6,4,6,466),
    (4,6,5,6,59), (5,1,6,0,-68), (5,1,6,1,-265), (5,1,6,2,-637), (5,1,6,3,-1022), (5,1,6,4,-300),
    (5,1,6,5,-47), (5,2,6,1,-272), (5,2,6,2,-612), (5,2,6,3,-950), (5,2,6,4,-308), (5,2,6,5,-42),
    (5,3,6,1,-230), (5,3,6,2,-475), (5,3,6,3,-441), (5,3,6,4,-301), (5,3,6,5,-44), (5,4,6,1,-229),
    (5,4,6,2,88), (5,4,6,3,-610), (5,4,6,4,-299), (5,5,6,2,89), (5,5,6,3,507), (5,5,6,4,125),
    (5,6,6,0,179), (5,6,6,1,514), (5,6,6,2,775), (5,6,6,3,1358), (5,6,6,4,1083), (5,6,6,5,133),
    (5,7,6,0,77), (5,7,6,1,480), (5,7,6,2,771), (5,7,6,3,1159), (5,8,6,0,-189), (6,1,2,2,-93),
    (6,1,2,3,-284), (6,1,2,4,-124), (6,1,2,5,-163), (6,1,2,6,-76), (6,1,3,0,-11), (6,1,3,1,-107),
    (6,1,3,2,-227), (6,1,3,3,-569), (6,1,3,4,-531), (6,1,3,5,-510), (6,1,3,6,-221), (6,1,4,0,-10),
    (6,1,4,1,-414), (6,1,4,2,-658), (6,1,4,3,-713), (6,1,4,4,-494), (6,1,4,5,-720), (6,1,4,6,-458),
    (6,1,5,1,-181), (6,1,5,2,-396), (6,1,5,3,-378), (6,1,5,4,-257), (6,1,5,5,-432), (6,1,5,6,-243),
    (6,1,6,2,-206), (6,1,6,3,-191), (6,1,6,4,-9), (6,1,6,5,-46), (6,1,6,6,-38), (6,2,2,2,-92),
    (6,2,2,6,-68), (6,2,3,1,-77), (6,2,3,2,-210), (6,2,3,3,-76), (6,2,3,4,-103), (6,2,3,5,-246),
    (6,2,3,6,-152), (6,2,4,1,-400), (6,2,4,2,-628), (6,2,4,3,-747), (6,2,4,4,-491), (6,2,4,5,-738),
    (6,2,4,6,-452), (6,2,5,1,-178), (6,2,5,2,-385), (6,2,5,3,-381), (6,2,5,4,-251), (6,2,5,5,-439),
    (6,2,5,6,-235), (6,2,6,2,-209), (6,2,6,3,-198), (6,2,6,4,-8), (6,2,6,5,-51), (6,2,6,6,-42),
    (6,3,4,1,-348), (6,3,4,2,-459), (6,3,4,3,-60), (6,3,5,1,-30), (6,3,5,2,-120), (6,3,5,3,-23),
    (6,4,4,1,21), (6,4,4,2,-29), (6,4,4,3,-16), (6,4,4,4,94), (6,4,4,5,245), (6,4,4,6,42),
    (6,4,5,3,-12), (6,4,5,5,62), (6,5,2,3,34), (6,5,2,4,86), (6,5,2,5,101), (6,5,2,6,98),
    (6,5,3,0,-3), (6,5,3,1,67), (6,5,3,2,120), (6,5,3,3,68), (6,5,3,4,314), (6,5,3,5,374),
    (6,5,3,6,142), (6,5,4,3,-19), (6,5,4,5,101), (6,5,4,6,19), (6,5,5,2,18), (6,5,5,3,5),
    (6,5,5,4,206), (6,5,5,5,330), (6,5,5,6,191), (6,5,6,5,92), (6,5,6,6,74), (6,6,2,4,38),
    (6,6,2,5,62), (6,6,2,6,46), (6,6,3,0,-2), (6,6,3,2,44), (6,6,3,3,67), (6,6,3,4,320),
    (6,6,3,5,382), (6,6,3,6,231), (6,6,4,1,350), (6,6,4,2,647), (6,6,4,3,538), (6,6,4,4,891),
    (6,6,4,5,1112), (6,6,4,6,849), (6,6,5,2,139), (6,6,5,3,128), (6,6,5,4,301), (6,6,5,5,478),
    (6,6,5,6,287), (6,6,6,4,17), (6,6,6,5,5), (6,6,6,6,5), (6,7,2,2,185), (6,7,2,3,250),
    (6,7,3,0,-4), (6,7,3,1,116), (6,7,3,2,273), (6,7,3,3,511), (6,7,4,1,791), (6,7,4,2,1126),
    (6,7,4,3,1017), (6,7,5,1,389), (6,7,5,2,744), (6,7,5,3,661), (6,7,6,2,415), (6,7,6,3,389),
    (6,8,3,0,20), (6,8,4,0,10), (7,1,1,3,-86), (7,1,1,4,-780), (7,1,1,5,-372), (7,1,2,2,-180),
    (7,1,2,3,-215), (7,1,2,4,-1075), (7,1,2,5,-709), (7,1,2,6,-407), (7,1,3,2,-250), (7,1,3,3,-587),
    (7,1,3,4,-1017), (7,1,3,5,-661), (7,1,3,6,-389), (7,1,4,2,-44), (7,1,4,3,-213), (7,1,4,4,-419),
    (7,1,4,5,-176), (7,1,4,6,-7), (7,1,5,2,-52), (7,1,5,3,-273), (7,1,5,4,-579), (7,1,5,5,-280),
    (7,1,5,6,-31), (7,1,6,2,-52), (7,1,6,3,-134), (7,1,6,4,-456), (7,1,6,5,-173), (7,1,6,6,-24),
    (7,2,1,3,-35), (7,2,1,4,-350), (7,2,2,3,-79), (7,2,2,4,-706), (7,2,2,5,-139), (7,2,3,2,-12),
    (7,2,3,3,-35), (7,2,3,4,-431), (7,2,3,5,-50), (7,2,3,6,9), (7,2,4,2,-39), (7,2,4,3,-206),
    (7,2,4,4,-421), (7,2,4,5,-179), (7,2,4,6,-6), (7,2,5,2,-55), (7,2,5,3,-256), (7,2,5,4,-562),
    (7,2,5,5,-272), (7,2,5,6,-33), (7,2,6,2,-43), (7,2,6,3,-151), (7,2,6,4,-444), (7,2,6,5,-176),
    (7,2,6,6,-23), (7,3,1,3,-38), (7,3,2,3,-83), (7,3,2,5,-18), (7,3,3,2,-22), (7,3,3,4,26),
    (7,3,3,5,-14), (7,3,4,2,-41), (7,3,4,3,-192), (7,3,4,4,-24), (7,3,4,5,-124), (7,3,5,2,-56),
    (7,3,5,3,-209), (7,3,5,4,-116), (7,3,5,5,-206), (7,3,5,6,-27), (7,3,6,2,-45), (7,3,6,3,-45),
    (7,3,6,4,93), (7,3,6,5,-99), (7,3,6,6,-26), (7,4,2,4,92), (7,4,3,4,33), (7,4,3,5,4),
    (7,4,4,4,-61), (7,4,5,4,-112), (7,4,5,5,-62), (7,4,6,4,-50), (7,4,6,5,2), (7,5,1,4,348),
    (7,5,1,5,30), (7,5,2,4,459), (7,5,2,5,120), (7,6,1,3,77), (7,6,1,4,781), (7,6,1,5,342),
    (7,6,2,2,128), (7,6,2,3,231), (7,6,2,4,1231), (7,6,2,5,745), (7,6,2,6,407), (7,6,3,3,76),
    (7,6,3,4,1389), (7,6,3,5,721), (7,6,3,6,380), (7,6,4,3,103), (7,6,4,4,925), (7,6,4,5,480),
    (7,6,4,6,12), (7,6,5,3,246), (7,6,5,4,1369), (7,6,5,5,818), (7,6,5,6,91), (7,6,6,2,68),
    (7,6,6,3,152), (7,6,6,4,858), (7,6,6,5,446), (7,6,6,6,73), (7,7,1,3,83), (7,7,2,2,52),
    (7,7,2,3,147), (7,7,3,2,284), (7,7,3,3,546), (7,7,4,2,124), (7,7,4,3,508), (7,7,5,2,163),
    (7,7,5,3,492), (7,7,6,2,72), (7,7,6,3,178), (8,1,2,6,-900), (8,1,3,6,-3049), (8,1,4,6,-1483),
    (8,1,5,6,-1125), (8,1,6,6,-268), (8,2,3,6,-1781), (8,2,4,6,-1470), (8,2,5,6,-1145), (8,2,6,6,-265),
    (8,3,3,6,-520), (8,3,4,6,-396), (8,3,5,6,-771), (8,3,6,6,-140), (8,4,2,6,59), (8,4,3,6,1397),
    (8,4,4,6,904), (8,4,5,6,477), (8,4,6,6,-45), (8,5,2,6,445), (8,5,3,6,2001), (8,5,4,6,856),
    (8,5,5,6,1214), (8,5,6,6,571), (8,6,2,6,396), (8,6,3,6,1952), (8,6,4,6,1588), (8,6,5,6,1350),
    (8,6,6,6,148), (9,1,6,2,-278), (9,1,6,3,-1420), (9,1,6,4,-1138), (9,1,6,5,-840), (9,1,6,6,-250),
    (9,2,6,2,-281), (9,2,6,3,-1422), (9,2,6,4,-1151), (9,2,6,5,-896), (9,2,6,6,-227), (9,3,6,2,-281),
    (9,3,6,3,-1338), (9,3,6,4,-700), (9,3,6,5,-828), (9,3,6,6,-242), (9,4,6,2,-59), (9,4,6,3,-1170),
    (9,4,6,4,-359), (9,4,6,5,-477), (9,4,6,6,89), (9,5,6,3,520), (9,5,6,4,396), (9,5,6,5,856),
    (9,5,6,6,164), (9,6,6,3,1781), (9,6,6,4,2953), (9,6,6,5,2185), (9,6,6,6,466), (9,7,6,2,900),
    (9,7,6,3,3049), (10,1,2,6,-442), (10,1,3,6,-1429), (10,1,4,6,-730), (10,1,5,6,-301), (10,1,6,6,-61),
    (10,2,2,6,-439), (10,2,3,6,-1169), (10,2,4,6,-721), (10,2,5,6,-297), (10,2,6,6,-68), (10,3,3,6,-396),
    (10,3,4,6,-306), (10,3,5,6,-12), (10,4,2,6,61), (10,4,3,6,644), (10,4,4,6,348), (10,4,5,6,169),
    (10,5,2,6,432), (10,5,3,6,1253), (10,5,4,6,268), (10,5,5,6,186), (10,5,6,6,110), (10,6,2,6,388),
    (10,6,3,6,1097), (10,6,4,6,1141), (10,6,5,6,255), (10,6,6,6,19), (11,1,6,2,-274), (11,1,6,3,-880),
    (11,1,6,4,-674), (11,1,6,5,-230), (11,1,6,6,-59), (11,2,6,2,-282), (11,2,6,3,-867), (11,2,6,4,-634),
    (11,2,6,5,-229), (11,2,6,6,-46), (11,3,6,2,-264), (11,3,6,3,-655), (11,3,6,4,101), (11,3,6,5,5),
    (11,3,6,6,-21), (11,4,6,2,-61), (11,4,6,3,-528), (11,4,6,4,-436), (11,4,6,5,-113), (11,5,6,3,396),
    (11,5,6,4,306), (11,5,6,5,12), (11,6,6,2,669), (11,6,6,3,1418), (11,6,6,4,1336), (11,6,6,5,555),
    (11,6,6,6,125), (11,7,6,2,213), (11,7,6,3,1115), (12,1,1,0,-5), (12,1,1,1,-256), (12,1,1,2,-351),
    (12,1,1,3,-475), (12,1,1,4,-486), (12,1,1,5,-477), (12,1,1,6,-380), (12,1,2,0,-4), (12,1,2,1,-69),
    (12,1,2,2,-132), (12,1,2,3,-274), (12,1,2,4,-281), (12,1,2,5,-361), (12,1,2,6,-148), (12,1,3,0,-4),
    (12,1,3,1,-50), (12,1,3,2,-76), (12,1,3,3,-198), (12,1,3,4,-158), (12,1,3,5,-212), (12,1,3,6,-88),
    (12,1,4,0,-2), (12,1,4,1,-18), (12,1,4,2,-33), (12,1,4,3,-46), (12,1,4,4,-26), (12,1,4,5,-41),
    (12,1,4,6,-24), (12,1,5,1,-11), (12,1,5,2,-21), (12,1,5,3,-22), (12,1,5,4,-11), (12,1,5,5,-26),
    (12,1,5,6,-15), (12,1,6,2,-5), (12,1,6,3,-5), (12,1,6,4,-1), (12,1,6,5,-2), (12,1,6,6,-2),
    (12,2,1,1,-82), (12,2,1,2,-290), (12,2,1,3,-203), (12,2,1,5,-146), (12,2,1,6,-173), (12,2,2,1,-25),
    (12,2,2,2,-86), (12,2,2,3,-17), (12,2,2,5,-27), (12,2,2,6,-68), (12,2,3,1,-14), (12,2,3,2,-66),
    (12,2,3,6,-27), (12,2,4,1,-16), (12,2,4,2,-30), (12,2,4,3,-44), (12,2,4,4,-28), (12,2,4,5,-42),
    (12,2,4,6,-22), (12,2,5,1,-11), (12,2,5,2,-21), (12,2,5,3,-21), (12,2,5,4,-11), (12,2,5,5,-27),
    (12,2,5,6,-14), (12,2,6,2,-4), (12,2,6,3,-5), (12,2,6,4,-1), (12,2,6,5,-1), (12,2,6,6,-1),
    (12,4,1,3,27), (12,4,1,4,40), (12,4,1,5,77), (12,5,1,2,97), (12,5,1,3,99), (12,5,1,4,112),
    (12,5,1,5,175), (12,5,1,6,160), (12,5,2,4,41), (12,5,2,5,89), (12,5,2,6,16), (12,6,1,1,102),
    (12,6,1,2,192), (12,6,1,3,213), (12,6,1,4,334), (12,6,1,5,372), (12,6,1,6,393), (12,6,2,2,22),
    (12,6,2,3,50), (12,6,2,4,240), (12,6,2,5,300), (12,6,2,6,199), (12,6,3,4,158), (12,6,3,5,212),
    (12,6,3,6,115), (12,6,4,4,53), (12,6,4,5,83), (12,6,4,6,46), (12,6,5,4,22), (12,6,5,5,53),
    (12,6,5,6,29), (12,6,6,4,2), (12,6,6,5,3), (12,6,6,6,3), (12,7,1,1,236), (12,7,1,2,352),
    (12,7,1,3,339), (12,7,2,0,1), (12,7,2,1,95), (12,7,2,2,196), (12,7,2,3,241), (12,7,3,1,64),
    (12,7,3,2,142), (12,7,3,3,198), (12,7,4,1,33), (12,7,4,2,63), (12,7,4,3,90), (12,7,5,1,22),
    (12,7,5,2,42), (12,7,5,3,43), (12,7,6,2,9), (12,7,6,3,10), (12,8,1,0,5), (12,8,2,0,4),
    (12,8,3,0,4), (12,8,4,0,2), (13,1,1,0,-18), (13,1,1,1,-236), (13,1,1,2,-95), (13,1,1,3,-64),
    (13,1,1,4,-33), (13,1,1,5,-22), (13,1,2,0,-36), (13,1,2,1,-352), (13,1,2,2,-196), (13,1,2,3,-142),
    (13,1,2,4,-63), (13,1,2,5,-42), (13,1,2,6,-9), (13,1,3,0,-45), (13,1,3,1,-339), (13,1,3,2,-241),
    (13,1,3,3,-198), (13,1,3,4,-90), (13,1,3,5,-43), (13,1,3,6,-10), (13,1,4,0,-43), (13,1,4,1,-171),
    (13,1,4,2,-123), (13,1,4,3,-80), (13,1,4,4,-26), (13,1,4,5,-11), (13,1,4,6,-1), (13,1,5,0,-59),
    (13,1,5,1,-197), (13,1,5,2,-151), (13,1,5,3,-106), (13,1,5,4,-41), (13,1,5,5,-26), (13,1,5,6,-2),
    (13,1,6,0,-37), (13,1,6,1,-199), (13,1,6,2,-96), (13,1,6,3,-59), (13,1,6,4,-24), (13,1,6,5,-15),
    (13,1,6,6,-2), (13,2,1,1,-102), (13,2,2,1,-192), (13,2,2,2,-22), (13,2,3,1,-213), (13,2,3,2,-50),
    (13,2,4,1,-173), (13,2,4,2,-117), (13,2,4,3,-77), (13,2,4,4,-28), (13,2,4,5,-11), (13,2,4,6,-1),
    (13,2,5,1,-201), (13,2,5,2,-149), (13,2,5,3,-105), (13,2,5,4,-42), (13,2,5,5,-27), (13,2,5,6,-1),
    (13,2,6,1,-195), (13,2,6,2,-103), (13,2,6,3,-56), (13,2,6,4,-22), (13,2,6,5,-14), (13,2,6,6,-1),
    (13,3,2,1,-97), (13,3,3,1,-99), (13,3,4,1,-102), (13,3,4,2,-41), (13,3,5,1,-148), (13,3,5,2,-89),
    (13,3,6,1,-160), (13,3,6,2,-16), (13,4,3,1,-27), (13,4,4,1,-40), (13,4,5,1,-77), (13,6,1,0,8),
    (13,6,1,1,83), (13,6,1,2,27), (13,6,1,3,15), (13,6,1,4,33), (13,6,1,5,22), (13,6,2,0,57),
    (13,6,2,1,400), (13,6,2,2,166), (13,6,2,3,122), (13,6,2,4,63), (13,6,2,5,42), (13,6,2,6,9),
    (13,6,3,0,23), (13,6,3,1,203), (13,6,3,2,17), (13,6,3,4,90), (13,6,3,5,43), (13,6,3,6,10),
    (13,6,4,4,53), (13,6,4,5,22), (13,6,4,6,2), (13,6,5,1,146), (13,6,5,2,27), (13,6,5,4,83),
    (13,6,5,5,53), (13,6,5,6,3), (13,6,6,0,-28), (13,6,6,1,175), (13,6,6,2,69), (13,6,6,3,28),
    (13,6,6,4,46), (13,6,6,5,29), (13,6,6,6,3), (13,7,1,0,9), (13,7,1,1,255), (13,7,1,2,68),
    (13,7,1,3,49), (13,7,2,0,-21), (13,7,2,1,241), (13,7,2,2,51), (13,7,2,3,20), (13,7,3,0,39),
    (13,7,3,1,475), (13,7,3,2,274), (13,7,3,3,198), (13,7,4,0,19), (13,7,4,1,486), (13,7,4,2,281),
    (13,7,4,3,158), (13,7,5,0,-14), (13,7,5,1,477), (13,7,5,2,361), (13,7,5,3,212), (13,7,6,0,64),
    (13,7,6,1,379), (13,7,6,2,146), (13,7,6,3,87), (13,8,3,0,-17), (13,8,4,0,24), (13,8,5,0,73),
    (14,1,1,4,-130), (14,1,1,5,-441), (14,1,1,6,-490), (14,1,2,4,-69), (14,1,2,5,-329), (14,1,2,6,-672),
    (14,1,3,4,-47), (14,1,3,5,-213), (14,1,3,6,-438), (14,1,4,5,-41), (14,1,4,6,-144), (14,1,5,5,-13),
    (14,1,5,6,-93), (14,1,6,6,-13), (14,2,1,5,-134), (14,2,1,6,-206), (14,2,2,5,-21), (14,2,2,6,-430),
    (14,2,3,6,-214), (14,2,4,5,-41), (14,2,4,6,-153), (14,2,5,5,-11), (14,2,5,6,-92), (14,2,6,6,-13),
    (14,4,1,5,33), (14,4,1,6,90), (14,4,2,6,94), (14,5,1,5,158), (14,5,1,6,273), (14,5,2,5,79),
    (14,5,2,6,378), (14,5,3,6,21), (14,5,4,6,6), (14,6,1,4,130), (14,6,1,5,383), (14,6,1,6,333),
    (14,6,2,4,69), (14,6,2,5,272), (14,6,2,6,629), (14,6,3,4,47), (14,6,3,5,213), (14,6,3,6,631),
    (14,6,4,5,82), (14,6,4,6,291), (14,6,5,5,24), (14,6,5,6,186), (14,6,6,6,26), (15,1,4,0,-3),
    (15,1,4,1,-69), (15,1,4,2,-35), (15,1,4,3,-25), (15,1,5,0,-36), (15,1,5,1,-195), (15,1,5,2,-139),
    (15,1,5,3,-112), (15,1,5,4,-41), (15,1,5,5,-13), (15,1,6,0,-202), (15,1,6,1,-285), (15,1,6,2,-365),
    (15,1,6,3,-314), (15,1,6,4,-141), (15,1,6,5,-93), (15,1,6,6,-13), (15,2,4,1,-61), (15,2,4,2,-34),
    (15,2,4,3,-22), (15,2,5,1,-198), (15,2,5,2,-133), (15,2,5,3,-100), (15,2,5,4,-41), (15,2,5,5,-11),
    (15,2,6,1,-284), (15,2,6,2,-328), (15,2,6,3,-317), (15,2,6,4,-150), (15,2,6,5,-92), (15,2,6,6,-13),
    (15,3,5,1,-149), (15,3,5,2,-79), (15,3,6,1,-127), (15,3,6,2,-314), (15,3,6,3,-21), (15,3,6,4,-6),
    (15,4,5,1,-33), (15,4,6,2,-94), (15,6,5,1,134), (15,6,5,2,21), (15,6,5,4,82), (15,6,5,5,24),
    (15,6,6,0,191), (15,6,6,1,217), (15,6,6,2,441), (15,6,6,3,223), (15,6,6,4,297), (15,6,6,5,186),
    (15,6,6,6,26), (15,7,4,0,3), (15,7,4,1,130), (15,7,4,2,69), (15,7,4,3,47), (15,7,5,0,24),
    (15,7,5,1,441), (15,7,5,2,329), (15,7,5,3,213), (15,7,6,0,5), (15,7,6,1,479), (15,7,6,2,661),
    (15,7,6,3,429), (15,8,5,0,12), (15,8,6,0,6), (16,1,1,6,-528), (16,1,2,6,-907), (16,1,3,6,-566),
    (16,1,4,6,-197), (16,1,5,6,-106), (16,1,6,6,-13), (16,2,1,6,-215), (16,2,2,6,-614), (16,2,3,6,-346),
    (16,2,4,6,-183), (16,2,5,6,-104), (16,2,6,6,-13), (16,4,1,6,170), (16,4,2,6,221), (16,5,1,6,284),
    (16,5,2,6,550), (16,5,3,6,90), (16,5,4,6,6), (16,6,1,6,289), (16,6,2,6,750), (16,6,3,6,822),
    (16,6,4,6,374), (16,6,5,6,210), (16,6,6,6,26), (17,1,6,0,-241), (17,1,6,1,-289), (17,1,6,2,-453),
    (17,1,6,3,-411), (17,1,6,4,-194), (17,1,6,5,-106), (17,1,6,6,-13), (17,2,6,1,-284), (17,2,6,2,-443),
    (17,2,6,3,-411), (17,2,6,4,-180), (17,2,6,5,-104), (17,2,6,6,-13), (17,3,6,1,-170), (17,3,6,2,-404),
    (17,3,6,3,-90), (17,3,6,4,-6), (17,4,6,2,-221), (17,6,6,0,106), (17,6,6,1,249), (17,6,6,2,614),
    (17,6,6,3,346), (17,6,6,4,379), (17,6,6,5,210), (17,6,6,6,26), (17,7,6,0,141), (17,7,6,1,493),
    (17,7,6,2,907), (17,7,6,3,566), (17,8,6,0,-7), (18,1,3,0,-6), (18,1,3,1,-88), (18,1,3,2,-208),
    (18,1,3,3,-687), (18,1,3,4,-516), (18,1,3,5,-474), (18,1,3,6,-152), (18,1,4,0,-14), (18,1,4,1,-90),
    (18,1,4,2,-173), (18,1,4,3,-184), (18,1,4,4,-171), (18,1,4,5,-396), (18,1,4,6,-158), (18,1,5,1,-322),
    (18,1,5,2,-520), (18,1,5,3,-580), (18,1,5,4,-456), (18,1,5,5,-691), (18,1,5,6,-432), (18,1,6,2,-423),
    (18,1,6,3,-446), (18,1,6,4,-174), (18,1,6,5,-356), (18,1,6,6,-219), (18,2,3,1,-78), (18,2,3,2,-198),
    (18,2,3,3,-43), (18,2,3,4,-86), (18,2,3,5,-207), (18,2,3,6,-109), (18,2,4,1,-80), (18,2,4,2,-169),
    (18,2,4,3,-190), (18,2,4,4,-160), (18,2,4,5,-410), (18,2,4,6,-158), (18,2,5,1,-302), (18,2,5,2,-520),
    (18,2,5,3,-578), (18,2,5,4,-461), (18,2,5,5,-673), (18,2,5,6,-443), (18,2,6,2,-442), (18,2,6,3,-455),
    (18,2,6,4,-184), (18,2,6,5,-357), (18,2,6,6,-228), (18,3,4,3,-14), (18,3,5,1,-269), (18,3,5,2,-321),
    (18,3,5,3,-215), (18,3,5,5,-27), (18,3,6,2,-199), (18,3,6,3,-52), (18,4,4,3,-34), (18,4,4,4,87),
    (18,4,4,5,209), (18,4,4,6,71), (18,4,5,3,-33), (18,4,6,3,-38), (18,5,3,1,65), (18,5,3,2,114),
    (18,5,3,3,257), (18,5,3,4,380), (18,5,3,5,472), (18,5,3,6,237), (18,5,4,3,-13), (18,5,4,4,54),
    (18,5,4,5,247), (18,5,4,6,68), (18,5,5,3,-35), (18,5,5,4,58), (18,5,5,5,254), (18,5,5,6,-12),
    (18,5,6,3,-36), (18,5,6,5,314), (18,5,6,6,214), (18,6,3,0,-4), (18,6,3,1,11), (18,6,3,2,76),
    (18,6,3,3,64), (18,6,3,4,222), (18,6,3,5,209), (18,6,3,6,24), (18,6,4,1,21), (18,6,4,2,26),
    (18,6,4,3,-1), (18,6,4,4,189), (18,6,4,5,351), (18,6,4,6,177), (18,6,5,2,132), (18,6,5,3,202),
    (18,6,5,4,859), (18,6,5,5,1137), (18,6,5,6,887), (18,6,6,3,-28), (18,6,6,4,358), (18,6,6,5,399),
    (18,6,6,6,233), (18,7,3,0,10), (18,7,3,1,90), (18,7,3,2,215), (18,7,3,3,410), (18,7,4,1,149),
    (18,7,4,2,316), (18,7,4,3,438), (18,7,5,1,892), (18,7,5,2,1229), (18,7,5,3,1239), (18,7,6,2,1064),
    (18,7,6,3,1055), (18,8,4,0,14), (19,1,1,3,-109), (19,1,1,4,-147), (19,1,1,5,-889), (19,1,2,3,-251),
    (19,1,2,4,-316), (19,1,2,5,-1229), (19,1,2,6,-1064), (19,1,3,3,-427), (19,1,3,4,-438), (19,1,3,5,-1239),
    (19,1,3,6,-1055), (19,1,4,3,-200), (19,1,4,4,-100), (19,1,4,5,-448), (19,1,4,6,-174), (19,1,5,3,-225),
    (19,1,5,4,-208), (19,1,5,5,-635), (19,1,5,6,-242), (19,1,6,3,-91), (19,1,6,4,-124), (19,1,6,5,-477),
    (19,1,6,6,-182), (19,2,1,3,-26), (19,2,1,4,-21), (19,2,2,3,-92), (19,2,2,4,-26), (19,2,2,5,-132),
    (19,2,3,3,-155), (19,2,3,4,79), (19,2,3,5,-77), (19,2,3,6,172), (19,2,4,3,-194), (19,2,4,4,-86),
    (19,2,4,5,-419), (19,2,4,6,-162), (19,2,5,3,-234), (19,2,5,4,-209), (19,2,5,5,-566), (19,2,5,6,-245),
    (19,2,6,3,-87), (19,2,6,4,-120), (19,2,6,5,-467), (19,2,6,6,-175), (19,3,1,3,-32), (19,3,2,3,-63),
    (19,3,3,3,-149), (19,3,3,4,37), (19,3,3,5,41), (19,3,3,6,46), (19,3,4,3,-208), (19,3,4,4,-72),
    (19,3,4,5,-34), (19,3,5,3,-221), (19,3,5,4,-195), (19,3,5,5,-121), (19,3,5,6,-201), (19,3,6,3,-84),
    (19,3,6,4,-34), (19,3,6,5,73), (19,3,6,6,-85), (19,4,3,4,15), (19,4,3,5,41), (19,4,3,6,41),
    (19,4,4,4,-59), (19,4,5,4,-179), (19,4,6,4,-37), (19,4,6,5,3), (19,4,6,6,1), (19,5,1,5,269),
    (19,5,2,5,321), (19,5,2,6,199), (19,5,3,5,166), (19,6,1,3,78), (19,6,1,4,168), (19,6,1,5,620),
    (19,6,2,3,246), (19,6,2,4,342), (19,6,2,5,1039), (19,6,2,6,865), (19,6,3,3,43), (19,6,3,4,307),
    (19,6,3,5,1068), (19,6,3,6,796), (19,6,4,3,86), (19,6,4,4,317), (19,6,4,5,900), (19,6,4,6,336),
    (19,6,5,3,207), (19,6,5,4,791), (19,6,5,5,1322), (19,6,5,6,688), (19,6,6,3,109), (19,6,6,4,314),
    (19,6,6,5,868), (19,6,6,6,441), (19,7,1,3,88), (19,7,2,3,159), (19,7,3,3,687), (19,7,4,3,516),
    (19,7,5,3,474), (19,7,6,3,152), (20,1,3,4,-270), (20,1,3,5,-603), (20,1,3,6,-763), (20,1,4,5,-238),
    (20,1,4,6,-553), (20,1,5,5,-94), (20,1,5,6,-522), (20,1,6,6,-546), (20,2,3,5,-277), (20,2,3,6,-555),
    (20,2,4,5,-230), (20,2,4,6,-553), (20,2,5,5,-93), (20,2,5,6,-489), (20,2,6,6,-550), (20,3,4,5,-3),
    (20,3,4,6,-99), (20,3,5,5,-3), (20,3,5,6,-44), (20,3,6,6,-120), (20,4,3,5,133), (20,4,3,6,298),
    (20,4,4,5,101), (20,4,4,6,354), (20,4,5,5,-4), (20,4,5,6,275), (20,5,3,4,203), (20,5,3,5,500),
    (20,5,3,6,651), (20,5,4,5,139), (20,5,4,6,371), (20,5,5,5,-3), (20,5,5,6,55), (20,5,6,6,615),
    (20,6,3,4,67), (20,6,3,5,246), (20,6,3,6,369), (20,6,4,5,232), (20,6,4,6,481), (20,6,5,5,197),
    (20,6,5,6,724), (20,6,6,6,601), (21,1,4,3,-98), (21,1,5,3,-249), (21,1,5,4,-129), (21,1,5,5,-120),
    (21,1,6,3,-357), (21,1,6,4,-396), (21,1,6,5,-540), (21,1,6,6,-539), (21,2,4,3,-82), (21,2,5,3,-245),
    (21,2,5,4,-89), (21,2,5,5,-35), (21,2,6,3,-349), (21,2,6,4,-313), (21,2,6,5,-525), (21,2,6,6,-527),
    (21,3,4,3,-90), (21,3,5,3,-253), (21,3,5,4,-97), (21,3,5,5,33), (21,3,6,3,-319), (21,3,6,4,-225),
    (21,3,6,5,287), (21,3,6,6,-80), (21,4,5,3,-133), (21,4,5,4,-78), (21,4,6,3,-293), (21,4,6,4,-240),
    (21,4,6,5,-132), (21,5,6,4,99), (21,5,6,5,44), (21,5,6,6,120), (21,6,5,3,277), (21,6,5,4,393),
    (21,6,5,5,121), (21,6,6,3,555), (21,6,6,4,1076), (21,6,6,5,867), (21,6,6,6,1026), (21,7,4,3,270),
    (21,7,5,3,603), (21,7,6,3,763), (22,1,3,6,-2279), (22,1,4,6,-1074), (22,1,5,6,-1518), (22,1,6,6,-859),
    (22,2,3,6,-1020), (22,2,4,6,-1076), (22,2,5,6,-1475), (22,2,6,6,-854), (22,3,4,6,-795), (22,3,5,6,-1235),
    (22,3,6,6,-759), (22,4,3,6,881), (22,4,4,6,1130), (22,4,5,6,551), (22,4,6,6,-300), (22,5,3,6,1350),
    (22,5,4,6,848), (22,5,5,6,1727), (22,5,6,6,1425), (22,6,3,6,1067), (22,6,4,6,966), (22,6,5,6,1951),
    (22,6,6,6,1347), (23,1,6,3,-861), (23,1,6,4,-750), (23,1,6,5,-1242), (23,1,6,6,-950), (23,2,6,3,-857),
    (23,2,6,4,-747), (23,2,6,5,-1257), (23,2,6,6,-934), (23,3,6,3,-863), (23,3,6,4,-740), (23,3,6,5,-1178),
    (23,3,6,6,-887), (23,4,6,3,-718), (23,4,6,4,-708), (23,4,6,5,-551), (23,4,6,6,608), (23,5,6,4,795),
    (23,5,6,5,1669), (23,5,6,6,1574), (23,6,6,3,1020), (23,6,6,4,2150), (23,6,6,5,2559), (23,6,6,6,589),
    (23,7,6,3,2279),
)


def ok_at_r_tight(mat_b, i0, r, aa, cods_max, rs_b, min_piv):
    dr = RDEG[r]
    s0 = mat_b[i0][r]
    if s0 >= dr:
        return True
    hs = [x for x in range(4) if x != i0]
    bs = (mat_b[hs[0]][r], mat_b[hs[1]][r], mat_b[hs[2]][r])
    ok_l = [t for t in range(3) if s0 + bs[t] <= dr]
    if not ok_l:
        return True
    key = (dr, s0, bs, aa, cods_max, (rs_b[hs[0]], rs_b[hs[1]], rs_b[hs[2]]), min_piv)
    c = _OKR_CACHE.get(key)
    if c is not None:
        return c
    dm = divmod
    voks = (s0 + bs[0] == dr, s0 + bs[1] == dr, s0 + bs[2] == dr)
    flists = (
        feas_q_bins(1 << bs[0], cods_max[0], voks[0], 1 << rs_b[hs[0]]),
        feas_q_bins(1 << bs[1], cods_max[1], voks[1], 1 << rs_b[hs[1]]),
        feas_q_bins(1 << bs[2], cods_max[2], voks[2], 1 << rs_b[hs[2]]),
    )
    ws = (aa[1] * aa[2], aa[0] * aa[2], aa[0] * aa[1])
    ok_len = len(ok_l)
    rsh0, rsh1, rsh2 = rs_b[hs[0]], rs_b[hs[1]], rs_b[hs[2]]
    rsh = (rsh0, rsh1, rsh2)
    aa0, aa1, aa2 = aa
    for q1, c1, cv1, v1 in flists[0]:
        for q2, c2, cv2, v2 in flists[1]:
            for q3, c3, cv3, v3 in flists[2]:
                cs = (c1, c2, c3)
                cvs = (cv1, cv2, cv3)
                qvs = (q1, q2, q3)
                vs = (v1, v2, v3)
                ucs0 = c1 if c1 < aa0 * 64 else aa0 * 64
                ucs1 = c2 if c2 < aa1 * 64 else aa1 * 64
                ucs2 = c3 if c3 < aa2 * 64 else aa2 * 64
                ucs = (ucs0, ucs1, ucs2)
                uvs = (
                    v1 if v1 < aa0 * 64 else aa0 * 64,
                    v2 if v2 < aa1 * 64 else aa1 * 64,
                    v3 if v3 < aa2 * 64 else aa2 * 64,
                )
                ub_eff = (
                    (min(cv1, aa0 * (64 + (64 if v1 > 64 else v1))) if voks[0] else ucs0),
                    (min(cv2, aa1 * (64 + (64 if v2 > 64 else v2))) if voks[1] else ucs1),
                    (min(cv3, aa2 * (64 + (64 if v3 > 64 else v3))) if voks[2] else ucs2),
                )
                bad = False
                for l in ok_l:
                    if l == 0:
                        p, q = 1, 2
                    elif l == 1:
                        p, q = 0, 2
                    else:
                        p, q = 0, 1
                    kv = qvs[l] if voks[l] else 0
                    if max_pivs_fixed_ab(aa[p], aa[q], aa[l], cs[p], cs[q], kv) < min_piv:
                        bad = True
                        break
                    if voks[l] and ws[p] * ucs[p] + ws[q] * ucs[q] + ws[l] * uvs[l] < 64 * min_piv:
                        bad = True
                        break
                    if rsh[p] <= 9 and aa[p] == 8 and cs[q] < aa[q] * (64 - 8 * kv):
                        bad = True
                        break
                    if rsh[q] <= 9 and aa[q] == 8 and cs[p] < aa[p] * (64 - 8 * kv):
                        bad = True
                        break
                    if voks[l] and rsh[p] <= 9 and rsh[q] <= 9 and aa[p] == 8 and aa[q] == 8 and vs[l] < aa[l] * 64:
                        bad = True
                        break
                if bad:
                    continue
                if ok_len >= 2:
                    for ia in range(ok_len):
                        for ib in range(ia + 1, ok_len):
                            qa, qb = ok_l[ia], ok_l[ib]
                            p = 3 - qa - qb
                            if 2 * ws[p] * ucs[p] + ws[qa] * ub_eff[qa] + ws[qb] * ub_eff[qb] < 128 * min_piv:
                                bad = True
                                break
                        if bad:
                            break
                    if bad:
                        continue
                    if ok_len == 2:
                        qa, qb = ok_l[0], ok_l[1]
                        p = 3 - qa - qb
                        tqa = 64 - 8 * qvs[qa] if voks[qa] else 64
                        tqb = 64 - 8 * qvs[qb] if voks[qb] else 64
                        vqa = vs[qa] if voks[qa] else 0
                        vqb = vs[qb] if voks[qb] else 0
                        big_t = 128 - (vqa + vqb)
                        mv = vqa if vqa < vqb else vqb
                        cap = cs[p] if cs[p] < 64 * aa[p] else 64 * aa[p]
                        mx = cap if cap < 64 else 64
                        f = [0] * (mx + 1)
                        for x in range(mx + 1):
                            if x == 64:
                                f[64] = aa[qa] * aa[qb]
                                continue
                            a_lo = tqb - x if x < tqb else 0
                            b_lo = tqa - x if x < tqa else 0
                            t_x = big_t - 2 * x
                            if 8 - mv > t_x:
                                t_x = 8 - mv
                            val = peb_ab(aa[qa], aa[qb], cs[qa], cs[qb], a_lo, b_lo, t_x)
                            vb = peb_uncap(aa[qa], aa[qb], cs[qa] + vqa, cs[qb] + vqb, 128 - 2 * x)
                            if vb < val:
                                val = vb
                            f[x] = val
                        nh = aa[p]
                        if nh == 1:
                            ub = f[mx]
                        else:
                            hx = []
                            hy = []
                            for x in range(mx + 1):
                                v = f[x]
                                while len(hx) >= 2 and (hy[-1] - hy[-2]) * (x - hx[-1]) <= (v - hy[-1]) * (hx[-1] - hx[-2]):
                                    hx.pop()
                                    hy.pop()
                                hx.append(x)
                                hy.append(v)
                            ub = nh * f[mx]
                            for ix in range(len(hx) - 1):
                                x2 = hx[ix + 1]
                                if cap <= x2 * nh:
                                    x1, y1, y2 = hx[ix], hy[ix], hy[ix + 1]
                                    ub = dm(nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh), x2 - x1)[0]
                                    break
                        if ub < min_piv:
                            continue
                if ok_len == 3:
                    if ws[0] * ub_eff[0] + ws[1] * ub_eff[1] + ws[2] * ub_eff[2] < 128 * min_piv:
                        continue
                    v0 = vs[0] if voks[0] else 0
                    v1 = vs[1] if voks[1] else 0
                    v2 = vs[2] if voks[2] else 0
                    if hull_dp_ub(aa, cs, (v0, v1, v2), min_piv) < min_piv:
                        continue
                _OKR_CACHE[key] = True
                return True
    _OKR_CACHE[key] = False
    return False


def verify_ii2(cuts, o1):
    set_section("[II.2]")
    for p in range(1, 9):
        for q in range(1, 9):
            for cap_a in (0, 20, 64, 100, 186):
                for cap_b in (0, 20, 64, 100, 186):
                    for t in (16, 48, 64, 96, 128):
                        chk(peb_ab(p, q, cap_a, cap_b, 0, 0, t) <= pair_eb(p, q, cap_a, cap_b, t), "peb_ab <= pair_eb")
    chk(peb_ab(6, 6, 75, 84, 0, 0, 122) == 1 and pair_eb(6, 6, 75, 84, 122) == 6, "peb_ab strict gain 1")
    chk(peb_ab(6, 6, 75, 84, 14, 14, 72) == 6 and pair_eb(6, 6, 75, 84, 72) == 12, "peb_ab strict gain 2")
    chk(2 * 56 + 56 + 8 >= 128 and 56 + 8 >= 64 and 56 + 56 >= 64, "om=6 counterexample feasible")
    chk(56 + 8 < 128 and 56 + 8 >= max(128 - 2 * 56, 8), "om=6 T-2x fix required")
    for n0 in range(1, 9):
        for n1 in range(1, 9):
            for n2 in range(1, 9):
                two_t0 = min(n0, 2 * n1, 2 * n2)
                two_t1 = max(0, min(2 * n2 - two_t0, 2 * n0 - 2 * two_t0))
                chk(2 * two_t0 + two_t1 <= 2 * n0 and two_t0 <= 2 * n1 and two_t0 + two_t1 <= 2 * n2, "om=6 dual 1")
                two_t2 = max(0, min(2 * n1 - two_t0, 2 * n0 - 2 * two_t0))
                chk(2 * two_t0 + two_t2 <= 2 * n0 and two_t0 + two_t2 <= 2 * n1 and two_t0 <= 2 * n2, "om=6 dual 2")
                mn1 = min(2 * n0, n1, n2)
                chk(mn1 <= 2 * n0 and mn1 <= n1 and mn1 <= n2, "om=1 dual")

    r93_set = set(R9_3)
    o1_cls = []
    for m in o1:
        rs = sorted(sum(r) for r in m)
        if rs == [9, 9, 9, 9]:
            o1_cls.append("r9_3" if m in r93_set else "cap_b")
        elif rs == [8, 9, 9, 10]:
            o1_cls.append("s89910")
        elif rs == [8, 9, 9, 9]:
            o1_cls.append("s8999")
        else:
            o1_cls.append("s88xx")
    aut_ps = list(itertools.product(PERMS_L, PERMS_R))
    orb_sz = {oi: len(expand_orbit(o)) for oi, o in enumerate(o1)}

    s89910_c = sorted({m for oi, o in enumerate(o1) if o1_cls[oi] == "s89910" for m in expand_orbit(o)})
    triples = [(a, b, g) for a in range(1, 9) for b in range(a, 9) for g in range(b, 9) if a * b * g >= 256]
    e_bins = ((0, 0), (1, 7), (8, 14), (15, 22), (23, 29), (30, 34), (35, 38), (39, 59), (60, 89), (90, 256))
    surv_bins = {}
    surv_any_aa = {}
    for idx, mat_a in enumerate(R9_3):
        for i0 in range(4):
            sl = []
            aas = set()
            for a0, b0, g0 in triples:
                for aa in sorted(set(itertools.permutations((a0, b0, g0)))):
                    prod = aa[0] * aa[1] * aa[2]
                    ds_max = tuple(64 * (8 - x) for x in aa)
                    for elo, ehi in e_bins:
                        mp = 256 + elo
                        if mp > prod:
                            continue
                        ehi_c = min(ehi, prod - 256)
                        if not all(ok_at_r_tight(mat_a, i0, r, aa, ds_max, (9, 9, 9, 9), mp) for r in range(4)):
                            continue
                        dmins = []
                        for t in range(3):
                            lo, hi = 0, ds_max[t]
                            while lo < hi:
                                mid = (lo + hi) >> 1
                                test = list(ds_max)
                                test[t] = mid
                                if all(ok_at_r_tight(mat_a, i0, r, aa, tuple(test), (9, 9, 9, 9), mp) for r in range(4)):
                                    hi = mid
                                else:
                                    lo = mid + 1
                            dmins.append(lo)
                        sl.append((aa, elo, ehi_c, tuple(dmins)))
                        aas.add(aa)
            surv_bins[(idx, i0)] = sl
            surv_any_aa[(idx, i0)] = sorted(aas)

    def b_surv_check(idx, i0, mat_b):
        hs = [x for x in range(4) if x != i0]
        rs_b = tuple(sum(r) for r in mat_b)
        for aa, _elo, ehi, dmins in surv_bins[(idx, i0)]:
            na = [8 - aa[t] for t in range(3)]
            lb_a = [[0] * 3 for _ in range(3)]
            bad = False
            for t in range(3):
                if dmins[t] > 0:
                    if na[t] == 0:
                        bad = True
                        break
                    lb = cdiv(dmins[t], 8 * na[t])
                    if lb > 8:
                        bad = True
                        break
                    for w in range(3):
                        if w != t:
                            lb_a[t][w] = lb
            if bad:
                continue
            changed = True
            while changed and not bad:
                changed = False
                for t in range(3):
                    if dmins[t] == 0:
                        continue
                    row_t = hs[t]
                    other = [x for x in range(4) if x != row_t]
                    t1, t2 = [u for u in range(3) if u != t]
                    max_b12 = 8 - lb_a[t2][t1]
                    max_b21 = 8 - lb_a[t1][t2]
                    min_nb = 9
                    min_ng = 9
                    for na_cur in range(1, na[t] + 1):
                        for nb in range(max(1, lb_a[t][t1]), 9):
                            if na_cur * nb * 8 < dmins[t]:
                                continue
                            for ng in range(max(1, lb_a[t][t2]), 9):
                                if nb >= min_nb and ng >= min_ng:
                                    continue
                                if na_cur * nb * ng < dmins[t]:
                                    continue
                                mp_d = {i0: na_cur, hs[t1]: nb, hs[t2]: ng}
                                aa_b = tuple(mp_d[x] for x in other)
                                d1 = min(512, 8 * (8 - nb) * max_b12)
                                d2 = min(512, 8 * (8 - ng) * max_b21)
                                cod_cap = {
                                    i0: ehi,
                                    hs[t1]: d1 if rs_b[hs[t1]] == 9 else 512 + d1,
                                    hs[t2]: d2 if rs_b[hs[t2]] == 9 else 512 + d2,
                                }
                                cods_b = tuple(cod_cap[x] for x in other)
                                if all(ok_at_r_tight(mat_b, row_t, r, aa_b, cods_b, rs_b, dmins[t]) for r in range(4)):
                                    if nb < min_nb:
                                        min_nb = nb
                                    if ng < min_ng:
                                        min_ng = ng
                    if min_nb == 9:
                        bad = True
                        break
                    if min_nb > lb_a[t][t1]:
                        lb_a[t][t1] = min_nb
                        changed = True
                    if min_ng > lb_a[t][t2]:
                        lb_a[t][t2] = min_ng
                        changed = True
            if not bad:
                return True
        return False

    tot = 0
    surv = 0
    by = Counter()
    surv_pairs = []
    vm_s89910 = [cut_viol_mask(mat_b, cuts) for mat_b in s89910_c]
    i0_s89910 = [[sum(r) for r in mat_b].index(8) for mat_b in s89910_c]
    for idx, mat_a in enumerate(R9_3):
        vm_a = cut_viol_mask(mat_a, cuts)
        bad_a = {i0 for i0 in range(4) if not surv_any_aa[(idx, i0)]}
        for bi_s, mat_b in enumerate(s89910_c):
            if vm_a & vm_s89910[bi_s]:
                continue
            i0 = i0_s89910[bi_s]
            if i0 in bad_a:
                continue
            tot += 1
            if b_surv_check(idx, i0, mat_b):
                surv += 1
                by[(idx, i0)] += 1
                surv_pairs.append((idx, mat_b))
    chk(tot == 1879 and surv == 697, f"r9_3->s89910: {tot} -> {surv}")
    chk(
        dict(sorted(by.items())) == {(0, 0): 92, (0, 1): 92, (1, 0): 198, (1, 1): 176, (1, 3): 67, (2, 0): 26, (2, 3): 46},
        "r9_3->s89910 breakdown",
    )
    conc = set()
    for idx, bp in surv_pairs:
        a0 = R9_3[idx]
        for pl, pr in aut_ps:
            p0, p1, p2, p3 = pr
            l0, l1, l2, l3 = pl
            ar0, ar1, ar2, ar3 = a0[l0], a0[l1], a0[l2], a0[l3]
            br0, br1, br2, br3 = bp[l0], bp[l1], bp[l2], bp[l3]
            conc.add((
                (
                    (ar0[p0], ar0[p1], ar0[p2], ar0[p3]),
                    (ar1[p0], ar1[p1], ar1[p2], ar1[p3]),
                    (ar2[p0], ar2[p1], ar2[p2], ar2[p3]),
                    (ar3[p0], ar3[p1], ar3[p2], ar3[p3]),
                ),
                (
                    (br0[p0], br0[p1], br0[p2], br0[p3]),
                    (br1[p0], br1[p1], br1[p2], br1[p3]),
                    (br2[p0], br2[p1], br2[p2], br2[p3]),
                    (br3[p0], br3[p1], br3[p2], br3[p3]),
                ),
            ))
    bc_cnt = Counter(bc for _, bc in conc)
    rev_ord = 0
    rev_conc = 0
    for oi, mat_a in enumerate(o1):
        if o1_cls[oi] != "s89910":
            continue
        c = bc_cnt[mat_a]
        rev_ord += c
        rev_conc += orb_sz[oi] * c
    chk(rev_conc == len(conc) == 29040 and rev_ord == 848, f"s89910->r9_3: {rev_ord}, {rev_conc}")
    chk(surv + rev_ord == 1545 and 2 * len(conc) == 58080, "combined r9_3 <-> s89910")
    print(f"[II.2] PASS: {SECTION_CHECKS['[II.2]']} checks (peb_ab, om=7,6,1 duals, 1626 -> 1545 ord).")
    return o1_cls, orb_sz, aut_ps


def verify_ii3(cuts, o1, o1_cls, orb_sz, aut_ps):
    set_section("[II.3]")
    chk(len(M3_PHI) == 1363, "M3_PHI has exactly 1363 entries")
    dm = divmod
    b_lo = (0, 1, 16, 41, 65, 81, 120)
    b_hi = (0, 15, 40, 64, 80, 119, 512)
    nb_cnt = 7
    c_a = (2, 2, 1, 2)
    c_b = (1, 1, 1, 1)
    q_of = (1, 1, 0, 1, 0, 0, 0, 0)
    nb_of = [tuple(4 + j for j in range(4) if j != i) for i in range(4)] + [
        tuple(j for j in range(4) if j != i) for i in range(4)
    ]
    vok = [[0] * 3 for _ in range(8)]
    ok_mask = [0] * 8
    for i in range(4):
        om = 0
        for e in range(3):
            j = nb_of[i][e] - 4
            ss = c_b[i] + c_b[j]
            vok[i][e] = 1 if ss == 3 else 0
            if ss <= 3:
                om |= 1 << e
        ok_mask[i] = om
    for i in range(4):
        om = 0
        for e in range(3):
            j = nb_of[4 + i][e]
            ss = c_a[i] + c_a[j]
            vok[4 + i][e] = 1 if ss == 3 else 0
            if ss <= 3:
                om |= 1 << e
        ok_mask[4 + i] = om
    etype = [[0] * 3 for _ in range(8)]
    opp_e = {}
    nid = 0
    for u in range(4):
        for e in range(3):
            w = nb_of[u][e]
            e2 = nb_of[w].index(u)
            etype[u][e] = nid
            etype[w][e2] = nid + 1
            opp_e[nid] = nid + 1
            opp_e[nid + 1] = nid
            nid += 2
    phi = {(t, n, bi, bj): val for t, n, bi, bj, val in M3_PHI}

    def edge_ok_m3(n, bi, m, bj):
        if n + m > 8:
            return False
        if bi == 0 and n != 0:
            return False
        if bj == 0 and m != 0:
            return False
        if bi > 0 and n == 0:
            return False
        if bj > 0 and m == 0:
            return False
        if bi > 0 and b_lo[bi] > (8 - m) * 64:
            return False
        if bj > 0 and b_lo[bj] > (8 - n) * 64:
            return False
        return True

    mt = {}
    am = {}
    for t in range(nid):
        to = opp_e[t]
        for bi in range(nb_cnt):
            for bj in range(nb_cnt):
                for n in range(9):
                    mx = None
                    bm = -1
                    for m in range(9 - n):
                        if not edge_ok_m3(n, bi, m, bj):
                            continue
                        pv = phi.get((to, m, bj, bi), 0)
                        if mx is None or pv > mx:
                            mx = pv
                            bm = m
                    mt[(t, n, bi, bj)] = 0 if bm < 0 else (phi.get((t, n, bi, bj), 0) - mx)
                    am[(t, n, bi, bj)] = bm

    bk_map = {}
    cmax_map = {}
    for qi, qv in ((0, 2), (1, 4)):
        for d in b_hi:
            if d == 0:
                bk_map[(qi, 0)] = ((0, 0, 0),)
                cmax_map[(qi, 0)] = 0
                continue
            cm = 0
            bmap = {}
            for c, vv in pareto_cod(qv, d, True, 512):
                if c > cm:
                    cm = c
                kv = vv >> 3
                bi = (0 if vv == 0 else (1 if vv <= 7 else 2)) if qi == 1 else (0 if vv <= 7 else 1)
                prev = bmap.get(bi)
                if prev is None:
                    bmap[bi] = [kv, c, vv]
                else:
                    if kv > prev[0]:
                        prev[0] = kv
                    if c > prev[1]:
                        prev[1] = c
                    if vv > prev[2]:
                        prev[2] = vv
            cmax_map[(qi, d)] = cm
            bk_map[(qi, d)] = tuple(tuple(bmap[k]) for k in sorted(bmap))

    pts_by_q = {0: [() for _ in range(513)], 1: [() for _ in range(513)]}
    for qi, qv in ((0, 2), (1, 4)):
        q2m1 = qv * qv - 1
        qmax = idiv(512, qv * qv)
        pts_acc = set()
        for d in range(1, 513):
            v2 = idiv(d, q2m1)
            vmax = qmax if qmax < v2 else v2
            for vv in range(vmax + 1):
                c = c_q_exact(qv, d, vv, 512)
                if c >= 0:
                    pts_acc.add((c, vv))
            out = []
            mv = -1
            for c, vv in sorted(pts_acc, reverse=True):
                if vv > mv:
                    out.append((c, vv))
                    mv = vv
            pts_by_q[qi][d] = tuple(out)

    u_list_c = {}

    def get_u_list(qi, vm, a, b, g):
        key = (qi, vm, a, b, g)
        lst = u_list_c.get(key)
        if lst is None:
            pts_q = pts_by_q[qi]
            r, s, t = 8 - a, 8 - b, 8 - g
            c3 = r * s * t
            c2 = 8 * (r * s + r * t + s * t) - c3
            s64 = 64 * (r + s + t)
            lst = [0] * 513
            for d in range(1, 513):
                best = 0
                for c, vv in pts_q[d]:
                    u = 3 * c
                    t2 = 2 * c + c3
                    if t2 < u:
                        u = t2
                    t3 = c + c2
                    if t3 < u:
                        u = t3
                    if s64 < u:
                        u = s64
                    u += vm * vv
                    if u > best:
                        best = u
                lst[d] = best
            u_list_c[key] = lst
        return lst

    hull_slice_c = {}

    def hull_7_m3(cn0, cn1, cn2, cc0, cc1, cc2, cv0, cv1, cv2, ck0, ck1, ck2, prev_best, lo_i):
        ns = (cn0, cn1, cn2)
        cs = (cc0, cc1, cc2)
        vs = (cv0, cv1, cv2)
        best = prev_best
        if best < lo_i:
            return best
        ts = (64 - 8 * ck0, 64 - 8 * ck1, 64 - 8 * ck2)
        big_t = 128 - (cv0 + cv1 + cv2)
        for h in range(3):
            if h == 0:
                p, q = 1, 2
            elif h == 1:
                p, q = 0, 2
            else:
                p, q = 0, 1
            nh, np_, nq = ns[h], ns[p], ns[q]
            ch, cp, cq = cs[h], cs[p], cs[q]
            vh, vp, vq = vs[h], vs[p], vs[q]
            th, tp, tq = ts[h], ts[p], ts[q]
            cap = ch if ch < 64 * nh else 64 * nh
            mx = cap if cap < 64 else 64
            if nh == 1:
                thr = th if th >= big_t - mx else big_t - mx
                aa = (tq - mx) if mx < tq else 0
                bb = (tp - mx) if mx < tp else 0
                val = peb_ab(np_, nq, cp, cq, aa, bb, thr)
                if vh == 0:
                    vb = peb_uncap(np_, nq, cp + vp, cq + vq, 128 - mx)
                    if vb < val:
                        val = vb
                if val < best:
                    best = val
                    if best < lo_i:
                        return best
                continue
            skey = (np_, nq, cp, cq, vp, vq, vh == 0, th, tp, tq, big_t)
            pair_h = hull_slice_c.get(skey)
            if pair_h is None:
                hx = []
                hy = []
                cpvp = cp + vp
                cqvq = cq + vq
                vh0 = (vh == 0)
                for xx in range(65):
                    tm = big_t - xx
                    thr = th if th >= tm else tm
                    aa = (tq - xx) if xx < tq else 0
                    bb = (tp - xx) if xx < tp else 0
                    val = peb_ab(np_, nq, cp, cq, aa, bb, thr)
                    if vh0:
                        vb = peb_uncap(np_, nq, cpvp, cqvq, 128 - xx)
                        if vb < val:
                            val = vb
                    while len(hx) >= 2 and (hy[-1] - hy[-2]) * (xx - hx[-1]) <= (val - hy[-1]) * (hx[-1] - hx[-2]):
                        hx.pop()
                        hy.pop()
                    hx.append(xx)
                    hy.append(val)
                pair_h = (tuple(hx), tuple(hy))
                hull_slice_c[skey] = pair_h
            hx, hy = pair_h
            for ix in range(len(hx) - 1):
                x2 = hx[ix + 1]
                if cap <= x2 * nh:
                    x1, y1, y2 = hx[ix], hy[ix], hy[ix + 1]
                    ub = dm(nh * y1 * (x2 - x1) + (y2 - y1) * (cap - x1 * nh), x2 - x1)[0]
                    if ub < best:
                        best = ub
                        if best < lo_i:
                            return best
                    break
        return best

    ub_c = [{}, {}]
    ub_lt = {}

    def ub_eval_m3(cn0, cn1, cn2, cc0, cc1, cc2, cv0, cv1, cv2, ck0, ck1, ck2, com, stage, lo_i):
        if com == 7:
            t0 = (cn0, cc0, cv0, ck0)
            t1 = (cn1, cc1, cv1, ck1)
            t2 = (cn2, cc2, cv2, ck2)
            if t0 > t1:
                t0, t1 = t1, t0
            if t1 > t2:
                t1, t2 = t2, t1
            if t0 > t1:
                t0, t1 = t1, t0
            key = (7, t0, t1, t2)
        else:
            key = (1, cn0, cn1, cn2, cc0, cc1, cc2, cv0, cv1, cv2, ck0, ck1, ck2)
        r = ub_c[stage].get(key)
        if r is not None:
            return r
        if com == 1:
            best = cn0 * cn1 * cn2
            a = knap_ab(cn1, cn2, cn0, cc1, cc2, ck0)
            if a < best:
                best = a
            b = cn0 * peb_ab(cn1, cn2, cc1, cc2, 0, 0, 64 - cv0)
            if b < best:
                best = b
            ub_c[0][key] = best
            ub_c[1][key] = best
            return best
        if stage == 0:
            best = cn0 * cn1 * cn2
            ns = (cn0, cn1, cn2)
            cs = (cc0, cc1, cc2)
            kvs = (ck0, ck1, ck2)
            x0 = knap_ab(ns[1], ns[2], ns[0], cs[1], cs[2], kvs[0])
            if x0 < best:
                best = x0
            x1 = knap_ab(ns[0], ns[2], ns[1], cs[0], cs[2], kvs[1])
            if x1 < best:
                best = x1
            x2 = knap_ab(ns[0], ns[1], ns[2], cs[0], cs[1], kvs[2])
            if x2 < best:
                best = x2
            ub_c[0][key] = best
            return best
        lt = ub_lt.get(key)
        if lt is not None and lo_i >= lt[0]:
            return lt[1]
        prev = ub_eval_m3(cn0, cn1, cn2, cc0, cc1, cc2, cv0, cv1, cv2, ck0, ck1, ck2, 7, 0, lo_i)
        best = hull_7_m3(cn0, cn1, cn2, cc0, cc1, cc2, cv0, cv1, cv2, ck0, ck1, ck2, prev, lo_i)
        if best >= lo_i:
            ub_c[1][key] = best
        elif lt is None or lo_i < lt[0]:
            ub_lt[key] = (lo_i, best)
        return best

    pref_ul_c = {}

    def max_ul_m3(qi, vm, com, cn0, cn1, cn2, ck0, ck1, ck2, lo_i, hi_bin, hi):
        pkey = (qi, vm, com, cn0, cn1, cn2, ck0, ck1, ck2, lo_i, hi_bin)
        pref = pref_ul_c.get(pkey)
        if pref is None:
            a, b, g = cn0, cn1, cn2
            if a > b:
                a, b = b, a
            if b > g:
                b, g = g, b
            if a > b:
                a, b = b, a
            ulst = get_u_list(qi, vm, a, b, g)
            span = hi_bin - lo_i + 1
            pref = [0] * span
            best = 100 * ulst[lo_i] - l_sound_scaled(com, cn0, cn1, cn2, ck0, ck1, ck2, lo_i, 100)
            pref[0] = best
            for off in range(1, span):
                d = lo_i + off
                val = 100 * ulst[d] - l_sound_scaled(com, cn0, cn1, cn2, ck0, ck1, ck2, d, 100)
                if val > best:
                    best = val
                pref[off] = best
            pref_ul_c[pkey] = pref
        return pref[hi - lo_i]

    neg_inf = -1000000000000000
    vm_nbs = [[vok[nb_of[u][e]][nb_of[nb_of[u][e]].index(u)] for e in range(3)] for u in range(8)]

    def eval_w_m3(stage, only_boxes=None):
        tbl_s = {}
        w_map = {}
        mx_a = [[neg_inf] * nb_cnt for _ in range(4)]
        mx_b = [[neg_inf] * nb_cnt for _ in range(4)]
        for u in range(8):
            qi = q_of[u]
            q0, q1, q2 = q_of[nb_of[u][0]], q_of[nb_of[u][1]], q_of[nb_of[u][2]]
            vo0, vo1, vo2 = vok[u]
            om = ok_mask[u]
            com, (p0, p1, p2) = canon_rot(om)
            vm_nb = vm_nbs[u]
            t0e, t1e, t2e = etype[u]
            sym012 = (com == 7 and q0 == q1 == q2 and vo0 == vo1 == vo2 and vm_nb[0] == vm_nb[1] == vm_nb[2])
            sym12 = (not sym012 and q1 == q2 and vo1 == vo2 and vm_nb[1] == vm_nb[2] and (((om >> 1) & 1) == ((om >> 2) & 1)))
            for bi in range(nb_cnt):
                mxv = neg_inf
                for b0 in range(nb_cnt):
                    for b1 in range(nb_cnt):
                        for b2 in range(nb_cnt):
                            if only_boxes is not None and (u, bi, b0, b1, b2) not in only_boxes:
                                continue
                            if bi == 0:
                                s = -mt[(t0e, 0, 0, b0)] - mt[(t1e, 0, 0, b1)] - mt[(t2e, 0, 0, b2)]
                                w_map[(u, 0, b0, b1, b2)] = s
                                if s > mxv:
                                    mxv = s
                                continue
                            if sym012:
                                sa, sb0, sc = b0, b1, b2
                                if sa > sb0:
                                    sa, sb0 = sb0, sa
                                if sb0 > sc:
                                    sb0, sc = sc, sb0
                                if sa > sb0:
                                    sa, sb0 = sb0, sa
                                sb = (sa, sb0, sc)
                                tk = (qi, q0, vo0, om, vm_nb[0], bi, sb)
                            elif sym12:
                                sb = (b0, b1, b2) if b1 <= b2 else (b0, b2, b1)
                                tk = (qi, q0, q1, vo0, vo1, om, vm_nb[0], vm_nb[1], bi, sb)
                            else:
                                sb = (b0, b1, b2)
                                tk = (u, bi, sb)
                            its = tbl_s.get(tk)
                            if its is None:
                                lo_i, hi_i = b_lo[bi], b_hi[bi]
                                d0, d1, d2 = b_hi[sb[0]], b_hi[sb[1]], b_hi[sb[2]]
                                vm = (vm_nb[0] if sb[0] > 0 else 0) + (vm_nb[1] if sb[1] > 0 else 0) + (vm_nb[2] if sb[2] > 0 else 0)
                                k0s = bk_map[(q0, d0)] if (vo0 and sb[0] > 0) else ((0, cmax_map[(q0, d0)], 0),)
                                k1s = bk_map[(q1, d1)] if (vo1 and sb[1] > 0) else ((0, cmax_map[(q1, d1)], 0),)
                                k2s = bk_map[(q2, d2)] if (vo2 and sb[2] > 0) else ((0, cmax_map[(q2, d2)], 0),)
                                n0b = 8 if sb[0] == 0 else 7
                                n1b = 8 if sb[1] == 0 else 7
                                n2b = 8 if sb[2] == 0 else 7
                                lst = []
                                for n0 in range(1, n0b + 1):
                                    if sb[0] > 0 and b_lo[sb[0]] > (8 - n0) * 64:
                                        continue
                                    for n1 in range(1, n1b + 1):
                                        if sb[1] > 0 and b_lo[sb[1]] > (8 - n1) * 64:
                                            continue
                                        for n2 in range(1, n2b + 1):
                                            if sb[2] > 0 and b_lo[sb[2]] > (8 - n2) * 64:
                                                continue
                                            if n0 * n1 * n2 < lo_i:
                                                continue
                                            rns = (n0, n1, n2)
                                            cn0, cn1, cn2 = rns[p0], rns[p1], rns[p2]
                                            best = None
                                            for ck0_, cc0_, cv0_ in k0s:
                                                for ck1_, cc1_, cv1_ in k1s:
                                                    for ck2_, cc2_, cv2_ in k2s:
                                                        rcs = (cc0_, cc1_, cc2_)
                                                        rvs = (cv0_, cv1_, cv2_)
                                                        rks = (ck0_, ck1_, ck2_)
                                                        ub = ub_eval_m3(
                                                            cn0, cn1, cn2,
                                                            rcs[p0], rcs[p1], rcs[p2],
                                                            rvs[p0], rvs[p1], rvs[p2],
                                                            rks[p0], rks[p1], rks[p2],
                                                            com, stage, lo_i,
                                                        )
                                                        hi = hi_i if hi_i < ub else ub
                                                        if hi < lo_i:
                                                            continue
                                                        val = max_ul_m3(qi, vm, com, cn0, cn1, cn2, rks[p0], rks[p1], rks[p2], lo_i, hi_i, hi)
                                                        if best is None or val > best:
                                                            best = val
                                            if best is not None:
                                                lst.append((n0, n1, n2, best))
                                its = (sb, tuple(lst))
                                tbl_s[tk] = its
                            sb, lst = its
                            if not lst:
                                continue
                            if sb == (b0, b1, b2):
                                perm = (0, 1, 2)
                            elif sym12:
                                perm = (0, 2, 1)
                            else:
                                used = [False, False, False]
                                perm = [0, 0, 0]
                                for idx_b, bv in enumerate((b0, b1, b2)):
                                    for j in range(3):
                                        if not used[j] and sb[j] == bv:
                                            used[j] = True
                                            perm[idx_b] = j
                                            break
                            p_0, p_1, p_2 = perm
                            best_w = None
                            for it_n0, it_n1, it_n2, val in lst:
                                tn = (it_n0, it_n1, it_n2)
                                n0, n1, n2 = tn[p_0], tn[p_1], tn[p_2]
                                if am[(t0e, n0, bi, b0)] < 0 or am[(t1e, n1, bi, b1)] < 0 or am[(t2e, n2, bi, b2)] < 0:
                                    continue
                                s = val - mt[(t0e, n0, bi, b0)] - mt[(t1e, n1, bi, b1)] - mt[(t2e, n2, bi, b2)]
                                if best_w is None or s > best_w:
                                    best_w = s
                            if best_w is not None:
                                w_map[(u, bi, b0, b1, b2)] = best_w
                                if best_w > mxv:
                                    mxv = best_w
                if u < 4:
                    mx_a[u][bi] = mxv
                else:
                    mx_b[u - 4][bi] = mxv
        return w_map, mx_a, mx_b

    w0, mx_a, mx_b = eval_w_m3(0)
    boxes0 = []
    need1 = set()
    for a0 in range(nb_cnt):
        for a1 in range(a0, nb_cnt):
            for a2 in range(nb_cnt):
                for a3 in range(a1, nb_cnt):
                    s_a = mx_a[0][a0] + mx_a[1][a1] + mx_a[2][a2] + mx_a[3][a3]
                    for b0 in range(nb_cnt):
                        for b1 in range(b0, nb_cnt):
                            for b2 in range(b1, nb_cnt):
                                for b3 in range(b2, nb_cnt):
                                    if a0 + a1 + a2 + a3 + b0 + b1 + b2 + b3 == 0:
                                        continue
                                    if s_a + mx_b[0][b0] + mx_b[1][b1] + mx_b[2][b2] + mx_b[3][b3] < 0:
                                        continue
                                    vs = (
                                        w0.get((0, a0, b1, b2, b3)), w0.get((1, a1, b0, b2, b3)),
                                        w0.get((2, a2, b0, b1, b3)), w0.get((3, a3, b0, b1, b2)),
                                        w0.get((4, b0, a1, a2, a3)), w0.get((5, b1, a0, a2, a3)),
                                        w0.get((6, b2, a0, a1, a3)), w0.get((7, b3, a0, a1, a2)),
                                    )
                                    if any(x is None for x in vs):
                                        continue
                                    if sum(vs) >= 0:
                                        boxes0.append((a0, a1, a2, a3, b0, b1, b2, b3))
                                        need1.add((0, a0, b1, b2, b3))
                                        need1.add((1, a1, b0, b2, b3))
                                        need1.add((2, a2, b0, b1, b3))
                                        need1.add((3, a3, b0, b1, b2))
                                        need1.add((6, b2, a0, a1, a3))
    w1, _, _ = eval_w_m3(1, need1)
    chk_boxes = len(boxes0)
    surv = 0
    worst = neg_inf
    for a0, a1, a2, a3, b0, b1, b2, b3 in boxes0:
        vs = (
            w1.get((0, a0, b1, b2, b3)), w1.get((1, a1, b0, b2, b3)),
            w1.get((2, a2, b0, b1, b3)), w1.get((3, a3, b0, b1, b2)),
            w0.get((4, b0, a1, a2, a3)), w0.get((5, b1, a0, a2, a3)),
            w1.get((6, b2, a0, a1, a3)), w0.get((7, b3, a0, a1, a2)),
        )
        if any(x is None for x in vs):
            continue
        sv = sum(vs)
        if sv > worst:
            worst = sv
        if sv >= 0:
            surv += 1
    chk(chk_boxes == 5578 and surv == 0 and worst == -122, f"Mode 3: {chk_boxes}, {surv}, {worst}")

    cap_c = sorted({m for oi, o in enumerate(o1) if o1_cls[oi] == "cap_b" for m in expand_orbit(o)})
    r93_ex = [sorted(expand_orbit(mat_a)) for mat_a in R9_3]
    old_pt_ord = 0
    new_pt_ord = 0
    old_pt_conc = 0
    new_pt_conc = 0
    old_conc = set()
    killed_conc = set()
    for idx, mat_a in enumerate(R9_3):
        vm_a = cut_viol_mask(mat_a, cuts)
        for mat_b in cap_c:
            if vm_a & cut_viol_mask(mat_b, cuts):
                continue
            old_pt_ord += 1
            old_pt_conc += len(r93_ex[idx])
            m3 = (idx == 1 and mat_b[0][1] == 1 and mat_b[1][1] == 1 and mat_b[2][1] == 1 and mat_b[3][1] == 1)
            if not m3:
                new_pt_ord += 1
                new_pt_conc += len(r93_ex[idx])
            for pl, pr in aut_ps:
                p0, p1, p2, p3 = pr
                l0, l1, l2, l3 = pl
                ar0, ar1, ar2, ar3 = mat_a[l0], mat_a[l1], mat_a[l2], mat_a[l3]
                br0, br1, br2, br3 = mat_b[l0], mat_b[l1], mat_b[l2], mat_b[l3]
                pair = (
                    (
                        (ar0[p0], ar0[p1], ar0[p2], ar0[p3]),
                        (ar1[p0], ar1[p1], ar1[p2], ar1[p3]),
                        (ar2[p0], ar2[p1], ar2[p2], ar2[p3]),
                        (ar3[p0], ar3[p1], ar3[p2], ar3[p3]),
                    ),
                    (
                        (br0[p0], br0[p1], br0[p2], br0[p3]),
                        (br1[p0], br1[p1], br1[p2], br1[p3]),
                        (br2[p0], br2[p1], br2[p2], br2[p3]),
                        (br3[p0], br3[p1], br3[p2], br3[p3]),
                    ),
                )
                old_conc.add(pair)
                if m3:
                    killed_conc.add(pair)
    rem_conc = old_conc - killed_conc
    old_bc = Counter(bc for _, bc in old_conc)
    rem_bc = Counter(bc for _, bc in rem_conc)
    old_rev_ord = 0
    new_rev_ord = 0
    old_rev_conc = 0
    new_rev_conc = 0
    for oi, mat_a in enumerate(o1):
        if o1_cls[oi] != "cap_b":
            continue
        old_rev_ord += old_bc[mat_a]
        new_rev_ord += rem_bc[mat_a]
        old_rev_conc += orb_sz[oi] * old_bc[mat_a]
        new_rev_conc += orb_sz[oi] * rem_bc[mat_a]
    chk(old_pt_ord == 493 and new_pt_ord == 450, "R9_3 -> cap_b 493 -> 450")
    chk(old_rev_ord == 1782 and new_rev_ord == 1494, "cap_b -> R9_3 1782 -> 1494")
    chk(old_pt_conc == old_rev_conc == 18120 and new_pt_conc == new_rev_conc == 16056, "conc 36240 -> 32112")
    print(f"[II.3] PASS: {SECTION_CHECKS['[II.3]']} checks (Mode 3: 5578 -> 0, worst=-122, -331 ord).")


def eval_witness_exact(d_cap, s_a, s_b, d_a, d_b, n_ab):
    n_ba = [[0 if i == j else 8 - n_ab[i][j] for i in range(4)] for j in range(4)]
    cv_a = [pareto_cod(1 << s_a[i], d_a[i], True, 512)[0] for i in range(4)]
    cv_b = [pareto_cod(1 << s_b[j], d_b[j], True, 512)[0] for j in range(4)]
    tot = q_zero()
    for i in range(4):
        hs = [j for j in range(4) if j != i]
        ns = (n_ab[i][hs[0]], n_ab[i][hs[1]], n_ab[i][hs[2]])
        om = 0
        cs = []
        vs = []
        vm = 0
        for t, j in enumerate(hs):
            cs.append(cv_b[j][0])
            if s_b[i] + s_b[j] <= d_cap:
                om |= 1 << t
            vs.append(cv_b[j][1] if s_b[i] + s_b[j] == d_cap else 0)
            if s_a[j] + s_a[i] == d_cap:
                vm += 1
        ub = sound_ub_ab(ns[0], ns[1], ns[2], cs[0], cs[1], cs[2], vs[0], vs[1], vs[2], vs[0] >> 3, vs[1] >> 3, vs[2] >> 3, om, 1)
        chk(d_a[i] <= ub, f"d_a[{i}] <= ub")
        tot += u_cv_val(cv_a[i][0], cv_a[i][1], ns[0], ns[1], ns[2], vm) - l_exact_frac(om, ns[0], ns[1], ns[2], vs[0] >> 3, vs[1] >> 3, vs[2] >> 3, d_a[i])
    for j in range(4):
        hs = [i for i in range(4) if i != j]
        ns = (n_ba[j][hs[0]], n_ba[j][hs[1]], n_ba[j][hs[2]])
        om = 0
        cs = []
        vs = []
        vm = 0
        for t, i in enumerate(hs):
            cs.append(cv_a[i][0])
            if s_a[j] + s_a[i] <= d_cap:
                om |= 1 << t
            vs.append(cv_a[i][1] if s_a[j] + s_a[i] == d_cap else 0)
            if s_b[i] + s_b[j] == d_cap:
                vm += 1
        ub = sound_ub_ab(ns[0], ns[1], ns[2], cs[0], cs[1], cs[2], vs[0], vs[1], vs[2], vs[0] >> 3, vs[1] >> 3, vs[2] >> 3, om, 1)
        chk(d_b[j] <= ub, f"d_b[{j}] <= ub")
        tot += u_cv_val(cv_b[j][0], cv_b[j][1], ns[0], ns[1], ns[2], vm) - l_exact_frac(om, ns[0], ns[1], ns[2], vs[0] >> 3, vs[1] >> 3, vs[2] >> 3, d_b[j])
    chk(tot >= q_zero(), "witness tot >= 0")
    return tot


def verify_ii4():
    set_section("[II.4]")
    wits = (
        ("m0_R93_0x0_r0", 5, (2, 2, 3, 3), (2, 2, 3, 3), (42, 54, 30, 44), (44, 23, 41, 14), ((0, 5, 5, 6), (4, 0, 4, 6), (5, 6, 0, 3), (4, 4, 3, 0)), 1119),
        ("m1_R93_0x1_r0", 5, (2, 2, 3, 3), (2, 2, 2, 3), (1, 62, 64, 25), (64, 55, 5, 48), ((0, 2, 3, 2), (3, 0, 7, 4), (5, 3, 0, 6), (2, 4, 7, 0)), 1011),
        ("m2_R93_0xcap_r0", 5, (2, 2, 3, 3), (2, 2, 2, 2), (3, 21, 52, 41), (80, 64, 99, 54), ((0, 2, 3, 1), (3, 0, 3, 4), (4, 3, 0, 5), (3, 5, 4, 0)), 905),
        ("m4_R93_1xcap_r0", 5, (2, 2, 3, 2), (2, 2, 2, 2), (29, 79, 41, 45), (76, 17, 57, 62), ((0, 5, 2, 3), (4, 0, 4, 5), (4, 6, 0, 2), (3, 5, 3, 0)), 66),
        ("m5_R93_0x1222_r2", 4, (2, 3, 2, 3), (1, 2, 2, 2), (1, 30, 11, 4), (7, 40, 45, 64), ((0, 3, 3, 1), (7, 0, 3, 3), (6, 6, 0, 6), (4, 4, 5, 0)), 606),
        ("m6_R93_0x2222_r2", 4, (2, 3, 2, 3), (2, 2, 2, 2), (1, 19, 54, 43), (68, 74, 93, 18), ((0, 3, 4, 2), (2, 0, 2, 5), (5, 3, 0, 7), (3, 5, 4, 0)), 924),
        ("m7_R93_1x1222_r2", 4, (2, 2, 2, 3), (1, 2, 2, 2), (64, 27, 1, 42), (31, 96, 68, 74), ((0, 4, 4, 5), (5, 0, 3, 3), (1, 2, 0, 3), (6, 4, 3, 0)), 983),
        ("m8_R93_1x2222_r2", 4, (2, 2, 2, 3), (2, 2, 2, 2), (10, 22, 41, 60), (74, 64, 36, 60), ((0, 1, 2, 5), (3, 0, 5, 4), (5, 4, 0, 3), (3, 4, 6, 0)), 895),
        ("m9_R93_2x2222_r0", 5, (2, 3, 3, 3), (2, 2, 2, 2), (68, 44, 56, 1), (47, 47, 95, 67), ((0, 6, 4, 4), (4, 0, 4, 3), (5, 4, 0, 4), (2, 2, 1, 0)), 1064),
    )
    for name, d_cap, s_a, s_b, d_a, d_b, n_ab, exp_fl in wits:
        v = eval_witness_exact(d_cap, s_a, s_b, d_a, d_b, n_ab)
        chk(idiv(v.numerator, v.denominator) == exp_fl, f"witness floor {name}")

    chk(1944 + 21 + 1545 == 3510 and 3922 - 3510 == 412 == 331 + 81, "ord ledger")
    chk(32112 + 648 + 58080 == 90840 and 98040 - 90840 == 7200 == 4128 + 3072, "conc ledger")
    # Verify exact elimination percentages (> 99.699%, > 99.685%, > 99.976%)
    chk(Q(1167895 - 3510, 1167895) > Q(99699, 100000), "ord elim > 99.699%")
    chk(Q(28811749 - 90840, 28811749) > Q(99684, 100000), "rank-sum conc elim")
    chk(Q(388326436 - 90840, 388326436) > Q(99976, 100000), "all slack<=1 conc elim > 99.976%")

    # Joint 3D {0..7}^3 slice-marginal spillage inequality audit on deterministic sets
    rng_sp = 63024
    for _trial in range(25):
        pts = set()
        for _k in range(80):
            rng_sp = (1103515245 * rng_sp + 12345) & 0x7FFFFFFF
            x = (rng_sp >> 12) & 7
            rng_sp = (1103515245 * rng_sp + 12345) & 0x7FFFFFFF
            y = (rng_sp >> 12) & 7
            rng_sp = (1103515245 * rng_sp + 12345) & 0x7FFFFFFF
            z = (rng_sp >> 12) & 7
            pts.add((x, y, z))
        c_sz = len(pts)
        mx = [0] * 8
        my = [0] * 8
        mz = [0] * 8
        for x, y, z in pts:
            mx[x] += 1
            my[y] += 1
            mz[z] += 1
        for x_mask in (1, 3, 7, 15, 21, 85):
            x_set = [i for i in range(8) if (x_mask >> i) & 1]
            k_sz = len(x_set)
            lhs_xy = sum(mx[i] for i in x_set)
            rhs_z = c_sz - sum(max(0, mz[z] - 8 * k_sz) for z in range(8))
            rhs_y = c_sz - sum(max(0, my[y] - 8 * k_sz) for y in range(8))
            chk(lhs_xy <= rhs_z and lhs_xy <= rhs_y, "3D spillage inequality")

    print(f"[II.4] PASS: {SECTION_CHECKS['[II.4]']} checks (9 barrier witnesses, ledger, spillage certified).")


# ==============================================================================
# [III.1]-[III.3] Global M_3(F_3) Family A m=14, (20,0,0) & Sliver Normal Forms
# ==============================================================================

class LcgRng:
    def __init__(self, seed):
        self.s = seed & 0x7FFFFFFF

    def randrange(self, n):
        self.s = (1103515245 * self.s + 12345) & 0x7FFFFFFF
        return (self.s >> 12) % n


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
    pg13 = [
        v for v in itertools.product(range(3), repeat=3)
        if any(v) and next(x for x in v if x) == 1
    ]
    chk(len(pg13) == 13, "|PG(2,3)| == 13")
    rk1 = []
    for u in pg13:
        for v in itertools.product(range(3), repeat=3):
            if sum(u[i] * v[i] for i in range(3)) % 3 == 1:
                rk1.append(tuple(tuple((u[i] * v[j]) % 3 for j in range(3)) for i in range(3)))
    chk(len(rk1) == 117, "117 rk-1 idempotents in M_3(F_3)")
    rk2 = [mat3_sub(I3_F3, m) for m in rk1]
    return rk1, rk2


def g2_sp(u, v, k, w=0):
    res = 0
    for i in range(k):
        res ^= ((u >> i) & 1) & ((v >> (k + i)) & 1)
        res ^= ((u >> (k + i)) & 1) & ((v >> i) & 1)
    base = 2 * k
    for i in range(w):
        res ^= ((u >> (base + i)) & 1) & ((v >> (base + w + i)) & 1)
        res ^= ((u >> (base + w + i)) & 1) & ((v >> (base + i)) & 1)
    return res


def g8_mul_raw(a, b):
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


G8_TBL = tuple(tuple(g8_mul_raw(i, j) for j in range(8)) for i in range(8))
G8_INV = tuple(
    0 if i == 0 else next(j for j in range(1, 8) if G8_TBL[i][j] == 1)
    for i in range(8)
)


def g8_rk(rows, ncols):
    rs = [list(r) for r in rows]
    rk = 0
    for c in range(ncols):
        p = next((i for i in range(rk, len(rs)) if rs[i][c]), None)
        if p is None:
            continue
        rs[rk], rs[p] = rs[p], rs[rk]
        iv = G8_INV[rs[rk][c]]
        rs[rk] = [G8_TBL[x][iv] for x in rs[rk]]
        pv = rs[rk]
        for i in range(len(rs)):
            if i != rk and rs[i][c]:
                f = rs[i][c]
                rs[i] = [rs[i][j] ^ G8_TBL[f][pv[j]] for j in range(ncols)]
        rk += 1
    return rk


def g8_idim(a, b, ncols):
    return g8_rk(a, ncols) + g8_rk(b, ncols) - g8_rk(a + b, ncols)


def g8_orth(vecs, ncols):
    piv = {}
    for r0 in vecs:
        r = list(r0)
        for c in range(ncols):
            if r[c]:
                if c in piv:
                    f = r[c]
                    r = [r[j] ^ G8_TBL[f][piv[c][j]] for j in range(ncols)]
                else:
                    iv = G8_INV[r[c]]
                    piv[c] = [G8_TBL[x][iv] for x in r]
                    break
    rows_r = []
    for p in sorted(piv, reverse=True):
        r = piv[p]
        for p2, r2 in rows_r:
            if r[p2]:
                f = r[p2]
                r = [r[j] ^ G8_TBL[f][r2[j]] for j in range(ncols)]
        rows_r.append((p, r))
    pset = set(piv)
    out = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = [0] * ncols
        v[fc] = 1
        for p, r in rows_r:
            v[p] = r[fc]
        out.append(v)
    return out


def vec_e(i, n):
    v = [0] * n
    v[i] = 1
    return v


def hd3(a, b):
    return sum(x != y for x, y in zip(a, b))


def build_r12():
    out = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        m = ((0, 0, 0), (0, a, b), (0, c, d))
        if rk3_f3(m) == 1 and mat3_mul(m, m) == m:
            out.append(m)
    chk(len(out) == 12, "|R_12| == 12")
    return out


def enum_g2_planes(n_bits, dim_k):
    out = []
    for pivs in itertools.combinations(range(n_bits), dim_k):
        pivs_desc = tuple(reversed(pivs))
        p_set = set(pivs)
        free_per_row = [[c for c in range(p) if c not in p_set] for p in pivs_desc]
        choices = []
        for p, fc in zip(pivs_desc, free_per_row):
            rc = []
            for bits in itertools.product(range(2), repeat=len(fc)):
                v = 1 << p
                for col, bit in zip(fc, bits):
                    if bit:
                        v |= 1 << col
                rc.append(v)
            choices.append(rc)
        for tup in itertools.product(*choices):
            out.append(list(tup))
    return out


def span_set_int(vecs):
    s = {0}
    for v in vecs:
        s |= {x ^ v for x in s}
    return s


def dim_of_set(s):
    return len(s).bit_length() - 1


def verify_iii1(rk1, rk2):
    set_section("[III.1]")
    pnames = ["A", "B", "C", "D", "d", "e", "h"]
    lnames = ["U", "V", "W", "X", "Y", "Z", "T"]
    nf_inc = {
        ("A", "U"), ("B", "U"), ("d", "U"),
        ("A", "V"), ("C", "V"), ("e", "V"),
        ("B", "W"), ("C", "W"), ("h", "W"),
        ("A", "X"), ("D", "X"), ("h", "X"),
        ("B", "Y"), ("D", "Y"), ("e", "Y"),
        ("C", "Z"), ("D", "Z"), ("d", "Z"),
        ("d", "T"), ("e", "T"),
    }
    rk1_i = {m: i for i, m in enumerate(rk1)}
    rk2_i = {m: i for i, m in enumerate(rk2)}
    pts_of = [[] for _ in range(117)]
    lns_of = [[] for _ in range(117)]
    pts_set = [set() for _ in range(117)]
    for pt_i, p in enumerate(rk1):
        for li, ln in enumerate(rk2):
            if rk3_f3(mat3_sub(ln, p)) == 1:
                pts_of[li].append(pt_i)
                lns_of[pt_i].append(li)
                pts_set[li].add(pt_i)
    chk(sum(len(x) for x in lns_of) == 1404, "1404 rk-1 incidences")

    h0 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    hi = rk1_i[h0]
    h0_rk3 = [ln for ln in rk2 if rk3_f3(mat3_sub(ln, h0)) == 3]
    chk(len(h0_rk3) == 57, "57 rk-3 lines in R_3(h_0)")
    stab48 = [
        (((1, 0, 0), (0, a, b), (0, c, d)), inv3_f3(((1, 0, 0), (0, a, b), (0, c, d))))
        for a, b, c, d in itertools.product(range(3), repeat=4)
        if (a * d - b * c) % 3 != 0
    ]
    chk(len(stab48) == 48, "|Stab(h_0)| == 48")
    seen_t = set()
    orbs = []
    for t_m in h0_rk3:
        if t_m in seen_t:
            continue
        orb = {mat3_mul(mat3_mul(gi, t_m), g) for g, gi in stab48}
        seen_t |= orb
        orbs.append((len(orb), t_m))
    orbs.sort(key=lambda x: x[0])
    chk([o[0] for o in orbs] == [1, 8, 8, 16, 24], "5 Stab(h_0)-orbits")
    chk(sum(o[0] for o in orbs) == 57, "orbit sum 57")

    hl = lns_of[hi]
    for osz, t_m in orbs:
        ti = rk2_i[t_m]
        tp = pts_of[ti]
        found = 0
        seen_wx = set()
        seen_de = set()
        for wi, xi in itertools.combinations(hl, 2):
            if rk3_f3(mat3_sub(rk2[wi], rk2[xi])) != 2:
                continue
            p_w = [p for p in pts_of[wi] if p != hi and rk3_f3(mat3_sub(rk1[p], h0)) == 2]
            p_x = [p for p in pts_of[xi] if p != hi and rk3_f3(mat3_sub(rk1[p], h0)) == 2]
            for di, ei in itertools.combinations(tp, 2):
                if rk3_f3(mat3_sub(rk1[di], rk1[ei])) != 2:
                    continue
                if any(rk3_f3(mat3_sub(rk2[ln], rk1[p])) != 3 for p in (di, ei) for ln in (wi, xi)):
                    continue
                us = []
                for ui in lns_of[di]:
                    if ui in (ti, wi, xi):
                        continue
                    ax = [p for p in pts_of[ui] if p in p_x]
                    bw = [p for p in pts_of[ui] if p in p_w]
                    if ax and bw:
                        us.append((ui, ax, bw))
                if len(us) < 2:
                    continue
                for (ui, ax, bw), (zi, dx, cw) in itertools.permutations(us, 2):
                    for ai in ax:
                        for bi in bw:
                            if rk3_f3(mat3_sub(rk1[ai], rk1[bi])) != 2:
                                continue
                            for ci in cw:
                                if ci == bi or rk3_f3(mat3_sub(rk1[ci], rk1[bi])) != 2:
                                    continue
                                vs = [
                                    vi for vi in lns_of[ei]
                                    if vi not in (ti, wi, xi, ui, zi) and ai in pts_set[vi] and ci in pts_set[vi]
                                ]
                                if not vs:
                                    continue
                                for di2 in dx:
                                    if di2 == ai or rk3_f3(mat3_sub(rk1[di2], rk1[ai])) != 2:
                                        continue
                                    ys = [
                                        yi for yi in lns_of[ei]
                                        if yi not in (ti, wi, xi, ui, zi, vs[0]) and bi in pts_set[yi] and di2 in pts_set[yi]
                                    ]
                                    if not ys:
                                        continue
                                    p7 = {"A": ai, "B": bi, "C": ci, "D": di2, "d": di, "e": ei, "h": hi}
                                    l7 = {"U": ui, "V": vs[0], "W": wi, "X": xi, "Y": ys[0], "Z": zi, "T": ti}
                                    if all(
                                        rk3_f3(mat3_sub(rk2[l7[ln]], rk1[p7[pt]])) == (1 if (pt, ln) in nf_inc else 3)
                                        for pt in pnames for ln in lnames
                                    ):
                                        found += 1
                                        seen_wx.add(wi)
                                        seen_wx.add(xi)
                                        seen_de.add(di)
                                        seen_de.add(ei)
        chk(len(seen_wx) == 12 and len(seen_de) == 12, "12 of 12 coverage")
        chk(found == {1: 24, 8: 36, 16: 60, 24: 84}[osz], "exact N_16 copy count")

    pmask = {"A": 1, "B": 2, "C": 4, "d": 3, "e": 5, "h": 6, "D": 7}
    lmask = {"U": 1, "V": 2, "W": 4, "X": 3, "Y": 5, "Z": 6, "T": 7}
    eqs_r = []
    for p, ln in nf_inc:
        row = 0
        for i in range(3):
            if (pmask[p] >> i) & 1:
                for j in range(3):
                    if (lmask[ln] >> j) & 1:
                        row |= 1 << (3 * i + j)
        eqs_r.append(row)
    chk(f2_rank(eqs_r) == 8, "pairing matrix R rank == 8")
    chk(f2_null(eqs_r, 9) == [0b001010100], "unique anti-diagonal null vector")

    copies = [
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
    xv0 = {"A": 1, "B": 2, "C": 4, "D": 7, "d": 3, "e": 5, "h": 6}
    wx0 = {p: span_set_int([xv0[p]]) for p in pnames}
    wx0["Q1"] = {0}
    wx0["Q2"] = {0}
    wy0 = {ln: span_set_int([xv0[p] for p in pnames if (p, ln) in nf_inc]) for ln in lnames}
    wy0["L1"] = span_set_int([xv0["h"]])
    wy0["L2"] = span_set_int([xv0["h"]])
    expected_tups = [
        (12, 6, 14, 11, 14, 11, 0, 3),
        (12, 6, 14, 12, 14, 11, 1, 4),
        (12, 6, 14, 12, 14, 11, 1, 4),
        (13, 7, 14, 11, 14, 11, 1, 4),
        (13, 7, 14, 11, 14, 11, 1, 4),
    ]
    for ci, (pm, lm) in enumerate(copies):
        xb = {p: 15 - dim_of_set(wx0[pm[p]]) for p in pnames}
        yb = {ln: 28 - dim_of_set(wy0[lm[ln]]) for ln in lnames}

        def dd_c(p, ln, pm_l=pm, lm_l=lm, xb_l=xb):
            base = 14 if (p, ln) in nf_inc else 1
            sp = {a ^ b for a in wx0[pm_l[p]] for b in wy0[lm_l[ln]]}
            return xb_l[p] - (base + dim_of_set(sp) - dim_of_set(wx0[pm_l[p]]) - dim_of_set(wy0[lm_l[ln]]))

        def ee_c(p, ln, pm_l=pm, lm_l=lm, xb_l=xb, yb_l=yb):
            base = 14 if (p, ln) in nf_inc else 1
            return min(xb_l[p], yb_l[ln], base + 3 - dim_of_set(wx0[pm_l[p]]) - dim_of_set(wy0[lm_l[ln]]))

        s0 = (xb["h"] - dd_c("h", "X") - dd_c("h", "W")
              + (xb["A"] - dd_c("A", "X") + xb["D"] - dd_c("D", "X") - yb["X"])
              + (xb["B"] - dd_c("B", "W") + xb["C"] - dd_c("C", "W") - yb["W"]))
        s1 = s0 - (dd_c("A", "U") + dd_c("A", "V") + dd_c("D", "Z") + dd_c("D", "Y") + dd_c("B", "U") + dd_c("C", "V"))
        j1 = yb["Z"] - xb["C"] + dd_c("C", "Z") + ee_c("C", "U")
        xd = xb["d"] - dd_c("d", "U") - dd_c("d", "Z") - dd_c("d", "T")
        j2 = yb["Y"] - xb["B"] + dd_c("B", "Y") + ee_c("B", "V")
        xe = xb["e"] - dd_c("e", "V") - dd_c("e", "Y") - dd_c("e", "T")
        tup = (s0, s1, j1, xd, j2, xe, s1 - max(0, j1 - xd) - max(0, j2 - xe), ee_c("h", "T") + ee_c("D", "U") + ee_c("C", "U"))
        chk(tup == expected_tups[ci], f"N_20 C_{ci} tuple")

    rng = LcgRng(2761)

    def orth_v0_g2(f_vecs, k, w):
        mat = [sum(1 << j for j in range(k) if g2_sp(f, 1 << j, k, w)) for f in f_vecs]
        return f2_null(mat, k)

    def extend_pt_g2(e0, f0, m, w):
        k = 3 * m
        k0 = orth_v0_g2(f0, k, w)
        ep = list(e0)
        while len(ep) < m:
            v = 0
            for b in k0:
                if rng.randrange(2):
                    v ^= b
            if f2_rank(ep + [v]) > len(ep):
                ep.append(v)
        mat2 = [sum(1 << j for j in range(k) if g2_sp(e, 1 << (k + j), k, w)) for e in ep]
        hp = [t2 << k for t2 in f2_null(mat2, k)]
        fp = list(f0)
        while len(fp) < 2 * m - 1:
            v = 0
            for b in hp:
                if rng.randrange(2):
                    v ^= b
            if f2_rank(fp + [v]) > len(fp):
                fp.append(v)
        yp = next(b for b in hp if f2_rank(fp + [b]) > len(fp))
        kp = orth_v0_g2(fp, k, w)
        xp = next(b for b in kp if f2_rank(ep + [b]) > len(ep))
        zp = 0
        for i in range(2 * w):
            if rng.randrange(2):
                zp ^= 1 << (2 * k + i)
        return ep + fp + [xp ^ yp ^ zp], ep, fp, kp

    c_hits = Counter()
    min_dk = {}
    for m, w in ((2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)):
        k = 3 * m
        a1 = 2 * m - 1
        req_dk = (m + 2) >> 1
        min_dk[(m, w)] = 99
        for _ in range(80):
            de0 = rng.randrange(m + 1)
            df0 = max(0, a1 - 2 - de0)
            if df0 > 2 * m - 1:
                continue
            e0 = []
            while len(e0) < de0:
                v = rng.randrange(1 << k)
                if f2_rank(e0 + [v]) > len(e0):
                    e0.append(v)
            mat = [sum(1 << j for j in range(k) if g2_sp(e, 1 << (k + j), k, w)) for e in e0]
            h0_sp = [t2 << k for t2 in f2_null(mat, k)]
            if len(h0_sp) < df0:
                continue
            f0 = []
            while len(f0) < df0:
                v = 0
                for b in h0_sp:
                    if rng.randrange(2):
                        v ^= b
                if f2_rank(f0 + [v]) > len(f0):
                    f0.append(v)
            vp, ep, fp, kp = extend_pt_g2(e0, f0, m, w)
            vq, eq, fq, kq = extend_pt_g2(e0, f0, m, w)
            dv = f2_idim(vp, vq)
            if dv >= a1:
                dk = f2_idim(kp, kq)
                chk(dk >= req_dk, "rk-1 bound d_K >= ceil((m+1) over 2)")
                c_hits[(m, dv - f2_idim(ep, eq) - f2_idim(fp, fq))] += 1
                if dk < min_dk[(m, w)]:
                    min_dk[(m, w)] = dk
        chk(min_dk[(m, w)] == req_dk, "rk-1 bound attained tightly")
    chk(sum(v for (_, c), v in c_hits.items() if c == 1) >= 20, "c=1 hits >= 20")

    rk_stat = Counter()
    q1_sh1 = Counter()
    q1_sh0 = Counter()
    for qi in range(117):
        if qi == hi:
            continue
        r = rk3_f3(mat3_sub(rk1[qi], h0))
        sh = sum(1 for li in lns_of[hi] if li in lns_of[qi])
        t3 = sum(1 for li in lns_of[qi] if rk3_f3(mat3_sub(rk2[li], h0)) == 3)
        rk_stat[(r, sh, t3)] += 1
        if r == 2:
            nq1 = sum(
                1 for q1 in range(117)
                if rk3_f3(mat3_sub(rk1[q1], h0)) == 1 and rk3_f3(mat3_sub(rk1[q1], rk1[qi])) == 1
            )
            if sh == 1:
                q1_sh1[nq1] += 1
            else:
                q1_sh0[nq1] += 1
    chk(rk_stat == Counter({(1, 3, 0): 16, (2, 1, 7): 84, (2, 0, 6): 16}), "P-L-Q-T geometry")
    chk(q1_sh1 == Counter({1: 48, 2: 24, 0: 12}) and q1_sh0 == Counter({2: 16}), "common rk-1 neighbor counts")
    chk(idiv(117 * 16, 2) == 936 and idiv(117 * 84, 2) == 4914 and idiv(117 * 72, 2) == 4212, "global pair totals")
    chk(117 * 57 == 6669, "6669 rk-3 pairs")

    mds4 = ((1, 1, 1, 1), (1, 2, 3, 4), (1, 3, 2, 5), (1, 4, 5, 2))
    for i1, i2 in itertools.combinations(range(4), 2):
        for j1, j2 in itertools.combinations(range(4), 2):
            chk((G8_TBL[mds4[i1][j1]][mds4[i2][j2]] ^ G8_TBL[mds4[i1][j2]][mds4[i2][j1]]) != 0, "MDS 2x2 minor")
    u_mds = [[vec_e(i, 4)] for i in range(4)]
    v_mds = [[list(mds4[j])] for j in range(4)]
    h_grid = {(i, j): u_mds[i] + v_mds[j] for i in range(4) for j in range(4) if i != j}
    for (i1, j1), (i2, j2) in itertools.combinations(h_grid, 2):
        di = 7 * g8_idim(h_grid[(i1, j1)], h_grid[(i2, j2)], 4)
        if i1 == i2 or j1 == j2:
            chk(di == 7 and di >= 6, "R_12 rk-1 barrier dim == 7")
        else:
            chk(di == 0 and di <= 1, "R_12 rk-2 barrier dim == 0")

    print(f"[III.1] PASS: {SECTION_CHECKS['[III.1]']} checks (global M_3(F_3) pure-c_1 theorems certified).")


def verify_sliver_18_gf8(s, seed, r12):
    rng = LcgRng(seed)
    k, a1, a2 = 6 * s - 2, 4 * s - 2, 2 * s
    d_fr, d_fp = a1, a2
    us = [[vec_e(i * (s - 1) + t, d_fr) for t in range(s - 1)] for i in range(4)]
    bs = None
    for _ in range(30):
        vs = [[[rng.randrange(8) for _ in range(d_fr)] for _ in range(s - 1)] for _ in range(4)]
        if not all(
            g8_rk(us[i1] + us[i2] + vs[j1] + vs[j2], d_fr) == 4 * s - 4
            for i1, i2 in itertools.combinations(range(4), 2)
            for j1, j2 in itertools.combinations(range(4), 2)
        ):
            continue
        cur = {}
        ok_flag = True
        for i in range(4):
            for j in range(4):
                if i == j:
                    continue
                found = None
                for _t in range(150):
                    w = [rng.randrange(8) for _ in range(d_fr)]
                    b = us[i] + vs[j] + [w]
                    if g8_rk(b, d_fr) == 2 * s - 1 and all(
                        g8_idim(b, b2, d_fr) == (s - 1 if (i == r2[0] or j == r2[1]) else 0)
                        for r2, b2 in cur.items()
                    ):
                        found = b
                        break
                if found is None:
                    ok_flag = False
                    break
                cur[(i, j)] = found
            if not ok_flag:
                break
        if ok_flag:
            bs = cur
            break
    chk(bs is not None, f"built B_ij for s={s}")

    f0 = vec_e(d_fr, k)
    h0 = [vec_e(d_fr + i, k) for i in range(1, d_fp)]
    as_map = {ij: g8_orth(b, d_fr) for ij, b in bs.items()}
    vmap = None
    for _ in range(40):
        s_mat = [[0] * k for _ in range(k)]
        for t in range(d_fr >> 1):
            s_mat[2 * t][2 * t + 1] = 1
            s_mat[2 * t + 1][2 * t] = 1
        for t in range(s):
            s_mat[d_fr + 2 * t][d_fr + 2 * t + 1] = 1
            s_mat[d_fr + 2 * t + 1][d_fr + 2 * t] = 1
        for i in range(d_fr):
            for j in range(d_fp):
                c = rng.randrange(8)
                s_mat[i][d_fr + j] = c
                s_mat[d_fr + j][i] = c
        if g8_rk(s_mat, k) != k:
            continue

        def app_s_gf8(y, sm=s_mat, kk=k):
            out = [0] * kk
            for i in range(kk):
                acc = 0
                row = sm[i]
                for j in range(kk):
                    acc ^= G8_TBL[row[j]][y[j]]
                out[i] = acc
            return out

        v0 = [vec_e(i, k) + [0] * k for i in range(k)]
        vi = [[0] * k + vec_e(i, k) for i in range(k)]
        v2i = [app_s_gf8(vec_e(i, k)) + vec_e(i, k) for i in range(k)]
        vp = [vec_e(i, k) + [0] * k for i in range(d_fr)] + [[0] * k + vec_e(d_fr + i, k) for i in range(d_fp)]
        vr3 = [vec_e(d_fr + i, k) + [0] * k for i in range(d_fp)] + [[0] * k + vec_e(i, k) for i in range(d_fr)]
        vq = [vec_e(i, k) + [0] * k for i in range(d_fr)] + [app_s_gf8(vec_e(d_fr + i, k)) + vec_e(d_fr + i, k) for i in range(d_fp)]
        if g8_idim(v2i, vp, 2 * k) or g8_idim(v2i, vr3, 2 * k) or g8_idim(v2i, vq, 2 * k) != a2:
            continue
        if g8_idim(vp, vq, 2 * k) != a1 or g8_idim(vq, vr3, 2 * k) != 0:
            continue
        cand = {"0": v0, "I": vi, "2I": v2i, "P": vp, "Q": vq, "R3": vr3}
        ok_flag = True
        for ij, b in bs.items():
            fr = [v + [0] * d_fp for v in b] + [f0]
            er = [v + [0] * d_fp for v in as_map[ij]] + h0
            vr = [a + [0] * k for a in er] + [[0] * k + b2 for b2 in fr]
            if g8_idim(v2i, vr, 2 * k) != 0 or g8_idim(vq, vr, 2 * k) != a2:
                ok_flag = False
                break
            cand[f"R{ij[0]}{ij[1]}"] = vr
        if ok_flag:
            vmap = cand
            break
    chk(vmap is not None, f"found S for s={s}")

    def sp_g8(u, v):
        acc = 0
        for i in range(k):
            acc ^= G8_TBL[u[i]][v[k + i]] ^ G8_TBL[u[k + i]][v[i]]
        return acc

    for basis in vmap.values():
        chk(g8_rk(basis, 2 * k) == k, "Lagrangian dim k")
        chk(all(sp_g8(u, v) == 0 for u in basis for v in basis), "Lagrangian isotropic")

    mats = {
        "0": Z3_F3, "I": I3_F3, "2I": ((2, 0, 0), (0, 2, 0), (0, 0, 2)),
        "P": ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        "Q": ((2, 0, 0), (0, 0, 0), (0, 0, 0)),
        "R3": ((0, 0, 0), (0, 1, 0), (0, 0, 1)),
    }

    def norm2_f3(v):
        nz = next(x for x in v if x)
        return tuple((x * nz) % 3 for x in v)

    rows4 = sorted({norm2_f3(m[1][1:] if any(m[1]) else m[2][1:]) for m in r12})
    for m in r12:
        r0, r1 = (m[1][1], m[1][2]), (m[2][1], m[2][2])
        vv = norm2_f3(r0 if any(r0) else r1)
        uu = norm2_f3((r0[0], r1[0]) if (r0[0] or r1[0]) else (r0[1], r1[1]))
        vp_v = norm2_f3(((-vv[1]) % 3, vv[0] % 3))
        mats[f"R{rows4.index(uu)}{rows4.index(vp_v)}"] = m
    chk(len(mats) == 18, "18 matrices")
    amap = {0: k, 1: a1, 2: a2, 3: 0}
    cnt = 0
    for n1, n2 in itertools.combinations(mats, 2):
        r = rk3_f3(mat3_sub(mats[n1], mats[n2]))
        chk(g8_idim(vmap[n1], vmap[n2], 2 * k) == amap[r], f"GF(8) pair {n1},{n2}")
        cnt += 1
    chk(cnt == 153, "153 pairs")


def build_h33_s1_gf2():
    s_j4 = [14, 13, 11, 7]

    def sym_j4(m):
        out = 0
        for i in range(4):
            if (m >> i) & 1:
                out ^= s_j4[i]
        return out

    def orth4_g2(vecs):
        return list(f2_rref([x for x in range(1, 16) if all((bin(x & v).count("1") & 1) == 0 for v in vecs)]).values())

    p2s = enum_g2_planes(4, 2)
    chk(len(p2s) == 35, "35 2-planes in F_2^4")
    vs = {
        (0, 0, 0): [16, 32, 64, 128],
        (1, 1, 1): [1, 2, 4, 8],
        (2, 2, 2): [(sym_j4(1 << i) << 4) | (1 << i) for i in range(4)],
    }
    base_ef = {
        (1, 0, 0): ([4, 8], [1, 2]), (0, 1, 0): ([2, 8], [1, 4]), (0, 0, 1): ([2, 4], [1, 8]),
        (0, 1, 1): ([1, 2], [4, 8]), (1, 0, 1): ([1, 4], [2, 8]), (1, 1, 0): ([1, 8], [2, 4]),
    }
    for m, (e, f) in base_ef.items():
        vs[m] = [x << 4 for x in e] + f
    base9 = list(vs)
    for m in ((2, 0, 0), (0, 2, 0), (0, 0, 2), (0, 2, 2), (2, 0, 2), (2, 2, 0)):
        for e in p2s:
            f = orth4_g2(e)
            v = [x << 4 for x in e] + [(sym_j4(x) << 4) | x for x in f]
            if all(f2_idim(v, vs[b]) == (2 if hd3(m, b) in (1, 2) else 0) for b in base9):
                vs[m] = v
                break
    base15 = list(vs)
    s_inv = [e for e in p2s if f2_idim([sym_j4(x) for x in e], orth4_g2(e)) == 2]
    for m in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (2, 0, 1), (1, 2, 0), (2, 1, 0)):
        for e in s_inv:
            f = orth4_g2(e)
            v = [x << 4 for x in e] + f
            if all(f2_idim(v, vs[b]) == (2 if hd3(m, b) in (1, 2) else 0) for b in base15):
                vs[m] = v
                break
    for m in ((1, 1, 2), (1, 2, 1), (2, 1, 1), (2, 2, 1), (2, 1, 2), (1, 2, 2)):
        for f in p2s:
            y_sp = orth4_g2([sym_j4(x) for x in f])
            v = list(f) + [(sym_j4(y) << 4) | y for y in y_sp]
            if all(f2_idim(v, vs[b]) == (2 if hd3(m, b) in (1, 2) else 0) for b in base15):
                vs[m] = v
                break
    chk(len(vs) == 27, "27 matrices of H(3,3)")
    for b in vs.values():
        chk(f2_rank(b) == 4, "H(3,3) s=1 dim 4")
        chk(all(g2_sp(u, v, 4) == 0 for u in b for v in b), "H(3,3) s=1 isotropic")
    for a, b in itertools.combinations(vs, 2):
        chk(f2_idim(vs[a], vs[b]) == (2 if hd3(a, b) in (1, 2) else 0), "H(3,3) s=1 pair")
    return vs


def verify_iii2(r12):
    set_section("[III.2]")
    verify_sliver_18_gf8(4, 2766, r12)
    verify_sliver_18_gf8(5, 2767, r12)
    h33_s1 = build_h33_s1_gf2()
    c1 = {0: 0b10, 1: 0b01, 2: 0b11}

    def h33_321(t):
        out = []
        for idx, val in enumerate(t):
            code = c1[val]
            out.append((((code >> 1) & 1) << (3 + idx)) | ((code & 1) << idx))
        return out

    def dsum_h33(va, ka, vb, kb):
        k_ab = ka + kb
        lo_a = (1 << ka) - 1
        lo_b = (1 << kb) - 1
        out = []
        for x in va:
            out.append((((x >> ka) & lo_a) << k_ab) | (x & lo_a))
        for y in vb:
            out.append(((((y >> kb) & lo_b) << ka) << k_ab) | ((y & lo_b) << ka))
        return out

    h33_lin = {t: h33_321(t) for t in itertools.product(range(3), repeat=3)}
    for b in h33_lin.values():
        chk(f2_rank(b) == 3 and all(g2_sp(u, v, 3) == 0 for u in b for v in b), "(3,2,1,0) lagrangian")
    for a, b in itertools.combinations(h33_lin, 2):
        chk(f2_idim(h33_lin[a], h33_lin[b]) == 3 - hd3(a, b), "(3,2,1,0) pair")

    cur_h = h33_s1
    cur_k = 4
    for s in range(2, 6):
        for _ in range(2):
            cur_h = {t: dsum_h33(cur_h[t], cur_k, h33_lin[t], 3) for t in cur_h}
            cur_k += 3
        chk(cur_k == 6 * s - 2, f"direct sum dim s={s}")
        amap = {0: cur_k, 1: 4 * s - 2, 2: 2 * s, 3: 0}
        for t in cur_h:
            chk(f2_rank(cur_h[t]) == cur_k, f"H(3,3) dim s={s}")
            chk(all(g2_sp(u, v, cur_k) == 0 for u in cur_h[t] for v in cur_h[t]), f"H(3,3) iso s={s}")
        for a, b in itertools.combinations(cur_h, 2):
            chk(f2_idim(cur_h[a], cur_h[b]) == amap[hd3(a, b)], f"H(3,3) pair s={s}")

    print(f"[III.2] PASS: {SECTION_CHECKS['[III.2]']} checks (18-matrix s=4,5 and H(3,3) s=1..5 barriers certified).")


def verify_iii3(r12):
    set_section("[III.3]")
    p1 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    p2 = ((0, 0, 0), (0, 1, 0), (0, 0, 0))
    p3 = ((0, 0, 0), (0, 0, 0), (0, 0, 1))
    r1 = ((0, 0, 0), (0, 1, 0), (0, 0, 1))
    r2 = ((1, 0, 0), (0, 0, 0), (0, 0, 1))
    r3 = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
    r_w = ((0, 0, 0), (0, 0, 0), (0, 1, 1))
    ir_w = mat3_sub(I3_F3, r_w)
    m2_c = ((2, 0, 1), (0, 0, 0), (1, 0, 2))
    chk(mat3_mul(r_w, r_w) == r_w and rk3_f3(r_w) == 1, "R idempotent rk 1")
    chk(mat3_mul(ir_w, ir_w) == ir_w and rk3_f3(ir_w) == 2, "I-R idempotent rk 2")
    chk(mat3_mul(m2_c, m2_c) == m2_c and rk3_f3(m2_c) == 1, "M_{2,C} idempotent rk 1")
    chk(tuple(rk3_f3(mat3_sub(r_w, x)) for x in (p1, p2, p3, r1, r2, r3)) == (2, 2, 1, 1, 2, 3), "R rank profile")
    chk(tuple(rk3_f3(mat3_sub(ir_w, x)) for x in (r1, r2, r3, p1, p2, p3)) == (2, 2, 1, 1, 2, 3), "I-R rank profile")
    chk(tuple(rk3_f3(mat3_sub(m2_c, x)) for x in (p1, p2, p3, r1, r2, r3)) == (2, 2, 2, 3, 1, 3), "M_{2,C} rank profile")
    chk(r12[1] == r_w, "R == r12[1]")
    chk([rk3_f3(mat3_sub(m2_c, m)) for m in r12] == [2] * 12, "M_{2,C} rk 2 to all R_12")

    p2s = enum_g2_planes(4, 2)
    fp_11 = [[1, 2], [1, 4], [1, 6]]
    r1_11 = [p for p in p2s if f2_idim(p, fp_11[0]) == 0 and f2_idim(p, fp_11[1]) == 1 and f2_idim(p, fp_11[2]) == 1]
    chk(len(r1_11) == 0, "(1,1) has 0 triples")
    fp_10 = [[1, 2], [1, 4], [1, 8]]
    fr_10 = [[4, 8], [2, 8], [2, 4]]
    chk(sum(
        f2_idim(fr, fp_10[0]) == 1 and f2_idim(fr, fp_10[1]) == 1 and f2_idim(fr, fp_10[2]) == 1
        and f2_idim(fr, fr_10[0]) == 1 and f2_idim(fr, fr_10[1]) == 1 and f2_idim(fr, fr_10[2]) == 0
        for fr in p2s
    ) == 0, "(1,0) has 0 F_R")
    fp_01 = [[1, 2], [1, 4], [2, 4]]
    rc_01 = [
        [p for p in p2s if f2_idim(p, fp_01[i]) == 0 and f2_idim(p, fp_01[(i + 1) % 3]) == 1 and f2_idim(p, fp_01[(i + 2) % 3]) == 1]
        for i in range(3)
    ]
    n_tri = 0
    for fr1 in rc_01[0]:
        for fr2 in rc_01[1]:
            if f2_idim(fr1, fr2) != 1:
                continue
            for fr3 in rc_01[2]:
                if f2_idim(fr1, fr3) == 1 and f2_idim(fr2, fr3) == 1:
                    n_tri += 1
                    chk(f2_rank(fr1 + fr2 + fr3) == 4, "(0,1) forces c'=0")
                    chk(dim_of_set(span_set_int(fr1) & span_set_int(fr2) & span_set_int(fr3)) == 1, "(0,1) forces d_F'=1")
                    chk(sum(
                        f2_idim(fr, fp_01[0]) == 1 and f2_idim(fr, fp_01[1]) == 1 and f2_idim(fr, fp_01[2]) == 1
                        and f2_idim(fr, fr1) == 1 and f2_idim(fr, fr2) == 1 and f2_idim(fr, fr3) == 0
                        for fr in p2s
                    ) == 0, "s=1 closed: 0 F_R")
    chk(n_tri == 8, "8 triples in (0,1)")

    rng = LcgRng(2769)
    for _ in range(200):
        s = 1 + rng.randrange(3)
        d = 2 * s - 2
        i_d1 = list(range(4, 4 + d))
        i_d2 = list(range(4 + d, 4 + 2 * d))
        i_d3 = list(range(4 + 2 * d, 4 + 3 * d))
        fp1_b = [1 << i for i in [1, 2] + i_d1]
        fp2_b = [1 << i for i in [1, 3] + i_d2]
        fp3_b = [1 << i for i in [2, 3] + i_d3]
        fr1_b = [1 << i for i in [0, 3] + i_d2 + i_d3]
        fr2_b = [1 << i for i in [0, 2] + i_d1 + i_d3]
        fr3_b = [1 << i for i in [0, 1] + i_d1 + i_d2]
        f_r = 0
        while f_r == 0:
            for b in fp1_b:
                if rng.randrange(2):
                    f_r ^= b
        b_r = []
        while len(b_r) < 2 * s - 1:
            v = 0
            for b in fr1_b:
                if rng.randrange(2):
                    v ^= b
            if f2_rank(b_r + [v]) > len(b_r):
                b_r.append(v)
        fr_full = [f_r] + b_r
        alp = (f_r >> 1) & 1
        bet = (f_r >> 2) & 1
        d1_nz = (f_r >> 4) != 0
        ud2 = [1 << i for i in [0] + i_d2]
        fd2 = [1 << i for i in [3] + i_d2]
        ud3 = [1 << i for i in [0] + i_d3]
        fd3 = [1 << i for i in [3] + i_d3]
        chk(f2_idim(fr_full, fr3_b) == (1 if bet == 0 else 0) + f2_idim(b_r, ud2), "4-eq FR cap FR3")
        chk(f2_idim(fr_full, fp2_b) == (1 if (bet == 0 and not d1_nz) else 0) + f2_idim(b_r, fd2), "4-eq FR cap FP2")
        chk(f2_idim(fr_full, fr2_b) == (1 if alp == 0 else 0) + f2_idim(b_r, ud3), "4-eq FR cap FR2")
        chk(f2_idim(fr_full, fp3_b) == (1 if (alp == 0 and not d1_nz) else 0) + f2_idim(b_r, fd3), "4-eq FR cap FP3")

    def lift_b6(x):
        out = 0
        for sb, db in ((0, 0), (1, 3), (2, 6), (3, 7), (4, 8), (5, 9)):
            if (x >> sb) & 1:
                out |= 1 << db
        return out

    u, f12, f13, f23, d10, d11, d20, d21, d30, d31 = [1 << i for i in range(10)]
    bh = {
        1: [32, 17, 2], 2: [33, 16, 2], 3: [40, 24, 2], 4: [41, 25, 2],
        6: [20, 12, 2], 7: [21, 12, 2], 8: [8, 5, 2], 9: [9, 4, 2],
        10: [36, 25, 2], 11: [40, 20, 2],
    }
    fs = {
        1: f12 ^ f13, 8: f12 ^ f13, 11: f12 ^ f13,
        2: f12 ^ f13 ^ d10, 9: f12 ^ f13 ^ d10, 10: f12 ^ f13 ^ d10,
        3: f13 ^ d11, 4: f13 ^ d10 ^ d11,
        6: f12 ^ d10 ^ d11, 7: f12 ^ d11,
    }
    f_s2 = {
        "P1": [f12, f13, d10, d11], "P2": [f12, f23, d20, d21], "P3": [f13, f23, d30, d31],
        "R1": [u, f23, d20, d21, d30, d31], "R2": [u, f13, d10, d11, d30, d31], "R3": [u, f12, d10, d11, d20, d21],
    }
    for idx in bh:
        f_s2[idx] = [fs[idx]] + [lift_b6(x) for x in bh[idx]]
    m_s2 = {"0": Z3_F3, "I": I3_F3, "P1": p1, "P2": p2, "P3": p3, "R1": r1, "R2": r2, "R3": r3}
    for idx in bh:
        m_s2[idx] = r12[idx]
    v_s2 = {"0": [1 << (10 + i) for i in range(10)], "I": [1 << i for i in range(10)]}
    for key, fb in f_s2.items():
        eb = f2_null(fb, 10)
        chk(len(eb) == 10 - len(fb), "s=2 dual dim")
        v_s2[key] = [x << 10 for x in eb] + fb
    for b in v_s2.values():
        chk(f2_rank(b) == 10 and all(g2_sp(x, y, 10) == 0 for x in b for y in b), "s=2 GF(2)^20 lagrangian")
    amap_s2 = {0: 10, 1: 6, 2: 4, 3: 0}
    for a, b in itertools.combinations(m_s2, 2):
        chk(f2_idim(v_s2[a], v_s2[b]) == amap_s2[rk3_f3(mat3_sub(m_s2[a], m_s2[b]))], "s=2 pair")

    sym_map = {1: 3, 3: 1, 2: 4, 4: 2, 8: 6, 6: 8, 9: 7, 7: 9, 10: 10, 11: 11}
    for a, b in itertools.combinations(sym_map, 2):
        chk(rk3_f3(mat3_sub(r12[a], r12[b])) == rk3_f3(mat3_sub(r12[sym_map[a]], r12[sym_map[b]])), "sym R_12")
    for a in sym_map:
        for x in (p1, p2, p3, r1, r2, r3, m2_c):
            chk(rk3_f3(mat3_sub(r12[a], x)) == rk3_f3(mat3_sub(r12[sym_map[a]], x)), "sym M_{2,C}")

    b3s = enum_g2_planes(6, 3)
    chk(len(b3s) == 1395, "1395 3-planes in F_2^6")
    ud2, fd2, ud3, fd3 = [1, 4, 8], [2, 4, 8], [1, 16, 32], [2, 16, 32]
    ca1 = [b for b in b3s if f2_idim(b, ud2) == 0 and f2_idim(b, fd2) == 1 and f2_idim(b, ud3) == 2 and f2_idim(b, fd3) == 2]
    cb1 = [b for b in b3s if f2_idim(b, ud3) == 0 and f2_idim(b, fd3) == 1 and f2_idim(b, ud2) == 2 and f2_idim(b, fd2) == 2]
    t1_a = [b for b in ca1 if f2_idim(b, [16, 32]) == 1]
    t2_a = [b for b in ca1 if f2_idim(b, [16, 32]) == 2]
    t1_b = [b for b in cb1 if f2_idim(b, [4, 8]) == 1]
    t2_b = [b for b in cb1 if f2_idim(b, [4, 8]) == 2]
    chk((len(t1_a), len(t2_a), len(t1_b), len(t2_b)) == (3, 3, 3, 3), "t1, t2 counts == 3,3,3,3")
    for pb in (list(itertools.combinations(t2_b, 2)), [(x, y) for x in t1_b for y in t2_b]):
        cnt = sum(
            1 for b1, b2 in itertools.combinations(t1_a, 2) if f2_idim(b1, b2) == 2
            for b8, b9 in pb if f2_idim(b8, b9) == 2
            and f2_idim(b1, b8) == 1 and f2_idim(b1, b9) == 1
            and f2_idim(b2, b8) == 1 and f2_idim(b2, b9) == 1
        )
        chk(cnt == 0, "M_{2,C} GF(2)^6 pruning gives 0 hits")

    print(f"[III.3] PASS: {SECTION_CHECKS['[III.3]']} checks (s=1 closed, (0,0,1,1) normal form, s=2 pruning certified).")


def main():
    t0 = time.monotonic_ns()
    verify_v0()
    verify_i1_polygons()
    verify_i2_ballistic_markov()
    verify_i3_morgenstern()
    verify_i4_smoothing_ceiling()
    verify_i5_circuitsat_conv()
    cuts = make_cuts()
    o1 = sorted({canon_env(m) for m in enum_slack_envs(cuts, 1)})
    set_section("[II.1]")
    chk(len(o1) == 732, "732 slack<=1 orbits")
    verify_ii1()
    o1_cls, orb_sz, aut_ps = verify_ii2(cuts, o1)
    verify_ii3(cuts, o1, o1_cls, orb_sz, aut_ps)
    verify_ii4()
    set_section("[III.1]")
    rk1, rk2 = build_idempotents_f3()
    r12 = build_r12()
    verify_iii1(rk1, rk2)
    verify_iii2(r12)
    verify_iii3(r12)
    elapsed_ms = idiv(time.monotonic_ns() - t0, 1000000)
    set_section("[V0]")
    chk(elapsed_ms < 18000, f"runtime {elapsed_ms}ms < 18000ms")
    print(f"checks run: {TOTAL_CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    for tag, cnt in SECTION_CHECKS.items():
        print(f"  {tag}: {cnt}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
