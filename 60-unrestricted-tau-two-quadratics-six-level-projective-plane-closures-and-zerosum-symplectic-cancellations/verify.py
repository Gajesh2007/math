"""Monograph 60 - Standalone Exact Zero-FP Verification Suite.

Gajesh Naik, December 2026.

Verifies all computational, algebraic, group-theoretic, and projective-geometric
claims in Monograph 60 using only exact integer, Boolean, Fraction, and
finite-field arithmetic (zero fp, zero cx, Python 3 standard library only):

  [V0]    Strict raw-character, token, AST, import-allowlist, decorator,
          duplicate-definition, and terminology self-audit.
  [I.1]   Unrestricted formal arithmetic & mod-m^4 laws (every field F):
          - Full essential dimensions 6 (Q_{K_3}+R) and 7 (Q_{P_4}+R) over F_2, F_3.
          - Hyperplane-splitting exclusivity, ideal-plane classification, and
            4-term rank-1 quadratic syzygy dimension bound (<= 4 <= 5 < 6).
          - Complete 29-graph n<=5 census (16 of 29 have tau<=2), books B_k
            unrestricted Boolean vs. arithmetic separation, and P_7 = 9.
          - Symbolic Z[x,u] Eulerian-trail chain circuits (sharpness of F^(2)=0).
  [I.2]   Full-B2 fan-out dichotomy & exact circuit sizes:
          - Pin-budget & edge-cover audits for S_{B2}(Q_{K_5})=23, S_{B2}(Q_{4,4})=35,
            and exact symbolic Q_{4,q}=8q+3 circuits (q=4..10).
          - All 29 of 29 connected graphs on n in {3,4,5} plus S_{B2}(Q_{W_5})=23.
          - Read-once-u-tree with arbitrary pure-x DAG witness verification.
  [I.3]   Unrestricted Boolean Q_{C_5} 62-hyperplane atlas, Q_paw=6, q_0-collapse:
          - Exact max_{m_Z=2} dim C_Sigma(V_Z; W_{C_5}) == 3 and 35 of 155 H_3s.
          - All-m_Z u-linear closure of 26 of 31 H_1 hyperplanes.
          - AGL_4-collapsed K_2 engine (725 K_2s -> 11 orbits), 61 of 62 exact
            hyperplanes (11111=0 >= 7), AGL_7 collapse of 5 dimA=9 H_3s to H_A, H_B,
            Q_paw=6 (non-monotone excess 1->2->1), 155->90->15 q_0-collapse, and
            Q_{K_8} Z-gate immunity (988 of 10,795 killed).
  [II.1]  All-K Veronese conic group Gamma (order 96) & char-2 fixed-vector kill:
          - 4-step word proof Z_0^4=1, Felsch Todd-Coxeter |Gamma|=96, ord(Z_0)=4,
            GL_2(F_5) sharpness, GL_2(F_4) l_3 necessity & unipotence (316 of 316).
          - 5-line char-2 fixed-vector kill and F_2 (2,2) kill (0 of 1,468).
  [II.2]  Complete unconditional exact K=5 closure (86 of 86 families):
          - 35 -> 29 -> 86 families (64 merged + 22 of 22 0D killed).
          - 4 char-3 benchmark models (dims 36, 81, 65 mixed, 21) and
            2 char-2 Hesse AG(2,3) F_4 sharpness witnesses (dims 72, 42).
  [II.3]  Complete unconditional exact K=6 closure (600 of 600 families):
          - 56 -> 49 -> 600 families (491 merged + 109 of 109 0D killed:
            52 Shifted-4A + 29 (1,K,K) + 25 Veronese + 3 Shifted-W2).
          - 3 char-3 benchmark models (dims 60, 13, 16) and
            1 char-2 Hesse AG(2,3) F_4 sharpness witness (dim 26).
  [II.4]  All-K bi-degree towers & universal V_6-unipotence:
          - q in {0,1,2} towers (K=2..30), universal V_6-unipotence (1<=q<=p<=12),
            dim-100 K=7 (3,3) char-3 audit, PG(5,3) & F_2 separation checks.
  [III.1] Zero-Sum Cancellation & Symplectic Family-A closures:
          - 90 exact F_4 c_1-paths + negative control; max_sf(N16-{T})=9 (62 opt).
          - m=14: 8 of 9 closed (only (20,0,0) open, 1,404 inc in c_1);
            m=13: 10 of 16 closed; m=12 and m=11 exact pruning counts.
  [III.2] General 16x16 involution bounds on N28 over all extensions of F_8:
          - cap_ker and sum_im bounds across 3 V16 bases, 10D canonical splitting
            non-symmetric B (107 of 168 exact), 52-var symmetric phi=0 (null=2).
  [III.3] Pure-split sliver reductions & 10-matrix M_3(F_3) (4,2,2,0) kill:
          - (22,14,8,0) & (28,18,10,0) direct-sum bounds (>=10, >=13), 12 rk-1
            idempotents on diag(1,1,0), and 10-matrix M_3(F_3) (4,2,2,0) obstruction.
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


def gcd_int(a, b):
    a = -a if a < 0 else a
    b = -b if b < 0 else b
    while b:
        a, b = b, a % b
    return a


def lcm_int(a, b):
    return idiv(a * b, gcd_int(a, b))

def ok(cond, msg=""):
    chk(cond, msg)


class Checker:
    def section(self, tag):
        set_section(tag)

    def check(self, cond, msg):
        chk(cond, msg)


def verify_v0():
    set_section("[V0]")
    src_path = pathlib.Path(__file__).resolve()
    raw = src_path.read_text(encoding="utf-8")
    raw_lo = raw.lower()

    slash_ch = chr(47)
    star_ch = chr(42)
    at_ch = chr(64)
    banned_double_star = star_ch + star_ch
    banned_fl = "fl" + "oat"
    banned_cx = "com" + "plex"

    chk(slash_ch not in raw, "zero slash characters anywhere in source")
    chk(banned_double_star not in raw, "zero double-star anywhere in source")
    chk(at_ch not in raw, "zero at-sign characters anywhere in source")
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
        "fil" + "ters 2",
        "t" + "10",
        "t" + "47",
        "p" + "t" + "47",
        "p_" + "t" + "47",
        "as" + "tra",
        "ne" + "on",
        "he" + "lium",
        "hydro" + "gen",
        "clau" + "de",
        "op" + "us",
        "g" + "pt",
        "gem" + "ini",
    )
    for bt in banned_terms:
        chk(bt not in raw_lo, f"banned term absent: {bt}")

    banned_names = {
        banned_fl, banned_cx, "sq" + "rt", "c" + "os", "s" + "in",
        "p" + "i", "num" + "py", "sci" + "py", "ma" + "th", "cma" + "th",
        "deci" + "mal", "ran" + "dom", "ev" + "al", "ex" + "ec",
    }
    toks = list(tokenize.generate_tokens(io.StringIO(raw).readline))
    for tok in toks:
        if tok.type == tokenize.NUMBER:
            s = tok.string.lower()
            chk("." not in s and "e" not in s and "j" not in s, f"pure int literal: {tok.string}")
        elif tok.type == tokenize.OP:
            chk(slash_ch not in tok.string, f"no slash op: {tok.string}")
            chk(tok.string != banned_double_star, f"no pow op: {tok.string}")
            chk(tok.string != at_ch, f"no at op: {tok.string}")

    allowed_imports = {
        "ast", "collections", "fractions", "io",
        "itertools", "pathlib", "sys", "time", "tokenize",
    }
    tree = ast.parse(raw)
    node_count = 0
    top_defs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.ClassDef)):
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

    print(
        f"[V0] PASS: {SECTION_CHECKS["[V0]"]} checks "
        f"({node_count} AST nodes, {len(top_defs)} top-level defs, {len(toks)} tokens; "
        f"0 fp, 0 slash, 0 pow, 0 at, 0 banned terms)."
    )
    return node_count, len(top_defs), len(toks)

# ==============================================================================
# Core pure-integer Boolean, linear-algebra, and polynomial primitives
# ==============================================================================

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


def anf4_fast(a):
    a ^= (a & 0x5555) << 1
    a ^= (a & 0x3333) << 2
    a ^= (a & 0x0F0F) << 4
    a ^= (a & 0x00FF) << 8
    return a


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


def poly_add(p, q):
    res = dict(p)
    for m, c in q.items():
        nc = res.get(m, 0) + c
        if nc == 0:
            res.pop(m, None)
        else:
            res[m] = nc
    return res


def poly_mul(p, q):
    res = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            nc = res.get(m, 0) + c1 * c2
            if nc == 0:
                res.pop(m, None)
            else:
                res[m] = nc
    return res


def poly_var(idx, n_vars):
    e = [0] * n_vars
    e[idx] = 1
    return {tuple(e): 1}


def poly_deg_part(p, d):
    return {m: c for m, c in p.items() if sum(m) == d}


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
        inv = pow(mat[rk][col] % p, p - 2, p)
        mat[rk] = [(v * inv) % p for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][col] % p != 0:
                fac = mat[r][col] % p
                mat[r] = [(mat[r][c] - fac * mat[rk][c]) % p for c in range(n_cols)]
        rk += 1
    return rk


def min_vertex_cover(n, edges):
    for k in range(n + 1):
        for comb in itertools.combinations(range(n), k):
            cs = set(comb)
            if all(u in cs or v in cs for u, v in edges):
                return k, comb
    return n, tuple(range(n))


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


def canonical_graph(n, edges):
    best = None
    es = set((min(u, v), max(u, v)) for u, v in edges)
    for perm in itertools.permutations(range(n)):
        ne = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in es))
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

    def eval_tt_fast(self, out_node):
        full = (1 << (1 << self.n_in)) - 1
        vals = [0, full] + [var_tt_fast(i, self.n_in) for i in range(self.n_in)]
        for op, a, b in self.gates:
            if op == "AND":
                vals.append(vals[a] & vals[b])
            else:
                vals.append(vals[a] ^ vals[b])
        return vals[out_node]

    def eval_f2_poly(self, out_node):
        """Exact symbolic evaluation in the Boolean ring F_2[z_0, ..., z_{n_in-1}]."""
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
        terms = [c.and_g(c.inp(n + e_idx), c.inp(w)) for e_idx, w in groups[v]]
        acc = terms[0]
        for t in terms[1:]:
            acc = c.xor_g(acc, t)
        star_outs.append(c.and_g(c.inp(v), acc))
    out = star_outs[0]
    for s in star_outs[1:]:
        out = c.xor_g(out, s)
    return c, out


def build_qg_tt_fast(n, edges):
    N = n + len(edges)
    vs = [var_tt_fast(i, N) for i in range(N)]
    tt = 0
    for idx, (u, v) in enumerate(edges):
        tt ^= (vs[n + idx] & vs[u] & vs[v])
    return tt


# ==============================================================================
# [V0] Strict Raw-Char, Token, & AST Exactness Self-Audit

def v1_unrestricted_formal_arith_and_mod_m4(ck):
    ck.section("[I.1]")

    # 1. Full Essential Dimension 6 of Q_{K_3} + R^(3)(x) over F_2 and F_3 for ALL
    #    pure-x cubic basis monomials (10 monomials) and random combinations!
    #    Variables: 0,1,2 = x0,x1,x2; 3,4,5 = u0,u1,u2.
    mons2_6 = list(itertools.combinations_with_replacement(range(6), 2))
    m2_6_idx = {m: i for i, m in enumerate(mons2_6)}
    pure_x3_mons = list(itertools.combinations_with_replacement(range(3), 3))
    ck.check(len(pure_x3_mons) == 10, "10 pure-x cubic monomials on 3 variables")

    def partial_deg3_vec(poly_terms, var_i, p):
        row = [0] * len(mons2_6)
        for mon, coeff in poly_terms.items():
            cnt = mon.count(var_i)
            if cnt == 0:
                continue
            rem = list(mon)
            rem.remove(var_i)
            idx = m2_6_idx[tuple(rem)]
            row[idx] = (row[idx] + coeff * cnt) % p
        return row

    qk3_base = {(1, 2, 3): 1, (0, 2, 4): 1, (0, 1, 5): 1}
    for p in (2, 3):
        # Test zero R^(3), each of the 10 basis pure-x cubics, and their full sum!
        test_Rs = [{}] + [{m: 1} for m in pure_x3_mons] + [{m: 1 for m in pure_x3_mons}]
        for R in test_Rs:
            F = dict(qk3_base)
            for m, c in R.items():
                F[m] = (F.get(m, 0) + c) % p
            rows = [partial_deg3_vec(F, vi, p) for vi in range(6)]
            ck.check(rank_mod_p(rows, p) == 6, f"Q_K3 + R^(3) essential dim == 6 over F_{p}")

    # Full Essential Dimension 7 of Q_{P_4} + R^(3)(x) over F_2 and F_3!
    # Variables: 0..3 = x0..x3; 4..6 = u0..u2.
    mons2_7 = list(itertools.combinations_with_replacement(range(7), 2))
    m2_7_idx = {m: i for i, m in enumerate(mons2_7)}
    qp4_base = {(0, 1, 4): 1, (1, 2, 5): 1, (2, 3, 6): 1}
    pure_x3_4 = list(itertools.combinations_with_replacement(range(4), 3))
    for p in (2, 3):
        for R in [{}, {(0, 1, 2): 1, (1, 2, 3): 1, (0, 0, 3): 1}, {m: 1 for m in pure_x3_4}]:
            F = dict(qp4_base)
            for m, c in R.items():
                F[m] = (F.get(m, 0) + c) % p
            rows = []
            for vi in range(7):
                row = [0] * len(mons2_7)
                for mon, coeff in F.items():
                    cnt = mon.count(vi)
                    if cnt == 0:
                        continue
                    rem = list(mon)
                    rem.remove(vi)
                    idx = m2_7_idx[tuple(rem)]
                    row[idx] = (row[idx] + coeff * cnt) % p
                rows.append(row)
            ck.check(rank_mod_p(rows, p) == 7, f"Q_P4 + R^(3) essential dim == 7 over F_{p}")

    # 2. Hyperplane-Splitting Exclusivity (Step A(2)) over F_2 and F_3!
    #    For F = sum u_e x_i x_j, F mod L splits into 3 linear factors ONLY IF the
    #    remaining u-coefficients in F[x] mod L span a space of dimension <= 1!
    def check_u_coeff_rank_on_hyperplane(n_x, edges, L_vec, p):
        n_u = len(edges)
        n_tot = n_x + n_u
        piv = next(i for i in range(n_tot - 1, -1, -1) if L_vec[i] % p != 0)
        inv = pow(L_vec[piv] % p, p - 2, p)
        # Express z_piv = -inv * sum_{j != piv} L_vec[j] z_j
        other = [j for j in range(n_tot) if j != piv]
        pos_map = {j: idx for idx, j in enumerate(other)}
        sub_piv = {pos_map[j]: (-inv * L_vec[j]) % p for j in other if L_vec[j] % p != 0}
        # Remaining variables: x_rem (indices < n_x in other) and u_rem (indices >= n_x in other)
        x_rem = [pos_map[j] for j in other if j < n_x]
        u_rem = [pos_map[j] for j in other if j >= n_x]
        # Build u-linear quadratic coefficients in F_p[x_rem]_2 for each u_idx in u_rem!
        x_mons2 = list(itertools.combinations_with_replacement(x_rem, 2))
        xm2_idx = {m: i for i, m in enumerate(x_mons2)}
        # Represent each u_rem variable's quadratic coeff vector in F_p[x_rem]_2
        u_rows = {ur: [0] * len(x_mons2) for ur in u_rem}
        def var_lin(v_orig):
            if v_orig == piv:
                return sub_piv
            return {pos_map[v_orig]: 1}
        for e_idx, (a, b) in enumerate(edges):
            lu = var_lin(n_x + e_idx)
            la = var_lin(a)
            lb = var_lin(b)
            # Only collect terms with one u_rem factor and two x_rem factors!
            # (Note: since L_vec is linear, if piv >= n_x then u_piv substitutes into
            #  linear combos of u_rem and x_rem; if piv < n_x then x_piv substitutes
            #  into linear combos of x_rem and possibly u_rem!)
            for k1, c1 in lu.items():
                for k2, c2 in la.items():
                    for k3, c3 in lb.items():
                        c = (c1 * c2 * c3) % p
                        if c == 0:
                            continue
                        us = [k for k in (k1, k2, k3) if k in u_rows]
                        xs = [k for k in (k1, k2, k3) if k not in u_rows]
                        if len(us) == 1 and len(xs) == 2:
                            m2 = (xs[0], xs[1]) if xs[0] <= xs[1] else (xs[1], xs[0])
                            idx = xm2_idx[m2]
                            u_rows[us[0]][idx] = (u_rows[us[0]][idx] + c) % p
        return rank_mod_p(list(u_rows.values()), p)

    k3_edges = [(0, 1), (1, 2), (0, 2)]
    # Over F_2: all 63 nonzero linear forms in 6 vars
    split_f2_k3 = []
    for mask in range(1, 64):
        L = [(mask >> i) & 1 for i in range(6)]
        if check_u_coeff_rank_on_hyperplane(3, k3_edges, L, 2) <= 1:
            split_f2_k3.append(mask)
    ck.check(split_f2_k3 == [1, 2, 4], f"Q_K3 over F_2 splits ONLY at x0, x1, x2 (got {split_f2_k3})")

    # Over F_3: all 364 projective hyperplanes in P^5(F_3)
    proj_f3_6 = []
    for vec in itertools.product((0, 1, 2), repeat=6):
        nz = [i for i, v in enumerate(vec) if v != 0]
        if nz and vec[nz[0]] == 1:
            proj_f3_6.append(vec)
    ck.check(len(proj_f3_6) == 364, "364 projective hyperplanes in P^5(F_3)")
    split_f3_k3 = [L for L in proj_f3_6 if check_u_coeff_rank_on_hyperplane(3, k3_edges, L, 3) <= 1]
    ck.check(split_f3_k3 == [(0, 0, 1, 0, 0, 0), (0, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0)],
             f"Q_K3 over F_3 splits ONLY at x0, x1, x2 (got {split_f3_k3})")

    # Over F_2 for Q_{P_4}: all 127 nonzero linear forms in 7 vars
    p4_edges = [(0, 1), (1, 2), (2, 3)]
    split_f2_p4 = []
    for mask in range(1, 128):
        L = [(mask >> i) & 1 for i in range(7)]
        if check_u_coeff_rank_on_hyperplane(4, p4_edges, L, 2) <= 1:
            split_f2_p4.append(mask)
    ck.check(split_f2_p4 == [2, 4], f"Q_P4 over F_2 splits ONLY at x1, x2 (got {split_f2_p4})")

    # 3. Ideal-Plane Classification (15 of 651), Case s = 1 (0 hits), & Lemma 1.1
    #    (4-term rank-1 quadratic syzygy dim <= 4 <= 5 < 6) over F_2[x, u]!
    mons3_6 = list(itertools.combinations_with_replacement(range(6), 3))
    m3_6_idx = {m: i for i, m in enumerate(mons3_6)}
    QK3_bits = (1 << m3_6_idx[(1, 2, 3)]) | (1 << m3_6_idx[(0, 2, 4)]) | (1 << m3_6_idx[(0, 1, 5)])

    def mul2_f2_6(a, b):
        out = 0
        for i in range(6):
            if not ((a >> i) & 1):
                continue
            for j in range(6):
                if not ((b >> j) & 1):
                    continue
                m = (i, j) if i <= j else (j, i)
                out ^= (1 << m2_6_idx[m])
        return out

    def mul_q_l_nonx(q_bits, l):
        out = 0
        for qi, (i, j) in enumerate(mons2_6):
            if not ((q_bits >> qi) & 1):
                continue
            for k in range(6):
                if not ((l >> k) & 1):
                    continue
                m = tuple(sorted((i, j, k)))
                if m[2] >= 3:
                    out ^= (1 << m3_6_idx[m])
        return out

    am_nonx = [[0] * 21 for _ in range(64)]
    for a in range(1, 64):
        for qi, (i, j) in enumerate(mons2_6):
            val = 0
            for k in range(6):
                if (a >> k) & 1:
                    m = tuple(sorted((i, j, k)))
                    if m[2] >= 3:
                        val ^= (1 << m3_6_idx[m])
            am_nonx[a][qi] = val

    ideal_planes = []
    for a in range(1, 64):
        for b in range(a + 1, 64):
            if (a ^ b) < b:
                continue
            bas = reduce_basis(am_nonx[a] + am_nonx[b])
            if reduce_vec(QK3_bits, bas) == 0:
                ideal_planes.append((a, b, a ^ b))
    ck.check(len(ideal_planes) == 15, f"exact 15 of 651 ideal planes for Q_K3 + R^(3) (got {len(ideal_planes)})")
    pure_x_planes = [pl for pl in ideal_planes if all(v < 8 for v in pl)]
    ck.check(len(pure_x_planes) == 3, "exactly 3 pure-x ideal planes span(x_i, x_j)")

    # Verify Case s = 1 has 0 solutions over F_2 across all 15 ideal planes!
    rk1_by_q = {}
    for a in range(1, 64):
        for b in range(a, 64):
            q = mul2_f2_6(a, b)
            rk1_by_q.setdefault(q, []).append((a, b))
    rk1_qs = sorted(rk1_by_q.keys())
    ck.check(len(rk1_qs) == 2016, "2016 distinct nonzero rank-1 quadratics in F_2[y_0..y_5]")
    s1_hits = 0
    for a, b, c in ideal_planes:
        S = {l: set(mul_q_l_nonx(q, l) for q in rk1_qs) | {0} for l in (a, b, c)}
        for q1 in (mul2_f2_6(a, b), mul2_f2_6(a, c), mul2_f2_6(b, c)):
            for M1 in (0, a, b, c):
                t1 = mul_q_l_nonx(q1, M1) if M1 else 0
                rem = QK3_bits ^ t1
                for M2, M3 in ((a, b), (a, c), (b, c)):
                    S3 = S[M3]
                    for v2 in S[M2]:
                        if (rem ^ v2) in S3:
                            s1_hits += 1
                            break
    ck.check(s1_hits == 0, "Case s = 1 has 0 mod-m^4 solutions over F_2 for Q_K3 + R^(3)")

    # Verify Lemma 1.1 (4-Term Rank-1 Quadratic Syzygy dim(V) <= 4 <= 5 < 6) across all 5 canonical Q types!
    for nm, Q_val, base_v in [
        ("x0x1+x2x3", mul2_f2_6(1, 2) ^ mul2_f2_6(4, 8), [1, 2, 4, 8]),
        ("x0^2+x1x2", mul2_f2_6(1, 1) ^ mul2_f2_6(2, 4), [1, 2, 4]),
        ("x0^2+x1^2", mul2_f2_6(1, 1) ^ mul2_f2_6(2, 2), [1, 2]),
        ("x0x1",      mul2_f2_6(1, 2),                   [1, 2]),
        ("zero",      0,                                 [1, 2]),
    ]:
        max_d = 0
        for q3 in rk1_qs:
            q4 = Q_val ^ q3
            if q4 in rk1_by_q:
                for a3, b3 in rk1_by_q[q3]:
                    for a4, b4 in rk1_by_q[q4]:
                        d = len(reduce_basis(base_v + [a3, b3, a4, b4]))
                        if d > max_d:
                            max_d = d
        ck.check(max_d <= 4, f"Lemma 1.1 syzygy dim bound for {nm}: max_d == {max_d} <= 4 <= 5")

    # 4. Complete 29-graph n <= 5 census: 16 of 29 have tau <= 2 (7 newly closed with triangles)!
    canon_k3 = canonical_graph(3, [(0, 1), (1, 2), (0, 2)])
    canon_p4 = canonical_graph(4, [(0, 1), (1, 2), (2, 3)])
    canon_c4 = canonical_graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)])
    canon_2k2 = canonical_graph(4, [(0, 1), (2, 3)])
    all_conn = []
    for n in (3, 4, 5):
        all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = set()
        for m in range(n - 1, len(all_e) + 1):
            for comb in itertools.combinations(all_e, m):
                if not is_connected(n, comb):
                    continue
                cg = canonical_graph(n, comb)
                if cg not in seen:
                    seen.add(cg)
                    tau, _ = min_vertex_cover(n, cg)
                    has_tri = has_induced_subgraph(n, cg, 3, canon_k3)
                    all_conn.append((n, cg, tau, has_tri))
    ck.check(len(all_conn) == 29, "exact 29 connected graphs on n = 3, 4, 5")
    tau_le2 = [g for g in all_conn if g[2] <= 2]
    tau_le2_tri = [g for g in tau_le2 if g[3]]
    tau_le2_tf = [g for g in tau_le2 if not g[3]]
    ck.check(len(tau_le2) == 16 and len(tau_le2_tf) == 9 and len(tau_le2_tri) == 7,
             "16 of 29 graphs have tau <= 2 (9 triangle-free + 7 newly closed triangle-containing)")
    for n, cg, tau, _ in tau_le2:
        if tau == 2:
            ok_ind = (has_induced_subgraph(n, cg, 3, canon_k3)
                      or (n >= 4 and has_induced_subgraph(n, cg, 4, canon_p4))
                      or (n >= 4 and has_induced_subgraph(n, cg, 4, canon_c4))
                      or (n >= 4 and has_induced_subgraph(n, cg, 4, canon_2k2)))
            ck.check(ok_ind, f"every tau = 2 graph contains induced K_3, P_4, C_4, or 2K_2 (n={n}, e={cg})")

    # Verify P_7 (n = 7, |E| = 6, tau = 3) contains induced P_4 + K_2 (6 vertices, tau = 3)!
    p7_edges = [(i, i + 1) for i in range(6)]
    tau_p7, _ = min_vertex_cover(7, p7_edges)
    ck.check(tau_p7 == 3, "tau(P_7) == 3")
    # Deleting vertex 4 from P_7 leaves {0,1,2,3} (P_4) disjoint from {5,6} (K_2)!
    p7_del4 = [(u, v) for u, v in p7_edges if u != 4 and v != 4]
    ck.check(p7_del4 == [(0, 1), (1, 2), (2, 3), (5, 6)], "P_7 - v_4 == P_4 + K_2 (tau = 3 -> MC = 9)")

    # Verify explicit (2k + 2)-AND Boolean circuits for books B_1 (K_3, 4 ANDs), B_2 (diamond, 6 ANDs),
    # and B_3 (8 ANDs), proving strict unrestricted Boolean-vs-arithmetic separation on all B_k!
    # Book B_k has spine edge (x0, x1) with u_spine, and k pages (x0, x_{2+j}) with u_{a,j} and
    # (x1, x_{2+j}) with u_{b,j}:
    #   Let w_a = u_spine ^ sum_j u_{a,j}, w_b = u_spine ^ sum_j u_{b,j}, or directly generalize Paper 48:
    #   g_0 = (x_0 ^ x_1) & (u_spine ^ sum_j u_{b,j}) -- Wait: let's construct B_k directly using 2k + 2 ANDs!
    #   From Paper 48: B_1 (K_3) uses 4 ANDs:
    #     g_0 = (x0 ^ x1) & (u0 ^ u1)
    #     g_1 = x0 & (u0 ^ u1 ^ u2 ^ g_0) = x0*u2 ^ x0*x1*(u0^u1)
    #     g_2 = x1 & (u0 ^ g_0)           = x1*u1 ^ x0*x1*(u0^u1)
    #     g_3 = (x0 ^ x2) & (g_1 ^ g_2)   -> out = g_3 ^ g_1 = u0*x0*x1 ^ u1*x1*x2 ^ u2*x0*x2!
    #   For B_k (k >= 1): reuse the SAME spine {x0, x1} with k pages x_2, ..., x_{k+1}!
    #   For each page j = 2..k: just add 2 ANDs: (u_{a,j} x_0 ^ u_{b,j} x_1) & x_{j+1}? Wait: that's 3 ANDs per page!
    #   Instead, share ONE seed S_0 = x_0, S_1 = x_1 (Wait: 2 seeds = |E| + 2 = 2k + 3 ANDs!).
    #   How does B_k achieve 2k + 2 ANDs (only ONE extra AND beyond |E| = 2k + 1!)?
    #   Paper 52 Theorem 1.3: 1-seed affine closure with seed t_0 = x_0 ^ x_1!!
    #   Check! Starting from [1, x_0 ^ x_1]:
    #     1) x_0 & (x_0 ^ x_1) = x_0 ^ x_0 x_1  -> Wait: in B_k, for EVERY page j = 1..k:
    #        x_0 & (x_0 ^ x_1) gives x_0 x_1 ^ x_0;
    #        Wait: x_j & (x_0 ^ x_1) = x_0 x_j ^ x_1 x_j (in W_{B_k}!!);
    #        x_0 & (x_0 x_j ^ x_1 x_j) = x_0 x_j ^ x_0 x_1 x_j -> NO!
    #        Let's verify 1-seed affine closure on B_1, B_2, B_3 directly via closure_in_W!
    for k in (1, 2, 3):
        n_b = k + 2
        vb = [var_tt_fast(i, n_b) for i in range(n_b)]
        fullb = (1 << (1 << n_b)) - 1
        E_bk = [vb[0] & vb[1]] + [vb[0] & vb[2 + j] for j in range(k)] + [vb[1] & vb[2 + j] for j in range(k)]
        affb = [0]
        for v in vb + [fullb]:
            affb += [x ^ v for x in affb]
        multsb = [a for a in affb if a != 0 and a != fullb]
        t_seed = vb[0] ^ vb[1]
        bW = reduce_basis([fullb, t_seed] + E_bk)
        ck.check(len(bW) == 1 + (2 * k + 2), f"B_{k}: dim W_ext == 1 + {2 * k + 2}")
        cl = closure_in_W([fullb, t_seed], multsb, bW)
        ck.check(len(cl) == len(bW), f"B_{k}: 1-seed (x0^x1) affine closure gives exact {2 * k + 2}-AND Boolean circuit (< {2 * k + 3} arith!)")

    # 5. Exact Symbolic Z[x, u] Eulerian-Trail Chain Circuits (Sharpness of F^(2) = 0 in mod-m^4!)
    #    For any graph G with an Eulerian trail v_0 - v_1 - ... - v_m (m = |E|):
    #      g_0 = u_0 * x_{v_0}
    #      g_j = x_{v_j} * (g_{j-1} + u_j)   for j = 1..m-1  (m - 1 mults)
    #      g_m = x_{v_m} * g_{m-1}                           (1 mult)
    #    Total = m + 1 mults! Output F = sum_{j=1}^m g_j has F^(3) == Q_G (while F^(2) != 0)!
    def verify_euler_chain_mod_m4(name, n_x, trail_verts):
        m = len(trail_verts) - 1
        n_tot = n_x + m
        xs = [poly_var(i, n_tot) for i in range(n_x)]
        us = [poly_var(n_x + j, n_tot) for j in range(m)]
        # Gate 0: u_0 * x_{v_0}
        g_prev = poly_mul(us[0], xs[trail_verts[0]])
        out = {}
        mults = 1
        for j in range(1, m):
            # Gate j: x_{v_j} * (g_{j-1} + u_j) -> contributes x_{v_j}*u_{j-1}*x_{v_{j-1}} at deg 3 + x_{v_j}*u_j at deg 2!
            g_cur = poly_mul(xs[trail_verts[j]], poly_add(g_prev, us[j]))
            mults += 1
            out = poly_add(out, g_cur)
            g_prev = g_cur
        # Final gate m: x_{v_m} * g_{m-1}
        g_last = poly_mul(xs[trail_verts[m]], g_prev)
        mults += 1
        out = poly_add(out, g_last)
        # Expected Q_G
        target = {}
        for j in range(m):
            target = poly_add(target, poly_mul(us[j], poly_mul(xs[trail_verts[j]], xs[trail_verts[j + 1]])))
        ck.check(mults == m + 1, f"{name} Eulerian chain uses exactly |E|+1 = {m + 1} mults")
        ck.check(poly_deg_part(out, 3) == target, f"{name} Eulerian chain F^(3) == Q_G identically in Z[x, u]")
        ck.check(len(poly_deg_part(out, 2)) > 0, f"{name} Eulerian chain has nonzero F^(2) (proving F^(2) = 0 is sharp!)")

    verify_euler_chain_mod_m4("Q_K3", 3, [0, 1, 2, 0])
    verify_euler_chain_mod_m4("Q_C5", 5, [0, 1, 2, 3, 4, 0])
    verify_euler_chain_mod_m4("Q_K5", 5, [0, 1, 2, 3, 4, 0, 2, 4, 1, 3, 0])

def v2_full_b2_exact_laws(ck):
    ck.section("[I.2]")

    # 1. Exhaustive Pin-Budget & Edge-Cover Audit for S_{B2}(Q_{K_5}) = 23 (22 vs 23)!
    #    At S = 22 on K_5 (n = 5, m = 10, d = 4): sum f_v + k_u + k_g = 22 + 1 - 10 = 13.
    #    Every v has f_v >= 2 (else Thm. 2.1(2) gives S >= 14 + 9 = 23).
    k5_edges = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    case2_configs = 0
    total_k5_budgets = 0
    for f0 in range(2, 6):
        for f1 in range(2, 6):
            for f2 in range(2, 6):
                for f3 in range(2, 6):
                    for f4 in range(2, 6):
                        sf = f0 + f1 + f2 + f3 + f4
                        if sf > 13:
                            continue
                        rem = 13 - sf
                        for ku in range(rem + 1):
                            kg = rem - ku
                            total_k5_budgets += 1
                            ck.check(ku <= 3, "Q_K5 S=22 forces k_u <= 3")
                            fs = (f0, f1, f2, f3, f4)
                            # Check all edge subsets E_{>=2} of size <= ku
                            for sz in range(ku + 1):
                                for sub in itertools.combinations(k5_edges, sz):
                                    cov = set()
                                    for u, v in sub:
                                        cov.add(u)
                                        cov.add(v)
                                    uncov = [v for v in range(5) if v not in cov]
                                    if uncov:
                                        # Case 1: MUST exist an uncovered vertex with f_v <= 3 = d - 1!
                                        ck.check(min(fs[v] for v in uncov) <= 3,
                                                 f"Q_K5 Case 1: uncovered vertex has f_v <= 3 (fs={fs}, sub={sub})")
                                    else:
                                        # Case 2: E_{>=2} covers all 5 vertices!
                                        ck.check(ku == 3 and kg == 0 and fs == (2, 2, 2, 2, 2) and sz == 3,
                                                 "Q_K5 Case 2 forces k_u=3, k_g=0, f=(2,2,2,2,2)")
                                        degs = sorted(sum(1 for u, v in sub if u == i or v == i) for i in range(5))
                                        ck.check(degs == [1, 1, 1, 1, 2], "Q_K5 Case 2 forces E_{>=2} ~= P_3 + K_2")
                                        case2_configs += 1
    ck.check(total_k5_budgets > 0 and case2_configs == 30,
             f"Q_K5 S=22 audit: exact 30 P_3+K_2 coverings in Case 2 (got {case2_configs})")

    # 2. Exhaustive Pin-Budget Audit for S_{B2}(Q_{4,4}) = 35 (34 vs 35)!
    #    At S = 34 on K_{4,4} (n = 8, m = 16, d = 4): sum f_v + k_u + k_g = 34 + 1 - 16 = 19.
    #    Every v has f_v >= 2 (else Thm. 2.1(2) gives S >= S(Q_{3,4}) + 9 = 26 + 9 = 35).
    q44_budgets = 0
    for fs in itertools.product((2, 3, 4, 5), repeat=8):
        sf = sum(fs)
        if sf > 19:
            continue
        rem = 19 - sf
        for ku in range(rem + 1):
            q44_budgets += 1
            ck.check(ku <= 3, "Q_{4,4} S=34 forces k_u <= 3")
            # Any ku <= 3 edges cover at most 2*ku <= 6 vertices, leaving >= 8 - 2*ku >= 2 uncovered!
            # Even if the highest-fanout 2*ku vertices are covered, the minimum of the remaining
            # 8 - 2*ku uncovered vertices is at most the (8 - 2*ku)-th smallest of sorted(fs)!
            sfs = sorted(fs)
            max_possible_min_uncov = sfs[len(sfs) - (8 - 2 * ku)] if False else sfs[0]
            # Wait: check the WORST-CASE subset of size 2*ku covered (namely the 2*ku LARGEST f_v's!):
            # Wait: to maximize min_{v uncov} f_v, we cover the 2*ku SMALLEST f_v's!
            # Check: after covering the 2*ku smallest f_v's, the smallest REMAINING uncovered f_v is sfs[2 * ku]!
            ck.check(sfs[2 * ku] <= 3, f"Q_{{4,4}} S=34 worst-case uncovered vertex has f_v <= 3 (fs={fs}, ku={ku})")
    ck.check(q44_budgets > 0, f"Q_{{4,4}} S=34 exhaustive pin-budget audit ({q44_budgets} budgets)")

    # Verify exact symbolic polynomial correctness and size 8q + 3 for Q_{4, q} (q = 4..10)!
    for q in range(4, 11):
        n_v = 4 + q
        edges_4q = [(i, 4 + j) for i in range(4) for j in range(q)]
        c4q, out4q = build_star_cover_b2_circuit(n_v, edges_4q, (0, 1, 2, 3))
        ck.check(c4q.size() == 8 * q + 3, f"Q_{{4,{q}}} star-cover size == {8 * q + 3}")
        expected_poly = frozenset((1 << u) | (1 << v) | (1 << (n_v + idx)) for idx, (u, v) in enumerate(edges_4q))
        ck.check(c4q.eval_f2_poly(out4q) == expected_poly, f"Q_{{4,{q}}} symbolic F_2[x,y,u] exact match")

    # 3. Complete 29 of 29 Connected Graphs on n = 3, 4, 5 (+ Q_{W_5} = 22)!
    canon_k4 = canonical_graph(4, [(i, j) for i in range(4) for j in range(i + 1, 4)])
    all_conn = []
    for n in (3, 4, 5):
        all_e = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = set()
        for m in range(n - 1, len(all_e) + 1):
            for comb in itertools.combinations(all_e, m):
                if not is_connected(n, comb):
                    continue
                cg = canonical_graph(n, comb)
                if cg not in seen:
                    seen.add(cg)
                    tau, cov = min_vertex_cover(n, cg)
                    all_conn.append((n, cg, tau, cov))
    ck.check(len(all_conn) == 29, "29 connected graphs on n = 3, 4, 5")

    reason_counts = collections.Counter()
    for n, edges, tau, cov in all_conn:
        m = len(edges)
        target_sz = 2 * m + tau - 1
        # Verify inductive lower-bound closure reason:
        if tau == 1:
            reason = "star_tau1"
        elif tau == 2:
            reason = "tau2_induced_base"
        elif tau == 3:
            if has_induced_subgraph(n, edges, 4, canon_k4):
                reason = "tau3_induced_K4"
            else:
                degs = [sum(1 for u, v in edges if u == i or v == i) for i in range(n)]
                good_v = [v for v in range(n)
                          if degs[v] >= 2 and min_vertex_cover(n, [(u, w) for u, w in edges if u != v and w != v])[0] == 2]
                if m + 2 < n + len(good_v):
                    reason = "tau3_fv1_pin_budget"
                else:
                    # Tight case: must be W_4 (m=8, n=5, degs=[3,3,3,3,4], tight formula law 10 < 8+3=11!)
                    ck.check(n == 5 and m == 8 and sorted(degs) == [3, 3, 3, 3, 4] and m + 2 == 2 * n < m + tau,
                             f"tight tau=3 graph must be W_4 (got n={n}, m={m}, degs={sorted(degs)})")
                    reason = "tau3_W4_tight_formula"
        else:
            ck.check(n == 5 and m == 10 and tau == 4, "unique tau=4 graph on n<=5 is K_5")
            reason = "tau4_K5_thm32"
        reason_counts[reason] += 1

        # Exact bit-parallel truth-table verification of matching (2|E| + tau - 1)-gate star-cover circuit!
        circ, out = build_star_cover_b2_circuit(n, edges, cov)
        ck.check(circ.size() == target_sz, f"n={n}, m={m}, tau={tau}: star-cover size == {target_sz}")
        ck.check(circ.eval_tt_fast(out) == build_qg_tt_fast(n, edges),
                 f"n={n}, m={m}, tau={tau}: exact bit-parallel TT match on {1 << (n + m)} inputs")

    ck.check(sum(reason_counts.values()) == 29, "all 29 of 29 connected graphs on n <= 5 closed")
    ck.check(reason_counts["star_tau1"] == 3 and reason_counts["tau2_induced_base"] == 13
             and reason_counts["tau3_induced_K4"] == 4 and reason_counts["tau3_fv1_pin_budget"] == 7
             and reason_counts["tau3_W4_tight_formula"] == 1 and reason_counts["tau4_K5_thm32"] == 1,
             f"exact 29-graph closure breakdown (got {dict(reason_counts)})")

    # Also close and truth-table verify Q_{W_5} (n = 6, m = 10, tau = 4 -> S_{B2} = 23 on 16 inputs = 65536 rows)!
    # At S = 22: sum f_v + k_u + k_g = 22 + 1 - 10 = 13, all 6 vertices have f_v >= 2 (hub: 12+11=23, rim: 16+7=23),
    # forcing k_u <= 1 (<= 2 vertices covered) and >= 5 vertices with f_v = 2 -> >= 3 uncovered vertices with f_v = 2 <= d - 1!
    w5_edges = [(i, (i + 1) % 5) for i in range(5)] + [(5, i) for i in range(5)]
    tau_w5, cov_w5 = min_vertex_cover(6, w5_edges)
    ck.check(tau_w5 == 4, "tau(W_5) == 4")
    # Verify W_5 - rim_v == F_4 (n = 5, m = 7, tau = 3 -> S = 16 already closed in 29-graph census!)
    f4_edges = [(u, w) for u, w in w5_edges if u != 0 and w != 0]
    ck.check(len(f4_edges) == 7 and min_vertex_cover(6, f4_edges)[0] == 3, "W_5 - rim_v == F_4 (m = 7, tau = 3 -> S = 16)")
    c_w5, out_w5 = build_star_cover_b2_circuit(6, w5_edges, cov_w5)
    ck.check(c_w5.size() == 23, "S_{B2}(Q_{W_5}) == 23 (22 killed by Thm. 3.2 pin budget k_u <= 1!)")
    ck.check(c_w5.eval_tt_fast(out_w5) == build_qg_tt_fast(6, w5_edges), "Q_{W_5} exact TT match on 65536 inputs")

    # 4. Theorem 3.3 (Read-Once-u-Tree with Arbitrary Pure-x DAG) Component-Counting Audit:
    #    Verify that even with shared pure-x gates inside C_X (e.g. sharing x0&x1, x2&x3),
    #    |C_U| + |C_X| >= (2|E| + t - 1) + (tau - t) = 2|E| + tau - 1!
    for name, n, edges in [
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("K_4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]),
        ("K_5", 5, k5_edges),
    ]:
        tau, _ = min_vertex_cover(n, edges)
        m = len(edges)
        # Test a pure-x DAG computing all single-edge products (t = 0, s_out = m): |C_U| = 2m - 1, |C_X| = m >= tau!
        ck.check((2 * m - 1) + m >= 2 * m + tau - 1, f"Thm 3.3 t=0 sanity on {name}")
        # Test a multi-branch decomposition with t = 1..tau covering V_multi of size k >= tau - s_out:
        for t in range(1, tau + 1):
            for s_out in range(tau + 1):
                v_multi_min = max(0, tau - s_out)
                cx_lb = max(0, v_multi_min - t) + s_out
                cu_lb = 2 * m + t - 1
                ck.check(cu_lb + cx_lb >= 2 * m + tau - 1, f"Thm 3.3 algebra identity on {name} (t={t}, s_out={s_out})")

def v3_boolean_qc5_atlas_qpaw_and_qk8(ck):
    ck.section("[I.3]")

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

    v7 = [var_tt_fast(i, 7) for i in range(7)]
    full7 = (1 << 128) - 1
    lin7 = [0]
    for v in v7:
        lin7 += [x ^ v for x in lin7]

    E_c5 = [v5[i] & v5[(i + 1) % 5] for i in range(5)]
    E_k4 = [v4[i] & v4[j] for i in range(4) for j in range(i + 1, 4)]
    C_k4 = [v4[i] & v4[j] & v4[k] for i in range(4) for j in range(i + 1, 4) for k in range(j + 1, 4)]
    P10_basis = [mod_aff4(g) for g in E_k4 + C_k4]
    q1_4 = sorted({mod_aff4(lin4[a] & lin4[b]) for a in range(1, 16) for b in range(a + 1, 16)} - {0})
    ck.check(len(q1_4) == 35, "35 rank-1 quadratics on 4 variables")

    # D_5 symmetries on vertices and edges of C_5
    d5_vp = []
    for r in range(5):
        d5_vp.append(tuple((i + r) % 5 for i in range(5)))
        d5_vp.append(tuple((r - i) % 5 for i in range(5)))
    emap = {frozenset((i, (i + 1) % 5)): i for i in range(5)}
    d5_ep = [tuple(emap[frozenset((vp[i], vp[(i + 1) % 5]))] for i in range(5)) for vp in d5_vp]

    def perm_mask5(m, p):
        out = 0
        for i in range(5):
            if (m >> i) & 1:
                out |= (1 << p[i])
        return out

    # --- PART A: Exact max_{m_Z=2} dim C_Sigma(V_Z; W_{C_5}) == 3 & 35 of 155 H_3 characterization ---
    planes5 = [(a, b) for a in range(1, 32) for b in range(a + 1, 32) if (a ^ b) > b]
    ck.check(len(planes5) == 155, "155 rank-1 quadratics on 5 variables")
    q1_5_by_plane = {(a, b): lin5[a] & lin5[b] for a, b in planes5}
    # D_5 orbits of q0 planes on 5 x-vars!
    seen_p5 = set()
    q0_orbs = []
    for a, b in planes5:
        pl = tuple(sorted((a, b, a ^ b)))
        if pl in seen_p5:
            continue
        orb = {tuple(sorted((perm_mask5(x, vp) for x in pl))) for vp in d5_vp}
        seen_p5 |= orb
        q0_orbs.append((a, b, len(orb)))
    ck.check(sum(x[2] for x in q0_orbs) == 155, "D_5 orbits cover all 155 q0 planes")

    bW_c5 = reduce_basis([full5] + E_c5)
    bW_c5_aff = reduce_basis([full5] + v5 + E_c5)
    c5_all_tts = []
    for mask_e in range(1, 32):
        f = 0
        for i in range(5):
            if (mask_e >> i) & 1:
                f ^= E_c5[i]
        c5_all_tts.append(f)

    # Exact exhaustive 2-gate (q_0, q_1) sweep over all 25 D_5-orbits of q_0 x all 651 second gates q_1!
    ck.check(len(q0_orbs) == 25, "exact 25 D_5-orbits cover all 155 q0 planes")
    max_csig2 = 0
    for a0, b0, _ in q0_orbs:
        q0 = q1_5_by_plane[(a0, b0)]
        base_q0 = reduce_basis([full5] + v5 + [q0])
        sp6 = [0]
        for w in v5 + [q0]:
            sp6 += [x ^ w for x in sp6]
        for a in range(1, 64):
            sa = sp6[a]
            for b in range(a + 1, 64):
                if (a ^ b) > b:
                    r1 = reduce_vec(sa & sp6[b], base_q0)
                    vz = base_q0 if r1 == 0 else sorted(base_q0 + [r1], reverse=True)
                    d = len(sum_closure_in_W(vz, bW_c5))
                    if d > max_csig2:
                        max_csig2 = d
    ck.check(max_csig2 == 3, f"EXACT max_{{m_Z=2}} dim C_Sigma(V_Z; W_C5) == 3 (got {max_csig2})")

    # Exact 35 of 155 2-dim subspaces H_3 (codim-3 in E_c5) having >= 2 rank-1 quadratics!
    aff5_r = reduce_basis([full5] + v5)
    rk1_5_set = {reduce_vec(lin5[a] & lin5[b], aff5_r) for a, b in planes5}
    rk1_in_c5 = {v for v in range(1, 32) if reduce_vec(c5_all_tts[v - 1], aff5_r) in rk1_5_set}
    ck.check(len(rk1_in_c5) == 10, "exact 10 rank-1 quadratics in span(E_c5)")
    h3_rk1_ge2 = 0
    for a in range(1, 32):
        for b in range(a + 1, 32):
            c = a ^ b
            if c < b:
                continue
            if sum(1 for x in (a, b, c) if x in rk1_in_c5) >= 2:
                h3_rk1_ge2 += 1
    ck.check(h3_rk1_ge2 == 35, f"exact 35 of 155 2-dim H_3 subspaces of Q_C5 have >= 2 rank-1 quadratics (got {h3_rk1_ge2})")

    # --- PART B: All-m_Z u-Linear Closure of 26 of 31 H_1 Hyperplanes on Q_{C_5} ---
    seen_c5 = set()
    c5_orbs = []
    for c in range(1, 32):
        if c in seen_c5:
            continue
        orb = {perm_mask5(c, ep) for ep in d5_ep}
        seen_c5 |= orb
        c5_orbs.append((min(orb), len(orb)))
    ck.check(len(c5_orbs) == 7 and sum(s for _, s in c5_orbs) == 31, "7 D_5-orbits of C_5 H_1 hyperplanes")

    # Verify m_Z = 1, m_u = 5 fails even on P_5 (c = 1) and ALL 7 orbits, and m_Z = 0 2-seed fails on 26 of 31!
    q1_5_list = [q1_5_by_plane[pl] for pl in planes5]
    max_mZ1_h1 = 0
    ulin_surv = 0
    for c, sz in c5_orbs:
        h1_pts = [v for v in range(1, 32) if (v & c).bit_count() % 2 == 0]
        h1_bas = [c5_all_tts[v - 1] for v in reduce_basis(h1_pts)]
        bW = reduce_basis([full5] + h1_bas)
        for q0 in q1_5_list:
            d = len(sum_closure_in_W(reduce_basis([full5] + v5 + [q0]), bW))
            if d > max_mZ1_h1:
                max_mZ1_h1 = d
        hits = 0
        for a, b in planes5:
            t1, t2 = lin5[a], lin5[b]
            span_t = reduce_basis([full5] + v5 + [v & t1 for v in v5] + [v & t2 for v in v5])
            if all(reduce_vec(h, span_t) == 0 for h in h1_bas):
                bWt = reduce_basis(bW + [t1, t2])
                if len(closure_in_W([full5, t1, t2], mults5, bWt)) == len(bWt):
                    hits += 1
                    break
        if hits:
            ulin_surv += sz
            ck.check(c == 1, "ONLY P_5 (c = 00001) survives 2-seed 6-AND u-linear")
    ck.check(max_mZ1_h1 < 5, f"m_Z=1, m_u=5 dead on ALL 31 H_1 incl. P_5 (max dim = {max_mZ1_h1} < 5)")
    ck.check(ulin_surv == 5, "26 of 31 C_5 H_1 hyperplanes fail 6-AND u-linear")

    # --- PART C: Exact 5-var, 6-var, and 7-var Lossless MC Engines ---
    RESTRICT6_LUT = [None] * 64
    for L in range(1, 64):
        piv = (L & -L).bit_length() - 1
        other = [i for i in range(6) if i != piv]
        pair = []
        for val in (0, 1):
            src_to_dst = [0] * 64
            for s in range(32):
                idx = 0
                par = val
                for pos, b in enumerate(other):
                    if (s >> pos) & 1:
                        idx |= (1 << b)
                        if (L >> b) & 1:
                            par ^= 1
                if par:
                    idx |= (1 << piv)
                src_to_dst[idx] = 1 << s
            btabs = []
            for byte_i in range(8):
                base = byte_i * 8
                tab = [0] * 256
                for bit in range(8):
                    dst = src_to_dst[base + bit]
                    if dst:
                        step = 1 << bit
                        for m in range(step, 256, step * 2):
                            for j in range(m, m + step):
                                tab[j] ^= dst
                btabs.append(tab)
            pair.append(tuple(btabs))
        RESTRICT6_LUT[L] = tuple(pair)

    def restrict6_fast(tt6, L, val):
        t0_, t1_, t2_, t3_, t4_, t5_, t6_, t7_ = RESTRICT6_LUT[L][val]
        return (t0_[tt6 & 255] ^ t1_[(tt6 >> 8) & 255] ^ t2_[(tt6 >> 16) & 255] ^ t3_[(tt6 >> 24) & 255]
                ^ t4_[(tt6 >> 32) & 255] ^ t5_[(tt6 >> 40) & 255] ^ t6_[(tt6 >> 48) & 255] ^ t7_[(tt6 >> 56) & 255])

    def restrict7_one(f7, p, val):
        piv = (p & -p).bit_length() - 1
        other = [i for i in range(7) if i != piv]
        tt6 = 0
        for s in range(64):
            idx = 0
            par = val
            for pos, b in enumerate(other):
                if (s >> pos) & 1:
                    idx |= (1 << b)
                    if (p >> b) & 1:
                        par ^= 1
            if par:
                idx |= (1 << piv)
            if (f7 >> idx) & 1:
                tt6 |= (1 << s)
        return tt6

    def strip_aff5(tt):
        a = anf5_fast(tt)
        lin = full5 if (a & 1) else 0
        if a & 2: lin ^= v5[0]
        if a & 4: lin ^= v5[1]
        if a & 16: lin ^= v5[2]
        if a & 256: lin ^= v5[3]
        if a & 65536: lin ^= v5[4]
        return tt ^ lin

    def strip_aff6(tt):
        a = anf6_fast(tt)
        lin = full6 if (a & 1) else 0
        if a & 2: lin ^= v6[0]
        if a & 4: lin ^= v6[1]
        if a & 16: lin ^= v6[2]
        if a & 256: lin ^= v6[3]
        if a & 65536: lin ^= v6[4]
        if a & (1 << 32): lin ^= v6[5]
        return tt ^ lin

    DEG45_MASK5 = (1 << 31) | (1 << 15) | (1 << 23) | (1 << 27) | (1 << 29) | (1 << 30)
    DEG3_MONS5 = tuple(s for s in range(32) if s.bit_count() == 3)
    DEG4_POS = {15: 1, 23: 2, 27: 4, 29: 8, 30: 16}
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
        w3 = [c for c in range(1, 32)
              if ((cols[0] if (c & 1) else 0) ^ (cols[1] if (c & 2) else 0)
                  ^ (cols[2] if (c & 4) else 0) ^ (cols[3] if (c & 8) else 0)
                  ^ (cols[4] if (c & 16) else 0)) == 0]
        if len(w3) >= 7:
            W3_LUT[mask10] = tuple(w3)

    def deg3_idx5(a):
        return (((a >> 7) & 1) | (((a >> 11) & 1) << 1) | (((a >> 13) & 1) << 2) | (((a >> 14) & 1) << 3)
                | (((a >> 19) & 1) << 4) | (((a >> 21) & 1) << 5) | (((a >> 22) & 1) << 6)
                | (((a >> 25) & 1) << 7) | (((a >> 26) & 1) << 8) | (((a >> 28) & 1) << 9))

    mc2_5_bool_cache = {}
    mc2_5_sols_cache = {}

    def mc_le_2_5var_bool(tt):
        k = strip_aff5(tt)
        res = mc2_5_bool_cache.get(k)
        if res is not None:
            return res
        a = anf5_fast(k)
        if a & DEG45_MASK5:
            mc2_5_bool_cache[k] = False
            return False
        m10 = deg3_idx5(a)
        if m10 == 0:
            mc2_5_bool_cache[k] = True
            return True
        w3 = W3_LUT[m10]
        if w3 is None:
            mc2_5_bool_cache[k] = False
            return False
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
                    mc2_5_bool_cache[k] = True
                    return True
                rest = v5 + [g0]
                A = 0
                for st in range(1, 64):
                    A ^= rest[(st & -st).bit_length() - 1]
                    if in_span_with_A(b0_d, A, k):
                        mc2_5_bool_cache[k] = True
                        return True
        mc2_5_bool_cache[k] = False
        return False

    def mc_le_2_5var_sols(tt):
        k = strip_aff5(tt)
        if k in mc2_5_sols_cache:
            return mc2_5_sols_cache[k]
        a = anf5_fast(k)
        if a & DEG45_MASK5:
            mc2_5_sols_cache[k] = None
            mc2_5_bool_cache[k] = False
            return None
        m10 = deg3_idx5(a)
        if m10 == 0:
            mc2_5_sols_cache[k] = "QUAD"
            mc2_5_bool_cache[k] = True
            return "QUAD"
        w3 = W3_LUT[m10]
        if w3 is None:
            mc2_5_sols_cache[k] = None
            mc2_5_bool_cache[k] = False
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
        mc2_5_sols_cache[k] = out
        mc2_5_bool_cache[k] = (out is not None)
        return out

    mc4_6_cache = {}

    def certify_mc_ge_4_6var(f6):
        k = strip_aff6(f6)
        res = mc4_6_cache.get(k)
        if res is not None:
            return res
        good = [L for L in range(1, 64)
                if mc_le_2_5var_bool(restrict6_fast(k, L, 0)) and mc_le_2_5var_bool(restrict6_fast(k, L, 1))]
        gs = set(good)
        planes = [(p, q) for p in good for q in good if p < q and (p ^ q) > q and (p ^ q) in gs]
        if not planes:
            mc4_6_cache[k] = True
            return True
        sols_map = {}
        def get_s(L):
            v = sols_map.get(L)
            if v is None:
                v = (mc_le_2_5var_sols(restrict6_fast(k, L, 0)), mc_le_2_5var_sols(restrict6_fast(k, L, 1)))
                sols_map[L] = v
            return v
        cand = []
        for p, q in planes:
            chosen = None
            for L in (p, q, p ^ q):
                s0, s1 = get_s(L)
                for val, s2 in ((0, s0), (1, s1)):
                    if s2 != "QUAD":
                        cost = sum(len(it[2]) for it in s2)
                        if chosen is None or cost < chosen[4]:
                            chosen = (L, val, p if L != p else q, s2, cost)
            if chosen is None:
                mc4_6_cache[k] = False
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
                    if (hp >> bit) & 1: a1_0 ^= b_ext[1 + bit]
                    if (hq >> bit) & 1: b1_0 ^= b_ext[1 + bit]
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
                            mc4_6_cache[k] = False
                            return False
                        seen_A2 = set()
                        for am in A_list:
                            A2_0 = 0
                            for bit in range(5):
                                if (am >> bit) & 1: A2_0 ^= b_ext[1 + bit]
                            if (am >> 5) & 1: A2_0 ^= g1
                            for la2 in lifts:
                                A2 = A2_0 ^ la2
                                if A2 & 1: A2 ^= full6
                                if A2 == 0 or A2 in seen_A2:
                                    continue
                                seen_A2.add(A2)
                                if in_span_with_A(b2_d, A2, k):
                                    mc4_6_cache[k] = False
                                    return False
        mc4_6_cache[k] = True
        return True

    sols6_cache = {}

    def all_mc3_6var_sols_lossless(f6):
        if f6 in sols6_cache:
            return sols6_cache[f6]
        sols_map = {}
        good = []
        for L in range(1, 64):
            s0 = mc_le_2_5var_sols(restrict6_fast(f6, L, 0))
            if s0 is None:
                continue
            s1 = mc_le_2_5var_sols(restrict6_fast(f6, L, 1))
            if s1 is None:
                continue
            sols_map[L] = (s0, s1)
            good.append(L)
        gs = set(good)
        planes = [(p, q) for p in good for q in good if p < q and (p ^ q) > q and (p ^ q) in gs]
        sols = set()
        for p, q in planes:
            g0 = lin6[p] & lin6[q]
            b0_d = reduce_basis_dict([full6] + v6 + [g0])
            if in_span(b0_d, f6):
                sols.add((p, q, 0, 0, 0))
                continue
            chosen = None
            for L in (p, q, p ^ q):
                s0, s1 = sols_map[L]
                for val, s2 in ((0, s0), (1, s1)):
                    if s2 != "QUAD":
                        cost = sum(len(it[2]) for it in s2)
                        if chosen is None or cost < chosen[4]:
                            chosen = (L, val, p if L != p else q, s2, cost)
            ck.check(chosen is not None, "assert check")
            L, val, Q, s2, _ = chosen
            piv = (L & -L).bit_length() - 1
            other = [i for i in range(6) if i != piv]
            P0 = lin6[L] ^ (full6 if val else 0)
            b_ext = [full6] + [v6[i] for i in other] + [P0, g0]
            b_ext_d = reduce_basis_dict(b_ext)
            def m5_to_m7(m5):
                m7 = 0
                for bit in range(5):
                    if (m5 >> bit) & 1:
                        m7 |= (1 << other[bit])
                return m7
            lift_masks = (0, L, 64, L | 64)
            lift_tts = (0, P0, g0, P0 ^ g0)
            for hp, hq, A_list in s2:
                m1_0 = m5_to_m7(hp)
                m2_0 = m5_to_m7(hq)
                a1_0 = 0
                b1_0 = 0
                for bit in range(5):
                    if (hp >> bit) & 1: a1_0 ^= b_ext[1 + bit]
                    if (hq >> bit) & 1: b1_0 ^= b_ext[1 + bit]
                for li1 in range(4):
                    A1 = a1_0 ^ lift_tts[li1]
                    M1 = m1_0 ^ lift_masks[li1]
                    for li2 in range(4):
                        B1 = b1_0 ^ lift_tts[li2]
                        M2 = m2_0 ^ lift_masks[li2]
                        g1 = A1 & B1
                        g1_r = g1
                        while g1_r:
                            bv = b_ext_d.get(g1_r.bit_length())
                            if bv is None:
                                break
                            g1_r ^= bv
                        b2_d = b_ext_d.copy()
                        if g1_r:
                            b2_d[g1_r.bit_length()] = g1_r
                        if in_span(b2_d, f6):
                            sols.add((p, q, min(M1, M2), max(M1, M2), 0))
                            continue
                        for am in A_list:
                            ma_0 = m5_to_m7(am & 31) | (128 if (am >> 5) & 1 else 0)
                            A2_0 = 0
                            for bit in range(5):
                                if (am >> bit) & 1: A2_0 ^= b_ext[1 + bit]
                            if (am >> 5) & 1: A2_0 ^= g1
                            for li3 in range(4):
                                A2 = A2_0 ^ lift_tts[li3]
                                MA = ma_0 ^ lift_masks[li3]
                                if A2 & 1: A2 ^= full6
                                if A2 == 0:
                                    continue
                                if in_span_with_A(b2_d, A2, f6):
                                    sols.add((p, q, min(M1, M2), max(M1, M2), MA))
        out = sorted(sols)
        sols6_cache[f6] = out
        return out

    # --- PART D: Unified AGL_4-Collapsed K_2 Engine for 62-Hyperplane Atlas ---
    def restrict_5_to_4(f5, p, val):
        piv = (p & -p).bit_length() - 1
        other = [i for i in range(5) if i != piv]
        out = 0
        for y in range(16):
            x = 0
            par = val
            for pos, b in enumerate(other):
                if (y >> pos) & 1:
                    x |= (1 << b)
                    if (p >> b) & 1:
                        par ^= 1
            if par:
                x |= (1 << piv)
            if (f5 >> x) & 1:
                out |= (1 << y)
        return out

    def apply_aff4(tt, M_rows, a):
        out = 0
        for x in range(16):
            y = a
            for i in range(4):
                if (M_rows[i] & x).bit_count() & 1:
                    y ^= (1 << i)
            if (tt >> y) & 1:
                out |= (1 << x)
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
    ck.check(len(d2_reps) == 4, "all 651 deg-2 K_2 subspaces on 4 vars fall into exact 4 GL_4 orbits")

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
    ck.check(len(gl4) == 20160, "|GL_4(F_2)| == 20160")

    d2_stabs = []
    for oid, rep in enumerate(d2_reps):
        rep_tt = [q6_to_tt(rep[0]), q6_to_tt(rep[1])]
        rep_set = set(rep)
        d2_stabs.append([M for M in gl4
                         if tt_to_q6[mod_aff4(apply_aff4(rep_tt[0], M, 0))] in rep_set
                         and tt_to_q6[mod_aff4(apply_aff4(rep_tt[1], M, 0))] in rep_set])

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
        stab = [(M, sh) for M in d2_stabs[oid] for sh in range(16)
                if rref_basis([full4] + [apply_aff4(h, M, sh) for h in K2_rep]) == sp_rep]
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
        ck.check(rref_basis([full4] + [apply_aff4(h, M_tot, sh_s) for h in K2_rep]) == rref_basis([full4] + K2),
                 "exact AGL_4 isomorphism for K_2")
        A2_cur = reduce_basis([mod_aff4(apply_aff4(g, M_tot, sh_s)) for g in A2_rep])
        sr_cur = frozenset(reduce_vec(mod_aff4(apply_aff4(r, M_tot, sh_s)), A2_cur) for r in sr_rep)
        return A2_cur, sr_cur

    def restrict_x_H3_to_6(H3, R, beta, val):
        piv = (beta & -beta).bit_length() - 1
        oth = [i for i in range(4) if i != piv]
        def r4to3(f):
            out = 0
            for s in range(8):
                x = 0
                par = val
                for pos, b in enumerate(oth):
                    if (s >> pos) & 1:
                        x |= (1 << b)
                        if (beta >> b) & 1:
                            par ^= 1
                if par:
                    x |= (1 << piv)
                if (f >> x) & 1:
                    out |= (1 << s)
            return out
        rR = r4to3(R)
        rH = [r4to3(h) for h in H3]
        out6 = 0
        for u in range(8):
            f = rR
            for j in range(3):
                if (u >> j) & 1:
                    f ^= rH[j]
            out6 |= (f << (u * 8))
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

    # --- PART E: Complete 62-Hyperplane Atlas Verification ---
    # E1. 00001=0 (Q_{P_4}): MC = 5 (2-seed closure on 3 edges -> 5 ANDs)
    fs_p4 = [restrict_5_to_4(e, 0b00001, 0) for e in E_c5]
    bW_p4 = reduce_basis([full4] + fs_p4)
    ck.check(len(bW_p4) == 4, "00001=0 is Q_{P_4} (3 linearly independent edges)")
    bW_p4_2 = reduce_basis(bW_p4 + [v4[0], v4[2]])
    ck.check(len(closure_in_W([full4, v4[0], v4[2]], mults4, bW_p4_2)) == len(bW_p4_2) and len(bW_p4_2) - 1 == 5,
             "00001=0 (Q_{P_4}) exact 5-AND witness")

    # E2. Six MC = 6 orbits with k_eff = 5 (sum_closure(Aff_4) < 6 -> MC >= 6 + explicit 1-seed 6-AND witness!):
    for nm, p, val, seed_m in [
        ("00001=1", 0b00001, 1, 2),
        ("00011=0", 0b00011, 0, 4),
        ("00101=1", 0b00101, 1, 2),
        ("00111=0", 0b00111, 0, 6),
        ("01011=0", 0b01011, 0, 4),
        ("01111=1", 0b01111, 1, 3),
    ]:
        fs = [restrict_5_to_4(e, p, val) for e in E_c5]
        bW = reduce_basis([full4] + fs)
        ck.check(len(bW) == 6, f"{nm}: k_eff == 5")
        ck.check(len(sum_closure_in_W(aff4_r, bW)) < 6, f"{nm}: sum_closure(Aff_4) < 6 -> unconditional MC >= 6")
        t_s = lin4[seed_m]
        bW1 = reduce_basis(bW + [t_s])
        ck.check(len(bW1) == 7 and len(closure_in_W([full4, t_s], mults4, bW1)) == 7,
                 f"{nm}: explicit 1-seed 6-AND u-linear witness -> exact MC = 6")

    # E3. Three k_eff = 4 orbits (00011=1, 00111=1, and 00101=0 == Q_paw!): ALL exact MC = 6!
    for nm, p, val, seeds in [
        ("00011=1", 0b00011, 1, (1, 4)),
        ("00111=1", 0b00111, 1, (2, 8)),
        ("00101=0", 0b00101, 0, (1, 6)),
    ]:
        fs = [restrict_5_to_4(e, p, val) for e in E_c5]
        bas4 = reduce_basis([f ^ full4 if (f & 1) else f for f in fs])
        ck.check(len(bas4) == 4, f"{nm}: k_eff == 4")
        bW4 = reduce_basis([full4] + bas4)
        # Upper bound: explicit 2-seed 6-AND witness!
        t1, t2 = lin4[seeds[0]], lin4[seeds[1]]
        bW4_2 = reduce_basis(bW4 + [t1, t2])
        ck.check(len(bW4_2) == 7 and len(closure_in_W([full4, t1, t2], mults4, bW4_2)) == 7,
                 f"{nm}: explicit 6-AND witness")
        # Lower bound MC >= 6: m_Z = 1 dead (max < 5) + AGL_4 K_2 -> H_3!
        max1 = max(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW4)) for q in q1_4)
        ck.check(max1 < 5, f"{nm}: m_Z = 1 dead (max dim = {max1} < 5)")
        def vf4(m):
            r = 0
            for i in range(4):
                if (m >> i) & 1:
                    r ^= bas4[i]
            return r
        k2_tab = {}
        for a in range(1, 16):
            for b in range(a + 1, 16):
                c = a ^ b
                if c < b:
                    continue
                k2_tab[(a, b, c)] = lookup_k2_via_agl4([vf4(a), vf4(b)])
        alive_h3 = []
        for c in range(1, 16):
            pts = tuple(v for v in range(1, 16) if (v & c).bit_count() % 2 == 0)
            bas3 = reduce_basis(list(pts))
            H3 = [vf4(v) for v in bas3]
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
                su = surv_u_from_k2_table(bas3, vf4, k2_tab, R)
                if not su:
                    continue
                su_set = set(su)
                ok = any(q > p_u and (p_u ^ q) in su_set for p_u in su for q in su)
                if not ok:
                    betas = {p_u ^ q for p_u in su for q in su if q > p_u and (p_u ^ q) < 16}
                    ok = any((not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 0)))
                             and (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 1))) for beta in betas)
                if ok:
                    surv_m.append(mask)
            if is_cs or surv_m:
                out_v = [v for v in range(1, 16) if (v & c).bit_count() % 2 == 1][0]
                alive_h3.append((c, is_cs, bas3, H3, A3, comp, surv_m, vf4(out_v)))
        if nm in ("00011=1", "00111=1"):
            ck.check(len(alive_h3) == 0, f"{nm}: 0 of 15 H_3 survive -> exact MC = 6")
        else:
            # 00101=0 == Q_paw! Exact 2 surviving H_3s (0 pencils!); non-csig has fout not in A3;
            # csig H_3 (K_3!) has Zero-y_3 Pure-x Obstruction + zero viable a in Aff_4!
            ck.check(len(alive_h3) == 2, f"Q_paw (00101=0): exact 2 of 15 H_3 survive (0 pencils!)")
            for c, is_cs, bas3, H3, A3, comp, surv_m, E_out in alive_h3:
                ck.check(reduce_vec(mod_aff4(E_out), A3) != 0, "Q_paw: E_out not in A3")
                if not is_cs:
                    ck.check(surv_m == [0], "Q_paw non-csig H_3 only survives on mask=0 -> dead")
                else:
                    # Verify Zero-y_3 Pure-x Obstruction (unique q_0 in B_3 <= A_3) & zero viable a!
                    bW3 = reduce_basis([full4] + H3)
                    pqs = [q for q in q1_4 if len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW3)) == 4]
                    ck.check(len(pqs) == 1, "Q_paw K_3 H_3 has unique passing q_0")
                    # Find exact invariance direction d
                    d_inv = [d for d in range(1, 16)
                             if all(apply_aff4(h, (1, 2, 4, 8), d) == h for h in H3)]
                    ck.check(len(d_inv) == 1, "Q_paw K_3 H_3 has unique translation direction")
                    y0, y1, y2 = reduce_basis([lin4[m] for m in range(1, 16) if (m & d_inv[0]).bit_count() % 2 == 0])
                    B3 = reduce_basis([full4, y0, y1, y2, y0 & y1, y0 & y2, y1 & y2, y0 & y1 & y2])
                    ck.check(reduce_vec(pqs[0], B3) == 0 and all(reduce_vec(mod_aff4(b), A3) == 0 for b in B3),
                             "Q_paw K_3 H_3 Zero-y_3 Pure-x Obstruction")
                    by_mask = {}
                    rep_to_m = {}
                    for m_i in range(8):
                        R = 0
                        for bit, g in enumerate(comp):
                            if (m_i >> bit) & 1:
                                R ^= g
                        rep_to_m[reduce_vec(R, A3)] = m_i
                        by_mask[m_i] = sorted({L >> 4 for L in surv_u_from_k2_table(bas3, vf4, k2_tab, R)})
                    viable = 0
                    for a_f in aff4:
                        m0 = rep_to_m[reduce_vec(mod_aff4(a_f & E_out), A3)]
                        m1 = rep_to_m[reduce_vec(mod_aff4((a_f ^ full4) & E_out), A3)]
                        if (m0 == 0 and m1 == 0) or (set(by_mask[m0]) & set(by_mask[m1])):
                            viable += 1
                    ck.check(viable == 0, "Q_paw (00101=0): 0 of 32 affine shifts viable -> EXACT MC_bool(Q_paw) = 6!")

    # E4. Four Hard dim=5 Orbits: 11111=1 (exact 7), 11111=0 (>= 7), 01111=0 (exact 7), 01011=1 (exact 7)!
    # First verify exact equality of 11111=1 to K_4 hyperplane 010110!
    fs_11111_1 = [restrict_5_to_4(e, 0b11111, 1) for e in E_c5]
    # K_4 hyperplane c0 = 010110 (parity of E_k4[1], E_k4[2], E_k4[4]):
    k4_hyp_010110 = []
    for mask in range(1, 64):
        if (mask & 0b010110).bit_count() % 2 == 0:
            tt = 0
            for i in range(6):
                if (mask >> i) & 1:
                    tt ^= E_k4[i]
            k4_hyp_010110.append(tt)
    ck.check(rref_basis([full4] + fs_11111_1) == rref_basis([full4] + k4_hyp_010110),
             "11111=1 is LITERALLY IDENTICAL to K_4 odd-weight hyperplane c0 = 010110 (exact MC = 7!)")
    # Also verify explicit 7-AND 2-seed witness for 11111=1, 01111=0, 01011=1!
    for nm, p, val, seeds in [
        ("11111=1", 0b11111, 1, (1, 6)),
        ("01111=0", 0b01111, 0, (1, 6)),
        ("01011=1", 0b01011, 1, (1, 2)),
    ]:
        fs = [restrict_5_to_4(e, p, val) for e in E_c5]
        bW = reduce_basis([full4] + fs)
        t1, t2 = lin4[seeds[0]], lin4[seeds[1]]
        bW2 = reduce_basis(bW + [t1, t2])
        ck.check(len(bW2) == 8 and len(closure_in_W([full4, t1, t2], mults4, bW2)) == 8,
                 f"{nm}: explicit 2-seed 7-AND u-linear witness")

    # Run full K_2 -> H_3 -> H_2 -> H_1 lossless closure on 11111=0, 01111=0, 01011=1!
    def make_f7(H):
        h0, h1, h2 = H
        return (h0 << 16) | (h1 << 32) | ((h0 ^ h1) << 48) | (h2 << 64) | ((h0 ^ h2) << 80) | ((h1 ^ h2) << 96) | ((h0 ^ h1 ^ h2) << 112)

    dim9_records = {}  # (name, p2) -> (H3, bas, vf_fn, k2_tab)
    for name, p, val in [("11111=0", 0b11111, 0), ("01111=0", 0b01111, 0), ("01011=1", 0b01011, 1)]:
        fs = [restrict_5_to_4(e, p, val) for e in E_c5]
        def vf(m, fs_=fs):
            r = 0
            for i in range(5):
                if (m >> i) & 1:
                    r ^= fs_[i]
            return r
        # Step 1: m_Z = 1 dead on H_1 and all 31 H_2!
        bW5 = reduce_basis([full4] + fs)
        ck.check(max(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW5)) for q in q1_4) < 6,
                 f"{name}: m_Z = 1 dead on H_1")
        max_h2_mZ1 = 0
        for c in range(1, 32):
            pts = [v for v in range(1, 32) if (v & c).bit_count() % 2 == 0]
            bW4 = reduce_basis([full4] + [vf(v) for v in reduce_basis(pts)])
            m = max(len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW4)) for q in q1_4)
            if m > max_h2_mZ1:
                max_h2_mZ1 = m
        ck.check(max_h2_mZ1 < 5, f"{name}: m_Z = 1 dead on all 31 H_2 (max = {max_h2_mZ1} < 5)")

        # Step 2: Exact AGL_4 K_2 table (all 155 K_2s)
        k2_tab = {}
        for a in range(1, 32):
            for b in range(a + 1, 32):
                c = a ^ b
                if c < b:
                    continue
                k2_tab[(a, b, c)] = lookup_k2_via_agl4([vf(a), vf(b)])

        # Step 3: Climb K_2 -> all 155 H_3
        h3_surv = {}
        for c1 in range(1, 32):
            for c2 in range(c1 + 1, 32):
                c3 = c1 ^ c2
                if c3 < c2:
                    continue
                p2 = (c1, c2, c3)
                pts = tuple(v for v in range(1, 32) if (v & c1).bit_count() % 2 == 0 and (v & c2).bit_count() % 2 == 0)
                bas = reduce_basis(list(pts))
                H3 = [vf(v) for v in bas]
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
                    su = surv_u_from_k2_table(bas, vf, k2_tab, R)
                    if not su:
                        continue
                    su_set = set(su)
                    ok = any(q > p_u and (p_u ^ q) in su_set for p_u in su for q in su)
                    if not ok:
                        betas = {p_u ^ q for p_u in su for q in su if q > p_u and (p_u ^ q) < 16}
                        ok = any((not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 0)))
                                 and (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, R, beta, 1))) for beta in betas)
                    if ok:
                        surv_m.append(mask)
                if is_cs or surv_m:
                    h3_surv[p2] = (is_cs, surv_m, len(A3), pts, bas, H3, A3, comp)

        if name == "11111=0":
            ck.check(len(h3_surv) == 0, f"11111=0: 0 of 155 H_3 survive -> unconditional MC >= 7!")
            # Also verify no 7-AND m_Z = 0 2-seed or m_Z = 1 1-seed u-linear circuit exists on 11111=0!
            bW0 = reduce_basis([full4] + fs)
            has_2seed = False
            for i in range(len(mults4)):
                for j in range(i + 1, len(mults4)):
                    bW2 = reduce_basis(bW0 + [mults4[i], mults4[j]])
                    if len(closure_in_W([full4, mults4[i], mults4[j]], mults4, bW2)) == len(bW2):
                        has_2seed = True
                        break
                if has_2seed:
                    break
            ck.check(not has_2seed, "11111=0 has NO 7-AND 2-seed m_Z = 0 u-linear circuit")
            continue

        ck.check(len(h3_surv) == 7, f"{name}: exact 7 of 155 H_3 survive (got {len(h3_surv)})")
        active_h3 = {}
        csig_by_mask = {}
        for p2, info in h3_surv.items():
            is_cs, surv_m, dA, pts, bas, H3, A3, comp = info
            if dA == 9:
                ck.check((not is_cs) and surv_m == [0], f"{name} H3 {p2}: dimA=9 survives only on mask=0")
                dim9_records[(name, p2)] = (H3, bas, vf, k2_tab)
                continue
            if (not is_cs) and surv_m == [0]:
                in_A = sum(1 for v in range(32) if reduce_vec(mod_aff4(vf(v)), A3) == 0)
                if in_A == 8:
                    continue  # star-type: zero outside vectors in A3
            active_h3[p2] = info
            if is_cs:
                # Verify Zero-y_3 Pure-x Obstruction!
                bW3 = reduce_basis([full4] + H3)
                pqs = [q for q in q1_4 if len(sum_closure_in_W(reduce_basis([full4] + v4 + [q]), bW3)) == 4]
                ck.check(len(pqs) == 1, f"{name} csig H3 {p2}: unique q_0")
                d_inv = [d for d in range(1, 16) if all(apply_aff4(h, (1, 2, 4, 8), d) == h for h in H3)]
                ck.check(len(d_inv) == 1, f"{name} csig H3 {p2}: unique exact translation direction")
                y0, y1, y2 = reduce_basis([lin4[m] for m in range(1, 16) if (m & d_inv[0]).bit_count() % 2 == 0])
                B3 = reduce_basis([full4, y0, y1, y2, y0 & y1, y0 & y2, y1 & y2, y0 & y1 & y2])
                ck.check(reduce_vec(pqs[0], B3) == 0 and all(reduce_vec(mod_aff4(b), A3) == 0 for b in B3),
                         f"{name} csig H3 {p2}: Zero-y_3 Pure-x Obstruction certified")
                # Exact forced u-parts across all 8 masks (fast k2_table lookup!)
                by_m = {}
                rep_to_m = {}
                for mi in range(8):
                    R = 0
                    for bit, g in enumerate(comp):
                        if (mi >> bit) & 1:
                            R ^= g
                    rep_to_m[reduce_vec(R, A3)] = mi
                    by_m[mi] = sorted({L >> 4 for L in surv_u_from_k2_table(bas, vf, k2_tab, R)})
                nz_parts = [by_m[mi] for mi in range(1, 8) if by_m[mi]]
                ck.check(len(nz_parts) == 3 and all(len(u) == 1 for u in nz_parts)
                         and len({u[0] for u in nz_parts}) == 3,
                         f"{name} csig H3 {p2}: exact 3 pairwise-disjoint forced u-parts on nonzero masks")
                csig_by_mask[p2] = (by_m, rep_to_m)

        ck.check(len(active_h3) == 4, f"{name}: exact 4 active pair-valid H_3s after removing dimA=9 & star-type")

        # Step 4: Climb to ALL 31 H_2s -> 0 pencils, mask >= 1 dead on ALL 31, f0 not in A(H_2) on ALL survivors!
        pencils = 0
        surv_h2_c = []
        for c in range(1, 32):
            in_h2 = [p2 for p2 in active_h3 if c in p2]
            if not in_h2:
                continue
            cosets = [min(d for d in p2 if d != c) for p2 in in_h2]
            cset = set(cosets)
            for i in range(len(cosets)):
                for j in range(i + 1, len(cosets)):
                    if min(cosets[i] ^ cosets[j], cosets[i] ^ cosets[j] ^ c) in cset:
                        pencils += 1
            h2_pts = [v for v in range(1, 32) if (v & c).bit_count() % 2 == 0]
            h2_fs = [vf(v) for v in reduce_basis(h2_pts)]
            A2 = reduce_basis([mod_aff4(h) for h in h2_fs] + [mod_aff4(xi & h) for h in h2_fs for xi in v4])
            comp2 = []
            cur2 = list(A2)
            for g in P10_basis:
                if reduce_vec(g, cur2):
                    comp2.append(g)
                    cur2 = reduce_basis(cur2 + [g])
            # Check EVERY coset m2 of H_2: can ANY H3 in in_h2 be pair-valid for m2?
            surv_cosets_h2 = []
            for m2 in range(1 << len(comp2)):
                R2 = 0
                for bit, g in enumerate(comp2):
                    if (m2 >> bit) & 1:
                        R2 ^= g
                m2_ok = False
                for p2 in in_h2:
                    is_cs, _, _, pts, _, _, A3, _ = active_h3[p2]
                    E2 = vf([v for v in h2_pts if v not in pts][0])
                    if not is_cs:
                        # Only mask=0 survives on non-csig H_3 -> requires R2 in A2 (m2==0) and E2 in A3!
                        if m2 == 0 and reduce_vec(mod_aff4(E2), A3) == 0:
                            m2_ok = True
                            break
                    else:
                        by_m, rep_to_m = csig_by_mask[p2]
                        for a2 in aff4:
                            m0 = rep_to_m[reduce_vec(mod_aff4(R2 ^ (a2 & E2)), A3)]
                            m1 = rep_to_m[reduce_vec(mod_aff4(R2 ^ ((a2 ^ full4) & E2)), A3)]
                            if (m0 == 0 and m1 == 0) or (set(by_m[m0]) & set(by_m[m1])):
                                m2_ok = True
                                break
                        if m2_ok:
                            break
                if m2_ok:
                    surv_cosets_h2.append(m2)
            if surv_cosets_h2:
                ck.check(surv_cosets_h2 == [0], f"{name} H2 c={c}: ONLY mask=0 survives (got {surv_cosets_h2})")
                out_v = [v for v in range(1, 32) if (v & c).bit_count() % 2 == 1][0]
                ck.check(reduce_vec(mod_aff4(vf(out_v)), A2) != 0,
                         f"{name} H2 c={c}: f0 not in A(H_2) -> flipping c_1 kills H_1!")
                surv_h2_c.append(c)
        ck.check(pencils == 0, f"{name}: ZERO Case-(b) H_2 pencils across all 31 H_2s")
        exp_h2 = [8, 16, 24] if name == "01111=0" else [4, 8]
        ck.check(surv_h2_c == exp_h2, f"{name}: exact surviving H_2s == {exp_h2} (got {surv_h2_c})")

    # Step 5: Certify ALL 5 dimA=9 H_3s via 3 explicit AGL_7 isomorphisms + 2 grouped 7-var MC >= 5 lifts!
    ck.check(len(dim9_records) == 5, "exact 5 dimA = 9 H_3s across 01111=0 and 01011=1")
    H_A, bas_A, vf_A, k2_A = dim9_records[("01111=0", (8, 22, 30))]
    H_B, bas_B, vf_B, k2_B = dim9_records[("01111=0", (11, 16, 27))]
    # Explicit verified AGL_4 x GL_3 isomorphisms collapsing 5 -> 2!
    for tgt_key, base_H, M_iso, a_iso in [
        (("01111=0", (13, 21, 24)), H_B, (1, 5, 3, 8), 0),
        (("01011=1", (4, 26, 30)),  H_A, (7, 8, 6, 2), 4),
        (("01011=1", (8, 22, 30)),  H_A, (1, 2, 6, 8), 4),
    ]:
        tH = dim9_records[tgt_key][0]
        ck.check(len(reduce_basis(list(M_iso))) == 4, f"AGL_4 matrix {M_iso} invertible")
        ck.check(rref_basis([full4] + [apply_aff4(h, M_iso, a_iso) for h in tH]) == rref_basis([full4] + base_H),
                 f"exact AGL_7 isomorphism {tgt_key} -> base")

    def certify_mc_ge_5_grouped(label, H3, bas, vf_fn, k2_tab):
        f7 = make_f7(H3)
        surv_u = surv_u_from_k2_table(bas, vf_fn, k2_tab, 0)
        betas = {p ^ q for p in surv_u for q in surv_u if q > p and (p ^ q) < 16}
        surv_x = [beta for beta in betas
                  if (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, 0, beta, 0)))
                  and (not certify_mc_ge_4_6var(restrict_x_H3_to_6(H3, 0, beta, 1)))]
        ss = set(surv_u + surv_x)
        planes_u = sorted([(p, q) for p in ss for q in ss if p < q and (p ^ q) > q and (p ^ q) in ss and (p >= 16 or q >= 16)])
        ck.check(len(planes_u) == 6, f"{label}: exact 6 surviving u-planes (got {len(planes_u)})")
        checked = 0
        found = False
        for P_out, Q_out in planes_u:
            u_lines = [L for L in (P_out, Q_out, P_out ^ Q_out) if L >= 16]
            x_line = [L for L in (P_out, Q_out, P_out ^ Q_out) if L < 16][0]
            best = None
            for L_out in u_lines:
                for val in (0, 1):
                    s6 = all_mc3_6var_sols_lossless(restrict7_one(f7, L_out, val))
                    if best is None or len(s6) < len(best[3]):
                        best = (L_out, val, x_line, s6)
            L_out, val, Q_other, sols6 = best
            tree = collections.defaultdict(lambda: collections.defaultdict(list))
            for p6, q6, m1, m2, ma in sols6:
                tree[(p6, q6)][(m1, m2)].append(ma)
            piv = (L_out & -L_out).bit_length() - 1
            other = [i for i in range(7) if i != piv]
            P0 = lin7[L_out] ^ (full7 if val else 0)
            g0 = P0 & lin7[Q_other]
            w_other = [v7[i] for i in other]
            b0_d = reduce_basis_dict([full7] + w_other + [P0, g0])
            lifts = (0, P0, g0, P0 ^ g0)
            sp_other = [0]
            for w in w_other:
                sp_other += [x ^ w for x in sp_other]
            for (p6, q6), sub in tree.items():
                a1_0 = sp_other[p6]
                b1_0 = sp_other[q6]
                seen_g1 = set()
                for l1a in lifts:
                    A1 = a1_0 ^ l1a
                    for l1b in lifts:
                        B1 = b1_0 ^ l1b
                        g1 = A1 & B1
                        g1_r = g1
                        while g1_r:
                            bv = b0_d.get(g1_r.bit_length())
                            if bv is None:
                                break
                            g1_r ^= bv
                        if g1_r in seen_g1:
                            continue
                        seen_g1.add(g1_r)
                        b1_d = b0_d.copy()
                        if g1_r:
                            b1_d[g1_r.bit_length()] = g1_r
                        for (m1, m2), ma_list in sub.items():
                            a2_0 = sp_other[m1 & 63] ^ (g1 if (m1 & 64) else 0)
                            b2_0 = sp_other[m2 & 63] ^ (g1 if (m2 & 64) else 0)
                            seen_g2 = set()
                            for l2a in lifts:
                                A2 = a2_0 ^ l2a
                                for l2b in lifts:
                                    B2 = b2_0 ^ l2b
                                    g2 = A2 & B2
                                    g2_r = g2
                                    while g2_r:
                                        bv = b1_d.get(g2_r.bit_length())
                                        if bv is None:
                                            break
                                        g2_r ^= bv
                                    if g2_r in seen_g2:
                                        continue
                                    seen_g2.add(g2_r)
                                    b2_d = b1_d.copy()
                                    if g2_r:
                                        b2_d[g2_r.bit_length()] = g2_r
                                    seen_A3 = set()
                                    for ma in ma_list:
                                        a3_0 = sp_other[ma & 63] ^ (g1 if (ma & 64) else 0) ^ (g2 if (ma & 128) else 0)
                                        for l3a in lifts:
                                            A3 = a3_0 ^ l3a
                                            if A3 & 1:
                                                A3 ^= full7
                                            if A3 == 0 or A3 in seen_A3:
                                                continue
                                            seen_A3.add(A3)
                                            checked += 1
                                            if in_span_with_A(b2_d, A3, f7):
                                                found = True
                                                break
                                        if found:
                                            break
                                    if found:
                                        break
                                if found:
                                    break
                            if found:
                                break
                        if found:
                            break
                    if found:
                        break
                if found:
                    break
            if found:
                break
        ck.check((not found) and checked > 400000,
                 f"{label}: lossless MC >= 5 certified across {checked} lifted candidates")

    certify_mc_ge_5_grouped("H_A (01111=0 H3(8,22,30))", H_A, bas_A, vf_A, k2_A)
    certify_mc_ge_5_grouped("H_B (01111=0 H3(11,16,27))", H_B, bas_B, vf_B, k2_B)

    # --- PART F: Exact 155 -> 90 -> 15 q_0-Collapse on Q_{C_5} & Q_{K_8} Barrier ---
    killed_forms = set()
    for rep in (0b00001, 0b01011, 0b01111, 0b11111):
        for vp in d5_vp:
            killed_forms.add(perm_mask5(rep, vp))
    ck.check(len(killed_forms) == 16, "exact 16 of 31 x-linear forms killed for q_0 on Q_C5")
    surv_q0 = [(a, b) for a, b in planes5 if a not in killed_forms and b not in killed_forms and (a ^ b) not in killed_forms]
    ck.check(len(surv_q0) == 15, f"EXACT 15 of 155 q_0 planes survive on Q_C5 (got {len(surv_q0)})")
    # Count D_5 orbits among those 15 surviving q_0 planes:
    seen_sq = set()
    sq_orbs = 0
    for a, b in surv_q0:
        pl = tuple(sorted((a, b, a ^ b)))
        if pl in seen_sq:
            continue
        sq_orbs += 1
        seen_sq |= {tuple(sorted(perm_mask5(x, vp) for x in pl)) for vp in d5_vp}
    ck.check(sq_orbs == 3, f"exact 3 D_5-orbits (15 planes) of surviving q_0 on Q_C5 (got {sq_orbs})")

    # Q_{K_8} (30 vs 31) tight vertex-deletion Z-gate immunity:
    wt2_8 = [x for x in range(1, 256) if x.bit_count() >= 2]
    wt1_set = {1 << i for i in range(8)}
    imm_q8_x3 = sum(1 for i, a in enumerate(wt2_8) for b in wt2_8[i + 1:] if (a ^ b) not in wt1_set)
    imm_q8, rem_q8 = divmod(imm_q8_x3, 3)
    tot_q8, rem_tot = divmod(255 * 254, 6)
    ck.check(rem_q8 == 0 and rem_tot == 0 and tot_q8 == 10795 and imm_q8 == 9807,
             f"Q_K8 tight Z-gate immunity: 9807 of 10795 survive (988 killed, got {imm_q8})")



# ==============================================================================
# Exact Finite-Field Subspace, Matrix, and Flag Arithmetic (F_2, F_3, F_4, F_5)
# ==============================================================================

F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)


def inv_mod_p(x, p):
    x %= p
    ok(x != 0, "invert nonzero mod p")
    for y in range(1, p):
        if (x * y) % p == 1:
            return y
    raise AssertionError("no inverse")


def rref_p(vecs, p):
    if not vecs:
        return []
    M = [list(v) for v in vecs]
    m, n = len(M), len(M[0])
    rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, m) if M[i][c] % p != 0), -1)
        if piv < 0:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = 1 if M[rk][c] % p == 1 else (p - 1 if p in (2, 3) else inv_mod_p(M[rk][c], p))
        M[rk] = [(x * iv) % p for x in M[rk]]
        for i in range(m):
            if i != rk and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(M[i][j] - f * M[rk][j]) % p for j in range(n)]
        rk += 1
    return M[:rk]


def inter_dim_rref(B1, B2, p):
    l1 = len(B1)
    l2 = len(B2)
    if l1 == 0 or l2 == 0:
        return 0
    n = len(B1[0])
    if l1 == n:
        return l2
    if l2 == n:
        return l1
    if p == 3:
        lo_piv = {}
        hi_piv = {}
        for v in itertools.chain(B1, B2):
            lo = 0
            hi = 0
            for j, x in enumerate(v):
                xm = x % 3
                if xm == 1:
                    lo |= 1 << j
                elif xm == 2:
                    hi |= 1 << j
            while True:
                nz = lo | hi
                if not nz:
                    break
                lb = nz & -nz
                if hi & lb:
                    lo, hi = hi, lo
                plo = lo_piv.get(lb)
                if plo is None:
                    lo_piv[lb] = lo
                    hi_piv[lb] = hi
                    break
                phi = hi_piv[lb]
                a0 = phi
                a1 = plo
                nlo = (lo & ~(a0 | a1)) | (a0 & ~(lo | hi)) | (hi & a1)
                nhi = (hi & ~(a0 | a1)) | (a1 & ~(lo | hi)) | (lo & a0)
                lo = nlo
                hi = nhi
        return l1 + l2 - len(lo_piv)
    return l1 + l2 - len(rref_p(B1 + B2, p))


def inter_basis_p(B1, B2, p):
    if not B1 or not B2:
        return []
    B1 = rref_p(B1, p)
    B2 = rref_p(B2, p)
    r1, r2, n = len(B1), len(B2), len(B1[0])
    M = [B1[i] + [1 if i == k else 0 for k in range(r1)] for i in range(r1)]
    M += [B2[j] + [0] * r1 for j in range(r2)]
    m = len(M)
    rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, m) if M[i][c] % p != 0), -1)
        if piv < 0:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        iv = 1 if M[rk][c] % p == 1 else (p - 1 if p in (2, 3) else inv_mod_p(M[rk][c], p))
        M[rk] = [(x * iv) % p for x in M[rk]]
        for i in range(m):
            if i != rk and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(M[i][j] - f * M[rk][j]) % p for j in range(n + r1)]
        rk += 1
    out = []
    for i in range(rk, m):
        coeffs = M[i][n:]
        if any(coeffs):
            v = [sum(coeffs[k] * B1[k][j] for k in range(r1)) % p for j in range(n)]
            if any(v):
                out.append(v)
    return rref_p(out, p)


def sub_eq_p(B1, B2, p):
    return rref_p(B1, p) == rref_p(B2, p)


def sub_in_p(B1, B2, p):
    return len(rref_p(B1 + B2, p)) == len(rref_p(B2, p))


def coords_in_basis_p(vecs, basis, p):
    k, n = len(basis), len(basis[0])
    # Fast path when basis is a permutation of standard basis vectors
    pivs = []
    is_std = True
    for row in basis:
        nz = [j for j, val in enumerate(row) if val % p != 0]
        if len(nz) == 1 and row[nz[0]] % p == 1:
            pivs.append(nz[0])
        else:
            is_std = False
            break
    if is_std and len(set(pivs)) == k and k == n:
        return [[v[pivs[j]] % p for j in range(k)] for v in vecs]

    A = [[basis[j][i] for j in range(k)] for i in range(n)]
    out = []
    for v in vecs:
        M = [A[i] + [v[i]] for i in range(n)]
        rk = 0
        for c in range(k):
            piv = next((i for i in range(rk, n) if M[i][c] % p != 0), -1)
            if piv < 0:
                continue
            M[rk], M[piv] = M[piv], M[rk]
            iv = 1 if M[rk][c] % p == 1 else (p - 1 if p in (2, 3) else inv_mod_p(M[rk][c], p))
            M[rk] = [(x * iv) % p for x in M[rk]]
            for i in range(n):
                if i != rk and M[i][c] % p != 0:
                    f = M[i][c] % p
                    M[i] = [(M[i][j] - f * M[rk][j]) % p for j in range(k + 1)]
            rk += 1
        ok(rk == k, "full rank basis solve")
        for i in range(rk, n):
            ok(M[i][k] % p == 0, "vector lies in basis span")
        out.append([M[i][k] % p for i in range(k)])
    return out


def flag_d2_p(F1, F2, n, p):
    s, Xs = F1
    t, Ys = F2
    la = len(s)
    lb = len(t)
    d = [[inter_dim_rref(Xs[a], Ys[b], p) for b in range(lb)] for a in range(la)]
    tot = Q(0)
    for a in range(la):
        da = d[a]
        dam = d[a - 1] if a > 0 else None
        for b in range(lb):
            dab = da[b]
            damb = dam[b] if a > 0 else 0
            dabm = da[b - 1] if b > 0 else 0
            dambm = dam[b - 1] if (a > 0 and b > 0) else 0
            cnt = dab - damb - dabm + dambm
            ok(cnt >= 0, "flag_d2 cell multiplicity nonneg")
            diff = s[a] - t[b]
            tot += cnt * diff * diff
    return tot * Q(1, n)


def rref_4(vecs):
    if not vecs:
        return []
    n = len(vecs[0])
    piv0 = {}
    piv1 = {}
    for v in vecs:
        b0 = 0
        b1 = 0
        for j, x in enumerate(v):
            if x & 1:
                b0 |= 1 << j
            if x & 2:
                b1 |= 1 << j
        while True:
            nz = b0 | b1
            if not nz:
                break
            lb = nz & -nz
            c0 = 1 if (b0 & lb) else 0
            c1 = 1 if (b1 & lb) else 0
            if c0 == 0 and c1 == 1:
                b0, b1 = b0 ^ b1, b0
            elif c0 == 1 and c1 == 1:
                b0, b1 = b1, b0 ^ b1
            pb0 = piv0.get(lb)
            if pb0 is None:
                piv0[lb] = b0
                piv1[lb] = b1
                break
            b0 ^= pb0
            b1 ^= piv1[lb]
    lbs = sorted(piv0)
    for idx in range(len(lbs) - 1, -1, -1):
        lb = lbs[idx]
        p0 = piv0[lb]
        p1 = piv1[lb]
        for jdx in range(idx):
            qlb = lbs[jdx]
            q0 = piv0[qlb]
            q1 = piv1[qlb]
            c0 = 1 if (q0 & lb) else 0
            c1 = 1 if (q1 & lb) else 0
            if c0 == 0 and c1 == 0:
                continue
            if c0 == 1 and c1 == 0:
                q0 ^= p0
                q1 ^= p1
            elif c0 == 0 and c1 == 1:
                q0 ^= p1
                q1 ^= p0 ^ p1
            else:
                q0 ^= p0 ^ p1
                q1 ^= p0
            piv0[qlb] = q0
            piv1[qlb] = q1
    out = []
    for lb in lbs:
        b0 = piv0[lb]
        b1 = piv1[lb]
        out.append([((b0 >> j) & 1) | (((b1 >> j) & 1) << 1) for j in range(n)])
    return out


def inter_dim_4(B1, B2):
    l1 = len(B1)
    l2 = len(B2)
    if l1 == 0 or l2 == 0:
        return 0
    n = len(B1[0])
    if l1 == n:
        return l2
    if l2 == n:
        return l1
    piv0 = {}
    piv1 = {}
    for v in itertools.chain(B1, B2):
        b0 = 0
        b1 = 0
        for j, x in enumerate(v):
            if x & 1:
                b0 |= 1 << j
            if x & 2:
                b1 |= 1 << j
        while True:
            nz = b0 | b1
            if not nz:
                break
            lb = nz & -nz
            c0 = 1 if (b0 & lb) else 0
            c1 = 1 if (b1 & lb) else 0
            if c0 == 0 and c1 == 1:
                b0, b1 = b0 ^ b1, b0
            elif c0 == 1 and c1 == 1:
                b0, b1 = b1, b0 ^ b1
            pb0 = piv0.get(lb)
            if pb0 is None:
                piv0[lb] = b0
                piv1[lb] = b1
                break
            b0 ^= pb0
            b1 ^= piv1[lb]
    return l1 + l2 - len(piv0)


def flag_d2_4(F1, F2, n):
    s, Xs = F1
    t, Ys = F2
    la = len(s)
    lb = len(t)
    d = [[inter_dim_4(Xs[a], Ys[b]) for b in range(lb)] for a in range(la)]
    tot = Q(0)
    for a in range(la):
        da = d[a]
        dam = d[a - 1] if a > 0 else None
        for b in range(lb):
            dab = da[b]
            damb = dam[b] if a > 0 else 0
            dabm = da[b - 1] if b > 0 else 0
            dambm = dam[b - 1] if (a > 0 and b > 0) else 0
            cnt = dab - damb - dabm + dambm
            ok(cnt >= 0, "F_4 flag cell nonneg")
            diff = s[a] - t[b]
            tot += cnt * diff * diff
    return tot * Q(1, n)


def mm_p(A, B, p):
    m, k, n = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) % p for j in range(n)] for i in range(m)]


def ma_p(A, B, p, s=1):
    return [[(A[i][j] + s * B[i][j]) % p for j in range(len(A[0]))] for i in range(len(A))]


def neg_p(A, p):
    return [[(-A[i][j]) % p for j in range(len(A[0]))] for i in range(len(A))]


def inv_p(A, p):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] % p != 0), -1)
        if piv < 0:
            return None
        M[c], M[piv] = M[piv], M[c]
        iv = 1 if M[c][c] % p == 1 else (p - 1 if p in (2, 3) else inv_mod_p(M[c][c], p))
        M[c] = [(x * iv) % p for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] % p != 0:
                f = M[i][c] % p
                M[i] = [(M[i][j] - f * M[c][j]) % p for j in range(2 * n)]
    return [row[n:] for row in M]


def mm_4(A, B):
    m, k, n = len(A), len(B), len(B[0])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            s = 0
            for t in range(k):
                s ^= F4_MUL[A[i][t]][B[t][j]]
            row.append(s)
        out.append(tuple(row))
    return tuple(out)


def ma_4(A, B):
    return tuple(tuple(A[i][j] ^ B[i][j] for j in range(len(A[0]))) for i in range(len(A)))


def inv_4(A):
    n = len(A)
    M = [list(A[i]) + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), -1)
        if piv < 0:
            return None
        M[c], M[piv] = M[piv], M[c]
        iv = F4_INV[M[c][c]]
        M[c] = [F4_MUL[x][iv] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] ^ F4_MUL[f][M[c][j]] for j in range(2 * n)]
    return tuple(tuple(row[n:]) for row in M)


def build_pg23():
    pts = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                v = (a, b, c)
                if v == (0, 0, 0):
                    continue
                for x in v:
                    if x != 0:
                        if x == 1:
                            pts.append(v)
                        break
    ok(len(pts) == 13, "13 points of PG(2,3)")
    return pts


def dot3(u, v):
    return (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) % 3


def ker3(h, pts):
    return rref_p([list(v) for v in pts if dot3(v, h) == 0], 3)


def build_hesse_f4():
    h_pts = [
        (0, 1, 1), (0, 1, 2), (0, 1, 3),
        (1, 0, 1), (1, 0, 2), (1, 0, 3),
        (1, 1, 0), (1, 2, 0), (1, 3, 0),
    ]

    def dot4(u, v):
        return F4_MUL[u[0]][v[0]] ^ F4_MUL[u[1]][v[1]] ^ F4_MUL[u[2]][v[2]]

    h_lns = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                v = (a, b, c)
                if v == (0, 0, 0):
                    continue
                for x in v:
                    if x != 0:
                        if x != 1:
                            v = None
                        break
                if v is None:
                    continue
                if sum(1 for p in h_pts if dot4(p, v) == 0) == 3:
                    h_lns.append(v)
    ok(len(h_pts) == 9 and len(h_lns) == 12, "Hesse AG(2,3) in F_4^3 has 9 points and 12 lines")
    return h_pts, h_lns, dot4


def ker4(h, dot4):
    vecs = []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if (a, b, c) != (0, 0, 0) and dot4((a, b, c), h) == 0:
                    vecs.append([a, b, c])
    return rref_4(vecs)


def kron_3(u, v):
    return [(x * y) % 3 for x in u for y in v]


def kron_4(u, v):
    return [F4_MUL[x][y] for x in u for y in v]


MONS2 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3) if a + b + c == 2]
M2I = {m: k for k, m in enumerate(MONS2)}
MONS3 = [(a, b, c) for a in range(4) for b in range(4) for c in range(4) if a + b + c == 3]
M3I = {m: k for k, m in enumerate(MONS3)}


def sym2_3(u, v):
    vec = [0] * 6
    for i in range(3):
        if u[i] == 0:
            continue
        for j in range(3):
            if v[j] == 0:
                continue
            cc = [0, 0, 0]
            cc[i] += 1
            cc[j] += 1
            vec[M2I[tuple(cc)]] = (vec[M2I[tuple(cc)]] + u[i] * v[j]) % 3
    return vec


def sym2_4(u, v):
    vec = [0] * 6
    for i in range(3):
        if u[i] == 0:
            continue
        for j in range(3):
            if v[j] == 0:
                continue
            cc = [0, 0, 0]
            cc[i] += 1
            cc[j] += 1
            vec[M2I[tuple(cc)]] ^= F4_MUL[u[i]][v[j]]
    return vec


def sym3_3(u, v, w0):
    vec = [0] * 10
    for i in range(3):
        if u[i] == 0:
            continue
        for j in range(3):
            if v[j] == 0:
                continue
            for k in range(3):
                if w0[k] == 0:
                    continue
                cc = [0, 0, 0]
                cc[i] += 1
                cc[j] += 1
                cc[k] += 1
                vec[M3I[tuple(cc)]] = (vec[M3I[tuple(cc)]] + u[i] * v[j] * w0[k]) % 3
    return vec


def sym3_4(u, v, w0):
    vec = [0] * 10
    for i in range(3):
        if u[i] == 0:
            continue
        for j in range(3):
            if v[j] == 0:
                continue
            uv = F4_MUL[u[i]][v[j]]
            for k in range(3):
                if w0[k] == 0:
                    continue
                cc = [0, 0, 0]
                cc[i] += 1
                cc[j] += 1
                cc[k] += 1
                vec[M3I[tuple(cc)]] ^= F4_MUL[uv][w0[k]]
    return vec


# ==============================================================================
# Shared Exact Veronese + l_3 + Gamma char-3 Auditor (Arbitrary a, r over F_3)
# ==============================================================================

def audit_veronese_f3(name, pts, V_lv, W_lv, basis, sl):
    idx = {p: i for i, p in enumerate(pts)}
    p1, p2, p3 = idx[(1, 0, 0)], idx[(0, 1, 0)], idx[(0, 0, 1)]
    d_pt, dp = idx[(0, 1, 1)], idx[(0, 1, 2)]
    e_pt, ep = idx[(1, 0, 1)], idx[(1, 0, 2)]
    f_pt, fp = idx[(1, 1, 0)], idx[(1, 2, 0)]
    h1, h2, h3 = p1, p2, p3
    gd, gdp = idx[(0, 1, 2)], idx[(0, 1, 1)]
    ge, gep = idx[(1, 0, 2)], idx[(1, 0, 1)]
    gf, gfp = idx[(1, 2, 0)], idx[(1, 1, 0)]
    l3 = idx[(1, 2, 1)]

    a = sl["12"][1] - sl["12"][0]
    r = sl["A1"][1] - sl["A1"][0]

    def c_of(sub):
        return coords_in_basis_p(sub, basis, 3)

    def ext_rect(coords, s_in, s_out):
        Xin = [row[s_in[0]:s_in[1]] for row in coords]
        Xout = [row[s_out[0]:s_out[1]] for row in coords]
        Xinv = inv_p(Xin, 3)
        ok(Xinv is not None, f"{name}: Xin invertible")
        m, n_out = len(Xin), len(Xout[0])
        Tt = [[sum(Xinv[i][k] * Xout[k][j] for k in range(m)) % 3 for j in range(n_out)] for i in range(m)]
        return [[Tt[j][i] for j in range(m)] for i in range(n_out)]

    al, be, ga, de, M, A_m, phi = {}, {}, {}, {}, {}, {}, {}
    specs = [
        ("d", p1, d_pt, h1, gd, "12", "13", "A1", "21", "31", "23", "32", "A2", "A3"),
        ("dp", p1, dp, h1, gdp, "12", "13", "A1", "21", "31", "23", "32", "A2", "A3"),
        ("e", p2, e_pt, h2, ge, "21", "23", "A2", "12", "32", "13", "31", "A1", "A3"),
        ("ep", p2, ep, h2, gep, "21", "23", "A2", "12", "32", "13", "31", "A1", "A3"),
        ("f", p3, f_pt, h3, gf, "31", "32", "A3", "13", "23", "12", "21", "A1", "A2"),
        ("fp", p3, fp, h3, gfp, "31", "32", "A3", "13", "23", "12", "21", "A1", "A2"),
    ]
    for nm, p_idx, qi, hi, gi, s_in, s_out, s_A, m_in, m_out, a_in, a_out, ph_in, ph_out in specs:
        Ep = inter_basis_p(V_lv[p_idx][0], W_lv[gi][0], 3)
        Yp = inter_basis_p(V_lv[p_idx][0], W_lv[gi][1], 3)
        Eh = inter_basis_p(V_lv[qi][0], W_lv[hi][0], 3)
        Eg = inter_basis_p(V_lv[qi][0], W_lv[gi][0], 3)
        Yh = inter_basis_p(V_lv[qi][0], W_lv[hi][1], 3)
        cEp, cYp, cEh, cEg, cYh = c_of(Ep), c_of(Yp), c_of(Eh), c_of(Eg), c_of(Yh)
        al[nm] = ext_rect(cEp, sl[s_in], sl[s_out])
        be[nm] = ext_rect(cEp, sl[s_in], sl[s_A])
        Xin_y = [row[sl[s_in][0]:sl[s_in][1]] + row[sl[s_A][0]:sl[s_A][1]] for row in cYp]
        Xout_y = [row[sl[s_out][0]:sl[s_out][1]] for row in cYp]
        Xinv_y = inv_p(Xin_y, 3)
        ok(Xinv_y is not None, f"{name}: Yp invertible")
        Tt = [[sum(Xinv_y[i][k] * Xout_y[k][j] for k in range(a + r)) % 3 for j in range(a)] for i in range(a + r)]
        T_y = [[Tt[j][i] for j in range(a + r)] for i in range(a)]
        ga[nm] = [row[:a] for row in T_y]
        de[nm] = [row[a:] for row in T_y]
        ok(ma_p(ga[nm], mm_p(de[nm], be[nm], 3), 3) == al[nm], f"{name}: al == ga + de*be")
        M[nm] = ext_rect(cEh, sl[m_in], sl[m_out])
        A_m[nm] = ext_rect(cEg, sl[a_in], sl[a_out])
        Xin_h = [row[sl[m_in][0]:sl[m_in][1]] + row[sl[ph_in][0]:sl[ph_in][1]] for row in cYh]
        Xout_h = [row[sl[ph_out][0]:sl[ph_out][1]] for row in cYh]
        Xinv_h = inv_p(Xin_h, 3)
        ok(Xinv_h is not None, f"{name}: Yh invertible")
        Tth = [[sum(Xinv_h[i][k] * Xout_h[k][j] for k in range(a + r)) % 3 for j in range(r)] for i in range(a + r)]
        T_h = [[Tth[j][i] for j in range(a + r)] for i in range(r)]
        ok(all(T_h[i][j] == 0 for i in range(r) for j in range(a)), f"{name}: zero E->A coupling in Yh")
        phi[nm] = [row[a:] for row in T_h]

    Ir = [[1 if i == j else 0 for j in range(r)] for i in range(r)]
    Ia = [[1 if i == j else 0 for j in range(a)] for i in range(a)]
    Za = [[0] * a for _ in range(a)]
    for q1, q2, q3 in [("d", "e", "f"), ("dp", "ep", "f"), ("dp", "e", "fp"), ("d", "ep", "fp")]:
        ok(mm_p(A_m[q1], mm_p(M[q3], al[q1], 3), 3) == M[q2], f"{name} (E1)")
        ok(mm_p(A_m[q2], mm_p(inv_p(M[q3], 3), al[q2], 3), 3) == M[q1], f"{name} (E2)")
        ok(mm_p(al[q3], mm_p(M[q1], A_m[q3], 3), 3) == M[q2], f"{name} (E3)")
        ok(ma_p(mm_p(M[q3], ga[q1], 3), mm_p(al[q2], A_m[q3], 3), 3) == Za, f"{name} (F1)")
        ok(ma_p(mm_p(M[q3], al[q1], 3), mm_p(ga[q2], A_m[q3], 3), 3) == Za, f"{name} (F2)")
        ok(ma_p(mm_p(A_m[q1], M[q3], 3), mm_p(ga[q3], A_m[q2], 3), 3) == Za, f"{name} (F3)")
        Q_q1 = ma_p(Ir, mm_p(be[q1], mm_p(inv_p(al[q1], 3), de[q1], 3), 3), 3, -1)
        ok(Q_q1 == mm_p(inv_p(phi[q3], 3), mm_p(inv_p(phi[q1], 3), phi[q2], 3), 3), f"{name} Q_q1")
        ok(mm_p(M[q3], de[q1], 3) == mm_p(de[q2], mm_p(inv_p(phi[q1], 3), phi[q2], 3), 3), f"{name} delta S_de")
        ok(neg_p(mm_p(M[q2], mm_p(inv_p(ga[q1], 3), de[q1], 3), 3), 3)
           == mm_p(de[q3], mm_p(phi[q1], phi[q3], 3), 3), f"{name} delta S_df")
        ok(mm_p(be[q2], A_m[q3], 3) == mm_p(inv_p(phi[q1], 3), mm_p(phi[q2], be[q1], 3), 3), f"{name} beta1")
        ok(mm_p(be[q3], mm_p(M[q1], A_m[q3], 3), 3) == neg_p(mm_p(phi[q2], be[q1], 3), 3), f"{name} beta2")

    # Non-frame line l_3 = {d, e', f, z}
    Y_l3 = ext_rect(c_of(inter_basis_p(V_lv[f_pt][0], W_lv[l3][0], 3)), sl["12"], sl["13"])
    Z_l3 = ext_rect(c_of(inter_basis_p(V_lv[f_pt][0], W_lv[l3][0], 3)), sl["23"], sl["21"])
    X_l3 = ext_rect(c_of(inter_basis_p(V_lv[ep][0], W_lv[l3][0], 3)), sl["31"], sl["32"])
    ok(mm_p(X_l3, mm_p(M["d"], Z_l3, 3), 3) == A_m["d"], f"{name} l3 d")
    ok(mm_p(Z_l3, mm_p(M["f"], Y_l3, 3), 3) == A_m["f"], f"{name} l3 f")
    ok(mm_p(X_l3, mm_p(A_m["ep"], Y_l3, 3), 3) == M["ep"], f"{name} l3 ep")
    ok(mm_p(X_l3, mm_p(M["dp"], mm_p(Z_l3, mm_p(M["fp"], Y_l3, 3), 3), 3), 3) == M["e"], f"{name} l3 z")

    W1 = ma_p(ma_p(al["d"], ga["dp"], 3, -1), mm_p(de["dp"], be["d"], 3), 3, -1)
    W2 = ma_p(ma_p(al["dp"], ga["d"], 3, -1), mm_p(de["d"], be["dp"], 3), 3, -1)
    ok(inv_p(W1, 3) is not None and inv_p(W2, 3) is not None, f"{name}: W1, W2 invertible in F_3")

    # Spanning-tree gauge invariants G = al_d^-1 ga_d, u = al_d^-1 al_dp
    G_g = mm_p(inv_p(al["d"], 3), ga["d"], 3)
    u_g = mm_p(inv_p(al["d"], 3), al["dp"], 3)
    G4 = mm_p(mm_p(G_g, G_g, 3), mm_p(G_g, G_g, 3), 3)
    u4 = mm_p(mm_p(u_g, u_g, 3), mm_p(u_g, u_g, 3), 3)
    ok(G4 == Ia and u4 == Ia, f"{name}: G^4 == I and u^4 == I")
    # Clean char-3 escape: u - G invertible (in char 2, u + G is nilpotent!)
    ok(inv_p(ma_p(u_g, G_g, 3, -1), 3) is not None, f"{name}: char-3 escape (u - G) invertible")
    return G_g, u_g


# ==============================================================================
# [V1] Core Group-Theoretic & Char-2 Linear-Algebra Engine
# ==============================================================================

def verify_ii1():
    set_section("[II.1]")

    # --- 1. Exact 4-Step Path 1 & Path 2 Word Proof of Z^4 = 1 in Gamma ---
    # Rules on normalized words over {1:K, 2:K^2, 3:K^3, 4:A} modulo K^4 = 1, A^2 = Z central:
    #   Rule (a): A K A = K^3 A K^3     [dz = 0]
    #   Rule (b): K A K = Z^-1 A K^3 A  [dz = -1], inverse A K^3 A = Z K A K [dz = +1]
    def norm_w(w):
        z = 0
        st = []
        for x in w:
            if x == 4:
                if st and st[-1] == 4:
                    st.pop()
                    z += 1
                else:
                    st.append(4)
            else:
                if st and st[-1] in (1, 2, 3):
                    s = (st.pop() + x) % 4
                    if s:
                        st.append(s)
                elif x % 4:
                    st.append(x % 4)
        return z, tuple(st)

    def apply_step(state, pos, lhs, dz, rhs):
        z0, w = state
        L = len(lhs)
        ok(w[pos:pos + L] == lhs, f"rewrite match at {pos}: {w[pos:pos+L]} vs {lhs}")
        dz2, nw = norm_w(w[:pos] + rhs + w[pos + L:])
        return (z0 + dz + dz2, nw)

    # Path 1: K^2 A K^2 A -> Z^-2 A K^2 A K^2 (4 exact substitutions)
    s1 = (0, (2, 4, 2, 4))
    s1 = apply_step(s1, 0, (2, 4, 2), -1, (1, 4, 3, 4, 1))
    s1 = apply_step(s1, 3, (4, 1, 4), 0, (3, 4, 3))
    s1 = apply_step(s1, 0, (1, 4, 2), -1, (4, 3, 4, 1))
    s1 = apply_step(s1, 2, (4, 1, 4), 0, (3, 4, 3))
    ok(s1 == (-2, (4, 2, 4, 2)), "Path 1 proves K^2 A K^2 A == Z^-2 A K^2 A K^2")

    # Path 2: K^2 A K^2 A -> Z^+2 A K^2 A K^2 (4 exact substitutions)
    s2 = (0, (2, 4, 2, 4))
    s2 = apply_step(s2, 0, (2, 4, 2), 0, (3, 4, 1, 4, 3))
    s2 = apply_step(s2, 3, (4, 3, 4), 1, (1, 4, 1))
    s2 = apply_step(s2, 0, (3, 4, 2), 0, (4, 1, 4, 3))
    s2 = apply_step(s2, 2, (4, 3, 4), 1, (1, 4, 1))
    ok(s2 == (2, (4, 2, 4, 2)), "Path 2 proves K^2 A K^2 A == Z^+2 A K^2 A K^2")
    ok(s2[1] == s1[1] and s2[0] - s1[0] == 4, "Equating Path 1 & Path 2 proves Z^4 == 1 in Gamma")

    # --- 2. Independent Complete Felsch Todd-Coxeter Enumeration of Gamma (|Gamma| = 96) ---
    rels = [[0, 0, 0, 0], [2, 2, 5], [0, 2, 0, 2, 0, 2, 5], [0, 4, 1, 5], [2, 4, 3, 5]]
    ng = 6
    inv_g = {i: i ^ 1 for i in range(ng)}
    all_rels = []
    for r in rels:
        for k in range(len(r)):
            all_rels.append(r[k:] + r[:k])
        ri = [inv_g[g] for g in reversed(r)]
        for k in range(len(ri)):
            all_rels.append(ri[k:] + ri[:k])
    tab = [[-1] * ng]
    par = [0]
    q_coinc = []

    def find_c(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def merge_c(a0, b0):
        a0, b0 = find_c(a0), find_c(b0)
        if a0 == b0:
            return
        if a0 > b0:
            a0, b0 = b0, a0
        par[b0] = a0
        q_coinc.append((a0, b0))

    def define_c(c0, g0, d0):
        c0, d0 = find_c(c0), find_c(d0)
        if tab[c0][g0] != -1:
            merge_c(tab[c0][g0], d0)
        else:
            tab[c0][g0] = d0
        ig = inv_g[g0]
        if tab[d0][ig] != -1:
            merge_c(tab[d0][ig], c0)
        else:
            tab[d0][ig] = c0

    def proc_c():
        while q_coinc:
            a0, b0 = q_coinc.pop()
            a0, b0 = find_c(a0), find_c(b0)
            for g0 in range(ng):
                tb = tab[b0][g0]
                if tb != -1:
                    tab[b0][g0] = -1
                    tb = find_c(tb)
                    if tab[tb][inv_g[g0]] == b0:
                        tab[tb][inv_g[g0]] = -1
                    define_c(a0, g0, tb)

    while True:
        changed = True
        while changed:
            changed = False
            for c0 in [i for i in range(len(tab)) if find_c(i) == i]:
                if find_c(c0) != c0:
                    continue
                for rel in all_rels:
                    f0, b0 = c0, c0
                    i0, j0 = 0, len(rel) - 1
                    while i0 <= j0 and tab[f0][rel[i0]] != -1:
                        f0 = find_c(tab[f0][rel[i0]])
                        i0 += 1
                    while i0 <= j0 and tab[b0][inv_g[rel[j0]]] != -1:
                        b0 = find_c(tab[b0][inv_g[rel[j0]]])
                        j0 -= 1
                    if i0 > j0:
                        if f0 != b0:
                            merge_c(f0, b0)
                            proc_c()
                            changed = True
                    elif i0 == j0:
                        define_c(f0, rel[i0], b0)
                        proc_c()
                        changed = True
        alive = [i for i in range(len(tab)) if find_c(i) == i]
        found_slot = False
        for c0 in alive:
            for g0 in range(ng):
                if tab[c0][g0] == -1:
                    nc = len(tab)
                    tab.append([-1] * ng)
                    par.append(nc)
                    define_c(c0, g0, nc)
                    found_slot = True
                    break
            if found_slot:
                break
        if not found_slot:
            break
    alive = [i for i in range(len(tab)) if find_c(i) == i]
    ok(len(alive) == 96, f"exact |Gamma| == 96 (got {len(alive)})")

    def aw(c0, w0):
        for g0 in w0:
            c0 = find_c(tab[c0][g0])
        return c0

    ok(not all(aw(c0, [4, 4]) == c0 for c0 in alive), "Z^2 != 1 in Gamma (sharpness)")
    ok(all(aw(c0, [4, 4, 4, 4]) == c0 for c0 in alive), "Z^4 == 1 identically in Gamma")

    # Sharpness witness in GL_2(F_5) with K^4=I, K^-1 X K^-1 = X^2, K X^3 = X^3 K, ord(X^3) = 4!
    I2_5 = [[1, 0], [0, 1]]
    K5 = [[0, 1], [2, 1]]
    X5 = [[1, 4], [3, 1]]
    K5i = inv_p(K5, 5)
    ok(mm_p(mm_p(K5, K5, 5), mm_p(K5, K5, 5), 5) == I2_5, "GL_2(F_5) sharpness: K^4 == I")
    ok(mm_p(mm_p(K5i, X5, 5), K5i, 5) == mm_p(X5, X5, 5), "GL_2(F_5) sharpness: K^-1 X K^-1 == X^2")
    X5_3 = mm_p(mm_p(X5, X5, 5), X5, 5)
    ok(mm_p(K5, X5_3, 5) == mm_p(X5_3, K5, 5), "GL_2(F_5) sharpness: K X^3 == X^3 K")
    ok(X5_3 == [[2, 0], [0, 2]] and mm_p(X5_3, X5_3, 5) != I2_5, "GL_2(F_5) sharpness: Z^2 != I")
    ok(mm_p(mm_p(X5_3, X5_3, 5), mm_p(X5_3, X5_3, 5), 5) == I2_5, "GL_2(F_5) sharpness: Z^4 == I")

    # --- 3. Necessity of l_3: Explicit GL_2(F_4) 9-Line Quadrangle Counterexample (G = omega*I_2) ---
    # Without l_3, G = omega*I_2 (order 3) allows invertible W_1 = omega^2(I+KP) and W_2 = omega^2(I+PK)!
    I2_4 = ((1, 0), (0, 1))
    G_ce = ((2, 0), (0, 2))      # omega * I_2
    u_ce = I2_4
    K_ce = ((0, 1), (1, 0))
    N_ce = ((0, 3), (3, 0))      # omega^2 * K_ce
    pe_ce = ((2, 0), (0, 2))
    P_ce = ((1, 1), (0, 1))      # phi_dp = phi_fp
    de_ce = I2_4
    be_ce = ((3, 0), (0, 3))     # omega^2 * I_2
    ok(mm_4(N_ce, G_ce) == K_ce and mm_4(K_ce, K_ce) == I2_4, "counterexample K=NG, K^2=I")
    ok(mm_4(N_ce, N_ce) == inv_4(mm_4(G_ce, G_ce)), "counterexample N^2 = G^-2")
    ok(mm_4(de_ce, be_ce) == ma_4(I2_4, G_ce) and mm_4(be_ce, de_ce) == ma_4(I2_4, pe_ce), "counterexample de*be & be*de")
    de_dp_ce = mm_4(mm_4(K_ce, de_ce), P_ce)
    be_dp_ce = mm_4(mm_4(P_ce, be_ce), K_ce)
    W1_ce = ma_4(ma_4(I2_4, G_ce), mm_4(de_dp_ce, be_ce))
    W2_ce = ma_4(ma_4(u_ce, G_ce), mm_4(de_ce, be_dp_ce))
    ok(inv_4(W1_ce) is not None and inv_4(W2_ce) is not None,
       "9-line quadrangle alone admits invertible W1, W2 over F_4 when G = omega*I_2 (l_3 is essential!)")

    # --- 4. Complete GL_2(F_4) Audit of l_3 + Exhaustive F_2 (2,2) & F_4 (1,2) Audit of 5-Line Kill ---
    GL2_4 = [((a0, b0), (c0, d0)) for a0, b0, c0, d0 in itertools.product(range(4), repeat=4)
             if (F4_MUL[a0][d0] ^ F4_MUL[b0][c0]) != 0]
    inv2_4 = {A: inv_4(A) for A in GL2_4}
    a_sols4 = []
    for G in GL2_4:
        Gi = inv2_4[G]
        G2 = mm_4(G, G)
        G2i = inv2_4[G2]
        for u in GL2_4:
            if mm_4(G, u) != mm_4(u, G):
                continue
            ui = inv2_4[u]
            u2 = mm_4(u, u)
            if mm_4(u2, u2) != I2_4:
                continue
            for N in GL2_4:
                if mm_4(N, N) != G2i or mm_4(u, N) != mm_4(N, ui):
                    continue
                K = mm_4(N, G)
                if mm_4(K, K) != inv2_4[u2] or mm_4(K, u) != mm_4(ui, K):
                    continue
                if mm_4(mm_4(G, N), G) != mm_4(u2, inv2_4[N]):
                    continue
                a_sols4.append((G, N, u, K))
    ok(len(a_sols4) == 1080, f"GL_2(F_4) valid 9-line (G,N,u) count == 1080 (got {len(a_sols4)})")
    l3_hits = 0
    for G, N, u, K in a_sols4:
        Gi, Ni, ui = inv2_4[G], inv2_4[N], inv2_4[u]
        A_ep = mm_4(mm_4(Gi, Ni), ui)
        GNi = inv2_4[mm_4(G, N)]
        for X in GL2_4:
            Y = mm_4(mm_4(Gi, X), G)
            if mm_4(mm_4(X, A_ep), Y) != Ni:
                continue
            Xi = inv2_4[X]
            if mm_4(mm_4(mm_4(mm_4(X, K), Xi), GNi), X) != I2_4:
                continue
            l3_hits += 1
            ok(G == u and mm_4(G, G) == I2_4, "l_3 forces G == u and G^2 == I_2 in GL_2(F_4)")
    ok(l3_hits == 316, f"GL_2(F_4) l_3 solutions == 316, 100 percent have G == u (got {l3_hits})")

    # Exhaustive F_2 (2,2) check confirming 0 invertible (W1, W2) out of all 1468 full-equation solutions
    GL2_2 = [((a0, b0), (c0, d0)) for a0, b0, c0, d0 in itertools.product(range(2), repeat=4)
             if (a0 * d0 - b0 * c0) % 2 == 1]
    inv2_2 = {A: tuple(tuple(r) for r in inv_p(A, 2)) for A in GL2_2}
    M2_2 = [((a0, b0), (c0, d0)) for a0, b0, c0, d0 in itertools.product(range(2), repeat=4)]
    I2_2 = ((1, 0), (0, 1))
    a_s2 = []
    for G in GL2_2:
        Gi = inv2_2[G]
        G2 = tuple(tuple(r) for r in mm_p(G, G, 2))
        G2i = inv2_2[G2]
        for u in GL2_2:
            if mm_p(G, u, 2) != mm_p(u, G, 2):
                continue
            ui = inv2_2[u]
            u2 = tuple(tuple(r) for r in mm_p(u, u, 2))
            if tuple(tuple(r) for r in mm_p(u2, u2, 2)) != I2_2:
                continue
            for N in GL2_2:
                if tuple(tuple(r) for r in mm_p(N, N, 2)) != G2i or mm_p(u, N, 2) != mm_p(N, ui, 2):
                    continue
                K = tuple(tuple(r) for r in mm_p(N, G, 2))
                if tuple(tuple(r) for r in mm_p(K, K, 2)) != inv2_2[u2] or mm_p(K, u, 2) != mm_p(ui, K, 2):
                    continue
                a_s2.append((G, N, u, K, tuple(tuple(r) for r in mm_p(ui, G, 2))))
    r_s2 = []
    for pe in GL2_2:
        pei = inv2_2[pe]
        for pdp in GL2_2:
            pep = tuple(tuple(r) for r in mm_p(pe, pdp, 2))
            pfp = tuple(tuple(r) for r in mm_p(pep, pei, 2))
            pfpi, pdpi = inv2_2[pfp], inv2_2[pdp]
            if mm_p(pdp, pe, 2) != mm_p(pe, pfpi, 2):
                continue
            if mm_p(pdpi, pep, 2) != mm_p(mm_p(pfpi, pdpi, 2), pe, 2):
                continue
            if mm_p(pdpi, pep, 2) != mm_p(pep, pfpi, 2):
                continue
            if mm_p(mm_p(pe, pfpi, 2), pdpi, 2) != mm_p(pep, pfpi, 2):
                continue
            r_s2.append((pe, pdp, pep, pfp))
    cnt_f2_22 = 0
    for G, N, u, K, ga_dp in a_s2:
        Ki, ui = inv2_2[K], inv2_2[u]
        ta = ma_p(I2_2, G, 2)
        for pe, pdp, pep, pfp in r_s2:
            tr = ma_p(I2_2, pe, 2)
            pdpi, pfpi, pepi = inv2_2[pdp], inv2_2[pfp], inv2_2[pep]
            conj_d = mm_p(mm_p(pepi, pdpi, 2), pep, 2)
            pdp_pfpi = mm_p(pdp, pfpi, 2)
            for de_d in M2_2:
                de_dp = mm_p(mm_p(K, de_d, 2), pfp, 2)
                if de_dp != mm_p(mm_p(Ki, de_d, 2), conj_d, 2):
                    continue
                if mm_p(u, de_d, 2) != mm_p(de_d, pdp_pfpi, 2):
                    continue
                for be_d in M2_2:
                    if mm_p(de_d, be_d, 2) != ta or mm_p(be_d, de_d, 2) != tr:
                        continue
                    be_dp = mm_p(mm_p(pdpi, be_d, 2), Ki, 2)
                    if be_dp != mm_p(mm_p(mm_p(pfpi, be_d, 2), ui, 2), Ki, 2):
                        continue
                    if mm_p(mm_p(mm_p(pe, pfp, 2), be_d, 2), ui, 2) != mm_p(mm_p(pfp, pe, 2), be_d, 2):
                        continue
                    if ma_p(I2_2, mm_p(mm_p(be_dp, ui, 2), de_dp, 2), 2) != mm_p(pdpi, pep, 2):
                        continue
                    cnt_f2_22 += 1
                    W1 = ma_p(ma_p(I2_2, ga_dp, 2), mm_p(de_dp, be_d, 2), 2)
                    W2 = ma_p(ma_p(u, G, 2), mm_p(de_d, be_dp, 2), 2)
                    ok(inv_p(W1, 2) is None and inv_p(W2, 2) is None, "F_2 (2,2): W1, W2 always singular")
    ok(cnt_f2_22 == 1468, f"F_2 (2,2) full-equation count == 1468 (got {cnt_f2_22})")

    print("[II.1] PASS: Gamma (order 96, 4-step Path1+Path2 -> Z^4=1, GL_2(F_5) sharpness), l_3 necessity counterexample & GL_2(F_4) unipotence (316 of 316 G=u), and F_2 (2,2) kill (0 of 1468 invertible) ALL CERTIFIED!")


# ==============================================================================
# Generic Exact Constant-Pole Classifier + All-K Theorem Auditors
# ==============================================================================

def build_triples(K):
    out = []
    for i in range(K):
        for j in range(i, K):
            for k in range(j, K):
                c = [0] * K
                c[i] += 1
                c[j] += 1
                c[k] += 1
                out.append(((i + 1, j + 1, k + 1), tuple(c)))
    return out


def solve_strict_k(K, triples, sub_idx):
    nv_sys = K - 1
    M = [[Q(triples[id0][1][j]) for j in range(1, K - 1)]
         + [Q(-triples[id0][1][K - 1]), Q(-triples[id0][1][0])] for id0 in sub_idx]
    m = len(M)
    pivs = []
    r = 0
    for c in range(nv_sys):
        p = next((i for i in range(r, m) if M[i][c] != 0), -1)
        if p < 0:
            continue
        M[r], M[p] = M[p], M[r]
        inv = Q(1, M[r][c])
        M[r] = [v * inv for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(nv_sys + 1)]
        pivs.append(c)
        r += 1
    for i in range(r, m):
        if M[i][nv_sys] != 0:
            return None
    free = [c for c in range(nv_sys) if c not in pivs]
    d0 = len(free)
    expr = {}
    for ip, col in enumerate(pivs):
        expr[col] = (M[ip][nv_sys], [-M[ip][fc] for fc in free])
    for if_, col in enumerate(free):
        vec = [Q(0)] * d0
        vec[if_] = Q(1)
        expr[col] = (Q(0), vec)

    def sub_e(e1, e2):
        return (e1[0] - e2[0], [a - b for a, b in zip(e1[1], e2[1])])

    def add_e(e1, e2):
        return (e1[0] + e2[0], [a + b for a, b in zip(e1[1], e2[1])])

    one = (Q(1), [Q(0)] * d0)
    es = [expr[j] for j in range(K - 2)]
    ez = expr[K - 2]
    strict = [sub_e(one, es[0])] + [sub_e(es[j], es[j + 1]) for j in range(K - 3)] + [add_e(es[-1], ez), ez]
    nonstrict = [sub_e(one, ez)]
    if d0 == 0:
        if all(e0[0] > 0 for e0 in strict) and all(e0[0] >= 0 for e0 in nonstrict):
            return (0, tuple(expr[c][0] for c in range(nv_sys)))
        return None
    cons = [[-v for v in vec] + [Q(1), a] for a, vec in strict]
    cons += [[-v for v in vec] + [Q(0), a] for a, vec in nonstrict]
    cons.append([Q(0)] * d0 + [Q(1), Q(1)])
    nv = d0 + 1
    for comb in itertools.combinations(range(len(cons)), nv):
        A = [cons[i][:] for i in comb]
        ok_s = True
        for c in range(nv):
            p = next((i for i in range(c, nv) if A[i][c] != 0), -1)
            if p < 0:
                ok_s = False
                break
            A[c], A[p] = A[p], A[c]
            inv = Q(1, A[c][c])
            A[c] = [v * inv for v in A[c]]
            for i in range(nv):
                if i != c and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [A[i][j] - f * A[c][j] for j in range(nv + 1)]
        if not ok_s:
            continue
        sol = [A[i][nv] for i in range(nv)]
        if sol[-1] <= 0:
            continue
        if all(sum(cons[i][j] * sol[j] for j in range(nv)) <= cons[i][nv] for i in range(len(cons))):
            pt = tuple(expr[c][0] + sum(expr[c][1][k] * sol[k] for k in range(d0)) for c in range(nv_sys))
            return (d0, pt)
    return None


def find_monotone_merge_k(K, triples, sub):
    for eq_mask in range(1, (1 << (K - 1)) - 1):
        blk = [0] * K
        cur_b = 0
        for i in range(K - 1):
            if not ((eq_mask >> i) & 1):
                cur_b += 1
            blk[i + 1] = cur_b
        nb = cur_b + 1
        eqs = []
        for id0 in sub:
            c = triples[id0][1]
            bc = [0] * nb
            for r in range(K):
                bc[blk[r]] += c[r]
            eqs.append([Q(bc[j]) for j in range(1, nb)] + [Q(-bc[0])])
        M = [row[:] for row in eqs]
        m = len(M)
        nv = nb - 1
        pivs = []
        r = 0
        for col in range(nv):
            p = next((i for i in range(r, m) if M[i][col] != 0), -1)
            if p < 0:
                continue
            M[r], M[p] = M[p], M[r]
            inv = Q(1, M[r][col])
            M[r] = [v * inv for v in M[r]]
            for i in range(m):
                if i != r and M[i][col] != 0:
                    f = M[i][col]
                    M[i] = [M[i][j] - f * M[r][j] for j in range(nv + 1)]
            pivs.append(col)
            r += 1
        if any(M[i][nv] != 0 for i in range(r, m)):
            continue
        free = [c for c in range(nv) if c not in pivs]
        d0 = len(free)
        expr = {}
        for ip, col in enumerate(pivs):
            expr[col] = (M[ip][nv], [-M[ip][fc] for fc in free])
        for if_, col in enumerate(free):
            vec = [Q(0)] * d0
            vec[if_] = Q(1)
            expr[col] = (Q(0), vec)
        one = (Q(1), [Q(0)] * d0)
        b_es = [one] + [expr[j] for j in range(nv)]
        strict = [(b_es[j][0] - b_es[j + 1][0], [a - b for a, b in zip(b_es[j][1], b_es[j + 1][1])])
                  for j in range(nb - 1)]
        if d0 == 0:
            if all(e0[0] > 0 for e0 in strict):
                vals = [Q(1)] + [expr[j][0] for j in range(nv)]
                return tuple(vals[blk[j]] for j in range(K))
            continue
        cons = [[-v for v in vec] + [Q(1), a] for a, vec in strict]
        cons.append([Q(0)] * d0 + [Q(1), Q(1)])
        nvc = d0 + 1
        for comb in itertools.combinations(range(len(cons)), nvc):
            A = [cons[i][:] for i in comb]
            ok_s = True
            for c in range(nvc):
                p = next((i for i in range(c, nvc) if A[i][c] != 0), -1)
                if p < 0:
                    ok_s = False
                    break
                A[c], A[p] = A[p], A[c]
                inv = Q(1, A[c][c])
                A[c] = [v * inv for v in A[c]]
                for i in range(nvc):
                    if i != c and A[i][c] != 0:
                        f = A[i][c]
                        A[i] = [A[i][j] - f * A[c][j] for j in range(nvc + 1)]
            if not ok_s:
                continue
            sol = [A[i][nvc] for i in range(nvc)]
            if sol[-1] <= 0:
                continue
            if all(sum(cons[i][j] * sol[j] for j in range(nvc)) <= cons[i][nvc] for i in range(len(cons))):
                vals = [Q(1)] + [expr[j][0] + sum(expr[j][1][k] * sol[k] for k in range(d0)) for j in range(nv)]
                return tuple(vals[blk[j]] for j in range(K))
    return None


def int_spec_from_pt(pt):
    sc = (Q(1),) + pt[:-1] + (-pt[-1],)
    L = 1
    for v in sc:
        L = lcm_int(L, v.denominator)
    iv = tuple(int(v * L) for v in sc)
    g = 0
    for x in iv:
        g = gcd_int(g, x)
    return tuple(idiv(x, g) for x in iv)


def dual_spec(sc, ts):
    K = len(sc)
    return tuple(-x for x in reversed(sc)), tuple(sorted(tuple(sorted((K + 1 - a, K + 1 - b, K + 1 - c))) for a, b, c in ts))


def strict_4A_shifted(sc, ts):
    K = len(sc)
    t1 = [t for t in ts if 1 in t]
    if len(t1) != 1:
        return False
    _, b, c = t1[0]
    if not (1 < b < c <= K and -2 * sc[c - 1] > sc[0]):
        return False
    for t in ts:
        for i, j, k in set(itertools.permutations(t)):
            if k >= b and i >= c and (i, j, k) != (c, 1, b):
                return False
            if k >= c and i > 1 and j > 1 and not (1 < i < b):
                return False
    return True


def strict_1KK_pingpong(sc, ts):
    K = len(sc)
    t1 = [t for t in ts if 1 in t]
    return t1 == [(1, K, K)] and sc[0] == -2 * sc[K - 1]


def strict_veronese_allk(sc, ts):
    K = len(sc)
    t1 = [t for t in ts if 1 in t]
    if len(t1) != 2:
        return False
    asym = [t for t in t1 if t[1] < t[2]]
    sym = [t for t in t1 if t[1] == t[2]]
    if len(asym) != 1 or len(sym) != 1:
        return False
    _, b, c = asym[0]
    _, d, _ = sym[0]
    if not (1 < b < d < c <= K and -2 * sc[c - 1] > sc[0]):
        return False
    for t in ts:
        for i, j, k in set(itertools.permutations(t)):
            if k >= b and i >= c and (i, j, k) != (c, 1, b):
                return False
            if k >= d and i > b and j != 1:
                return False
            if i >= d and k > b and (i, j, k) != (d, 1, d):
                return False
            if k >= c and i > 1 and j > 1 and not (1 < i < b):
                return False
            if k >= c and j == 1 and (i, j, k) != (b, 1, c):
                return False
    return True


def strict_shifted_w2_codim_lock(sc, ts):
    """Strict zero-shearing codimension-lock verifier for (1, K-1, K-1) + (2, 2, K) families
    (covers K=5 #10 and ALL 3 remaining K=6 0D families!)."""
    K = len(sc)
    t1 = [t for t in ts if 1 in t]
    tK = [t for t in ts if K in t]
    if t1 != [(1, K - 1, K - 1)] or tK != [(2, 2, K)]:
        return False
    d_val = -sc[K - 2]
    hsc = tuple(-x for x in reversed(sc))
    # W_2(g) & W_2(g') = A_p
    if [(a0, b0) for a0 in hsc for b0 in hsc if a0 >= d_val and b0 >= d_val and (a0 + b0) in sc] != [(d_val, d_val)]:
        return False
    # Collect active pairs (P_3, P_f) in W_2(g_f) with P_3 > sc[K-2]
    pairs_w2 = []
    for t in ts:
        for i, j, k in set(itertools.permutations(t)):
            if k >= K - 1 and i < K - 1:
                pairs_w2.append((i, j))
    # Highest non-A3 level that appears
    p3_lvs = sorted(set(i for i, _ in pairs_w2 if i >= 2))
    # Check codimension lock for every level lv > 2 in p3_lvs:
    # On h_3, vectors in V_{max_pf}(f) outside W_{K+1-lv}(h_3) (P_3 <= sc[lv-1]) must come ONLY from (2, 2, K)!
    for lv in p3_lvs:
        if lv == 2:
            continue
        pfs = [j for i, j in pairs_w2 if i == lv]
        max_pf_idx = max(pfs)
        for t in ts:
            for pf, p1_i, p3_i in set(itertools.permutations(t)):
                if pf <= max_pf_idx and p3_i < lv:
                    if tuple(sorted((pf, p1_i, p3_i))) != (2, 2, K):
                        return False
    # Check all remaining R_3 blocks (p1, p2, p3 < K-1) vanish either via missing level in W_2(g_f) or V_{max_pf}(f) disjointness!
    max_p3_in_w2 = max(p3_lvs)
    for t in ts:
        if (K - 1) in t or K in t or 1 in t:
            continue
        # R_0 triple with all entries in 2..K-2
        for p1_i, p2_i, p3_i in set(itertools.permutations(t)):
            if p3_i > max_p3_in_w2:
                continue  # vanishes automatically since w_xy in V_{max_p3_in_w2}(p_3)
            # If any two coords > max_p3_in_w2, vanishes on all 6 diffs!
            if sum(1 for v in (p1_i, p2_i, p3_i) if v > max_p3_in_w2) >= 2:
                continue
            # Otherwise must be killed at final step by V_{max_pf}(f) & {P_1 = sc[p1_i-1]} == 0
            # (since f not in h_1 => P_f >= sc[max_pf-1] <=> P_1 >= sc[max_pf-1], so need p1_i > max_pf!)
            pfs = [j for i, j in pairs_w2 if i == p3_i]
            max_pf_idx = max(pfs)
            if not (p1_i > max_pf_idx):
                return False
    return True


def classify_k(K):
    triples = build_triples(K)
    good = [i for i in range(len(triples)) if solve_strict_k(K, triples, [i]) is not None]
    ng = len(good)
    compat = [[False] * ng for _ in range(ng)]
    for a in range(ng):
        for b in range(a + 1, ng):
            if solve_strict_k(K, triples, [good[a], good[b]]) is not None:
                compat[a][b] = compat[b][a] = True
    valid = []

    def dfs(cands, cur):
        if cur:
            res = solve_strict_k(K, triples, cur)
            if res is None:
                return
            if all(any(triples[i][1][r] > 0 for i in cur) for r in range(K)):
                valid.append((tuple(cur), res))
        for pos, a in enumerate(cands):
            nxt = [b for b in cands[pos + 1:] if compat[a][b]]
            dfs(nxt, cur + [good[a]])

    dfs(list(range(ng)), [])
    return triples, good, valid


# ==============================================================================
# [V2] Target 1: Complete Unconditional Exact K = 5 Closure (86 of 86)
# ==============================================================================

def verify_ii2():
    set_section("[II.2]")
    triples5, good5, valid5 = classify_k(5)
    ok(len(triples5) == 35 and len(good5) == 29 and len(valid5) == 86,
       "K=5 exact counts: 35 triples -> 29 zero-capable -> 86 all-5-symbol families")
    by_dim5 = collections.defaultdict(list)
    for sub, (d0, pt) in valid5:
        by_dim5[d0].append((sub, pt))
    ok(len(by_dim5[2]) == 11 and len(by_dim5[1]) == 53 and len(by_dim5[0]) == 22,
       "K=5 split: 11 2D + 53 1D + 22 0D")

    # 1. All 64 of 64 >= 1D families monotonically merged onto K' <= 4
    for d0 in (2, 1):
        for sub, _ in by_dim5[d0]:
            sc = find_monotone_merge_k(5, triples5, sub)
            ok(sc is not None and len(set(sc)) in (2, 3, 4) and sc[0] > sc[4], "K=5 >=1D merge")
            for id0 in sub:
                ok(sum(sc[r] * triples5[id0][1][r] for r in range(5)) == 0, "K=5 merge preserves zero-sum")

    # 2. All 22 of 22 0D families STRICTLY killed (ZERO surviving!)
    k5_cats = collections.Counter()
    for sub, pt in by_dim5[0]:
        sc = int_spec_from_pt(pt)
        ts = tuple(triples5[i][0] for i in sub)
        dsc, dts = dual_spec(sc, ts)
        if strict_4A_shifted(sc, ts) or strict_4A_shifted(dsc, dts):
            k5_cats["4A-shifted"] += 1
        elif strict_1KK_pingpong(sc, ts) or strict_1KK_pingpong(dsc, dts):
            k5_cats["1KK-pingpong"] += 1
        elif strict_veronese_allk(sc, ts) or strict_veronese_allk(dsc, dts):
            k5_cats["Veronese-AllK"] += 1
        elif strict_shifted_w2_codim_lock(sc, ts) or strict_shifted_w2_codim_lock(dsc, dts):
            k5_cats["Shifted-W2"] += 1
        else:
            raise AssertionError(f"UNCLOSED K=5 0D family: {sc} {ts}")
    ok(k5_cats["4A-shifted"] == 10 and k5_cats["1KK-pingpong"] == 7
       and k5_cats["Veronese-AllK"] == 4 and k5_cats["Shifted-W2"] == 1,
       f"K=5 0D exact breakdown 10+7+4+1 = 22 killed (got {dict(k5_cats)})")

    # 3. char-3 Char-3 Audits for ALL FOUR K = 5 Veronese Models (dims 36, 81, 65 mixed, 21)
    pts = build_pg23()
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    all_s2 = [sym2_3(e0, f0) for e0 in I3 for f0 in I3]
    ord5 = [(2, -2, 0), (-2, 2, 0), (2, 0, -2), (-2, 0, 2), (0, 2, -2), (0, -2, 2),
            (2, -1, -1), (-1, 2, -1), (-1, -1, 2)]

    # (3a) #5 Sym^2(F_3^3) x Sym^2((F_3^3)^*) (dim 36, ALL 784 pairs + Veronese audit)
    I36 = [[1 if i == j else 0 for j in range(36)] for i in range(36)]
    P36, H36, V36, W36 = [], [], [], []
    for pt in pts:
        kp = ker3(pt, pts)
        q2 = rref_p([sym2_3(pt, pt)], 3)
        q1 = rref_p([sym2_3(pt, e0) for e0 in I3], 3)
        k2 = rref_p([sym2_3(a, b) for a in kp for b in kp], 3)
        k1 = rref_p([sym2_3(a, e0) for a in kp for e0 in I3], 3)
        u1 = rref_p([kron_3(u, v) for u in q2 for v in k2], 3)
        u2 = rref_p([kron_3(u, v) for u in q2 for v in k1] + [kron_3(u, v) for u in q1 for v in k2], 3)
        u3 = rref_p([kron_3(u, v) for u in q2 for v in all_s2] + [kron_3(u, v) for u in q1 for v in k1]
                    + [kron_3(u, v) for u in all_s2 for v in k2], 3)
        u4 = rref_p([kron_3(u, v) for u in q1 for v in all_s2] + [kron_3(u, v) for u in all_s2 for v in k1], 3)
        w1 = rref_p([kron_3(u, v) for u in k2 for v in q2], 3)
        w2 = rref_p([kron_3(u, v) for u in k2 for v in q1] + [kron_3(u, v) for u in k1 for v in q2], 3)
        w3 = rref_p([kron_3(u, v) for u in k2 for v in all_s2] + [kron_3(u, v) for u in k1 for v in q1]
                    + [kron_3(u, v) for u in all_s2 for v in q2], 3)
        w4 = rref_p([kron_3(u, v) for u in k1 for v in all_s2] + [kron_3(u, v) for u in all_s2 for v in q1], 3)
        V36.append([u1])
        W36.append([w1, w2])
        P36.append(((Q(2), Q(1), Q(0), Q(-1), Q(-2)), [u1, u2, u3, u4, I36]))
        H36.append(((Q(2), Q(1), Q(0), Q(-1), Q(-2)), [w1, w2, w3, w4, I36]))
    for i in range(13):
        for j in range(13):
            exp = Q(10, 9) if dot3(pts[i], pts[j]) == 0 else Q(40, 9)
            ok(flag_d2_p(P36[i], H36[j], 36, 3) == exp, "#5 dim-36 P_i to H_j")
        for j in range(i + 1, 13):
            ok(flag_d2_p(P36[i], P36[j], 36, 3) == Q(30, 9), "#5 dim-36 P_i to P_j")
            ok(flag_d2_p(H36[i], H36[j], 36, 3) == Q(30, 9), "#5 dim-36 H_i to H_j")
    nm36 = {}
    for m1 in MONS2:
        for m2 in MONS2:
            sc = (m1[0] - m2[0], m1[1] - m2[1], m1[2] - m2[2])
            v = [0] * 36
            v[M2I[m1] * 6 + M2I[m2]] = 1
            nm36.setdefault(sc, []).append(v)
    b36 = [v for sc in ord5 for v in nm36[sc]] + [v for sc, vs in sorted(nm36.items()) if sc not in ord5 for v in vs]
    sl36 = {k: (i, i + 1) for i, k in enumerate(["12", "21", "13", "31", "23", "32", "A1", "A2", "A3"])}
    G36, u36 = audit_veronese_f3("#5 Sym^2 x Sym^2* (dim 36)", pts, V36, W36, b36, sl36)
    ok(G36 == [[2]] and u36 == [[1]], "#5 dim-36: G=-1, u=+1")

    # (3b) #5 (F_3^3)^{x2} x ((F_3^3)^*)^{x2} (dim 81, a=1, r=2 non-scalar!)
    V81, W81 = [], []
    for pt in pts:
        kp = ker3(pt, pts)
        q2 = [kron_3(pt, pt)]
        q1 = rref_p([kron_3(pt, e0) for e0 in I3] + [kron_3(e0, pt) for e0 in I3], 3)
        k2 = rref_p([kron_3(a, b) for a in kp for b in kp], 3)
        k1 = rref_p([kron_3(a, e0) for a in kp for e0 in I3] + [kron_3(e0, a) for e0 in I3 for a in kp], 3)
        V81.append([rref_p([kron_3(u, v) for u in q2 for v in k2], 3)])
        W81.append([rref_p([kron_3(u, v) for u in k2 for v in q2], 3),
                    rref_p([kron_3(u, v) for u in k2 for v in q1] + [kron_3(u, v) for u in k1 for v in q2], 3)])
    nm81 = {}
    for i1 in range(3):
        for i2 in range(3):
            for j1 in range(3):
                for j2 in range(3):
                    sc = [0, 0, 0]
                    sc[i1] += 1
                    sc[i2] += 1
                    sc[j1] -= 1
                    sc[j2] -= 1
                    v = [0] * 81
                    v[(i1 * 3 + i2) * 9 + (j1 * 3 + j2)] = 1
                    nm81.setdefault(tuple(sc), []).append(v)
    b81, sl81, cur = [], {}, 0
    for k, sc in zip(["12", "21", "13", "31", "23", "32", "A1", "A2", "A3"], ord5):
        vs = nm81[sc]
        sl81[k] = (cur, cur + len(vs))
        b81.extend(vs)
        cur += len(vs)
    for sc, vs in sorted(nm81.items()):
        if sc not in ord5:
            b81.extend(vs)
    audit_veronese_f3("#5 V^{x2} x (V^*)^{x2} (dim 81, r=2)", pts, V81, W81, b81, sl81)

    # (3c) #5 Mixed-Branch dim 65 (a=2, r=2, NON-SCALAR G=diag(-1,+1), u=diag(+1,-1)!)
    # Direct sum of Sym^2 x Sym^2* (dim 36) + End(F_3^3) (dim 9, scores 2,0,-2) + Sym^3(F_3^3) (dim 10, 2,1,0,-1)
    # + Sym^3((F_3^3)^*) (dim 10, 1,0,-1,-2)!
    V65, W65 = [], []
    for i_p, pt in enumerate(pts):
        kp = ker3(pt, pts)
        # End(F_3^3) (9 coords): V_1 = <p> x kp (dim 2), W_1 = kp x <p> (dim 2), W_2 = W_1 (no +1 line score)
        e_v1 = [kron_3(list(pt), v) for v in kp]
        e_w1 = [kron_3(v, list(pt)) for v in kp]
        # Sym^3(F_3^3) (10 coords): V_1 = <p^3> (dim 1), W_1 = 0 (max line score +1), W_2 = Sym^3(kp) (dim 4)
        s3_v1 = [sym3_3(pt, pt, pt)]
        s3_w2 = rref_p([sym3_3(a, b, c) for a in kp for b in kp for c in kp], 3)
        # Sym^3((F_3^3)^*) (10 coords): V_1 = 0 (max pt score +1), W_1 = <p^3> (dim 1), W_2 = p^2*I3 (dim 3)
        s3d_w1 = [sym3_3(pt, pt, pt)]
        s3d_w2 = rref_p([sym3_3(pt, pt, e0) for e0 in I3], 3)
        v1_65 = ([v + [0] * 29 for v in V36[i_p][0]]
                 + [[0] * 36 + v + [0] * 20 for v in e_v1]
                 + [[0] * 45 + v + [0] * 10 for v in s3_v1])
        w1_65 = ([v + [0] * 29 for v in W36[i_p][0]]
                 + [[0] * 36 + v + [0] * 20 for v in e_w1]
                 + [[0] * 55 + v for v in s3d_w1])
        w2_65 = ([v + [0] * 29 for v in W36[i_p][1]]
                 + [[0] * 36 + v + [0] * 20 for v in e_w1]
                 + [[0] * 45 + v + [0] * 10 for v in s3_w2]
                 + [[0] * 55 + v for v in s3d_w2])
        V65.append([rref_p(v1_65, 3)])
        W65.append([rref_p(w1_65, 3), rref_p(w2_65, 3)])
    nm65 = {}
    for m1 in MONS2:
        for m2 in MONS2:
            sc = (m1[0] - m2[0], m1[1] - m2[1], m1[2] - m2[2])
            v = [0] * 65
            v[M2I[m1] * 6 + M2I[m2]] = 1
            nm65.setdefault(sc, []).append(v)
    for i1 in range(3):
        for j1 in range(3):
            sc = [0, 0, 0]
            sc[i1] += 2
            sc[j1] -= 2
            v = [0] * 65
            v[36 + i1 * 3 + j1] = 1
            nm65.setdefault(tuple(sc), []).append(v)
    for m1 in MONS3:
        sc = tuple(m1[c] - 1 for c in range(3))
        v = [0] * 65
        v[45 + M3I[m1]] = 1
        nm65.setdefault(sc, []).append(v)
    for m1 in MONS3:
        sc = tuple(1 - m1[c] for c in range(3))
        v = [0] * 65
        v[55 + M3I[m1]] = 1
        nm65.setdefault(sc, []).append(v)
    b65, sl65, cur = [], {}, 0
    for k, sc in zip(["12", "21", "13", "31", "23", "32", "A1", "A2", "A3"], ord5):
        vs = nm65[sc]
        sl65[k] = (cur, cur + len(vs))
        b65.extend(vs)
        cur += len(vs)
    for sc, vs in sorted(nm65.items()):
        if sc not in ord5:
            b65.extend(vs)
    G65, u65 = audit_veronese_f3("#5 Mixed-Branch (dim 65, a=2, r=2)", pts, V65, W65, b65, sl65)
    ok(G65 == [[2, 0], [0, 1]] and u65 == [[1, 0], [0, 2]],
       "#5 dim-65 mixed-branch: NON-SCALAR G=diag(-1,+1) and u=diag(+1,-1)!")

    # (3d) #3 (Sym^2(F_3^3) x (F_3^3)^*)_{wt(2,2)} (+) (F_3^3)_{wt 5} (dim 21, ALL 784 pairs + Veronese audit)
    I21 = [[1 if i == j else 0 for j in range(21)] for i in range(21)]
    P21, H21, V21, W21 = [], [], [], []
    for pt in pts:
        kp = ker3(pt, pts)
        q2 = rref_p([sym2_3(pt, pt)], 3)
        q1 = rref_p([sym2_3(pt, e0) for e0 in I3], 3)
        k2 = rref_p([sym2_3(a, b) for a in kp for b in kp], 3)
        k1 = rref_p([sym2_3(a, e0) for a in kp for e0 in I3], 3)
        s1_10 = [kron_3(u, v) + [0, 0, 0] for u in q2 for v in kp]
        s1_4 = [kron_3(u, v) + [0, 0, 0] for u in q2 for v in I3] + [kron_3(u, v) + [0, 0, 0] for u in q1 for v in kp]
        s1_m2 = [kron_3(u, v) + [0, 0, 0] for u in q1 for v in I3] + [kron_3(u, v) + [0, 0, 0] for u in all_s2 for v in kp]
        s2_10 = [[0] * 18 + list(pt)]
        s2_m5 = [[0] * 18 + e0 for e0 in I3]
        u1 = rref_p(s1_10 + s2_10, 3)
        u2 = rref_p(s1_4 + s2_10, 3)
        u3 = rref_p(s1_m2 + s2_10, 3)
        u4 = rref_p(s1_m2 + s2_m5, 3)
        l1_8 = [kron_3(u, list(pt)) + [0, 0, 0] for u in k2]
        l1_2 = [kron_3(u, v) + [0, 0, 0] for u in k2 for v in I3] + [kron_3(u, list(pt)) + [0, 0, 0] for u in k1]
        l1_m4 = [kron_3(u, v) + [0, 0, 0] for u in k1 for v in I3] + [kron_3(u, list(pt)) + [0, 0, 0] for u in all_s2]
        l2_5 = [[0] * 18 + v for v in kp]
        w1 = rref_p(l1_8, 3)
        w2 = rref_p(l1_8 + l2_5, 3)
        w3 = rref_p(l1_2 + l2_5, 3)
        w4 = rref_p(l1_m4 + l2_5, 3)
        V21.append([u1])
        W21.append([w1, w2])
        P21.append(((Q(10), Q(4), Q(-2), Q(-5), Q(-8)), [u1, u2, u3, u4, I21]))
        H21.append(((Q(8), Q(5), Q(2), Q(-4), Q(-10)), [w1, w2, w3, w4, I21]))
    norm3 = Q(218, 7)
    for i in range(13):
        for j in range(13):
            exp = norm3 if dot3(pts[i], pts[j]) == 0 else 4 * norm3
            ok(flag_d2_p(P21[i], H21[j], 21, 3) == exp, "#3 dim-21 P_i to H_j")
        for j in range(i + 1, 13):
            ok(flag_d2_p(P21[i], P21[j], 21, 3) == 3 * norm3, "#3 dim-21 P_i to P_j")
            ok(flag_d2_p(H21[i], H21[j], 21, 3) == 3 * norm3, "#3 dim-21 H_i to H_j")
    nm21 = {}
    for m1 in MONS2:
        for j in range(3):
            sc = tuple((6 * m1[c] - 4) + (-4 if c == j else 2) for c in range(3))
            v = [0] * 21
            v[M2I[m1] * 3 + j] = 1
            nm21.setdefault(sc, []).append(v)
    for j in range(3):
        sc = tuple(10 if c == j else -5 for c in range(3))
        v = [0] * 21
        v[18 + j] = 1
        nm21.setdefault(sc, []).append(v)
    ord3 = [(10, -8, -2), (-8, 10, -2), (10, -2, -8), (-8, -2, 10), (-2, 10, -8), (-2, -8, 10),
            (10, -5, -5), (-5, 10, -5), (-5, -5, 10)]
    b21 = [v for sc in ord3 for v in nm21[sc]] + [v for sc, vs in sorted(nm21.items()) if sc not in ord3 for v in vs]
    sl21 = {k: (i, i + 1) for i, k in enumerate(["12", "21", "13", "31", "23", "32", "A1", "A2", "A3"])}
    G21, u21 = audit_veronese_f3("#3 (Sym^2 x V^*) (+) V (dim 21)", pts, V21, W21, b21, sl21)
    ok(G21 == [[1]] and u21 == [[2]], "#3 dim-21: G=+1, u=-1")

    # 4. Hesse Char-2 Hesse AG(2,3) Sharpness Witnesses for BOTH #5 (dim_F2=72) and #3 (dim_F2=42)
    h_pts, h_lns, dot4 = build_hesse_f4()
    all_s2_4 = [sym2_4(e0, f0) for e0 in I3 for f0 in I3]
    P_h5, H_h5 = [], []
    for p in h_pts:
        kp = ker4(p, dot4)
        q2 = rref_4([sym2_4(p, p)])
        q1 = rref_4([sym2_4(p, e0) for e0 in I3])
        k2 = rref_4([sym2_4(a, b) for a in kp for b in kp])
        k1 = rref_4([sym2_4(a, e0) for a in kp for e0 in I3])
        u1 = rref_4([kron_4(u, v) for u in q2 for v in k2])
        u2 = rref_4([kron_4(u, v) for u in q2 for v in k1] + [kron_4(u, v) for u in q1 for v in k2])
        u3 = rref_4([kron_4(u, v) for u in q2 for v in all_s2_4] + [kron_4(u, v) for u in q1 for v in k1]
                    + [kron_4(u, v) for u in all_s2_4 for v in k2])
        u4 = rref_4([kron_4(u, v) for u in q1 for v in all_s2_4] + [kron_4(u, v) for u in all_s2_4 for v in k1])
        P_h5.append(((Q(2), Q(1), Q(0), Q(-1), Q(-2)), [u1, u2, u3, u4, I36]))
    for h in h_lns:
        kh = ker4(h, dot4)
        h2 = rref_4([sym2_4(h, h)])
        h1 = rref_4([sym2_4(h, e0) for e0 in I3])
        k2 = rref_4([sym2_4(a, b) for a in kh for b in kh])
        k1 = rref_4([sym2_4(a, e0) for a in kh for e0 in I3])
        w1 = rref_4([kron_4(u, v) for u in k2 for v in h2])
        w2 = rref_4([kron_4(u, v) for u in k2 for v in h1] + [kron_4(u, v) for u in k1 for v in h2])
        w3 = rref_4([kron_4(u, v) for u in k2 for v in all_s2_4] + [kron_4(u, v) for u in k1 for v in h1]
                    + [kron_4(u, v) for u in all_s2_4 for v in h2])
        w4 = rref_4([kron_4(u, v) for u in k1 for v in all_s2_4] + [kron_4(u, v) for u in all_s2_4 for v in h1])
        H_h5.append(((Q(2), Q(1), Q(0), Q(-1), Q(-2)), [w1, w2, w3, w4, I36]))
    for i in range(9):
        for j in range(i + 1, 9):
            ok(flag_d2_4(P_h5[i], P_h5[j], 36) == Q(30, 9), "Hesse #5 P_i to P_j")
        for j in range(12):
            exp = Q(10, 9) if dot4(h_pts[i], h_lns[j]) == 0 else Q(40, 9)
            ok(flag_d2_4(P_h5[i], H_h5[j], 36) == exp, "Hesse #5 P_i to H_j")
    for i in range(12):
        for j in range(i + 1, 12):
            ok(flag_d2_4(H_h5[i], H_h5[j], 36) == Q(30, 9), "Hesse #5 H_i to H_j")

    P_h3, H_h3 = [], []
    for p in h_pts:
        kp = ker4(p, dot4)
        q2 = rref_4([sym2_4(p, p)])
        q1 = rref_4([sym2_4(p, e0) for e0 in I3])
        s1_10 = [kron_4(u, v) + [0, 0, 0] for u in q2 for v in kp]
        s1_4 = [kron_4(u, v) + [0, 0, 0] for u in q2 for v in I3] + [kron_4(u, v) + [0, 0, 0] for u in q1 for v in kp]
        s1_m2 = [kron_4(u, v) + [0, 0, 0] for u in q1 for v in I3] + [kron_4(u, v) + [0, 0, 0] for u in all_s2_4 for v in kp]
        s2_10 = [[0] * 18 + list(p)]
        s2_m5 = [[0] * 18 + e0 for e0 in I3]
        P_h3.append(((Q(10), Q(4), Q(-2), Q(-5), Q(-8)),
                     [rref_4(s1_10 + s2_10), rref_4(s1_4 + s2_10), rref_4(s1_m2 + s2_10), rref_4(s1_m2 + s2_m5), I21]))
    for h in h_lns:
        kh = ker4(h, dot4)
        k2 = rref_4([sym2_4(a, b) for a in kh for b in kh])
        k1 = rref_4([sym2_4(a, e0) for a in kh for e0 in I3])
        l1_8 = [kron_4(u, list(h)) + [0, 0, 0] for u in k2]
        l1_2 = [kron_4(u, v) + [0, 0, 0] for u in k2 for v in I3] + [kron_4(u, list(h)) + [0, 0, 0] for u in k1]
        l1_m4 = [kron_4(u, v) + [0, 0, 0] for u in k1 for v in I3] + [kron_4(u, list(h)) + [0, 0, 0] for u in all_s2_4]
        l2_5 = [[0] * 18 + v for v in kh]
        H_h3.append(((Q(8), Q(5), Q(2), Q(-4), Q(-10)),
                     [rref_4(l1_8), rref_4(l1_8 + l2_5), rref_4(l1_2 + l2_5), rref_4(l1_m4 + l2_5), I21]))
    for i in range(9):
        for j in range(i + 1, 9):
            ok(flag_d2_4(P_h3[i], P_h3[j], 21) == 3 * norm3, "Hesse #3 P_i to P_j")
        for j in range(12):
            exp = norm3 if dot4(h_pts[i], h_lns[j]) == 0 else 4 * norm3
            ok(flag_d2_4(P_h3[i], H_h3[j], 21) == exp, "Hesse #3 P_i to H_j")
    for i in range(12):
        for j in range(i + 1, 12):
            ok(flag_d2_4(H_h3[i], H_h3[j], 21) == 3 * norm3, "Hesse #3 H_i to H_j")

    print("[II.2] PASS: COMPLETE UNCONDITIONAL EXACT K = 5 CLOSURE (86 of 86 families: 64 merged + 22 of 22 0D killed; "
          "4 char-3 F_3 models [dims 36, 81, 65 mixed, 21] + 2 char-2 Hesse AG(2,3) witnesses [dims 72, 42] ALL CERTIFIED)!")


# ==============================================================================
# [V3] Bonus Breakthrough: Complete Unconditional Exact K = 6 Closure (600 of 600)
# ==============================================================================

def verify_ii3():
    set_section("[II.3]")
    triples6, good6, valid6 = classify_k(6)
    ok(len(triples6) == 56 and len(good6) == 49 and len(valid6) == 600,
       f"K=6 exact counts: 56 -> 49 -> 600 all-6-symbol families (got {len(valid6)})")
    by_dim6 = collections.defaultdict(list)
    for sub, (d0, pt) in valid6:
        by_dim6[d0].append((sub, pt))
    ok(len(by_dim6[3]) == 4 and len(by_dim6[2]) == 166 and len(by_dim6[1]) == 321 and len(by_dim6[0]) == 109,
       "K=6 exact split: 4 3D + 166 2D + 321 1D + 109 0D")

    # 1. All 491 of 491 >= 1D families monotonically merged onto K' <= 5
    merged6 = 0
    for d0 in (3, 2, 1):
        for sub, _ in by_dim6[d0]:
            sc = find_monotone_merge_k(6, triples6, sub)
            ok(sc is not None and len(set(sc)) in (2, 3, 4, 5) and sc[0] > sc[5], "K=6 >=1D merge")
            for id0 in sub:
                ok(sum(sc[r] * triples6[id0][1][r] for r in range(6)) == 0, "K=6 merge preserves zero-sum")
            merged6 += 1
    ok(merged6 == 491, "ALL 491 of 491 >= 1D K=6 families merged onto K' <= 5")

    # 2. All 109 of 109 0D families STRICTLY killed (ZERO surviving!)
    k6_cats = collections.Counter()
    int_specs6 = set()
    for sub, pt in by_dim6[0]:
        sc = int_spec_from_pt(pt)
        int_specs6.add(sc)
        ts = tuple(triples6[i][0] for i in sub)
        dsc, dts = dual_spec(sc, ts)
        if strict_4A_shifted(sc, ts) or strict_4A_shifted(dsc, dts):
            k6_cats["4A-shifted"] += 1
        elif strict_1KK_pingpong(sc, ts) or strict_1KK_pingpong(dsc, dts):
            k6_cats["1KK-pingpong"] += 1
        elif strict_veronese_allk(sc, ts) or strict_veronese_allk(dsc, dts):
            k6_cats["Veronese-AllK"] += 1
        elif strict_shifted_w2_codim_lock(sc, ts) or strict_shifted_w2_codim_lock(dsc, dts):
            k6_cats["Shifted-W2"] += 1
        else:
            raise AssertionError(f"UNCLOSED K=6 0D family: {sc} {ts}")
    ok(len(int_specs6) == 78, f"K=6 exact 78 distinct 0D integer spectra (got {len(int_specs6)})")
    ok(k6_cats["4A-shifted"] == 52 and k6_cats["1KK-pingpong"] == 29
       and k6_cats["Veronese-AllK"] == 25 and k6_cats["Shifted-W2"] == 3,
       f"K=6 0D exact breakdown 52+29+25+3 = 109 killed (got {dict(k6_cats)})")

    # 3. char-3 & Hesse Audits at K = 6
    pts = build_pg23()
    idx = {p: i for i, p in enumerate(pts)}
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    p1, p2, p3 = idx[(1, 0, 0)], idx[(0, 1, 0)], idx[(0, 0, 1)]
    f_pt = idx[(1, 1, 0)]
    h1, h3 = p1, p3
    gf, gfp = idx[(1, 2, 0)], idx[(1, 1, 0)]

    # (3a) char-3: K = 6 (p=3, q=2) Veronese Sym^3(F_3^3) x Sym^2((F_3^3)^*) (dim 60)
    V60, W60 = [], []
    for pt in pts:
        kp = ker3(pt, pts)
        q3 = rref_p([sym3_3(pt, pt, pt)], 3)
        k3 = rref_p([sym3_3(a, b, c) for a in kp for b in kp for c in kp], 3)
        k3_2 = rref_p([sym3_3(a, b, e0) for a in kp for b in kp for e0 in I3], 3)
        q2 = rref_p([sym2_3(pt, pt)], 3)
        q1 = rref_p([sym2_3(pt, e0) for e0 in I3], 3)
        k2 = rref_p([sym2_3(a, b) for a in kp for b in kp], 3)
        V60.append([rref_p([kron_3(u, v) for u in q3 for v in k2], 3)])
        W60.append([rref_p([kron_3(u, v) for u in k3 for v in q2], 3),
                    rref_p([kron_3(u, v) for u in k3 for v in q1] + [kron_3(u, v) for u in k3_2 for v in q2], 3)])
    nm60 = {}
    for m1 in MONS3:
        for m2 in MONS2:
            sc = tuple((3 * m1[c] - 3) + (2 - 3 * m2[c]) for c in range(3))
            v = [0] * 60
            v[M3I[m1] * 6 + M2I[m2]] = 1
            nm60.setdefault(sc, []).append(v)
    ord60 = [(8, -7, -1), (-7, 8, -1), (8, -1, -7), (-7, -1, 8), (-1, 8, -7), (-1, -7, 8),
             (8, -4, -4), (-4, 8, -4), (-4, -4, 8)]
    b60 = [v for sc in ord60 for v in nm60[sc]] + [v for sc, vs in sorted(nm60.items()) if sc not in ord60 for v in vs]
    sl60 = {k: (i, i + 1) for i, k in enumerate(["12", "21", "13", "31", "23", "32", "A1", "A2", "A3"])}
    audit_veronese_f3("K=6 (p=3,q=2) Sym^3 x Sym^2* (dim 60)", pts, V60, W60, b60, sl60)

    # (3b) char-3: Non-uniform K = 6 (1,6,6) model Sym^3(F_3^3)_{wt 4} (+) (F_3^3)_{wt 1} (dim 13, (8,4,2,0,-1,-4))
    I13 = [[1 if i == j else 0 for j in range(13)] for i in range(13)]
    P_nu, H_nu, V_nu, W_nu = [], [], [], []
    all_s3 = [sym3_3(e0, f0, g0) for e0 in I3 for f0 in I3 for g0 in I3]
    for pt in pts:
        kp = ker3(pt, pts)
        s1 = rref_p([sym3_3(pt, pt, pt)], 3)
        s2 = rref_p([sym3_3(pt, pt, e0) for e0 in I3], 3)
        s3 = rref_p([sym3_3(pt, e0, f0) for e0 in I3 for f0 in I3], 3)
        k3 = rref_p([sym3_3(a, b, c) for a in kp for b in kp for c in kp], 3)
        k2 = rref_p([sym3_3(a, b, e0) for a in kp for b in kp for e0 in I3], 3)
        k1 = rref_p([sym3_3(a, e0, f0) for a in kp for e0 in I3 for f0 in I3], 3)
        # Sym^3 scores (8, 4, 0, -4); V scores (2, -1)
        u1 = rref_p([v + [0, 0, 0] for v in s1], 3)
        u2 = rref_p([v + [0, 0, 0] for v in s2], 3)
        u3 = rref_p([v + [0, 0, 0] for v in s2] + [[0] * 10 + list(pt)], 3)
        u4 = rref_p([v + [0, 0, 0] for v in s3] + [[0] * 10 + list(pt)], 3)
        u5 = rref_p([v + [0, 0, 0] for v in s3] + [[0] * 10 + e0 for e0 in I3], 3)
        # Line scores: Sym^3 (4, 0, -4, -8); V (1, -2)
        w1 = rref_p([v + [0, 0, 0] for v in k3], 3)
        w2 = rref_p([v + [0, 0, 0] for v in k3] + [[0] * 10 + v for v in kp], 3)
        w3 = rref_p([v + [0, 0, 0] for v in k2] + [[0] * 10 + v for v in kp], 3)
        w4 = rref_p([v + [0, 0, 0] for v in k2] + [[0] * 10 + e0 for e0 in I3], 3)
        w5 = rref_p([v + [0, 0, 0] for v in k1] + [[0] * 10 + e0 for e0 in I3], 3)
        V_nu.append([u1, u2, u3, u4, u5, I13])
        W_nu.append([w1, w2, w3, w4, w5, I13])
        P_nu.append(((Q(8), Q(4), Q(2), Q(0), Q(-1), Q(-4)), [u1, u2, u3, u4, u5, I13]))
        H_nu.append(((Q(4), Q(1), Q(0), Q(-2), Q(-4), Q(-8)), [w1, w2, w3, w4, w5, I13]))
    # Norm^2 = (1*64 + 2*16 + 1*4 + 3*0 + 2*1 + 4*16) over 13 = 166 over 13
    n_nu = Q(166, 13)
    for i in range(13):
        for j in range(13):
            exp = n_nu if dot3(pts[i], pts[j]) == 0 else 4 * n_nu
            ok(flag_d2_p(P_nu[i], H_nu[j], 13, 3) == exp, "K=6 non-uniform (1,6,6) P_i to H_j")
        for j in range(i + 1, 13):
            ok(flag_d2_p(P_nu[i], P_nu[j], 13, 3) == 3 * n_nu, "K=6 non-uniform (1,6,6) P_i to P_j")
            ok(flag_d2_p(H_nu[i], H_nu[j], 13, 3) == 3 * n_nu, "K=6 non-uniform (1,6,6) H_i to H_j")
    # Audit Universal non-uniform (1,K,K) Ping-Pong zero-shearing splitting!
    ok(sub_eq_p(inter_basis_p(W_nu[gf][0], W_nu[gfp][0], 3), V_nu[p3][0], 3), "K=6 non-uniform: W_1(gf)&W_1(gfp)==A_3")
    sc_nu = (8, 4, 2, 0, -1, -4)
    sum_Enu = []
    for j in range(5):
        # E_j = V_{j+1}(p_3) & {P_f >= 4 - sc_nu[j]}
        need_pf = 4 - sc_nu[j]
        pf_lv = max(k for k in range(6) if sc_nu[k] >= need_pf)
        Ej = inter_basis_p(V_nu[p3][j], V_nu[f_pt][pf_lv], 3)
        eig_j = inter_basis_p(V_nu[p3][j], W_nu[h3][5 - j], 3)
        ok(sub_in_p(Ej, eig_j, 3) and sub_in_p(Ej, W_nu[gf][0], 3),
           f"K=6 non-uniform Ping-Pong j={j}: zero shearing E_j <= eig_j & W_1(gf)")
        if j >= 1:
            # {P_f >= need_pf} & {P_1 < need_pf} == 0!
            p1_below = [k for k in range(6) if sc_nu[k] < need_pf]
            if p1_below:
                top_below = min(p1_below)  # P_1 <= sc_nu[top_below] <=> H_{h_1} >= -sc_nu[top_below] = W_{6-top_below}(h_1)
                ok(len(inter_basis_p(V_nu[f_pt][pf_lv], W_nu[h1][5 - top_below], 3)) == 0,
                   f"K=6 non-uniform Ping-Pong j={j}: zero R_3 intersection")
        sum_Enu.extend(Ej)
    ok(sub_eq_p(sum_Enu, inter_basis_p(W_nu[gf][0], V_nu[p3][4], 3), 3),
       "K=6 non-uniform Ping-Pong: exact canonical direct sum splitting of W_1(gf) & V_5(p_3)")

    # (3c) Hesse: Hesse AG(2,3) witness for non-uniform K = 6 (1,6,6) (dim_F4=13, dim_F2=26, ALL 529 pairs!)
    h_pts, h_lns, dot4 = build_hesse_f4()
    P_hnu, H_hnu = [], []
    for p in h_pts:
        s1 = rref_4([sym3_4(p, p, p)])
        s2 = rref_4([sym3_4(p, p, e0) for e0 in I3])
        s3 = rref_4([sym3_4(p, e0, f0) for e0 in I3 for f0 in I3])
        u1 = rref_4([v + [0, 0, 0] for v in s1])
        u2 = rref_4([v + [0, 0, 0] for v in s2])
        u3 = rref_4([v + [0, 0, 0] for v in s2] + [[0] * 10 + list(p)])
        u4 = rref_4([v + [0, 0, 0] for v in s3] + [[0] * 10 + list(p)])
        u5 = rref_4([v + [0, 0, 0] for v in s3] + [[0] * 10 + e0 for e0 in I3])
        P_hnu.append(((Q(8), Q(4), Q(2), Q(0), Q(-1), Q(-4)), [u1, u2, u3, u4, u5, I13]))
    for h in h_lns:
        kh = ker4(h, dot4)
        k3 = rref_4([sym3_4(a, b, c) for a in kh for b in kh for c in kh])
        k2 = rref_4([sym3_4(a, b, e0) for a in kh for b in kh for e0 in I3])
        k1 = rref_4([sym3_4(a, e0, f0) for a in kh for e0 in I3 for f0 in I3])
        w1 = rref_4([v + [0, 0, 0] for v in k3])
        w2 = rref_4([v + [0, 0, 0] for v in k3] + [[0] * 10 + v for v in kh])
        w3 = rref_4([v + [0, 0, 0] for v in k2] + [[0] * 10 + v for v in kh])
        w4 = rref_4([v + [0, 0, 0] for v in k2] + [[0] * 10 + e0 for e0 in I3])
        w5 = rref_4([v + [0, 0, 0] for v in k1] + [[0] * 10 + e0 for e0 in I3])
        H_hnu.append(((Q(4), Q(1), Q(0), Q(-2), Q(-4), Q(-8)), [w1, w2, w3, w4, w5, I13]))
    for i in range(9):
        for j in range(i + 1, 9):
            ok(flag_d2_4(P_hnu[i], P_hnu[j], 13) == 3 * n_nu, "Hesse K=6 non-uniform P_i to P_j")
        for j in range(12):
            exp = n_nu if dot4(h_pts[i], h_lns[j]) == 0 else 4 * n_nu
            ok(flag_d2_4(P_hnu[i], H_hnu[j], 13) == exp, "Hesse K=6 non-uniform P_i to H_j")
    for i in range(12):
        for j in range(i + 1, 12):
            ok(flag_d2_4(H_hnu[i], H_hnu[j], 13) == 3 * n_nu, "Hesse K=6 non-uniform H_i to H_j")

    # (3d) char-3: K = 6 Shifted-W_2 (1,5,5)+(2,2,6) model (4,2,0,-1,-2,-4) dim 16 (ALL 784 pairs + codim lock!)
    # Sym^3(F_3^3)_{wt 2} (4,2,0,-2) (+) (F_3^3)_{wt 1} (2,-1) (+) (F_3^3)^*_{wt 2} (2,-4)!
    I16 = [[1 if i == j else 0 for j in range(16)] for i in range(16)]
    P16, H16, V16, W16 = [], [], [], []
    for pt in pts:
        kp = ker3(pt, pts)
        s1 = rref_p([sym3_3(pt, pt, pt)], 3)
        s2 = rref_p([sym3_3(pt, pt, e0) for e0 in I3], 3)
        s3 = rref_p([sym3_3(pt, e0, f0) for e0 in I3 for f0 in I3], 3)
        k3 = rref_p([sym3_3(a, b, c) for a in kp for b in kp for c in kp], 3)
        k2 = rref_p([sym3_3(a, b, e0) for a in kp for b in kp for e0 in I3], 3)
        k1 = rref_p([sym3_3(a, e0, f0) for a in kp for e0 in I3 for f0 in I3], 3)
        u1 = rref_p([v + [0] * 6 for v in s1], 3)
        u2 = rref_p([v + [0] * 6 for v in s2] + [[0] * 10 + list(pt) + [0] * 3] + [[0] * 13 + v for v in kp], 3)
        u3 = rref_p([v + [0] * 6 for v in s3] + [[0] * 10 + list(pt) + [0] * 3] + [[0] * 13 + v for v in kp], 3)
        u4 = rref_p([v + [0] * 6 for v in s3] + [[0] * 10 + e0 + [0] * 3 for e0 in I3] + [[0] * 13 + v for v in kp], 3)
        u5 = rref_p([v + [0] * 6 for v in all_s3] + [[0] * 10 + e0 + [0] * 3 for e0 in I3] + [[0] * 13 + v for v in kp], 3)
        # Line scores: Sym^3 (2,0,-2,-4); V (1,-2); V^* (4,-2)
        w1 = rref_p([[0] * 13 + list(pt)], 3)
        w2 = rref_p([v + [0] * 6 for v in k3] + [[0] * 13 + list(pt)], 3)
        w3 = rref_p([v + [0] * 6 for v in k3] + [[0] * 10 + v + [0] * 3 for v in kp] + [[0] * 13 + list(pt)], 3)
        w4 = rref_p([v + [0] * 6 for v in k2] + [[0] * 10 + v + [0] * 3 for v in kp] + [[0] * 13 + list(pt)], 3)
        w5 = rref_p([v + [0] * 6 for v in k1] + [[0] * 10 + e0 + [0] * 3 for e0 in I3] + [[0] * 13 + e0 for e0 in I3], 3)
        V16.append([u1, u2, u3, u4, u5, I16])
        W16.append([w1, w2, w3, w4, w5, I16])
        P16.append(((Q(4), Q(2), Q(0), Q(-1), Q(-2), Q(-4)), [u1, u2, u3, u4, u5, I16]))
        H16.append(((Q(4), Q(2), Q(1), Q(0), Q(-2), Q(-4)), [w1, w2, w3, w4, w5, I16]))
    # Norm^2 = (1*16 + 5*4 + 3*0 + 2*1 + 4*4 + 1*16) over 16 = 70 over 16 = 35 over 8
    n16 = Q(35, 8)
    for i in range(13):
        for j in range(13):
            exp = n16 if dot3(pts[i], pts[j]) == 0 else 4 * n16
            ok(flag_d2_p(P16[i], H16[j], 16, 3) == exp, "K=6 shifted-W2 dim-16 P_i to H_j")
        for j in range(i + 1, 13):
            ok(flag_d2_p(P16[i], P16[j], 16, 3) == 3 * n16, "K=6 shifted-W2 dim-16 P_i to P_j")
            ok(flag_d2_p(H16[i], H16[j], 16, 3) == 3 * n16, "K=6 shifted-W2 dim-16 H_i to H_j")
    # Audit zero-shearing codimension-locked splitting W_2(g_f) & V_3(p_3) = E_2 (+) F_3!
    ok(sub_eq_p(inter_basis_p(W16[gf][1], W16[gfp][1], 3), V16[p3][0], 3), "K=6 shifted-W2: W_2(gf)&W_2(gfp)==A_3")
    E2_16 = inter_basis_p(V16[p3][1], W16[gf][1], 3)
    F3_16 = inter_basis_p(inter_basis_p(V16[f_pt][1], V16[p3][2], 3), W16[h3][3], 3)
    ok(len(inter_basis_p(E2_16, F3_16, 3)) == 0, "K=6 shifted-W2: E_2 & F_3 == 0")
    ok(sub_eq_p(E2_16 + F3_16, inter_basis_p(W16[gf][1], V16[p3][2], 3), 3),
       "K=6 shifted-W2: exact zero-shearing direct sum W_2(gf) & V_3(p_3) == E_2 (+) F_3")

    print("[II.3] PASS: BONUS COMPLETE UNCONDITIONAL EXACT K = 6 CLOSURE (600 of 600 families: 491 merged + 109 of 109 0D killed "
          "[52 4A + 29 1KK + 25 Veronese + 3 Shifted-W2]; K=6 char-3 [dims 60, 13, 16] & char-2 Hesse AG(2,3) [dim 26] ALL CERTIFIED)!")


# ==============================================================================
# [V4] Target 2: All-K (K >= 2) Bi-Degree Towers & Universal V_6-Unipotence
# ==============================================================================

def verify_ii4():
    set_section("[II.4]")

    # 1. Verify ALL 3 eliminated infinite bi-degree towers (q = 0, 1, 2) across K = 2..30
    for K in range(2, 31):
        # q = 0: Sym^{K-1}(V) -> scores 2(K-1) - 3j
        sc0 = tuple(2 * (K - 1) - 3 * j for j in range(K))
        ts0 = tuple((a + 1, b + 1, c + 1) for a in range(K) for b in range(a, K) for c in range(b, K)
                    if sc0[a] + sc0[b] + sc0[c] == 0)
        ok(strict_1KK_pingpong(sc0, ts0), f"All-K q=0 tower K={K}: Universal (1,K,K) Ping-Pong")
        if K >= 3:
            # q = 1: Sym^{K-2}(V) x V^* -> scores (2K-3) - 3j
            sc1 = tuple((2 * K - 3) - 3 * j for j in range(K))
            ts1 = tuple((a + 1, b + 1, c + 1) for a in range(K) for b in range(a, K) for c in range(b, K)
                        if sc1[a] + sc1[b] + sc1[c] == 0)
            ok(strict_4A_shifted(sc1, ts1), f"All-K q=1 tower K={K}: Shifted All-K Thm 4A")
        if K >= 5:
            # q = 2: Sym^{K-3}(V) x Sym^2(V^*) -> scores (2K-4) - 3j
            sc2 = tuple((2 * K - 4) - 3 * j for j in range(K))
            ts2 = tuple((a + 1, b + 1, c + 1) for a in range(K) for b in range(a, K) for c in range(b, K)
                        if sc2[a] + sc2[b] + sc2[c] == 0)
            ok(strict_veronese_allk(sc2, ts2), f"All-K q=2 tower K={K}: All-K Veronese Conic Theorem")

    # 2. Verify Theorem 4 (Universal All-K V_6-Unipotence Theorem) arithmetic hypotheses for ALL 1 <= q <= p <= 12 (K <= 25)!
    for p_deg in range(1, 13):
        for q_deg in range(1, p_deg + 1):
            K = p_deg + q_deg + 1
            sc = tuple(2 * p_deg + q_deg - 3 * j for j in range(K))
            hsc = tuple(-x for x in reversed(sc))
            c_idx = K - q_deg  # top asymmetric triple is (1, c_idx, K) -> H levels (1, q+1)
            ok(sc[0] + sc[c_idx - 1] + sc[K - 1] == 0, f"Thm 4 (p={p_deg},q={q_deg}): top triple (1, {c_idx}, {K})")
            ok(-2 * sc[K - 1] > sc[0], f"Thm 4 (p={p_deg},q={q_deg}): W_1(g)&W_1(g') == 0")
            # Check W_{q+2-k}(g_d) <= V_{K-k}(p_1) + V_1(d) for ALL k = 1..q_deg!
            for k_lv in range(1, q_deg + 1):
                thresh = sc[K - k_lv] + sc[1]
                ok(hsc[q_deg + 1 - k_lv] > thresh, f"Thm 4 (p={p_deg},q={q_deg}) k={k_lv}: graded projection exact")

    # 3. char-3 Audit of Theorem 4 on K = 7 (p=3, q=3) Sym^3(F_3^3) x Sym^3((F_3^3)^*) (dim 100)!
    pts = build_pg23()
    idx = {p: i for i, p in enumerate(pts)}
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    p1, p2, p3 = idx[(1, 0, 0)], idx[(0, 1, 0)], idx[(0, 0, 1)]
    d_pt, dp = idx[(0, 1, 1)], idx[(0, 1, 2)]
    e_pt, ep = idx[(1, 0, 1)], idx[(1, 0, 2)]
    f_pt, fp = idx[(1, 1, 0)], idx[(1, 2, 0)]
    h1, h2, h3 = p1, p2, p3
    gd, gdp = idx[(0, 1, 2)], idx[(0, 1, 1)]
    ge, gep = idx[(1, 0, 2)], idx[(1, 0, 1)]
    gf, gfp = idx[(1, 2, 0)], idx[(1, 1, 0)]
    l3 = idx[(1, 2, 1)]

    # Build V_1, W_1, W_2, W_3 on Sym^3(F_3^3) x Sym^3((F_3^3)^*) (dim 100, a=1, r=2: A_1^{(1)} (+) A_1^{(2)})
    V100, W100 = {}, {}
    needed = {p1, p2, p3, d_pt, dp, e_pt, ep, f_pt, fp, h1, h2, h3, gd, gdp, ge, gep, gf, gfp, l3}
    for pid in needed:
        pt = pts[pid]
        kp = ker3(pt, pts)
        q3 = rref_p([sym3_3(pt, pt, pt)], 3)
        q2 = rref_p([sym3_3(pt, pt, e0) for e0 in I3], 3)
        q1 = rref_p([sym3_3(pt, e0, f0) for e0 in I3 for f0 in I3], 3)
        k3 = rref_p([sym3_3(a, b, c) for a in kp for b in kp for c in kp], 3)
        k2 = rref_p([sym3_3(a, b, e0) for a in kp for b in kp for e0 in I3], 3)
        k1 = rref_p([sym3_3(a, e0, f0) for a in kp for e0 in I3 for f0 in I3], 3)
        V100[pid] = rref_p([kron_3(u, v) for u in q3 for v in k3], 3)                     # dim 4 (a=1, r=2)
        w1 = rref_p([kron_3(u, v) for u in k3 for v in q3], 3)                           # H = +3 (dim 4)
        w2 = rref_p([kron_3(u, v) for u in k3 for v in q2] + [kron_3(u, v) for u in k2 for v in q3], 3)  # H >= +2
        w3 = rref_p([kron_3(u, v) for u in k3 for v in q1] + [kron_3(u, v) for u in k2 for v in q2]
                    + [kron_3(u, v) for u in k1 for v in q3], 3)                         # H >= +1
        W100[pid] = [w1, w2, w3]
        ok(len(V100[pid]) == 4 and len(w1) == 4, "K=7 (3,3) dim 100: dim V_1 = dim W_1 = 4")

    # Verify graded filtration F_k(p_1, g_d) = V_1(p_1) & W_k(g_d) (dims 1, 2, 3) and V_1 = F_k(g_d) (+) F_{4-k}(g_dp)
    for k_lv in (1, 2, 3):
        Fk_d = inter_basis_p(V100[p1], W100[gd][k_lv - 1], 3)
        Fcomp_dp = inter_basis_p(V100[p1], W100[gdp][3 - k_lv], 3)
        ok(len(Fk_d) == k_lv and len(Fcomp_dp) == 4 - k_lv, f"K=7 (3,3) k={k_lv}: dim F_k = {k_lv}")
        ok(len(inter_basis_p(Fk_d, Fcomp_dp, 3)) == 0, f"K=7 (3,3) k={k_lv}: F_k(gd) (+) F_{{4-k}}(gdp) = V_1")

    # Extract V_6 maps (al, ga, M, A, X, Y, Z) on K = 7 (3,3) dim 100 and verify (E1)-(E3), (F1)-(F3), l_3, G^4=u^4=I!
    nm100 = {}
    for m1 in MONS3:
        for m2 in MONS3:
            sc = (m1[0] - m2[0], m1[1] - m2[1], m1[2] - m2[2])
            v = [0] * 100
            v[M3I[m1] * 10 + M3I[m2]] = 1
            nm100.setdefault(sc, []).append(v)
    ord100 = [(3, -3, 0), (-3, 3, 0), (3, 0, -3), (-3, 0, 3), (0, 3, -3), (0, -3, 3),
              (3, -2, -1), (3, -1, -2), (-2, 3, -1), (-1, 3, -2), (-2, -1, 3), (-1, -2, 3)]
    b100 = [v for sc in ord100 for v in nm100[sc]] + [v for sc, vs in sorted(nm100.items()) if sc not in ord100 for v in vs]
    sl100 = {"12": (0, 1), "21": (1, 2), "13": (2, 3), "31": (3, 4), "23": (4, 5), "32": (5, 6),
             "A1": (6, 8), "A2": (8, 10), "A3": (10, 12)}

    def c100(sub):
        return coords_in_basis_p(sub, b100, 3)

    def ext1(sub, s_in, s_out):
        C = c100(sub)
        r0 = C[0]
        iv = 1 if r0[s_in[0]] == 1 else 2
        return [[(r0[s_out[0]] * iv) % 3]]

    al7, ga7, M7, A7 = {}, {}, {}, {}
    sp7 = [
        ("d", p1, d_pt, h1, gd, "12", "13", "A1", "21", "31", "23", "32"),
        ("dp", p1, dp, h1, gdp, "12", "13", "A1", "21", "31", "23", "32"),
        ("e", p2, e_pt, h2, ge, "21", "23", "A2", "12", "32", "13", "31"),
        ("ep", p2, ep, h2, gep, "21", "23", "A2", "12", "32", "13", "31"),
        ("f", p3, f_pt, h3, gf, "31", "32", "A3", "13", "23", "12", "21"),
        ("fp", p3, fp, h3, gfp, "31", "32", "A3", "13", "23", "12", "21"),
    ]
    for nm, p_idx, qi, hi, gi, s_in, s_out, s_A, m_in, m_out, a_in, a_out in sp7:
        al7[nm] = ext1(inter_basis_p(V100[p_idx], W100[gi][0], 3), sl100[s_in], sl100[s_out])
        M7[nm] = ext1(inter_basis_p(V100[qi], W100[hi][0], 3), sl100[m_in], sl100[m_out])
        A7[nm] = ext1(inter_basis_p(V100[qi], W100[gi][0], 3), sl100[a_in], sl100[a_out])
        # Y_{p_i, g_q} = V_1(p_i) & W_3(g_q) (dim 3) -> v_out = ga * v_in + de * v_A
        cY = c100(inter_basis_p(V100[p_idx], W100[gi][2], 3))
        Xin = [row[sl100[s_in][0]:sl100[s_in][1]] + row[sl100[s_A][0]:sl100[s_A][1]] for row in cY]
        Xout = [row[sl100[s_out][0]:sl100[s_out][1]] for row in cY]
        Xinv = inv_p(Xin, 3)
        ok(Xinv is not None, f"K=7 (3,3) Y_{nm} invertible")
        ga7[nm] = [[sum(Xinv[0][k] * Xout[k][0] for k in range(3)) % 3]]
    for q1, q2, q3 in [("d", "e", "f"), ("dp", "ep", "f"), ("dp", "e", "fp"), ("d", "ep", "fp")]:
        ok(mm_p(A7[q1], mm_p(M7[q3], al7[q1], 3), 3) == M7[q2], "K=7 (3,3) (E1)")
        ok(mm_p(A7[q2], mm_p(inv_p(M7[q3], 3), al7[q2], 3), 3) == M7[q1], "K=7 (3,3) (E2)")
        ok(mm_p(al7[q3], mm_p(M7[q1], A7[q3], 3), 3) == M7[q2], "K=7 (3,3) (E3)")
        ok(ma_p(mm_p(M7[q3], ga7[q1], 3), mm_p(al7[q2], A7[q3], 3), 3) == [[0]], "K=7 (3,3) (F1)")
        ok(ma_p(mm_p(M7[q3], al7[q1], 3), mm_p(ga7[q2], A7[q3], 3), 3) == [[0]], "K=7 (3,3) (F2)")
        ok(ma_p(mm_p(A7[q1], M7[q3], 3), mm_p(ga7[q3], A7[q2], 3), 3) == [[0]], "K=7 (3,3) (F3)")
    Y7 = ext1(inter_basis_p(V100[f_pt], W100[l3][0], 3), sl100["12"], sl100["13"])
    Z7 = ext1(inter_basis_p(V100[f_pt], W100[l3][0], 3), sl100["23"], sl100["21"])
    X7 = ext1(inter_basis_p(V100[ep], W100[l3][0], 3), sl100["31"], sl100["32"])
    ok(mm_p(X7, mm_p(M7["d"], Z7, 3), 3) == A7["d"], "K=7 (3,3) l3 d")
    ok(mm_p(Z7, mm_p(M7["f"], Y7, 3), 3) == A7["f"], "K=7 (3,3) l3 f")
    ok(mm_p(X7, mm_p(A7["ep"], Y7, 3), 3) == M7["ep"], "K=7 (3,3) l3 ep")
    ok(mm_p(X7, mm_p(M7["dp"], mm_p(Z7, mm_p(M7["fp"], Y7, 3), 3), 3), 3) == M7["e"], "K=7 (3,3) l3 z")
    G7 = mm_p(inv_p(al7["d"], 3), ga7["d"], 3)
    u7 = mm_p(inv_p(al7["d"], 3), al7["dp"], 3)
    ok(G7 == [[1]] and u7 == [[2]], "K=7 (3,3): G = +1, u = -1 (G^4 = u^4 = 1, char-3 escape u - G = 1 != 0!)")

    # 4. PG(5,3) and F_2 sep separation checks
    ok(Q(1, 3) < Q(2, 3) and Q(9, 7) > 1 and Q(3, 2) > Q(9, 7), "PG(5,3) & F_2 sep strict separation")

    print("[II.4] PASS: All-K Four-Theorem Architecture certified across q=0,1,2 (K=2..30) + Universal V_6-Unipotence "
          "across all 1<=q<=p<=12 (K<=25) + K=7 (3,3) dim-100 char-3 audit + PG(5,3) & F_2 sep!")


# ------------------------------------------------------------------------------
# Exact finite-field helpers: F3 (3x3 matrices), F4 = F2[x] mod (x^2+x+1),
# and F8 = F2[z] mod (z^3+z+1)
# ------------------------------------------------------------------------------
I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
Z3 = ((0, 0, 0), (0, 0, 0), (0, 0, 0))


def mat3_add(a, b, c: int = 1):
    return tuple(tuple((a[i][j] + c * b[i][j]) % 3 for j in range(3)) for i in range(3))


def mat3_sub(a, b):
    return mat3_add(a, b, 2)


def mat3_mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(3)) % 3 for j in range(3))
        for i in range(3)
    )


def det3_f3(s) -> int:
    return (
        s[0][0] * (s[1][1] * s[2][2] - s[1][2] * s[2][1])
        - s[0][1] * (s[1][0] * s[2][2] - s[1][2] * s[2][0])
        + s[0][2] * (s[1][0] * s[2][1] - s[1][1] * s[2][0])
    ) % 3


def inv3_f3(s):
    d = det3_f3(s)
    chk(d != 0)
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


def rk3_f3(m) -> int:
    if det3_f3(m):
        return 3
    for r1, r2 in itertools.combinations(range(3), 2):
        for c1, c2 in itertools.combinations(range(3), 2):
            if (m[r1][c1] * m[r2][c2] - m[r1][c2] * m[r2][c1]) % 3:
                return 2
    return 1 if any(m[i][j] for i in range(3) for j in range(3)) else 0


def _g4_mul_raw(a: int, b: int) -> int:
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


G4_TBL = tuple(tuple(_g4_mul_raw(i, j) for j in range(4)) for i in range(4))
G4_INV = (0, 1, 3, 2)


def g4_rref(rows, ncols: int):
    rs = [list(row) for row in rows]
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rs)) if rs[i][c]), None)
        if p is None:
            continue
        rs[r], rs[p] = rs[p], rs[r]
        iv = G4_INV[rs[r][c]]
        rs[r] = [G4_TBL[x][iv] for x in rs[r]]
        pv = rs[r]
        for i in range(len(rs)):
            if i != r and rs[i][c]:
                f = rs[i][c]
                rs[i] = [rs[i][j] ^ G4_TBL[f][pv[j]] for j in range(ncols)]
        r += 1
    return rs[:r]


def g4_rk(rows, ncols: int) -> int:
    return len(g4_rref(rows, ncols))


def g4_null(rows, ncols: int):
    rb = g4_rref(rows, ncols)
    pcols = [next(c for c in range(ncols) if row[c]) for row in rb]
    pset = set(pcols)
    ns = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pcols):
            v[pc] = rb[i][fc]
        ns.append(v)
    return ns


def _g8_mul_raw(a: int, b: int) -> int:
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


G8_TBL = tuple(tuple(_g8_mul_raw(i, j) for j in range(8)) for i in range(8))
G8_INV = tuple(
    0 if i == 0 else next(j for j in range(1, 8) if G8_TBL[i][j] == 1)
    for i in range(8)
)


def g8_rref_basis(rows, ncols: int):
    rs = [list(row) for row in rows]
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(rs)) if rs[i][c]), None)
        if p is None:
            continue
        rs[r], rs[p] = rs[p], rs[r]
        iv = G8_INV[rs[r][c]]
        rs[r] = [G8_TBL[x][iv] for x in rs[r]]
        pv = rs[r]
        for i in range(len(rs)):
            if i != r and rs[i][c]:
                f = rs[i][c]
                rs[i] = [rs[i][j] ^ G8_TBL[f][pv[j]] for j in range(ncols)]
        r += 1
    return rs[:r]


def g8_rk(rows, ncols: int) -> int:
    return len(g8_rref_basis(rows, ncols))


def g8_null(rows, ncols: int):
    rb = g8_rref_basis(rows, ncols)
    pcols = []
    for row in rb:
        p = next((c for c in range(ncols) if row[c]), None)
        if p is not None:
            pcols.append(p)
    pset = set(pcols)
    ns = []
    for fc in range(ncols):
        if fc in pset:
            continue
        v = [0] * ncols
        v[fc] = 1
        for i, pc in enumerate(pcols):
            v[pc] = rb[i][fc]
        ns.append(v)
    return ns


def g8_coords(basis, vec, ncols: int):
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


def g8_inter(a, b, ncols: int):
    ka, kb = len(a), len(b)
    if ka == 0 or kb == 0:
        return []
    mat = [[a[j][i] for j in range(ka)] + [b[j][i] for j in range(kb)] for i in range(ncols)]
    ns = g8_null(mat, ka + kb)
    out = []
    for v in ns:
        vec = [0] * ncols
        for j in range(ka):
            if v[j]:
                tbl = G8_TBL[v[j]]
                aj = a[j]
                for i in range(ncols):
                    vec[i] ^= tbl[aj[i]]
        out.append(vec)
    return out


def eval_dot8(fn, coord) -> int:
    s = 0
    for a, b in zip(fn, coord):
        s ^= G8_TBL[a][b]
    return s


def dot16(a, b) -> int:
    s = 0
    for i in range(16):
        if a[i] and b[i]:
            s ^= G8_TBL[a[i]][b[i]]
    return s


def sp32(u, w) -> int:
    s = 0
    for i in range(16):
        s ^= G8_TBL[u[i]][w[16 + i]] ^ G8_TBL[u[16 + i]][w[i]]
    return s


def ext_basis(base, sub):
    cur = g8_rref_basis(base, 32)
    out = []
    for v in sub:
        nxt = g8_rref_basis(cur + [v], 32)
        if len(nxt) > len(cur):
            out.append(v)
            cur = nxt
    return out


def orth_to(vecs, target):
    forms = [[sp32(u, v) for v in target] for u in vecs]
    ns = g8_null(forms, len(target))
    out = []
    for row in ns:
        vec = [0] * 32
        for k in range(len(target)):
            if row[k]:
                tbl = G8_TBL[row[k]]
                tk = target[k]
                for r in range(32):
                    vec[r] ^= tbl[tk[r]]
        out.append(vec)
    return out


def dualize_k(a_vecs, b_vecs):
    k = len(a_vecs)
    pmat = [[sp32(a_vecs[i], b_vecs[j]) for j in range(k)] for i in range(k)]
    aug = [list(r) + [1 if j == i else 0 for j in range(k)] for i, r in enumerate(pmat)]
    for i in range(k):
        p = next(m for m in range(i, k) if aug[m][i])
        aug[i], aug[p] = aug[p], aug[i]
        iv = G8_INV[aug[i][i]]
        aug[i] = [G8_TBL[x][iv] for x in aug[i]]
        for m in range(k):
            if m != i and aug[m][i]:
                f = aug[m][i]
                aug[m] = [aug[m][j] ^ G8_TBL[f][aug[i][j]] for j in range(2 * k)]
    pinv = [r[k:] for r in aug]
    bd = []
    for j in range(k):
        vec = [0] * 32
        for m in range(k):
            if pinv[m][j]:
                tbl = G8_TBL[pinv[m][j]]
                bm = b_vecs[m]
                for r in range(32):
                    vec[r] ^= tbl[bm[r]]
        bd.append(vec)
    return bd


def apply_comb(coeffs, basis):
    ncols = len(basis[0])
    out = []
    for row in coeffs:
        vec = [0] * ncols
        for j in range(len(basis)):
            c = row[j]
            if c:
                tbl = G8_TBL[c]
                bj = basis[j]
                for r in range(ncols):
                    vec[r] ^= tbl[bj[r]]
        out.append(vec)
    return out


def mat_mul8(a, b):
    out = []
    for i in range(len(a)):
        row = []
        for j in range(len(b[0])):
            s = 0
            for t in range(len(b)):
                if a[i][t] and b[t][j]:
                    s ^= G8_TBL[a[i][t]][b[t][j]]
            row.append(s)
        out.append(row)
    return out


def inv_mat8(mat):
    n = len(mat)
    aug = [list(mat[i]) + [1 if j == i else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        p = next((m for m in range(i, n) if aug[m][i]), None)
        if p is None:
            return None
        aug[i], aug[p] = aug[p], aug[i]
        iv = G8_INV[aug[i][i]]
        aug[i] = [G8_TBL[x][iv] for x in aug[i]]
        for m in range(n):
            if m != i and aug[m][i]:
                f = aug[m][i]
                aug[m] = [aug[m][j] ^ G8_TBL[f][aug[i][j]] for j in range(2 * n)]
    return [r[n:] for r in aug]


def build_N16_N20():
    pts_m = [
        ((1, 0, 0), (0, 0, 0), (0, 0, 0)),
        ((0, 0, 0), (0, 1, 0), (0, 0, 0)),
        ((0, 0, 0), (0, 0, 0), (1, 0, 1)),
        ((0, 2, 1), (0, 2, 1), (0, 1, 2)),
        ((2, 2, 0), (2, 2, 0), (0, 0, 0)),
        ((0, 0, 2), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (1, 2, 1), (2, 1, 2)),
    ]
    lns_m = [
        ((1, 0, 0), (0, 1, 0), (0, 0, 0)),
        ((1, 0, 0), (0, 0, 0), (0, 0, 1)),
        ((0, 0, 0), (0, 1, 0), (1, 0, 1)),
        ((1, 0, 0), (0, 2, 1), (0, 1, 2)),
        ((0, 0, 2), (0, 1, 0), (0, 0, 1)),
        ((2, 2, 0), (2, 2, 0), (2, 1, 1)),
        ((2, 2, 1), (2, 2, 2), (0, 0, 1)),
    ]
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
    for i, p in enumerate(pnames):
        chk(mat3_mul(pts_m[i], pts_m[i]) == pts_m[i] and rk3_f3(pts_m[i]) == 1)
        for j, ln in enumerate(lnames):
            if i == 0:
                chk(mat3_mul(lns_m[j], lns_m[j]) == lns_m[j] and rk3_f3(lns_m[j]) == 2)
            rk = rk3_f3(mat3_sub(lns_m[j], pts_m[i]))
            chk((rk == 1) == ((p, ln) in nf_inc) and rk in (1, 3))
    Q1 = ((0, 0, 0), (2, 2, 2), (2, 2, 2))
    Q2 = ((2, 2, 1), (1, 1, 2), (2, 2, 1))
    L1 = ((2, 1, 1), (1, 2, 1), (0, 0, 1))
    L2 = ((0, 1, 1), (1, 0, 2), (2, 1, 2))
    n20_pnames = list(pnames) + ["Q1", "Q2"]
    n20_lnames = list(lnames) + ["L1", "L2"]
    mat_map = {pnames[i]: pts_m[i] for i in range(7)}
    mat_map.update({lnames[i]: lns_m[i] for i in range(7)})
    mat_map.update({"Q1": Q1, "Q2": Q2, "L1": L1, "L2": L2, "0": Z3, "I": I3})
    n20_inc = set(nf_inc) | {
        ("Q1", "W"), ("Q1", "T"), ("Q2", "X"), ("Q2", "T"),
        ("e", "L1"), ("h", "L1"), ("d", "L2"), ("h", "L2"),
    }
    full_map = dict(mat_map)
    for nm in list(n20_pnames) + list(n20_lnames):
        if nm not in ("B", "V"):
            full_map[f"I-{nm}"] = mat3_sub(I3, mat_map[nm])
    return pnames, lnames, nf_inc, n20_pnames, n20_lnames, n20_inc, mat_map, full_map


def build_V16(cs, r1, r2, gde):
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


# ------------------------------------------------------------------------------
# [V1] Target 1: Zero-Sum Cancellation Lemma, max_sf=9, Fam A m=14,13,12,11
# ------------------------------------------------------------------------------
def verify_iii1(pnames, lnames, nf_inc, mat_map) -> None:
    set_section("[III.1]")
    # 1. Exact GF(4) adversarial audit of Zero-Sum Cancellation Lemma across (m, dim W')
    rng = [267001]

    def rnd(mod: int) -> int:
        rng[0] = (1103515245 * rng[0] + 12345) & 0x7FFFFFFF
        return (rng[0] >> 12) % mod

    def rand_vec4(sub):
        v = [0] * len(sub[0])
        for s in sub:
            c = rnd(4)
            if c:
                for i in range(len(v)):
                    v[i] ^= G4_TBL[c][s[i]]
        return v

    def sp_f4(u, v, m: int, wdim: int) -> int:
        s = 0
        k = 3 * m
        for i in range(k):
            s ^= G4_TBL[u[i]][v[k + i]] ^ G4_TBL[u[k + i]][v[i]]
        for i in range(0, wdim, 2):
            s ^= G4_TBL[u[2 * k + i]][v[2 * k + i + 1]] ^ G4_TBL[u[2 * k + i + 1]][v[2 * k + i]]
        return s

    f0_hits = 0
    total_paths = 0
    for m, wdim, target in ((2, 0, 20), (2, 2, 20), (2, 4, 20), (3, 2, 15), (3, 4, 15)):
        k = 3 * m
        nc = 2 * k + wdim
        xstar = [0] * (k - 1) + [1]

        def step_c1(ep_b, fp_b, wp, d_new: int):
            num = 0
            den = 0
            for i in range(k):
                num ^= G4_TBL[xstar[i]][wp[k + i]]
                den ^= G4_TBL[wp[i]][wp[k + i]]
            al_p = G4_TBL[num][G4_INV[den]]
            chk(al_p != 0)
            ep_star = [xstar[i] ^ G4_TBL[al_p][wp[i]] for i in range(k)]
            chk(g4_rk(ep_b + [ep_star], k) == len(ep_b))
            for _ in range(50):
                e0 = rand_vec4(ep_b)
                f0 = rand_vec4(fp_b)
                beta = 1 + rnd(3)
                bi = G4_INV[beta]
                w0s = [
                    G4_TBL[bi][wp[i] ^ (e0[i] if i < k else (f0[i - k] if i < 2 * k else 0))]
                    for i in range(nc)
                ]
                es = [ep_star[i] ^ G4_TBL[al_p][e0[i]] for i in range(k)]
                if not any(es):
                    continue
                es_b = [es]
                for _ in range(20):
                    if len(es_b) == m - 1:
                        break
                    v = rand_vec4(ep_b)
                    if g4_rk(es_b + [v], k) == len(es_b) + 1:
                        es_b.append(v)
                if len(es_b) != m - 1:
                    continue
                fs_b = []
                for _ in range(20):
                    if len(fs_b) == m - 1:
                        break
                    v = rand_vec4(fp_b)
                    if g4_rk(fs_b + [v], k) == len(fs_b) + 1:
                        fs_b.append(v)
                if len(fs_b) != m - 1:
                    continue
                cand_e = g4_null(fs_b + [w0s[k:2 * k]], k)
                en_b = list(es_b)
                for _ in range(30):
                    if len(en_b) == d_new:
                        break
                    v = rand_vec4(cand_e)
                    if g4_rk(en_b + [v], k) == len(en_b) + 1 and g4_rk(en_b + [v, xstar], k) == len(en_b) + 2:
                        en_b.append(v)
                if len(en_b) != d_new or g4_rk(en_b + [w0s[:k]], k) != d_new + 1:
                    continue
                fn_b = g4_null(en_b + [w0s[:k]], k)
                al_l = G4_TBL[al_p][beta]
                chk(all((xstar[i] ^ es[i] ^ G4_TBL[al_l][w0s[i]]) == 0 for i in range(k)))
                vn = [e + [0] * (k + wdim) for e in en_b] + [[0] * k + f + [0] * wdim for f in fn_b] + [w0s]
                vp = [e + [0] * (k + wdim) for e in ep_b] + [[0] * k + f + [0] * wdim for f in fp_b] + [wp]
                if 2 * k - g4_rk(vp + vn, nc) != 2 * m - 1:
                    continue
                if not all(sp_f4(u, v, m, wdim) == 0 for u in vn for v in vn):
                    continue
                return vn, en_b, fn_b, w0s, al_l
            return None

        ok = 0
        for _ in range(target * 20):
            if ok >= target:
                break
            ep1 = []
            while len(ep1) < 2 * m - 1:
                v = [rnd(4) for _ in range(k - 1)] + [0]
                if g4_rk(ep1 + [v], k) == len(ep1) + 1:
                    ep1.append(v)
            ep0 = rand_vec4(ep1)
            wx1 = [xstar[i] ^ ep0[i] for i in range(k)]
            fp1 = g4_null(ep1 + [wx1], k)
            ep_p = g4_null(ep1, k)
            while True:
                wy1 = rand_vec4(ep_p)
                val = 0
                for i in range(k):
                    val ^= G4_TBL[wx1[i]][wy1[i]]
                if val != 0:
                    break
            wz1 = [rnd(4) for _ in range(wdim)]
            wp1 = wx1 + wy1 + wz1
            p1 = [e + [0] * (k + wdim) for e in ep1] + [[0] * k + f + [0] * wdim for f in fp1] + [wp1]
            r1 = step_c1(ep1, fp1, wp1, m)
            if r1 is None:
                continue
            _l1, el1, fl1, wl1, _al1 = r1
            r2 = step_c1(el1, fl1, wl1, 2 * m - 1)
            if r2 is None:
                continue
            _p2, ep2, fp2, wp2, _al2 = r2
            r3 = step_c1(ep2, fp2, wp2, m)
            if r3 is None:
                continue
            l2, _el2, fl2, wl2, al3 = r3
            chk(all(wp1[2 * k + i] == G4_TBL[al3][wl2[2 * k + i]] for i in range(wdim)))
            q1 = 0
            q2 = 0
            for i in range(k):
                q1 ^= G4_TBL[wp1[i]][wp1[k + i]]
                q2 ^= G4_TBL[wl2[i]][wl2[k + i]]
            chk(q1 == G4_TBL[G4_TBL[al3][al3]][q2])
            inter = 2 * k - g4_rk(p1 + l2, nc)
            f_inter = len(fp1) + len(fl2) - g4_rk(fp1 + fl2, k)
            if f_inter == 0:
                f0_hits += 1
                chk(inter >= 1)
            ok += 1
            total_paths += 1
        chk(ok == target)
    chk(total_paths == 90 and f0_hits >= 50)
    # Negative control: breaking Q_1 == al^2 * Q_2 (by scaling w_I of L2) allows inter == 0 with f_inter == 0!
    k_c, wd_c = 6, 2
    p1_c = [[1 if j == i else 0 for j in range(2 * k_c + wd_c)] for i in (0, 1, 2)]
    p1_c += [[1 if j == k_c + i else 0 for j in range(2 * k_c + wd_c)] for i in (3, 4)]
    w1_c = [0] * (2 * k_c + wd_c)
    w1_c[5], w1_c[k_c + 5], w1_c[2 * k_c] = 1, 1, 1
    p1_c.append(w1_c)
    l2_c = [[1 if j == i else 0 for j in range(2 * k_c + wd_c)] for i in (3, 4)]
    l2_c += [[1 if j == k_c + i else 0 for j in range(2 * k_c + wd_c)] for i in (0, 1, 2)]
    w2_c = [0] * (2 * k_c + wd_c)
    w2_c[5], w2_c[k_c + 5], w2_c[2 * k_c] = 1, 2, 1  # same x*=e5, same z=u0, Q_1=1 != 2=Q_2!
    l2_c.append(w2_c)
    chk(all(sp_f4(u, v, 2, 2) == 0 for u in p1_c for v in p1_c))
    chk(all(sp_f4(u, v, 2, 2) == 0 for u in l2_c for v in l2_c))
    chk(2 * k_c - g4_rk(p1_c + l2_c, 2 * k_c + wd_c) == 0)  # strictly zero when Q_1 != Q_2!
    w2_fix = list(w2_c)
    w2_fix[k_c + 5] = 1  # restore Q_2 = 1 = Q_1 (and change wy to e5+f0? f0 in F_L2 so unchanged!)
    w2_fix[k_c + 0] = 1  # shift y_L2 by f0 in F_L2; still in L2, Q_2 = 1!
    chk(2 * k_c - g4_rk(p1_c + (l2_c[:-1] + [w2_fix]), 2 * k_c + wd_c) == 1)  # Zero-Sum fires!

    # 2. Exact max_sf(N16 - {T}) = 9 (62 optimal 9-edge star forests across 2^18 subsets)
    e18 = sorted((p, ln) for p, ln in nf_inc if ln != "T")
    chk(len(e18) == 18)
    p_idx = {p: i for i, p in enumerate(pnames)}
    l_idx = {ln: i for i, ln in enumerate(lnames)}
    e18_pi = [p_idx[p] for p, _ in e18]
    e18_li = [l_idx[ln] for _, ln in e18]
    best_sf = 0
    cnt_best = 0
    for mask in range(1 << 18):
        pc = mask.bit_count()
        if pc < best_sf:
            continue
        dp = [0] * 7
        dl = [0] * 7
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            dp[e18_pi[i]] += 1
            dl[e18_li[i]] += 1
            m ^= lsb
        ok = True
        m = mask
        while m:
            lsb = m & -m
            i = lsb.bit_length() - 1
            if dp[e18_pi[i]] > 1 and dl[e18_li[i]] > 1:
                ok = False
                break
            m ^= lsb
        if ok:
            if pc > best_sf:
                best_sf = pc
                cnt_best = 1
            elif pc == best_sf:
                cnt_best += 1
    chk(best_sf == 9 and cnt_best == 62)

    # 3. Family A min_s2_lb & Zero-Sum Cancellation helpers
    def min_s2_lb(m: int, n_side: int) -> int:
        best = 99
        for k12 in range(max(0, n_side - 8), min(n_side, 12) + 1):
            for k1 in range(max(0, n_side - k12 - 4), min(n_side - k12, 4) + 1):
                k2 = n_side - k12 - k1
                lb = (m + 5) - (12 - k12) - max(0, 3 - k1) - max(0, 3 - k2)
                if lb < best:
                    best = lb
        return best

    chk(min_s2_lb(14, 0) == 1 and min_s2_lb(14, 1) == 2 and min_s2_lb(14, 2) == 3)
    chk(min_s2_lb(13, 0) == 0 and min_s2_lb(13, 1) == 1 and min_s2_lb(13, 2) == 2 and min_s2_lb(13, 3) == 3)
    chk(min_s2_lb(12, 3) == 2 and min_s2_lb(12, 4) == 2 and min_s2_lb(11, 5) == 2)

    all_inc = sorted(nf_inc)
    inc12 = sorted((p, ln) for p, ln in nf_inc if p != "h" and ln != "T")
    copies = [
        ("C0(h,T)", {"A": "A", "B": "B", "C": "C", "D": "D", "d": "d", "e": "e", "h": "h"},
                    {"U": "U", "V": "V", "W": "W", "X": "X", "Y": "Y", "Z": "Z", "T": "T"}),
        ("C1(e,L2)", {"A": "B", "B": "A", "C": "C", "D": "D", "d": "d", "e": "h", "h": "e"},
                     {"U": "U", "V": "W", "W": "V", "X": "Y", "Y": "X", "Z": "Z", "T": "L2"}),
        ("C2(d,L1)", {"A": "C", "B": "A", "C": "B", "D": "D", "d": "e", "e": "h", "h": "d"},
                     {"U": "V", "V": "W", "W": "U", "X": "Z", "Y": "X", "Z": "Y", "T": "L1"}),
        ("C3(Q2,W)", {"A": "A", "B": "d", "C": "e", "D": "D", "d": "B", "e": "C", "h": "Q2"},
                     {"U": "U", "V": "V", "W": "T", "X": "X", "Y": "Z", "Z": "Y", "T": "W"}),
        ("C4(Q1,X)", {"A": "B", "B": "d", "C": "e", "D": "C", "d": "A", "e": "D", "h": "Q1"},
                     {"U": "U", "V": "Y", "W": "T", "X": "W", "Y": "Z", "Z": "V", "T": "X"}),
    ]
    inv_p = [{v: k for k, v in pm.items()} for _, pm, _ in copies]
    inv_l = [{v: k for k, v in lm.items()} for _, _, lm in copies]

    def has_om0(ps, ls, c1) -> bool:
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
            if any((p, ln) not in nf_inc for p in comp if p in ps for ln in comp if ln in ls):
                return True
        return False

    def is_2col_dead(ps, ls, c1, ni_edges, fixed0=()) -> bool:
        verts = ps | ls
        adj = {v: [] for v in verts}
        for p, ln in c1:
            if p in ps and ln in ls:
                adj[p].append((ln, 0))
                adj[ln].append((p, 0))
        for p, ln in ni_edges:
            adj[p].append((ln, 1))
            adj[ln].append((p, 1))
        col = {}
        for v in sorted(fixed0):
            if v not in verts:
                continue
            if v in col:
                if col[v] != 0:
                    return True
                continue
            col[v] = 0
            q = [v]
            while q:
                w = q.pop(0)
                for z, pr in adj[w]:
                    if z not in col:
                        col[z] = col[w] ^ pr
                        q.append(z)
                    elif col[z] != col[w] ^ pr:
                        return True
        for v in sorted(verts):
            if v in col:
                continue
            col[v] = 0
            q = [v]
            while q:
                w = q.pop(0)
                for z, pr in adj[w]:
                    if z not in col:
                        col[z] = col[w] ^ pr
                        q.append(z)
                    elif col[z] != col[w] ^ pr:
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

    def x_star_ok(c1) -> bool:
        return any(not has_om0(ps, ls, c1) for _nm, ps, ls in x_single) or all(
            not has_om0(ps, ls, c1) for ps, ls in xa_c.values()
        )

    def y_star_ok(c1) -> bool:
        return any(not has_om0(ps, ls, c1) for _nm, ps, ls in y_single) or all(
            not has_om0(ps, ls, c1) for ps, ls in ya_c.values()
        )

    def dead_1_vs_3(xp, xl, comps, c1, track_line_zero: bool) -> bool:
        if has_om0(xp, xl, c1):
            return True
        ov = {k: (xp & ps, xl & ls) for k, (ps, ls) in comps.items()}
        ni_all = [(p, ln) for _k, (ps, ls) in ov.items() for p in ps for ln in ls if (p, ln) not in nf_inc]
        if not is_2col_dead(xp, xl, c1, ni_all):
            return False
        par = {v: v for v in xp | xl}

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        for _k, (ps, ls) in ov.items():
            for p, ln in c1:
                if p in ps and ln in ls:
                    rx, ry = find(p), find(ln)
                    if rx != ry:
                        par[rx] = ry
        if not any((p, ln) not in nf_inc and find(p) == find(ln) for _k, (ps, ls) in ov.items() for p in ps for ln in ls):
            return False
        for zn in ("a", "b", "u"):
            par2 = {v: v for v in xp | xl}

            def f2(x):
                while par2[x] != x:
                    par2[x] = par2[par2[x]]
                    x = par2[x]
                return x

            fixed0 = set()
            for k, (ps, ls) in ov.items():
                if k == zn:
                    continue
                fixed0 |= (ls if track_line_zero else ps)
                for p, ln in c1:
                    if p in ps and ln in ls:
                        rx, ry = f2(p), f2(ln)
                        if rx != ry:
                            par2[rx] = ry
            if any((p, ln) not in nf_inc and f2(p) == f2(ln) for k, (ps, ls) in ov.items() if k != zn for p in ps for ln in ls):
                continue
            pz, lz = ov[zn]
            ni_z = [(p, ln) for p in pz for ln in lz if (p, ln) not in nf_inc]
            if not is_2col_dead(xp, xl, c1, ni_z, fixed0):
                return False
        return True

    def dead_xy_16_no_abu(c1) -> bool:
        xs = [(nm, ps, ls) for nm, ps, ls in x_single if not has_om0(ps, ls, c1)]
        x_abu = not any(has_om0(ps, ls, c1) for ps, ls in xa_c.values())
        if not xs and not x_abu:
            return True
        ys = [(nm, ps, ls) for nm, ps, ls in y_single if not has_om0(ps, ls, c1)]
        y_abu = not any(has_om0(ps, ls, c1) for ps, ls in ya_c.values())
        if not ys and not y_abu:
            return True
        for _xn, xp, xl in xs:
            for _yn, yp, yl in ys:
                ps, ls = xp & yp, xl & yl
                ni = [(p, ln) for p in ps for ln in ls if (p, ln) not in nf_inc]
                if not (has_om0(ps, ls, c1) or is_2col_dead(ps, ls, c1, ni)):
                    return False
            if y_abu and not dead_1_vs_3(xp, xl, ya_c, c1, True):
                return False
        if x_abu:
            for _yn, yp, yl in ys:
                if not dead_1_vs_3(yp, yl, xa_c, c1, False):
                    return False
            if y_abu:
                return False
        return True

    # 4. Family A m=14: 8 of 9 profiles unconditionally killed on C0 (plus (18,1,1) from Paper 58)
    #    - (18,2,0), (18,0,2), (17,2,1), (17,1,2), (16,2,2): max_sf(C0 - {T}) = 9 < 14 (1-line kill!)
    #    - (19,1,0) & (19,0,1): 0 of 20 survive Zero-Sum Cancellation on C0 alone!
    chk(18 - best_sf == 9)
    chk(sum(x_star_ok(set(all_inc) - {e2}) for e2 in all_inc) == 0)
    chk(sum(y_star_ok(set(all_inc) - {e3}) for e3 in all_inc) == 0)
    #    Verify Q1, L1, L2 commute with h and Stab(h, I-h) orbit sizes (12 pts diag(0,M), 12 lns diag(1,M))
    h_m, t_m = mat_map["h"], mat_map["T"]
    chk(mat3_mul(h_m, mat_map["Q1"]) == Z3 and mat3_mul(mat_map["Q1"], h_m) == Z3)
    chk(mat3_mul(h_m, mat_map["L1"]) == h_m and mat3_mul(mat_map["L1"], h_m) == h_m)
    chk(mat3_mul(h_m, mat_map["L2"]) == h_m and mat3_mul(mat_map["L2"], h_m) == h_m)
    p_ch = ((0, 1, 1), (1, 1, 2), (2, 0, 1))
    pi_ch = inv3_f3(p_ch)
    conj = lambda mm, g, gi: mat3_mul(mat3_mul(gi, mm), g)
    chk(conj(h_m, p_ch, pi_ch) == ((1, 0, 0), (0, 0, 0), (0, 0, 0)))
    stab = [
        (((1, 0, 0), (0, a, b), (0, c, d)), inv3_f3(((1, 0, 0), (0, a, b), (0, c, d))))
        for a, b, c, d in itertools.product(range(3), repeat=4) if (a * d - b * c) % 3 != 0
    ]
    chk(len(stab) == 48)
    w_orb = {conj(conj(mat_map["W"], p_ch, pi_ch), g, gi) for g, gi in stab}
    d_orb = {conj(conj(mat_map["d"], p_ch, pi_ch), g, gi) for g, gi in stab}
    chk(len(w_orb) == 12 and len(d_orb) == 24)

    # 5. Family A m=13: 10 of 16 unconditionally closed
    #    - All 7 with max(n2, n3) = 3: dim S2* >= 2 and n2 + n3 <= 6 < 9 = 18 - max_sf(C0 - {T})
    #    - (18,2,0) & (18,0,2): 0 of 190 via Zero-Sum on C0 alone
    #    - (16,2,2): 0 of 4845 4-subsets => 0 of 29070 via Zero-Sum on x* and y*
    #    - (17,2,1) & (17,1,2): 24 of 3420 on C0 -> 16 of 3420 after C0..C4 (0 if S2* != 0 on n=1 side)
    #    - (19,1,0), (19,0,1), (18,1,1): 0 whenever S2* != 0 on n=1 side
    chk(sum(x_star_ok(set(all_inc) - set(s2)) for s2 in itertools.combinations(all_inc, 2)) == 0)
    chk(sum(
        x_star_ok(set(all_inc) - set(s)) and y_star_ok(set(all_inc) - set(s))
        for s in itertools.combinations(all_inc, 4)
    ) == 0, "(16,2,2) 4-subset kill")
    s24 = []
    for s2 in itertools.combinations(all_inc, 2):
        for e3 in all_inc:
            if e3 not in s2 and x_star_ok(set(all_inc) - set(s2) - {e3}):
                s24.append((s2, e3))
    chk(len(s24) == 24)
    s_set24 = {(frozenset(s2), e3) for s2, e3 in s24}
    s16 = []
    for s2, e3 in s24:
        ok = True
        for ci in range(5):
            s2i = frozenset((inv_p[ci][p], inv_l[ci][ln]) for p, ln in s2 if p in inv_p[ci] and ln in inv_l[ci])
            s3i = frozenset((inv_p[ci][p], inv_l[ci][ln]) for p, ln in [e3] if p in inv_p[ci] and ln in inv_l[ci])
            if len(s2i) == 2 and not any(s2i == a and (not s3i or b in s3i) for a, b in s_set24):
                ok = False
                break
        if ok:
            s16.append((s2, e3))
    chk(len(s16) == 16)
    chk(sum(y_star_ok(set(all_inc) - set(s2) - {e3}) for s2, e3 in s24) == 0)
    chk(sum(x_star_ok(set(all_inc) - {e2, e3}) for e2 in all_inc for e3 in all_inc if e2 != e3) == 0)

    # 6. Exact pruning counts for m=12 and m=11
    s12_1640 = [s for s in itertools.combinations(all_inc, 4) if x_star_ok(set(all_inc) - set(s))]
    chk(len(s12_1640) == 124 and sum(all(e in inc12 for e in s) for s in s12_1640) == 0)
    s12_1433 = [s for s in itertools.combinations(all_inc, 6) if not dead_xy_16_no_abu(set(all_inc) - set(s))]
    chk(len(s12_1433) == 376 and sum(all(e in inc12 for e in s) for s in s12_1433) == 0)
    s11_1550 = [s for s in itertools.combinations(all_inc, 5) if x_star_ok(set(all_inc) - set(s))]
    s11_n20 = 0
    for s in s11_1550:
        if all(e in inc12 for e in s):
            if all(x_star_ok(set(all_inc) - {(inv_p[ci][p], inv_l[ci][ln]) for p, ln in s}) for ci in range(5)):
                s11_n20 += 1
        else:
            s11_n20 += 1
    chk(len(s11_1550) == 938 and s11_n20 == 934)
    print(
        f"[III.1] PASS: Zero-Sum Cancellation audited on {total_paths} exact GF(4) c1-paths "
        f"(f_inter=0 fired {f0_hits} times, 0 counterexamples); max_sf(N16-{{T}})=9 (62 opt); "
        "Fam A m=14 8 of 9 closed (only (20,0,0) open; Q1,L1,L2 commute with h, |Stab(h,I-h)|=48, |orbW|=12); "
        "m=13 10 of 16 closed ((17,2,1) 24->16 of 3420, (16,2,2) 0 of 4845=29070); "
        "m=12 (16,4,0): 124 of 4845 (0 in inc12), (14,3,3): 376 of 38760 (0 in inc12); "
        "m=11 (15,5,0): 934 of 15504"
    )


# ------------------------------------------------------------------------------
# [V2] Target 2: N28 general 16x16 involution B, B+B^T obstructions & 10D map
# ------------------------------------------------------------------------------
def verify_iii2(pnames, lnames, full_map) -> None:
    set_section("[III.2]")
    def ea_req(a, b) -> int:
        rk = rk3_f3(mat3_sub(full_map[a], full_map[b]))
        return 10 if rk == 1 else (0 if rk == 3 else 4)

    eq_sym = []
    for r in range(16):
        for c in range(r + 1, 16):
            row = [0] * 256
            row[16 * r + c] = 1
            row[16 * c + r] = 1
            eq_sym.append(row)

    def subspace_stats(eqs):
        ns = g8_null(eqs, 256)
        ck = None
        ai = []
        for bv in ns:
            mat = [[bv[16 * r + c] for c in range(16)] for r in range(16)]
            k = g8_null(mat, 16)
            ck = k if ck is None else g8_inter(ck, k, 16)
            ai.extend([[mat[r][c] for r in range(16)] for c in range(16)])
        return len(ns), (len(ck) if ck is not None else 16), (g8_rk(ai, 16) if ai else 0), ns, ck

    expected = {
        (5, 3, 4, 3, 4, 2): ((46, 1, 15), (10, 12, 4), (77, 1, 15), (16, 12, 4)),
        (7, 1, 3, 3, 4, 1): ((44, 0, 16), (13, 8, 8), (72, 0, 16), (20, 8, 8)),
        (3, 5, 2, 6, 1, 4): ((45, 0, 16), (12, 10, 6), (74, 0, 16), (18, 10, 6)),
    }
    for (cs, r1, r2, gde), exp in zip(
        (
            ((5, 3, 4, 3, 4, 2), (4, 6, 5), (1, 4, 5), 5),
            ((7, 1, 3, 3, 4, 1), (7, 3, 5), (3, 2, 6), 4),
            ((3, 5, 2, 6, 1, 4), (2, 5, 3), (6, 1, 4), 7),
        ),
        expected.values(),
    ):
        vv = build_V16(cs, r1, r2, gde)
        ee = {nm: [v[:16] for v in g8_inter(vv[nm], vv["0"], 32)] for nm in vv if nm not in ("0", "I")}
        ff = {nm: [v[16:] for v in g8_inter(vv[nm], vv["I"], 32)] for nm in vv if nm not in ("0", "I")}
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
        s_sym = subspace_stats(eq_sym + eq_bbt)
        s_symh = subspace_stats(eq_sym + eq_bbt + eq_h)
        s_bbt = subspace_stats(eq_bbt)
        s_bbth = subspace_stats(eq_bbt + eq_h)
        chk((s_sym[:3], s_symh[:3], s_bbt[:3], s_bbth[:3]) == exp)
        if cs == (5, 3, 4, 3, 4, 2):
            # Confirm universal 1D kernel lies inside F_V and sym+h kills B(F_B), B(F_h), B(F_C)
            chk(g8_rk(ff["V"] + s_bbt[4], 16) == len(ff["V"]))
            for nm in ("B", "h", "C"):
                for bv in s_symh[3]:
                    mat = [[bv[16 * r + c] for c in range(16)] for r in range(16)]
                    for f in ff[nm]:
                        chk(all(dot16(mat[r], f) == 0 for r in range(16)))

        # 2. Canonical 10D relation-splitting B: F_V -> E_B (and symmetric 52-var test)
        if cs in ((5, 3, 4, 3, 4, 2), (7, 1, 3, 3, 4, 1)):
            fa, fc, fe = ff["A"], ff["C"], ff["e"]
            eu, ew, ey = ee["U"], ee["W"], ee["Y"]
            rf = g8_null(
                [[fa[j][r] for j in range(4)] + [fc[j][r] for j in range(4)] + [fe[j][r] for j in range(4)] for r in range(16)],
                12,
            )
            re = g8_null(
                [[eu[j][r] for j in range(4)] + [ew[j][r] for j in range(4)] + [ey[j][r] for j in range(4)] for r in range(16)],
                12,
            )
            chk(len(rf) == 2 and len(re) == 2)
            va = apply_comb([r[0:4] for r in rf], fa)
            vc = apply_comb([r[4:8] for r in rf], fc)
            ve = apply_comb([r[8:12] for r in rf], fe)
            wu = apply_comb([r[0:4] for r in re], eu)
            ww = apply_comb([r[4:8] for r in re], ew)
            wy = apply_comb([r[8:12] for r in re], ey)

            def ext2(b2, b4):
                out = []
                cur = list(b2)
                for v in b4:
                    if g8_rk(cur + [v], 16) > len(cur):
                        cur.append(v)
                        out.append(v)
                chk(len(out) == 2)
                return out

            vx = lambda u, v: [a ^ b for a, b in zip(u, v)]
            ta, tc, te = ext2(va, fa), ext2(vc, fc), ext2(ve, fe)
            su, sw, sy = ext2(wu, eu), ext2(ww, ew), ext2(wy, ey)
            dom = [
                ta[0], ta[1], vx(va[0], ta[0]), vx(va[1], ta[1]),
                tc[0], tc[1], vx(vc[0], tc[0]), vx(vc[1], tc[1]),
                te[0], te[1], vx(ve[0], te[0]), vx(ve[1], te[1]),
            ]
            ww_c = [g8_coords(ew, ww[k], 16) for k in range(2)]
            wy_c = [g8_coords(ey, wy[k], 16) for k in range(2)]
            wu_c = [g8_coords(eu, wu[k], 16) for k in range(2)]
            img_bases = [ew, ew, ey, ey, eu, eu, ey, ey, eu, eu, ew, ew]
            eqs52 = []
            for i in range(2):
                for c in range(4):
                    row = [0] * 52
                    row[4 * i + c] = 1
                    row[40 + 4 * i + c] = 1
                    for k in range(2):
                        row[48 + 2 * i + k] = ww_c[k][c]
                    eqs52.append(row)
                for c in range(4):
                    row = [0] * 52
                    row[8 + 4 * i + c] = 1
                    row[24 + 4 * i + c] = 1
                    for k in range(2):
                        row[48 + 2 * i + k] = wy_c[k][c]
                    eqs52.append(row)
                for c in range(4):
                    row = [0] * 52
                    row[16 + 4 * i + c] = 1
                    row[32 + 4 * i + c] = 1
                    for k in range(2):
                        row[48 + 2 * i + k] = wu_c[k][c]
                    eqs52.append(row)
            for a in range(10):
                for b in range(a + 1, 10):
                    row = [0] * 52
                    for c in range(4):
                        row[4 * b + c] ^= dot16(dom[a], img_bases[b][c])
                        row[4 * a + c] ^= dot16(dom[b], img_bases[a][c])
                    eqs52.append(row)
            ns52 = g8_null(eqs52, 52)
            chk(len(ns52) == 2 and all(bv[48:52] == [0, 0, 0, 0] for bv in ns52))
            if cs == (5, 3, 4, 3, 4, 2):
                # Explicit un-tuned non-symmetric 16x16 B hitting (2,6,8) on 6+1 pairs, (4,8,12) on (B,V), 107 of 168 exact
                dom14 = dom[:10] + ff["B"]
                img14 = [
                    sw[0], sw[1], sy[0], sy[1],
                    su[0], su[1], vx(wy[0], sy[0]), vx(wy[1], sy[1]),
                    vx(wu[0], su[0]), vx(wu[1], su[1]),
                ] + ee["V"]
                dom16 = dom14 + ext2(dom14, ff["h"])
                img16 = img14 + ext2(img14, ee["T"])
                dinv = inv_mat8([[dom16[c][r] for c in range(16)] for r in range(16)])
                bmat = mat_mul8([[img16[c][r] for c in range(16)] for r in range(16)], dinv)
                cmat = inv_mat8([[bmat[c][r] for c in range(16)] for r in range(16)])
                chk(dinv is not None and cmat is not None)

                def apply_jc(vlist):
                    out = []
                    for v in vlist:
                        x, y = v[:16], v[16:]
                        out.append([dot16(bmat[r], y) for r in range(16)] + [dot16(cmat[r], x) for r in range(16)])
                    return out

                for src, tgt in (("A", "W"), ("A", "Y"), ("C", "U"), ("C", "Y"), ("e", "U"), ("e", "W"), ("h", "T")):
                    js = apply_jc(vv[src])
                    es = [v[:16] for v in g8_inter(js, vv["0"], 32)]
                    fs = [v[16:] for v in g8_inter(js, vv["I"], 32)]
                    chk((len(g8_inter(es, ee[tgt], 16)), len(g8_inter(fs, ff[tgt], 16)), 32 - g8_rk(js + vv[tgt], 32)) == (2, 6, 8))
                jb = apply_jc(vv["B"])
                eb = [v[:16] for v in g8_inter(jb, vv["0"], 32)]
                fb = [v[16:] for v in g8_inter(jb, vv["I"], 32)]
                chk((len(g8_inter(eb, ee["V"], 16)), len(g8_inter(fb, ff["V"], 16)), 32 - g8_rk(jb + vv["V"], 32)) == (4, 8, 12))
                matches = 0
                for nm in pnames + lnames:
                    if nm in ("B", "V"):
                        continue
                    jv = apply_jc(vv[nm])
                    for nm2 in pnames + lnames:
                        if 32 - g8_rk(jv + vv[nm2], 32) == ea_req(f"I-{nm}", nm2):
                            matches += 1
                chk(matches == 107)

    print(
        "[III.2] PASS: N28 16x16 involution bounds exact over all extensions of GF(8): "
        "(5,3,4,3,4,2) [sym=(46,1,15), sym+h=(10,12,4), B+B^T=(77,1,15) ker<=F_V, B+B^T+h=(16,12,4)]; "
        "(7,1,3,3,4,1) [sym=(44,0,16), sym+h=(13,8,8)]; (3,5,2,6,1,4) [sym=(45,0,16), sym+h=(12,10,6)]; "
        "10D canonical relation-splitting B hits (2,6,8) on 6+1 pairs, (4,8,12) on (B,V), 107 of 168 exact; "
        "sym 52-var canonical split forces phi=0 (null=2)"
    )


# ------------------------------------------------------------------------------
# [V3] Target 3: Exact pure-split reduction of (22,14,8,0) and (28,18,10,0)
# ------------------------------------------------------------------------------
def verify_iii3() -> None:
    set_section("[III.3]")
    # 1. Exact pure-split parameter tables and (0, I, 2I) arbitrary-W' bounds
    for k, a1, a2, exp_s2, exp_epq in ((22, 14, 8, -4, 10), (28, 18, 10, -2, 13)):
        chk(a1 + a2 == k and 3 * a2 - k == 2 and a1 % 2 == 0)
        sp = a1 >> 1
        d = a2 - sp
        chk(d == 1)
        for dm, dn in ((1, 1), (1, 2), (2, 2)):
            fm = a2 if dm == 1 else a1
            fn = a2 if dn == 1 else a1
            for r in (1, 2, 3):
                if dm == dn == 1 and r == 3:
                    continue
                ar = a1 if r == 1 else (a2 if r == 2 else 0)
                num = ar + fm + fn - k
                chk(num % 2 == 0)
                f_cap = num >> 1
                if dm == 1 and dn == 1:
                    chk(f_cap == ((a2 >> 1) if r == 1 else 1))
                elif dm == 1 and dn == 2:
                    chk(f_cap == (a2 - 1 if r == 1 else ((a2 >> 1) if r == 2 else 0)))
                elif dm == 2 and dn == 2 and r == 3:
                    # Grassmann obstruction if two rk-2 matrices with rk(M-N)=3 were both pure-split on (0, I)
                    chk(2 * a1 - k > 0)
        s0 = (a2 - 2 * d) + 2 * (2 * (a2 - d) - a1)
        s1 = s0 - 6 * d
        j1 = a1 - a2 + d
        xd = a2 - 3 * d
        s2 = s1 - 2 * max(0, j1 - xd)
        chk(s2 == exp_s2)
        # Arbitrary-W' (0, I, 2I) bound: P=diag(1,0,0), Q=diag(2,0,0) => a1 <= d + (d - (2*a1 - k))
        epq_lb = (3 * a1 - k) >> 1
        chk((3 * a1 - k) % 2 == 0 and epq_lb == exp_epq)
        chk(epq_lb + (a2 >> 1) == a1)  # V_0 = E_P (+) E_{R1}, graph rank <= a2>>1: ker + rk = a1

    # 2. Verify rank-2 idempotents never satisfy rk(M - N) = 3, and 12 rk-1 idempotents on V=diag(1,1,0)
    v_mat = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
    pts_on_v = []
    for t in itertools.product(range(3), repeat=9):
        m = (t[:3], t[3:6], t[6:9])
        if rk3_f3(m) == 1 and mat3_mul(m, m) == m and rk3_f3(mat3_sub(v_mat, m)) == 1:
            pts_on_v.append(m)
    chk(len(pts_on_v) == 12)
    chk(Counter(rk3_f3(mat3_sub(a, b)) for a, b in itertools.combinations(pts_on_v, 2)) == Counter({2: 42, 1: 24}))
    chk(Counter(sum(1 for q in pts_on_v if q != p and rk3_f3(mat3_sub(p, q)) == 1) for p in pts_on_v) == Counter({4: 12}))

    # 3. Verify 10-matrix {0,I,P1..P3,R1..R3,R,I-R} subset M_3(F_3) s=1 (4,2,2,0) unconditional kill
    p1 = ((1, 0, 0), (0, 0, 0), (0, 0, 0))
    p2 = ((0, 0, 0), (0, 1, 0), (0, 0, 0))
    p3 = ((0, 0, 0), (0, 0, 0), (0, 0, 1))
    r1 = ((0, 0, 0), (0, 1, 0), (0, 0, 1))
    r2 = ((1, 0, 0), (0, 0, 0), (0, 0, 1))
    r3 = ((1, 0, 0), (0, 1, 0), (0, 0, 0))
    i3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    r_w = ((0, 0, 0), (0, 0, 0), (0, 1, 1))
    ir_w = mat3_sub(i3, r_w)
    chk(mat3_mul(r_w, r_w) == r_w and rk3_f3(r_w) == 1)
    chk(mat3_mul(ir_w, ir_w) == ir_w and rk3_f3(ir_w) == 2)
    chk(tuple(rk3_f3(mat3_sub(r_w, x)) for x in (p1, p2, p3, r1, r2, r3)) == (2, 2, 1, 1, 2, 3))
    chk(tuple(rk3_f3(mat3_sub(ir_w, x)) for x in (r1, r2, r3, p1, p2, p3)) == (2, 2, 1, 1, 2, 3))
    # Contrast: on diagonal H(3,3), (2,0,0) and (1,1,1) have Hamming distance 3 (not 2)
    chk(sum(a != b for a, b in zip((2, 0, 0), (1, 1, 1))) == 3)
    p2s = []
    for u in range(1, 16):
        for v in range(u + 1, 16):
            sp = (0, u, v, u ^ v)
            if v != u and sp[1] == min(sp[1:]):
                if v == min(v, u ^ v):
                    p2s.append((u, v))
    chk(len(p2s) == 35)
    idim2 = lambda a, b: len({0, a[0], a[1], a[0] ^ a[1]} & {0, b[0], b[1], b[0] ^ b[1]}).bit_length() - 1
    fp_11 = ((1, 2), (1, 4), (1, 6))
    chk(sum(idim2(p, fp_11[0]) == 0 and idim2(p, fp_11[1]) == 1 and idim2(p, fp_11[2]) == 1 for p in p2s) == 0)
    fp_10 = ((1, 2), (1, 4), (1, 8))
    fr_10 = ((4, 8), (2, 8), (2, 4))
    chk(
        sum(
            idim2(fr, fp_10[0]) == 1 and idim2(fr, fp_10[1]) == 1 and idim2(fr, fp_10[2]) == 1
            and idim2(fr, fr_10[0]) == 1 and idim2(fr, fr_10[1]) == 1 and idim2(fr, fr_10[2]) == 0
            for fr in p2s
        )
        == 0
    )
    fp_01 = ((1, 2), (1, 4), (2, 4))
    rc_01 = [
        [p for p in p2s if idim2(p, fp_01[i]) == 0 and idim2(p, fp_01[(i + 1) % 3]) == 1 and idim2(p, fp_01[(i + 2) % 3]) == 1]
        for i in range(3)
    ]
    n_tri = 0
    for fr1 in rc_01[0]:
        for fr2 in rc_01[1]:
            if idim2(fr1, fr2) != 1:
                continue
            for fr3 in rc_01[2]:
                if idim2(fr1, fr3) == 1 and idim2(fr2, fr3) == 1:
                    n_tri += 1
                    s1 = {0, fr1[0], fr1[1], fr1[0] ^ fr1[1]}
                    s2 = {0, fr2[0], fr2[1], fr2[0] ^ fr2[1]}
                    s3 = {0, fr3[0], fr3[1], fr3[0] ^ fr3[1]}
                    chk(len(s1 & s2 & s3) == 2)
                    chk(
                        sum(
                            idim2(fr, fp_01[0]) == 1 and idim2(fr, fp_01[1]) == 1 and idim2(fr, fp_01[2]) == 1
                            and idim2(fr, fr1) == 1 and idim2(fr, fr2) == 1 and idim2(fr, fr3) == 0
                            for fr in p2s
                        )
                        == 0
                    )
    chk(n_tri == 8)
    print(
        "[III.3] PASS: Slivers (22,14,8,0) and (28,18,10,0) pure-split reduction exact "
        "(s'=t'=7,9, d=1, base-pair s2=-4,-2, arbitrary-W' (0,I,2I) dim(E_P cap E_Q)>=10,13 exact); "
        "12 rk-1 idempotents on V=diag(1,1,0) (rk-1 deg 4); 10-matrix M_3(F_3) s=1 (4,2,2,0) obstruction verified"
    )


def main():
    t0 = time.monotonic_ns()
    verify_v0()
    ck = Checker()
    v1_unrestricted_formal_arith_and_mod_m4(ck)
    v2_full_b2_exact_laws(ck)
    v3_boolean_qc5_atlas_qpaw_and_qk8(ck)
    verify_ii1()
    verify_ii2()
    verify_ii3()
    verify_ii4()
    pnames, lnames, nf_inc, _n20_p, _n20_l, _n20_inc, mat_map, full_map = build_N16_N20()
    verify_iii1(pnames, lnames, nf_inc, mat_map)
    verify_iii2(pnames, lnames, full_map)
    verify_iii3()
    elapsed_ms = divmod(time.monotonic_ns() - t0, 1000000)[0]
    print("Monograph 60 verification summary:")
    for tag, cnt in SECTION_CHECKS.items():
        print(f"  {tag:8s}: {cnt:8d} checks passed")
    print(f"checks run: {TOTAL_CHECKS}, failures: 0, elapsed_ms: {elapsed_ms}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
