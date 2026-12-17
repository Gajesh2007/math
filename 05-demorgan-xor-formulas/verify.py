#!/usr/bin/env python3
"""verify.py -- exact, zero-float verifier for the paper

    "Quadratic-Scale Lower Bounds and Sharp Small-Formula Bounds for
     De Morgan Formulas over Affine Parities"

Every finite certificate, exact rational inequality, explicit construction and
exhaustive census used in the paper is re-checked here.  Only the Python
standard library is used and all arithmetic is exact: int, fractions.Fraction
and Boolean / GF(2) bit operations.  An AST self-audit at start-up rejects
float and complex literals, true division '/', the calls float(), complex(),
round() and pow(), negative literal exponents, float-valued functions of the
math, random and time modules, and float-valued random generators.

Usage:   python3 -B -W error verify.py     (exit status 0 iff every check passes)
"""

import ast
import itertools
import random
import sys
import time
from fractions import Fraction as Fr
from math import comb, gcd, isqrt

N_CHECKS = [0]
FAILURES = []


def check(cond, msg):
    N_CHECKS[0] += 1
    if not cond:
        FAILURES.append(msg)
        print("    FAIL: " + msg)


def info(msg):
    print("    " + msg)


def header(title):
    print("== " + title)


# ---------------------------------------------------------------------------
# 0. AST self-audit (zero-float policy)
# ---------------------------------------------------------------------------

BANNED_CALLS = {"float", "complex", "round", "pow", "eval", "exec"}
BANNED_MODULE_ATTRS = {
    "math": {"log", "log2", "log10", "log1p", "sqrt", "cbrt", "exp", "exp2", "expm1",
             "pow", "fsum", "sin", "cos", "tan", "asin", "acos", "atan", "atan2",
             "hypot", "ceil", "floor", "fabs", "fmod", "frexp", "ldexp", "modf",
             "trunc", "e", "pi", "tau", "inf", "nan", "dist", "erf", "erfc", "gamma",
             "lgamma", "radians", "degrees", "copysign", "isclose"},
    "time": {"time", "perf_counter", "monotonic", "process_time", "thread_time"},
    "random": {"random", "uniform", "gauss", "normalvariate", "lognormvariate",
               "expovariate", "vonmisesvariate", "gammavariate", "betavariate",
               "paretovariate", "weibullvariate", "triangular", "binomialvariate"},
}
BANNED_METHODS = BANNED_MODULE_ATTRS["random"]


def ast_zero_float_audit():
    with open(__file__, encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append("float/complex literal at line %d" % line)
        if isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            bad.append("true division at line %d" % line)
        if (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
                and isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub)):
            bad.append("negative literal exponent at line %d" % line)
        if isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in BANNED_CALLS:
                bad.append("call of %s() at line %d" % (fn.id, line))
            if isinstance(fn, ast.Attribute) and fn.attr in BANNED_METHODS:
                bad.append("float-valued method .%s() at line %d" % (fn.attr, line))
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.attr in BANNED_MODULE_ATTRS.get(node.value.id, ()):
                bad.append("%s.%s at line %d" % (node.value.id, node.attr, line))
        if isinstance(node, ast.ImportFrom) and node.module in BANNED_MODULE_ATTRS:
            for alias in node.names:
                if alias.name in BANNED_MODULE_ATTRS[node.module]:
                    bad.append("import of %s.%s at line %d" % (node.module, alias.name, line))
    return bad


# ---------------------------------------------------------------------------
# Exact linear algebra over Q
# ---------------------------------------------------------------------------

def mat_mul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def identity(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def mat_inv(A):
    n = len(A)
    M = [list(r) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        inv = Fr(1, M[col][col])
        M[col] = [v * inv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [a - fac * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def rank(A):
    M = [list(r) for r in A]
    rows = len(M)
    cols = len(M[0]) if rows else 0
    rk = 0
    for col in range(cols):
        piv = next((r for r in range(rk, rows) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(rows):
            if r != rk and M[r][col] != 0:
                fac = Fr(M[r][col], M[rk][col])
                M[r] = [a - fac * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk


def nullspace(A, ncols):
    """Basis (list of vectors) of {x : A x = 0} over Q."""
    M = [list(r) for r in A]
    pivcols = []
    rk = 0
    for col in range(ncols):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        inv = Fr(1, M[rk][col])
        M[rk] = [v * inv for v in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [a - fac * b for a, b in zip(M[r], M[rk])]
        pivcols.append(col)
        rk += 1
    basis = []
    for fc in [c for c in range(ncols) if c not in pivcols]:
        v = [Fr(0)] * ncols
        v[fc] = Fr(1)
        for r, pc in enumerate(pivcols):
            v[pc] = -M[r][fc]
        basis.append(v)
    return basis


def lcm_list(vals):
    out = 1
    for v in vals:
        out = out * v // gcd(out, v)
    return out


def ceil_log2(x):
    """Smallest integer k >= 0 with 2^k >= x (x a positive rational)."""
    x = Fr(x)
    k = 0
    while Fr(2) ** k < x:
        k += 1
    return k


def walsh_l1(vals, n):
    """Exact Fourier l1 norm sum_v |E_y g(y) (-1)^{v.y}| of g given on {0,1}^n (dict over ints)."""
    a = [Fr(vals[y]) for y in range(1 << n)]
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            for j in range(i, i + h):
                a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
        h *= 2
    return sum(abs(c) for c in a) * Fr(1, 1 << n)


# ---------------------------------------------------------------------------
# Part I.  Formulas, series-parallel graphs, the reflection walk
# ---------------------------------------------------------------------------
# Formula: ("leaf", id, kind, data) | ("and", F, G) | ("or", F, G).
# Leaf kinds: "lit" (var, neg) ; "par" (subset, c) = affine parity ; "and2" (a, b) = y_a AND y_b.
# Sign norms ||(-1)^leaf||_A : lit, par -> 1 ; and2 -> 2.

LEAF_NORM = {"lit": 1, "par": 1, "and2": 2}


def leaf_value(leaf, y):
    _, _, kind, data = leaf
    if kind == "lit":
        return ((y >> data[0]) & 1) ^ data[1]
    if kind == "par":
        sub, c = data
        return (sum((y >> v) & 1 for v in sub) + c) & 1
    return ((y >> data[0]) & 1) & ((y >> data[1]) & 1)


def formula_value(f, y):
    if f[0] == "leaf":
        return leaf_value(f, y)
    a, b = formula_value(f[1], y), formula_value(f[2], y)
    return (a & b) if f[0] == "and" else (a | b)


def leaves_of(f):
    return [f] if f[0] == "leaf" else leaves_of(f[1]) + leaves_of(f[2])


def rand_formula(rng, nvars, size, kind, shape, ctr):
    if size == 1:
        ctr[0] += 1
        if kind == "lit":
            data = (rng.randrange(nvars), rng.randrange(2))
        elif kind == "par":
            sub = tuple(v for v in range(nvars) if rng.randrange(2)) or (rng.randrange(nvars),)
            data = (sub, rng.randrange(2))
        else:
            a = rng.randrange(nvars)
            b = (a + 1 + rng.randrange(nvars - 1)) % nvars
            data = (a, b)
        return ("leaf", ctr[0], kind, data)
    if shape == "caterpillar":
        left = 1
    elif shape == "balanced":
        left = size // 2
    else:
        left = rng.randrange(1, size)
    op = ("and", "or")[rng.randrange(2)]
    return (op, rand_formula(rng, nvars, left, kind, shape, ctr),
            rand_formula(rng, nvars, size - left, kind, shape, ctr))


def fsize(f, delays=None):
    """Leaf count, or the sum of squared delays when delays = {leaf id: d}."""
    if f[0] == "leaf":
        return 1 if delays is None else delays[f[1]] ** 2
    return fsize(f[1], delays) + fsize(f[2], delays)


def build_graph(f, delays=None):
    """Series-parallel graph in normalised coordinates rho_e = r_e / sqrt(u_root).
    Leaf: rho = 1/d (d = delay, default 1).  Series child: rho *= u_child/u_node.
    Parallel child: rho unchanged.  Edge 0 (special) is filled in by walk_setup.
    Returns edges [(tail, head, rho, leaf)], vertex count, and terminals per node."""
    edges = [None]
    nv = [2]
    term = {}

    def key(node):
        return tuple(l[1] for l in leaves_of(node))

    def rec(node, s_, t_, mult):
        term[key(node)] = (s_, t_)
        if node[0] == "leaf":
            base = Fr(1) if delays is None else Fr(1, delays[node[1]])
            edges.append((s_, t_, base * mult, node))
            return
        u = fsize(node, delays)
        if node[0] == "and":
            mid = nv[0]
            nv[0] += 1
            rec(node[1], s_, mid, mult * Fr(fsize(node[1], delays), u))
            rec(node[2], mid, t_, mult * Fr(fsize(node[2], delays), u))
        else:
            rec(node[1], s_, t_, mult)
            rec(node[2], s_, t_, mult)
    rec(f, 0, 1, Fr(1))
    return edges, nv[0], term, key


def walk_setup(f, eta, delays=None):
    edges, nv, term, key = build_graph(f, delays)
    s = fsize(f, delays)
    edges[0] = (0, 1, Fr(4, eta), None)            # rho_0 = r_0 / sqrt(s) = 4 / eta
    E = len(edges)
    Binc = [[Fr(0)] * E for _ in range(nv)]
    for e, (t_, h_, _, _) in enumerate(edges):
        Binc[h_][e] += 1
        Binc[t_][e] -= 1
    cyc = nullspace(Binc, E)                       # columns of F span the cycle space
    F = [list(r) for r in zip(*cyc)]
    rho = [ed[2] for ed in edges]
    G = mat_mul(cyc, [[F[i][j] * rho[i] for j in range(len(cyc))] for i in range(E)])
    M = mat_mul(mat_mul(F, mat_inv(G)), cyc)       # P = Delta M Delta, Delta = diag(sqrt(rho))
    Rt = [[2 * M[i][j] * rho[j] - (1 if i == j else 0) for j in range(E)] for i in range(E)]
    den = lcm_list([x.denominator for row in Rt for x in row])
    Nint = [[int(x * den) for x in row] for row in Rt]
    return dict(edges=edges, nv=nv, term=term, key=key, s=s, rho=rho, M=M, Rt=Rt,
                den=den, Nint=Nint, E=E)


def collatz_wielandt_upper(A, iters=60):
    """Rational upper bound max_i (Av)_i / v_i >= Perron root of a nonnegative matrix A."""
    n = len(A)
    v = [Fr(1)] * n
    for _ in range(iters):
        w = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
        mx = max(w)
        v = [Fr(int(x * Fr(1 << 40, mx)) + 1, 1 << 40) for x in w]
    w = [sum(A[i][j] * v[j] for j in range(n)) for i in range(n)]
    return max(Fr(w[i], v[i]) for i in range(n))


def subtree_edge_sets(f, W):
    """Edge-index sets of all subtrees (edges numbered as in build_graph)."""
    leaf_edge = {W["edges"][e][3][1]: e for e in range(1, W["E"])}
    out = []

    def rec(node):
        if node[0] == "leaf":
            st = [leaf_edge[node[1]]]
        else:
            st = rec(node[1]) + rec(node[2])
        out.append(st)
        return st
    rec(f)
    return out


def witness(f, W, y):
    """Section-2 inductive witness: unit flow (value one) or potential (value zero)."""
    edges, term, key = W["edges"], W["term"], W["key"]
    leaf_edge = {edges[e][3][1]: e for e in range(1, W["E"])}
    if formula_value(f, y):
        flow = [Fr(0)] * W["E"]

        def fl(node):
            if node[0] == "leaf":
                flow[leaf_edge[node[1]]] = Fr(1)
            elif node[0] == "and":
                fl(node[1])
                fl(node[2])
            else:
                fl(node[1] if formula_value(node[1], y) else node[2])
        fl(f)
        return "flow", flow
    pot = {}

    def fill(node, val):
        for lf in leaves_of(node):
            e = leaf_edge[lf[1]]
            pot[edges[e][0]] = val
            pot[edges[e][1]] = val

    def assign(node, lo, hi):
        s_, t_ = term[key(node)]
        pot[s_], pot[t_] = lo, hi
        if node[0] == "leaf":
            return
        if node[0] == "or":
            assign(node[1], lo, hi)
            assign(node[2], lo, hi)
        elif not formula_value(node[1], y):
            fill(node[2], hi)
            assign(node[1], lo, hi)
        else:
            fill(node[1], lo)
            assign(node[2], lo, hi)
        pot[s_], pot[t_] = lo, hi
    assign(f, Fr(0), Fr(1))
    return "pot", pot


def int_walk_returns(Nint, den, J, T, start=0):
    """Integer numerators w_t of the returns (R~ J)^t e_start at 'start', t = 1..T (return = w_t/den^t)."""
    E = len(Nint)
    v = [int(i == start) for i in range(E)]
    out = []
    for _ in range(T):
        jv = [J[k] * v[k] for k in range(E)]
        v = [sum(Nint[i][k] * jv[k] for k in range(E)) for i in range(E)]
        out.append(v[start])
    return out


def T_of(s, eta):
    """T = ceil((2/eta) sqrt(1 + 4 s / eta)) computed exactly."""
    T = 1
    while Fr(T * T) * eta * eta < 4 * (1 + 4 * s * Fr(1, eta)):
        T += 1
    return T


def walk_tests():
    header("Part I, Secs. 3-5: graph energies, R^2 = I, rank-one cuts, Collatz-Wielandt, returns")
    rng = random.Random(20261217)
    worst_cw = Fr(0)
    worst_cw2 = Fr(0)
    worst_ret = Fr(0)
    configs = []
    for trial in range(24):
        kind = ("lit", "par", "and2")[trial % 3]
        shape = ("random", "caterpillar", "balanced")[(trial // 3) % 3]
        eta = Fr(1, 1 << (trial % 4))
        size = 1 + (trial % 6)
        nvars = 3 if kind != "lit" or trial % 2 else 2
        configs.append((kind, shape, eta, size, nvars))
    for (kind, shape, eta, size, nvars) in configs:
        f = rand_formula(rng, nvars, size, kind, shape, [0])
        W = walk_setup(f, eta)
        E, Rt, M, rho, s, den, Nint = W["E"], W["Rt"], W["M"], W["rho"], W["s"], W["den"], W["Nint"]
        check(mat_mul(Rt, Rt) == identity(E), "R~^2 = I")
        check(all(M[i][j] == M[j][i] for i in range(E) for j in range(E)), "P symmetric")
        MDM = mat_mul(mat_mul(M, [[rho[i] if i == j else Fr(0) for j in range(E)] for i in range(E)]), M)
        check(MDM == M, "P^2 = P (M diag(rho) M = M)")
        for A in subtree_edge_sets(f, W):
            Ac = [e for e in range(E) if e not in A]
            check(rank([[M[i][j] for j in Ac] for i in A]) <= 1, "rank P_{A,A^c} <= 1")
        Ks = 1 + 2 * ceil_log2(s + 1)
        absR = [[abs(x) for x in row] for row in Rt]
        cw = collatz_wielandt_upper(absR)
        check(cw <= Ks, "|| |R| || <= K_s via Collatz-Wielandt")
        worst_cw = max(worst_cw, Fr(cw, Ks))
        if s >= 2:
            worst_cw2 = max(worst_cw2, Fr(cw, Ks))
        T = T_of(s, eta)
        Bn = LEAF_NORM[kind]
        rets = {j: {} for j in range(1, 5)}
        for y in range(1 << nvars):
            val = formula_value(f, y)
            J = [1] + [1 if leaf_value(W["edges"][e][3], y) else -1 for e in range(1, E)]
            ws = int_walk_returns(Nint, den, J, T)
            num = sum(w * den ** (T - t - 1) for t, w in enumerate(ws))
            a = Fr(num, T * den ** T)
            p = 1 - 2 * a
            fval = 1 - 2 * val
            check(abs(p - fval) <= eta, "|p - f| <= eta")
            worst_ret = max(worst_ret, abs(p - fval) * Fr(1, eta))
            for j in range(1, 5):
                if j <= T:
                    rets[j][y] = Fr(ws[j - 1], den ** j)
            kindw, wit = witness(f, W, y)
            if val:
                check(all((1 - eta * Fr(1, 2)) * den ** (t + 1) <= w <= den ** (t + 1)
                          for t, w in enumerate(ws)), "value one: returns in [1 - eta/2, 1]")
                en = sum(rho[e] * wit[e] * wit[e] for e in range(1, E))
                check(en <= 1, "flow energy sum rho a^2 <= 1")
                hvec = [Fr(1)] + [-wit[e] for e in range(1, E)]
                check(all(hvec[e] == 0 or J[e] == 1 for e in range(E)), "h supported on active edges")
                Rh = [sum(Rt[i][k] * J[k] * hvec[k] for k in range(E)) for i in range(E)]
                check(Rh == hvec, "U h = h (value-one fixed vector)")
                check(1 + sum(Fr(rho[e], rho[0]) * wit[e] ** 2 for e in range(1, E)) <= 1 + eta * Fr(1, 4),
                      "||h||^2 <= 1 + eta/4")
            else:
                check(abs(a) <= eta * Fr(1, 2), "value zero: |a| <= eta/2")
                pot = wit
                check(pot[0] == 0 and pot[1] == 1, "potential terminal values")
                for e in range(1, E):
                    if J[e] == 1:
                        check(pot[W["edges"][e][0]] == pot[W["edges"][e][1]], "potential constant on active edges")
                dv = [pot[W["edges"][e][1]] - pot[W["edges"][e][0]] for e in range(E)]
                en = sum(Fr(dv[e] * dv[e], rho[e]) for e in range(1, E))
                check(en <= s, "potential energy sum (dv)^2/rho <= u")
                what = [Fr(rho[0], rho[e]) * dv[e] for e in range(E)]          # rescaled w
                check(what[0] == 1 and all(what[e] == 0 for e in range(1, E) if J[e] == 1),
                      "Pi_y w = e_0")
                Pw = [sum(M[i][k] * rho[k] * what[k] for k in range(E)) for i in range(E)]
                check(all(x == 0 for x in Pw), "P w = 0")
                Uw = [sum(Rt[i][k] * J[k] * what[k] for k in range(E)) for i in range(E)]
                Ue0 = [Rt[i][0] for i in range(E)]
                check([Uw[i] - what[i] for i in range(E)] == [2 * Ue0[i] for i in range(E)],
                      "(U - I) w = 2 U e_0 (telescoping identity)")
                check(sum(Fr(rho[0], rho[e]) * dv[e] ** 2 for e in range(E)) <= 1 + 4 * s * Fr(1, eta),
                      "||w||^2 <= 1 + 4s/eta")
        Pj = identity(E)
        for j in range(1, min(T, 4) + 1):
            Pj = mat_mul(Pj, absR)
            l1 = walsh_l1(rets[j], nvars)
            check(l1 <= Fr(Bn) ** j * Pj[0][0], "||return_j||_A <= B^j (|R|^j)_00")
            check(Pj[0][0] <= Fr(Ks) ** j, "(|R|^j)_00 <= K_s^j")
    info("formulas tested: %d (literal, affine-parity and AND leaves; random, caterpillar, balanced)" % len(configs))
    # the one-leaf graph at eta = 1: |R~| = [[3/5, 2/5], [8/5, 3/5]] has the positive eigenvector (1, 2)
    # with eigenvalue 7/5, so || |R| || = 7/5 = (7/15) K_1 exactly (|R| is symmetric and similar to |R~|)
    W1 = walk_setup(("leaf", 1, "lit", (0, 0)), Fr(1))
    A1 = [[abs(x) for x in row] for row in W1["Rt"]]
    check(A1 == [[Fr(3, 5), Fr(2, 5)], [Fr(8, 5), Fr(3, 5)]]
          and [A1[0][0] + 2 * A1[0][1], A1[1][0] + 2 * A1[1][1]] == [Fr(7, 5), Fr(14, 5)],
          "one leaf, eta = 1: || |R| || = 7/5 = (7/15) K_1 exactly (Perron vector (1, 2))")
    info("max certified || |R| || / K_s: all test formulas %s ~ %s; formulas with >= 2 leaves %s"
         % (worst_cw, dec(worst_cw), dec(worst_cw2)))
    info("max |p - f| / eta over all test inputs = %s ~ %s" % (worst_ret, dec(worst_ret)))
    check(worst_cw <= Fr(7, 15) + Fr(1, 10 ** 9), "certified ratio <= 7/15 (+ certificate slack) on the test family")
    check(worst_cw2 < Fr(2, 5), "test formulas with >= 2 leaves: certified || |R| || < (2/5) K_s")
    check(Fr(1, 2) <= worst_ret <= Fr(2, 3), "max |p - f| / eta lies in [1/2, 2/3]: the guarantee eta is not vacuous")
    return worst_cw, worst_ret


def dec(x, digits=4):
    """Decimal string of a nonnegative rational (truncated), for display only."""
    x = Fr(x)
    ip = x.numerator // x.denominator
    frac = x - ip
    s = str(ip) + "."
    for _ in range(digits):
        frac *= 10
        d = frac.numerator // frac.denominator
        s += str(d)
        frac -= d
    return s


def delayed_walk_tests():
    header("Part I, Sec. 8.1: delayed walk (orthogonality, energies, returns, condition (3), path weights)")
    rng = random.Random(7101)
    for trial in range(6):
        kind = ("lit", "and2", "par")[trial % 3]
        f = rand_formula(rng, 3, 2 + (trial % 2), kind, "random", [0])
        lv = leaves_of(f)
        s_count = len(lv)
        Ks = 1 + 2 * ceil_log2(s_count + 1)
        Bn = {lf[1]: LEAF_NORM[lf[2]] for lf in lv}
        delays = {lf[1]: ceil_log2(4 * Ks * Bn[lf[1]]) for lf in lv}      # H = 1
        eta = (Fr(1), Fr(1, 2))[trial % 2]
        W = walk_setup(f, eta, delays)
        E, Rt, rho, Mtot = W["E"], W["Rt"], W["rho"], W["s"]
        d = [1] + [delays[W["edges"][e][3][1]] for e in range(1, E)]
        coords = [(e, l) for e in range(E) for l in range(d[e])]
        ix = {c: k for k, c in enumerate(coords)}
        n_c = len(coords)
        rho_ext = [rho[e] for (e, l) in coords]

        def vmat(J, absA=None):
            V = [[Fr(0)] * n_c for _ in range(n_c)]
            for (e, l), k in ix.items():
                if l + 1 < d[e]:
                    V[ix[(e, l + 1)]][k] = Fr(1)
                else:
                    for j in range(E):
                        V[ix[(j, 0)]][k] = (J[e] * Rt[j][e]) if absA is None else abs(Rt[j][e]) * absA[e]
            return V
        T = T_of(Mtot, eta)
        rets_by_t = {}
        for y in range(8):
            val = formula_value(f, y)
            J = [1] + [1 if leaf_value(W["edges"][e][3], y) else -1 for e in range(1, E)]
            V = vmat(J)
            G = [[sum(V[r][i] * rho_ext[r] * V[r][j] for r in range(n_c)) for j in range(n_c)] for i in range(n_c)]
            check(all(G[i][j] == (rho_ext[i] if i == j else 0) for i in range(n_c) for j in range(n_c)),
                  "delayed operator V orthogonal")
            den = lcm_list([x.denominator for row in V for x in row])
            Vint = [[int(x * den) for x in row] for row in V]
            ws = int_walk_returns(Vint, den, [1] * n_c, T, start=ix[(0, 0)])
            a = Fr(sum(w * den ** (T - t - 1) for t, w in enumerate(ws)), T * den ** T)
            check(abs((1 - 2 * a) - (1 - 2 * val)) <= eta, "delayed walk |p - f| <= eta")
            for t in range(1, 8):
                rets_by_t.setdefault(t, {})[y] = Fr(ws[t - 1], den ** t)
            kindw, wit = witness(f, W, y)
            if val:
                check(sum(d[e] * rho[e] * wit[e] ** 2 for e in range(1, E)) <= 1, "delayed flow energy <= sqrt(M)")
            else:
                dv = [wit[W["edges"][e][1]] - wit[W["edges"][e][0]] for e in range(E)]
                check(sum(d[e] * Fr(dv[e] ** 2, rho[e]) for e in range(1, E)) <= Mtot,
                      "delayed potential energy <= sqrt(M)")
        Avec = [Fr(1)] + [Fr(Bn[W["edges"][e][3][1]]) for e in range(1, E)]
        check(all(Avec[e] * Fr(1, 1 << d[e]) <= Fr(1, 4 * Ks) for e in range(1, E)), "condition (3) of Sec. 8.1 with H = 1")
        Vabs = vmat(None, Avec)
        Pw = [Fr(int(k == ix[(0, 0)])) for k in range(n_c)]
        for t in range(1, 8):
            Pw = [sum(Vabs[r][k] * Pw[k] for k in range(n_c)) for r in range(n_c)]
            wt = Pw[ix[(0, 0)]]
            check(wt <= 4 * Fr(2) ** t, "return path weight at time t <= 4 * 2^(H t)")
            check(walsh_l1(rets_by_t[t], 3) <= wt, "Fourier norm of delayed return <= path weight")
    info("6 delayed-walk instances checked (literal, AND and parity leaves; eta in {1, 1/2})")


def series_tests():
    header("Part I, Sec. 7.1: one-variable formal series (81/17 < 5) and truncation")
    cj = [Fr(comb(2 * j, j), 4 ** j) for j in range(90)]
    for k in range(89):
        check(sum(cj[i] * cj[k - i] for i in range(k + 1)) == 1, "(sum_j c_j w^j)^2 = 1/(1-w), coefficient k")
        check(0 < cj[k] <= 1, "0 < c_j <= 1")
    geo = Fr(1, 1 - Fr(64, 81))
    check(geo == Fr(81, 17) and geo < 5, "sum_j (64/81)^j = 81/17 < 5")
    check(Fr(1) - Fr(7, 9) ** 2 == Fr(32, 81) and Fr(8, 9) * Fr(9, 8) == 1, "1 - (7/9)^2 = 32/81")
    rng = random.Random(6101)
    for trial in range(3):
        f = rand_formula(rng, 3, 2 + trial, "lit", "random", [0])
        W = walk_setup(f, Fr(1, 16))
        E, Rt = W["E"], W["Rt"]
        y = rng.randrange(8)
        sg = [1] + [1 if leaf_value(W["edges"][e][3], y) else -1 for e in range(1, E)]
        xs = [Fr(1)] + [sg[e] * (Fr(7, 9), Fr(8, 9), Fr(1))[rng.randrange(3)] for e in range(1, E)]
        Tp = 3
        D = 8 * Tp
        Jk = [[(xs[e] * cj[k] * (1 - xs[e] * xs[e]) ** k if e else Fr(int(k == 0))) for e in range(E)]
              for k in range(D + 1)]
        for k in range(D + 1):
            check(max(abs(Jk[k][e]) for e in range(E)) <= Fr(32, 81) ** k, "|[z^k] J(z)| <= (32/81)^k")
        v = [[Fr(int(e == 0)) if k == 0 else Fr(0) for e in range(E)] for k in range(D + 1)]
        vexact = [Fr(int(e == 0)) for e in range(E)]
        for t in range(1, Tp + 1):
            w = [[sum(Jk[j][e] * v[k - j][e] for j in range(k + 1)) for e in range(E)] for k in range(D + 1)]
            v = [[sum(Rt[i][e] * w[k][e] for e in range(E)) for i in range(E)] for k in range(D + 1)]
            vexact = [sum(Rt[i][e] * sg[e] * vexact[e] for e in range(E)) for i in range(E)]
            coeffs = [v[k][0] for k in range(D + 1)]
            check(sum(Fr(2) ** k * abs(coeffs[k]) for k in range(D + 1)) <= Fr(81, 17) ** t,
                  "weighted coefficient sum of return_t <= (81/17)^t (conjugated coordinates)")
            check(abs(sum(coeffs) - vexact[0]) <= Fr(5 ** t, 2 ** D), "truncation error <= 2^-D 5^t")
    for T in range(1, 60):
        check(2 * Fr(5 ** T, 2 ** (8 * T)) <= Fr(1, 16), "2 * 2^(-8T) 5^T <= 1/16")
        check(comb(9 * T, T) <= 2 ** (9 * T), "binom(D+T, T) <= 2^(9T) with D = 8T")
    for Wn in range(1, 40):
        for j in range(0, 12):
            check(2 ** Wn * (1 + 2 ** (2 * Wn)) ** j <= 2 ** (Wn * (1 + 3 * j)), "2^W (1 + 2^2W)^j <= 2^(W(1+3j))")


def reconstruction_tests():
    header("Part I, Sec. 6: reconstruction at unequal costs (tail bound, character inversion)")
    cj = [Fr(comb(2 * j, j), 4 ** j) for j in range(80)]
    rng = random.Random(5101)
    for g in (1, 2, 3):
        delta = Fr(1, 8)
        D = 5 * g + ceil_log2(Fr(1, delta))
        check(Fr(5 ** g, 2 ** D) <= delta * Fr(1, 2 ** g), "2^-D 5^g <= delta 2^-g")
        xs = [(1, -1)[rng.randrange(2)] * (Fr(7, 9), Fr(8, 9), Fr(1))[rng.randrange(3)] for _ in range(g)]
        fs = [1 if x > 0 else -1 for x in xs]
        RS = {}
        for S in itertools.product((0, 1), repeat=g):
            idx = [i for i in range(g) if S[i]]
            tot = Fr(0)
            for js in itertools.product(range(D + 1), repeat=len(idx)):
                if sum(js) <= D:
                    term = Fr(1)
                    for i, j in zip(idx, js):
                        term *= xs[i] * cj[j] * (1 - xs[i] * xs[i]) ** j
                    tot += term
            exact = 1
            for i in idx:
                exact *= fs[i]
            check(abs(tot - exact) <= delta * Fr(1, 2 ** g), "tail of R_S <= delta 2^-g")
            RS[S] = tot
        l1 = Fr(0)
        for b in itertools.product((-1, 1), repeat=g):
            Pb = Fr(0)
            for S in RS:
                sgn = 1
                for i in range(g):
                    if S[i]:
                        sgn *= b[i]
                Pb += sgn * RS[S]
            Pb *= Fr(1, 2 ** g)
            l1 += abs(Pb - (1 if list(b) == fs else 0))
        check(l1 <= delta, "P_b is delta-close in l1 to the point mass at the true sign string")
    for Jm in range(0, 60):
        check(sum(2 ** l * (1 + Jm - l) for l in range(Jm + 1)) <= 4 * 2 ** Jm, "sum_l 2^l (1+J-l) <= 4 * 2^J")
        x = [Fr(1, 32) * Fr(2 ** l, 2 ** Jm) for l in range(Jm + 1)]        # eta = 1/4 allocation
        prod = Fr(1)
        for xl in x:
            prod *= 1 + xl
        check(prod - 1 <= Fr(1, 4), "prod_l (1 + delta_l) - 1 <= eta  (eta = 1/4)")
        check(sum(x) <= Fr(1, 16), "sum_l delta_l <= eta/4")
    for D in range(0, 40):
        for g in range(0, 8):
            check(comb(D + g, g) <= 2 ** (D + g), "binom(D+g, g) <= 2^(D+g)")


def numeric_lemma_tests():
    header("Part I, Secs. 5 and 7: numerical lemmas of the splitting argument and the log* iteration")
    check(Fr(2, 3) ** 2 < Fr(1, 2), "(2/3)^2 < 1/2")
    for k in range(10, 400):
        check(2 * (k + 2) ** 2 <= 2 ** k, "2 (k+2)^2 <= 2^k for k >= 10")
    check(Fr(13, 12) ** 2 < 2, "induction step ((k+3)/(k+2))^2 <= (13/12)^2 < 2")
    for k in range(0, 30):
        # for 2^(2^k) <= s < 2^(2^(k+1)):  4s < 2^(2^(k+1)+2) <= 2^(2^(k+2)), so loglog(4s) < k+2
        check(2 ** (k + 1) + 2 <= 2 ** (k + 2), "log(4s) < 2^(k+2)")
    for s in range(1, 3000):
        Ks = 1 + 2 * ceil_log2(s + 1)
        depth = 2 * ceil_log2(s + 1)
        check(Fr(2, 3) ** depth * (s + 1) < 1, "after 2 ceil(log(s+1)) splits at most one of the s+1 indices remains")
        check(Ks == depth + 1 and Ks >= 3, "K_s = 1 + (number of split levels)")


def target_tests():
    header("Part I, Sec. 9: targets IP_n and G_N (field, LOGSPACE evaluation, Fourier bound)")
    # IP_n: every Fourier coefficient has magnitude exactly 2^-n
    for nn in (1, 2, 3, 4):
        vals = {}
        for y in range(1 << (2 * nn)):
            vals[y] = 1 - 2 * (bin(y & (y >> nn) & ((1 << nn) - 1)).count("1") & 1)
        a = [Fr(vals[y]) for y in range(1 << (2 * nn))]
        h = 1
        while h < len(a):
            for i in range(0, len(a), 2 * h):
                for j in range(i, i + h):
                    a[j], a[j + h] = a[j] + a[j + h], a[j] - a[j + h]
            h *= 2
        check({abs(c) * Fr(1, 4 ** nn) for c in a} == {Fr(1, 2 ** nn)}, "IP_n: |hat f(v)| = 2^-n for all v")
    # order of 2 modulo 3^(q+1) equals 2 * 3^q
    for q in range(0, 25):
        mod = 3 ** (q + 1)
        m = 2 * 3 ** q
        check(pow_mod(2, m, mod) == 1, "2^(2*3^q) = 1 mod 3^(q+1)")
        check(pow_mod(2, m // 2, mod) != 1 and pow_mod(2, m // 3, mod) != 1 if q >= 1 else pow_mod(2, 1, mod) != 1,
              "order of 2 modulo 3^(q+1) is exactly 2*3^q")
        r4 = pow_mod(4, 3 ** q, 3 ** (q + 2))
        check((r4 - 1) % 3 ** (q + 1) == 0 and (r4 - 1) % 3 ** (q + 2) != 0,
              "v_3(4^(3^q) - 1) = q + 1")
    for q in (0, 1, 2):
        m = 2 * 3 ** q
        phi = (1 << m) | (1 << (m // 2)) | 1
        check(poly_irreducible(phi), "U^m + U^(m/2) + 1 irreducible over F_2 (m = %d)" % m)
        for k in range(0, m * m + 3 * m):
            r = poly_mod(1 << k, phi)
            ell = bin(r).count("1") & 1
            check(ell == (1 if k % (3 * m // 2) < m else 0), "ell(U^k mod Phi) = [k mod 3m/2 < m]")
    # G over K = F_64 (q = 1, m = 6): Fourier bound and the LOGSPACE evaluation formula
    m = 6
    phi = (1 << 6) | (1 << 3) | 1
    mul = lambda x, y: poly_mod(clmul(x, y), phi)

    def PX(X, a):
        r, pw = 0, 1
        for i in range(m):
            if (X >> i) & 1:
                r ^= pw
            pw = mul(pw, a)
        return r
    worst = Fr(0)
    nonconst = 0
    for X in range(1 << m):
        vals = [PX(X, a) for a in range(1 << m)]
        if len(set(vals)) == 1:
            check(X in (0, 1), "only the two messages X in {0, e_0} give a constant P_X")
            continue
        nonconst += 1
        tbl = [0] * (1 << (2 * m))
        for a in range(1 << m):
            pa = vals[a]
            for z in range(1 << m):
                tbl[a | (z << m)] = 1 - 2 * (bin(mul(z, pa)).count("1") & 1)
        F = fwht_int(tbl)
        mx = max(abs(c) for c in F)
        worst = max(worst, Fr(mx, 1 << (2 * m)))
        check(Fr(mx, 1 << (2 * m)) <= Fr(m - 1, 1 << m), "G: max |coef| <= (m-1) 2^-m")
    info("F_64 instance: %d nonconstant messages, max |coefficient| = %s <= (m-1)/2^m = 5/64" % (nonconst, worst))
    # LOGSPACE evaluation: G = sum_{k : k mod 3m/2 < m} d_k with d_k = sum_{u != 0} D(u) u^{-k} in F_Q
    for mm, qdeg in ((2, 3), (6, 6)):
        phim = (1 << mm) | (1 << (mm // 2)) | 1
        Qmod = next(p for p in range(1 << qdeg, 1 << (qdeg + 1)) if poly_irreducible(p))
        Q = 1 << qdeg
        check(Q - 1 > mm * mm and (Q >> 1) - 1 <= mm * mm, "auxiliary field: minimal Q with Q - 1 > m^2")
        mq = lambda x, y: poly_mod(clmul(x, y), Qmod)
        powtab = {u: [f_pow(u, e, mq) for e in range(Q - 1)] for u in range(1, Q)}
        check(all(powtab[u][1] != 1 or u == 1 for u in range(1, Q)) and
              all(f_pow(u, Q - 1, mq) == 1 for u in range(1, Q)), "u^(Q-1) = 1 on the auxiliary field")
        for j in range(Q - 1):                       # sum_{u != 0} u^j = [j = 0]  (odd group order)
            tot = 0
            for u in range(1, Q):
                tot ^= powtab[u][j]
            check(tot == (1 if j == 0 else 0), "sum_{u in F_Q^*} u^j = [j = 0 mod Q-1]")
        rng = random.Random(97 + mm)
        for _ in range(40):
            X, a, z = rng.randrange(1 << mm), rng.randrange(1 << mm), rng.randrange(1 << mm)
            # direct value
            r, pw = 0, 1
            for i in range(mm):
                if (X >> i) & 1:
                    r ^= pw
                pw = poly_mod(clmul(pw, a), phim)
            direct = bin(poly_mod(clmul(z, r), phim)).count("1") & 1
            # streamed value: D(u) = Z(u) P_X(A(u)) by Horner, then Fourier inversion on F_Q^*
            Dval = {}
            for u in range(1, Q):
                Au = eval_bits(a, u, mq)
                Zu = eval_bits(z, u, mq)
                Pu = 0
                for i in reversed(range(mm)):
                    Pu = mq(Pu, Au) ^ ((X >> i) & 1)
                Dval[u] = mq(Zu, Pu)
            acc = 0
            for k in range(mm * mm):
                if k % (3 * mm // 2) >= mm:
                    continue
                dk = 0
                for u in range(1, Q):
                    dk ^= mq(Dval[u], powtab[u][(Q - 1 - k) % (Q - 1)])
                check(dk in (0, 1), "d_k lies in F_2")
                acc ^= dk
            check(acc == direct, "streamed evaluation equals G (m = %d)" % mm)
    info("LOGSPACE evaluation formula verified on 40 random inputs for m = 2 and m = 6")


def pow_mod(b, e, m):
    r = 1
    b %= m
    while e:
        if e & 1:
            r = r * b % m
        b = b * b % m
        e >>= 1
    return r


def clmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def poly_mod(a, p):
    dp = p.bit_length() - 1
    while a and a.bit_length() - 1 >= dp:
        a ^= p << (a.bit_length() - 1 - dp)
    return a


def poly_irreducible(p):
    d = p.bit_length() - 1
    for q in range(2, 1 << (d // 2 + 1)):
        if q.bit_length() - 1 <= d // 2 and poly_mod(p, q) == 0:
            return False
    return d >= 1


def eval_bits(c, u, mq):
    """Evaluate the F_2-polynomial with coefficient bits c at u in the auxiliary field."""
    r, pw = 0, 1
    while c:
        if c & 1:
            r ^= pw
        pw = mq(pw, u)
        c >>= 1
    return r


def f_pow(u, e, mq):
    r = 1
    while e:
        if e & 1:
            r = mq(r, u)
        u = mq(u, u)
        e >>= 1
    return r


def fwht_int(vec):
    a = list(vec)
    h = 1
    n = len(a)
    while h < n:
        for i in range(0, n, 2 * h):
            x = a[i:i + h]
            y = a[i + h:i + 2 * h]
            a[i:i + h] = [p + q for p, q in zip(x, y)]
            a[i + h:i + 2 * h] = [p - q for p, q in zip(x, y)]
        h *= 2
    return a


def xor_subtree_tests():
    header("Part I, Sec. 8.3: XOR subtrees with t nonlinear gates have sign norm <= 2^t")
    rng = random.Random(7301)
    contracted = []
    for trial in range(40):
        n = 4
        tcount = [0]

        def build(sz):
            if sz == 1:
                v = rng.randrange(n)
                neg = rng.randrange(2)
                return lambda y, v=v, neg=neg: ((y >> v) & 1) ^ neg
            l = rng.randrange(1, sz)
            A_, B_ = build(l), build(sz - l)
            if rng.randrange(3) == 0:
                tcount[0] += 1
                pa, pb, po, isor = rng.randrange(2), rng.randrange(2), rng.randrange(2), rng.randrange(2)
                if isor:
                    return lambda y, A_=A_, B_=B_, pa=pa, pb=pb, po=po: ((A_(y) ^ pa) | (B_(y) ^ pb)) ^ po
                return lambda y, A_=A_, B_=B_, pa=pa, pb=pb, po=po: ((A_(y) ^ pa) & (B_(y) ^ pb)) ^ po
            return lambda y, A_=A_, B_=B_: A_(y) ^ B_(y)
        nleaves = 2 + rng.randrange(6)
        fn = build(nleaves)
        vals = {y: 1 - 2 * fn(y) for y in range(1 << n)}
        check(walsh_l1(vals, n) <= 2 ** tcount[0], "XOR subtree with t nonlinear gates: sign norm <= 2^t")
        check(1 + tcount[0] <= nleaves, "a binary subtree with t nonlinear gates has >= 1 + t leaves")
        contracted.append((tcount[0], nleaves))
    for extra in (0, 1, 7):
        ts = [t for t, _ in contracted] + [0] * extra
        s0 = sum(lv for _, lv in contracted) + extra
        bmax = max(ts)
        check(sum((1 + t) ** 2 for t in ts) <= (1 + bmax) * sum(1 + t for t in ts) <= (1 + bmax) * s0,
              "sum (1+t_i)^2 <= (1+b) sum (1+t_i) <= (1+b) s_0")
    # indicator of an affine subspace has Fourier norm <= 1 (all affine subspaces of F_2^3 given by 0..3 equations)
    for eqs in itertools.product(range(8), repeat=2):
        for cs in itertools.product((0, 1), repeat=2):
            vals = {y: int(all(bin(y & e).count("1") % 2 == c for e, c in zip(eqs, cs))) for y in range(8)}
            if any(vals.values()):
                check(walsh_l1(vals, 3) <= 1, "affine-subspace indicator has Fourier norm <= 1")
                sgn = {y: 1 - 2 * vals[y] for y in vals}
                check(walsh_l1(sgn, 3) <= 3, "its sign has Fourier norm <= 3")


# ---------------------------------------------------------------------------
# Part II.  Truth tables, formulas over affine leaves, the inner product
# ---------------------------------------------------------------------------
# A truth table on n variables is an int whose bit y is the value at the point y
# (variable i is bit i of y).  Formula: ("aff", mask, c) | ("and", F, G) | ("or", F, G),
# where ("aff", mask, c) is the affine function y -> <mask, y> + c over F_2.

def popcount(x):
    return bin(x).count("1")


def var_tables(n):
    out = []
    for i in range(n):
        t = ((1 << (1 << i)) - 1) << (1 << i)
        length = 1 << (i + 1)
        while length < (1 << n):
            t |= t << length
            length <<= 1
        out.append(t)
    return out


def lin_table(mask, VT):
    t, i = 0, 0
    while mask:
        if mask & 1:
            t ^= VT[i]
        mask >>= 1
        i += 1
    return t


def aff(mask, c=0):
    return ("aff", mask, c)


def AND(*fs):
    out = fs[0]
    for g in fs[1:]:
        out = ("and", out, g)
    return out


def OR(*fs):
    out = fs[0]
    for g in fs[1:]:
        out = ("or", out, g)
    return out


def neg(f):
    if f[0] == "aff":
        return ("aff", f[1], f[2] ^ 1)
    return ("or" if f[0] == "and" else "and", neg(f[1]), neg(f[2]))


def XOR(f, g):
    """f XOR g = (f AND not g) OR (not f AND g): leaf count 2 L(f) + 2 L(g)."""
    return OR(AND(f, neg(g)), AND(neg(f), g))


def nleaves(f):
    return 1 if f[0] == "aff" else nleaves(f[1]) + nleaves(f[2])


def remap(f, perm):
    if f[0] == "aff":
        m = 0
        for i in range(len(perm)):
            if (f[1] >> i) & 1:
                m |= 1 << perm[i]
        return ("aff", m, f[2])
    return (f[0], remap(f[1], perm), remap(f[2], perm))


def table(f, VT, full):
    if f[0] == "aff":
        return lin_table(f[1], VT) ^ (full if f[2] else 0)
    a, b = table(f[1], VT, full), table(f[2], VT, full)
    return (a & b) if f[0] == "and" else (a | b)


def ev(f, y):
    if f[0] == "aff":
        return (popcount(y & f[1]) + f[2]) & 1
    a = ev(f[1], y)
    if f[0] == "and":
        return ev(f[2], y) if a else 0
    return 1 if a else ev(f[2], y)


def ip_val(y, m):
    return popcount(y & (y >> m) & ((1 << m) - 1)) & 1


def ip_table(m, VT):
    t = 0
    for i in range(m):
        t ^= VT[i] & VT[m + i]
    return t


def apply_lin(M, x):
    return sum((popcount(x & row) & 1) << j for j, row in enumerate(M))


def dm_family(leaves, K):
    """S[k] = set of truth tables of De Morgan formulas with at most k leaves from 'leaves'."""
    S = {1: set(leaves)}
    for k in range(2, K + 1):
        new = set(S[k - 1])
        for i in range(1, k // 2 + 1):
            B = list(S[k - i])
            for a in S[i]:
                new.update([a & b for b in B])
                new.update([a | b for b in B])
        S[k] = new
    return S


def in_next_level(S, k, target, full):
    """Is target = a AND b or a OR b with a in S[i], b in S[k-i]?  (One extra level, by filtering.)"""
    for i in range(1, k // 2 + 1):
        up1 = [a for a in S[i] if a & target == target]
        up2 = [b for b in S[k - i] if b & target == target]
        if any(a & b == target for a in up1 for b in up2):
            return True
        dn1 = [a for a in S[i] if a & ~target & full == 0]
        dn2 = [b for b in S[k - i] if b & ~target & full == 0]
        if any(a | b == target for a in dn1 for b in dn2):
            return True
    return False


# Orthogonal matrices (rows = masks of the output coordinates; a_j = bit j, b_j = bit m+j)
M_IP3 = (56, 21, 61, 31, 62, 14)
M_IP4_2 = (82, 243, 207, 74, 63, 26, 88, 252)
M_IP4_3 = (220, 95, 245, 90, 165, 231, 219, 55)


def or_of_pairs(rows, m, last_single=False):
    terms = []
    for j in range(m):
        if last_single and j == m - 1:
            terms.append(aff(rows[j]))
        else:
            terms.append(AND(aff(rows[j]), aff(rows[m + j])))
    return OR(*terms)


def ip_base(m):
    ident = tuple(1 << i for i in range(2 * m))
    if m == 1:
        return AND(aff(1), aff(2))
    if m == 2:      # (a0 v a1) ^ (b0 v b1) ^ ((a0 + b1) v (a1 + b0))
        return AND(OR(aff(1), aff(2)), OR(aff(4), aff(8)), OR(aff(1 | 8), aff(2 | 4)))
    if m == 3:      # T(x) ^ T(Mx)
        return AND(or_of_pairs(ident, 3), or_of_pairs(M_IP3, 3))
    return AND(or_of_pairs(ident, 4), or_of_pairs(M_IP4_2, 4), or_of_pairs(M_IP4_3, 4, True))


def ip_split(m):
    return m // 2 if m % 2 == 0 else 3


def ip_formula(m):
    if m <= 4:
        return ip_base(m)
    k = ip_split(m)
    f1 = remap(ip_formula(k), list(range(k)) + [m + j for j in range(k)])
    f2 = remap(ip_formula(m - k), [k + j for j in range(m - k)] + [m + k + j for j in range(m - k)])
    return XOR(f1, f2)


def ip_leaf_bound(m):
    if m <= 4:
        return (2, 6, 12, 23)[m - 1]
    k = ip_split(m)
    if 2 * k == m:
        return 4 * ip_leaf_bound(k)
    return 2 * ip_leaf_bound(k) + 2 * ip_leaf_bound(m - k)


def is_isometry(M, m):
    imgs = [apply_lin(M, x) for x in range(1 << (2 * m))]
    return len(set(imgs)) == 1 << (2 * m) and all(ip_val(imgs[x], m) == ip_val(x, m) for x in range(1 << (2 * m)))


def ip_upper_tests():
    header("Part II, Sec. 10: explicit DM-over-parity formulas for IP_m (6, 12, 23 leaves; XOR recursion)")
    check(is_isometry(M_IP3, 3), "M in O+(6,2): bijective and preserves IP_3")
    check(is_isometry(M_IP4_2, 4) and is_isometry(M_IP4_3, 4), "M_2, M_3 in O+(8,2)")
    # zero-set bookkeeping of the 12- and 23-leaf formulas
    VT6 = var_tables(6)
    full6 = (1 << 64) - 1
    ident3 = tuple(1 << i for i in range(6))
    z1 = full6 ^ table(or_of_pairs(ident3, 3), VT6, full6)
    z2 = full6 ^ table(or_of_pairs(M_IP3, 3), VT6, full6)
    check((popcount(z1), popcount(z2), popcount(z1 & z2), popcount(z1 | z2)) == (27, 27, 18, 36),
          "IP_3 zeros: 27 + 27 - 18 = 36")
    VT8 = var_tables(8)
    full8 = (1 << 256) - 1
    ident4 = tuple(1 << i for i in range(8))
    zs = [full8 ^ table(or_of_pairs(ident4, 4), VT8, full8), full8 ^ table(or_of_pairs(M_IP4_2, 4), VT8, full8),
          full8 ^ table(or_of_pairs(M_IP4_3, 4, True), VT8, full8)]
    check([popcount(z) for z in zs] == [81, 81, 54] and popcount(zs[0] | zs[1] | zs[2]) == 136
          and popcount(full8 ^ ip_table(4, VT8)) == 136, "IP_4 zeros: three cylinders of sizes 81, 81, 54 cover all 136")
    rows = []
    for m in (1, 2, 3, 4, 5, 6, 8):
        f = ip_formula(m)
        VT = var_tables(2 * m)
        full = (1 << (1 << (2 * m))) - 1
        check(table(f, VT, full) == ip_table(m, VT), "formula computes IP_%d (exhaustive)" % m)
        check(nleaves(f) == ip_leaf_bound(m), "leaf count of the IP_%d formula" % m)
        rows.append((m, nleaves(f)))
    rng = random.Random(1212)
    for m in (12, 16, 24):
        f = ip_formula(m)
        check(nleaves(f) == ip_leaf_bound(m), "leaf count of the IP_%d formula" % m)
        for _ in range(300):
            y = rng.getrandbits(2 * m)
            check(ev(f, y) == ip_val(y, m), "formula computes IP_%d (random point)" % m)
        rows.append((m, nleaves(f)))
    check(dict(rows) == {1: 2, 2: 6, 3: 12, 4: 23, 5: 36, 6: 48, 8: 92, 12: 192, 16: 368, 24: 768},
          "leaf counts 2, 6, 12, 23, 36, 48, 92, 192, 368, 768")
    info("IP_m leaf counts: " + ", ".join("m=%d: %d" % r for r in rows))
    for t in range(0, 40):
        m = 3 * 2 ** t
        check(ip_leaf_bound(m) == 12 * 4 ** t and 3 * ip_leaf_bound(m) == 4 * m * m, "L(IP_{3*2^t}) <= 12*4^t = (4/3) m^2")
        m = 4 * 2 ** t
        check(ip_leaf_bound(m) == 23 * 4 ** t and 16 * ip_leaf_bound(m) == 23 * m * m, "L(IP_{2^(t+2)}) <= 23*4^t = (23/16) m^2")
        m = 2 * 2 ** t
        check(2 * (6 * 4 ** t) == 3 * m * m, "IP_2-only recursion: 6*4^t = (3/2) m^2 for m = 2^(t+1)")
    check(2 * 6 + 2 * 2 == 16 and Fr(16) > Fr(3, 2) * 9, "odd m: IP_3 = IP_2 + IP_1 gives 16 > (3/2)*9 leaves")


def ip2_exact_tests():
    header("Part II, Sec. 11: exact small values L(IP_1) = 2, L(IP_2) = 6 < 8 = L_DM(IP_2) = L_loc(IP_2)")
    VT = var_tables(4)
    full = (1 << 16) - 1
    ip2 = ip_table(2, VT)
    check(popcount(ip2) == 6, "IP_2 has 6 ones and 10 zeros")
    W = fwht_int([1 - 2 * ((ip2 >> y) & 1) for y in range(16)])
    check(all(abs(w) == 4 for w in W) and all(W[v] == 4 * (1 - 2 * ip_val(v, 2)) for v in range(16)),
          "IP_2 is bent and self-dual: W(alpha, beta) = 4 (-1)^(alpha.beta)")
    hyps = [lin_table(v, VT) ^ (full if c == 0 else 0) for v in range(1, 16) for c in (0, 1)]
    check(sorted(set(popcount(h & ip2) for h in hyps)) == [2, 4], "every affine hyperplane of F_2^4 contains 2 or 4 ones")
    flats2 = {h & g for h in hyps for g in hyps if popcount(h & g) == 4}
    check(len(flats2) == 140 and all(p & ip2 != p for p in flats2), "no 2-flat (of 140) lies inside the ones of IP_2")
    # explicit 6-leaf formulas
    fA = ip_base(2)
    fB = AND(OR(AND(aff(1), aff(4)), AND(aff(2), aff(8))), OR(aff(1 | 2), aff(4 | 8)))
    check(table(fA, VT, full) == ip2 and nleaves(fA) == 6, "formula (A) computes IP_2 with 6 leaves")
    check(table(fB, VT, full) == ip2 and nleaves(fB) == 6, "formula (B) computes IP_2 with 6 leaves")
    # IP_1 = a AND b needs two leaves (it is not affine)
    VT2 = var_tables(2)
    check(all((VT2[0] & VT2[1]) != (lin_table(v, VT2) ^ (15 if c else 0)) for v in range(4) for c in (0, 1)),
          "IP_1 is not affine, so L(IP_1) = 2")
    # exhaustive closure over all affine leaves of F_2^4
    aff_leaves = {lin_table(v, VT) ^ (full if c else 0) for v in range(16) for c in (0, 1)}
    S = dm_family(aff_leaves, 5)
    sizes = [len(S[k]) for k in range(1, 6)]
    check(sizes == [32, 312, 2232, 17024, 57344], "numbers of 4-variable functions of DM-over-parity size <= 1..5")
    check(ip2 not in S[5], "IP_2 has no DM-over-parity formula with <= 5 leaves (exhaustive)")
    check(in_next_level(S, 6, ip2, full), "IP_2 has a 6-leaf formula (exhaustive closure)")
    info("cumulative counts for sizes 1..5: %s; IP_2 first appears at size 6" % sizes)
    # raw literals and gadget-local parities: IP_2 needs 8 leaves
    lits = {VT[i] for i in range(4)} | {full ^ VT[i] for i in range(4)} | {0, full}
    local = {lin_table(v, VT) ^ (full if c else 0) for v in (1, 4, 5, 2, 8, 10) for c in (0, 1)} | {0, full}
    for name, lv in (("raw literals", lits), ("block-local parities", local)):
        Sx = dm_family(lv, 6)
        check(ip2 not in Sx[6] and not in_next_level(Sx, 7, ip2, full), "IP_2 needs >= 8 leaves over " + name)
    a0, a1, b0, b1 = aff(1), aff(2), aff(4), aff(8)
    f8 = OR(AND(a0, b0, OR(neg(a1), neg(b1))), AND(OR(neg(a0), neg(b0)), a1, b1))
    check(table(f8, VT, full) == ip2 and nleaves(f8) == 8, "8-literal formula for IP_2")
    # monotone separation: covering numbers inside one block (points 00, 01, 10 versus 11)
    pts = [(0, 0), (0, 1), (1, 0)]
    loc_fns = [lambda a, b: a, lambda a, b: b, lambda a, b: 1 ^ a ^ b,
               lambda a, b: 1 ^ a, lambda a, b: 1 ^ b, lambda a, b: a ^ b]
    clsA = [g for g in loc_fns if g(1, 1) == 1]
    clsB = [g for g in loc_fns if g(1, 1) == 0]
    check(len(clsA) == 3 and len(clsB) == 3, "the six nonconstant block functions split 3 + 3 by their value at 11")
    for cls, want in ((clsA, 0), (clsB, 1)):
        single = any(all(g(*p) == want for p in pts) for g in cls)
        pair = any(all(g(*p) == want or h(*p) == want for p in pts) for g in cls for h in cls)
        check(not single and pair, "covering {00, 01, 10} needs exactly two block leaves of each class")


# ---------------------------------------------------------------------------
# Part II.  The lower bound L(IP_3) >= 10
# ---------------------------------------------------------------------------
# Points of F_2^6 are ints with a_i = bit i, b_i = bit 3+i.  For A in {Z, O} (zeros / ones of
# IP_3) cap_A(k) = max |ones(G)| over formulas G with <= k leaves and ones(G) inside A
# (by De Morgan duality cap_Z is the largest zero set inside IP_3^{-1}(0)).

IP3_SYMS = [
    lambda x: x ^ ((x >> 4) & 1) ^ (((x >> 3) & 1) << 1),     # a0 += b1, a1 += b0
    lambda x: x ^ ((x >> 1) & 1) ^ (((x >> 3) & 1) << 4),     # a0 += a1, b1 += b0
    lambda x: ((x & 7) << 3) | (x >> 3),                        # swap the a- and b-blocks
    lambda x: apply_lin(M_IP3, x),                              # the matrix M of the 12-leaf formula
    lambda x: sum(((x >> j) & 1) << (j // 3 * 3 + (j % 3 + 1) % 3) for j in range(6)),
    lambda x: sum(((x >> j) & 1) << (j // 3 * 3 + (1, 0, 2)[j % 3]) for j in range(6)),
]


def set_image(perm, s):
    r = 0
    while s:
        low = s & -s
        r |= 1 << perm[low.bit_length() - 1]
        s ^= low
    return r


def orbit_reps(sets, perms):
    seen, reps = set(), []
    for s in sets:
        if s in seen:
            continue
        reps.append(s)
        orb, frontier = {s}, [s]
        while frontier:
            nxt = []
            for u in frontier:
                for p in perms:
                    w = set_image(p, u)
                    if w not in orb:
                        orb.add(w)
                        nxt.append(w)
            frontier = nxt
        seen |= orb
    return reps


def coord_map(L, n):
    """An affine bijection F_2^(n-1) -> L for an affine hyperplane L of F_2^n (list of points)."""
    pts = [x for x in range(1 << n) if (L >> x) & 1]
    p0 = pts[0]
    basis, span = [], {0}
    for q in pts:
        d = q ^ p0
        if d not in span:
            basis.append(d)
            span |= {u ^ d for u in span}
    out = []
    for y in range(1 << (n - 1)):
        x = p0
        for j in range(n - 1):
            if (y >> j) & 1:
                x ^= basis[j]
        out.append(x)
    return out


def partitions(n, mx):
    if n == 0:
        return [()]
    return [(p,) + r for p in range(min(n, mx), 0, -1) for r in partitions(n - p, p)]


SHAPE_CACHE = {}


def shapes(n, op):
    """Alternating AND/OR trees with n leaves and root label op (leaf = 1), up to order of children."""
    if n == 1:
        return (1,)
    if (n, op) not in SHAPE_CACHE:
        other = "or" if op == "and" else "and"
        res = set()
        for pt in partitions(n, n - 1):
            for combo in itertools.product(*[shapes(p, other) for p in pt]):
                res.add((op, tuple(sorted(combo, key=repr))))
        SHAPE_CACHE[(n, op)] = tuple(sorted(res, key=repr))
    return SHAPE_CACHE[(n, op)]


def shape_size(s):
    return 1 if s == 1 else sum(shape_size(c) for c in s[1])


def ip3_lower_bound_tests():
    header("Part II, Sec. 12: L(IP_3) >= 10 -- flats, restricted caps, triple covers, 106 topologies")
    VT = var_tables(6)
    full = (1 << 64) - 1
    O = ip_table(3, VT)
    Z = full ^ O
    check(popcount(O) == 28 and popcount(Z) == 36, "IP_3 has 28 ones and 36 zeros")
    W = fwht_int([1 - 2 * ((O >> y) & 1) for y in range(64)])
    check(all(W[v] == 8 * (1 - 2 * ip_val(v, 3)) for v in range(64)), "IP_3 is bent and self-dual")
    # hyperplanes {v.x = c}: type I (12 ones) iff Q(v) + c = 0, type II (16 ones) otherwise
    hyps, types = [], [0, 0]
    for v in range(1, 64):
        for c in (0, 1):
            h = lin_table(v, VT) ^ (0 if c else full)
            hyps.append(h)
            t = (ip_val(v, 3) + c) % 2
            types[t] += 1
            check(popcount(h & O) == (12 if t == 0 else 16), "hyperplane type: 12 ones iff Q(v) + c = 0")
            r = ((v & 7) << 3) | (v >> 3)                   # r = sigma(v): translation inside the hyperplane
            pts = [x for x in range(64) if (h >> x) & 1]
            check(all(((h >> (x ^ r)) & 1) and ip_val(x ^ r, 3) == ip_val(x, 3) ^ t for x in pts),
                  "IP_3(x + sigma(v)) = IP_3(x) + c + Q(v) on the hyperplane")
    check(len(hyps) == 126 and types == [63, 63], "126 hyperplanes = 63 of type I + 63 of type II")
    flats4 = sorted({h & g for h in hyps for g in hyps if popcount(h & g) == 16})
    dist = {}
    for f in flats4:
        k = popcount(f & O)
        dist[k] = dist.get(k, 0) + 1
    check(len(flats4) == 2604 and dist == {4: 315, 6: 1008, 8: 945, 10: 336}, "2604 4-flats with 4/6/8/10 ones: 315/1008/945/336")
    check(all(s & Z != s and s & O != s for s in hyps + flats4), "no hyperplane and no 4-flat lies inside Z or inside O")
    cap4 = {"Z": max(popcount(f & Z) for f in flats4), "O": max(popcount(f & O) for f in flats4)}
    capL = {"Z": max(popcount(h & Z) for h in hyps), "O": max(popcount(h & O) for h in hyps)}
    check(cap4 == {"Z": 12, "O": 10} and capL == {"Z": 20, "O": 16}, "max |F & A|: 4-flats 12/10, hyperplanes 20/16")
    TGT = {"Z": Z, "O": O}
    # symmetries: linear bijections preserving IP_3
    perms = []
    for g in IP3_SYMS:
        p = [g(x) for x in range(64)]
        check(sorted(p) == list(range(64)) and p[0] == 0 and all(p[x ^ y] == p[x] ^ p[y] for x in range(64) for y in range(64))
              and all(ip_val(p[x], 3) == ip_val(x, 3) for x in range(64)), "symmetry generator is a linear isometry of IP_3")
        perms.append(p)
    hreps = orbit_reps(hyps, perms)
    check(len(hreps) == 4, "the 126 hyperplanes form 4 orbits under the generated group")
    # restricted caps r2_A(j): best size-<=j formula inside A on a hyperplane (exhaustive on F_2^5, j <= 4)
    VT5 = var_tables(5)
    full5 = (1 << 32) - 1
    S5 = dm_family({lin_table(v, VT5) ^ (full5 if c else 0) for v in range(32) for c in (0, 1)}, 4)
    check([len(S5[k]) for k in range(1, 5)] == [64, 1304, 21144, 462336], "numbers of 5-variable functions of size <= 1..4")
    level = {}
    for k in range(4, 0, -1):
        for g in S5[k]:
            level[g] = k
    r2 = {"Z": [0] * 6, "O": [0] * 6}
    for L in hreps:
        mp = coord_map(L, 6)
        check(sorted(mp) == [x for x in range(64) if (L >> x) & 1], "coordinate map is a bijection onto the hyperplane")
        check(all(mp[y ^ z] ^ mp[0] == mp[y] ^ mp[z] for y in range(32) for z in range(32)), "coordinate map is affine")
        for t, A in TGT.items():
            notA5 = full5 ^ sum(1 << y for y in range(32) if (A >> mp[y]) & 1)
            best = [0] * 5
            for g, k in level.items():
                if g & notA5 == 0:
                    pcg = popcount(g)
                    if pcg > best[k]:
                        best[k] = pcg
            for j in range(1, 5):
                r2[t][j] = max(r2[t][j], max(best[1:j + 1]))
    for t in TGT:
        r2[t][5] = capL[t]
    check(r2["Z"][1:5] == [0, 8, 12, 18] and r2["O"][1:5] == [0, 0, 4, 6], "restricted caps r2_Z = 0,8,12,18 and r2_O = 0,0,4,6")
    # triple covers of the ones by 4-flats (shape (2,2,2) under an AND root)
    freps = orbit_reps(flats4, perms)
    check(len(freps) == 10, "the 2604 four-flats form 10 orbits under the generated group")
    thru = [[f for f in flats4 if (f >> p) & 1] for p in range(64)]
    best_cov, n_opt = 65, 0
    for f1 in freps:
        r1 = O & ~f1
        p = (r1 & -r1).bit_length() - 1
        for f2 in thru[p]:
            rr = r1 & ~f2
            if popcount(rr) > 10:
                continue
            cands = thru[(rr & -rr).bit_length() - 1] if rr else [f1]
            for f3 in cands:
                if rr & ~f3 == 0:
                    u = popcount(f1 | f2 | f3)
                    if u < best_cov:
                        best_cov, n_opt = u, 0
                    if u == best_cov:
                        n_opt += 1
    check(best_cov == 37, "min |F1 u F2 u F3| over triples of 4-flats covering the 28 ones = 37")
    check(Fr(10 + 8 + 8) < 28 <= 10 + 10 + 8, "a triple cover needs two 4-flats with 10 ones")
    info("4-flat orbits: %d; hyperplane orbits: %d; minimum triple-cover union: %d" % (len(freps), len(hreps), best_cov))
    # the 106 alternating topologies with 2..6 leaves
    counts = [len(shapes(n, "and")) for n in range(2, 7)]
    check(counts == [1, 2, 5, 12, 33] and counts == [len(shapes(n, "or")) for n in range(2, 7)],
          "alternating topologies per root label: 1, 2, 5, 12, 33 (A000669)")
    check(2 * sum(counts) == 106, "106 topologies with 2..6 leaves")

    def cap(p, t):
        if p == ("and", (1, 1)):
            return cap4[t]
        if 1 in p[1]:
            return capL[t]
        return popcount(TGT[t])

    def bd(s, t, ba, rec=None):
        if s == 1:
            return 0                                    # a leaf: hyperplane (never inside A) or constant
        op, ch = s
        k = shape_size(s)
        if op == "or":                                  # R1: union of children, each inside A
            rule, val = "R1", sum(bd(c, t, ba) for c in ch)
        elif 1 in ch:                                   # R2: restrict to the hyperplane of a leaf child
            rule, val = "R2", r2[t][k - 1]
        elif len(ch) >= 3:                              # R5: only (2,2,2) for k <= 6
            check(t == "Z" and k == 6 and all(c == ("or", (1, 1)) for c in ch), "only the (2,2,2) shape has 3 leafless OR children")
            rule, val = "R5", 64 - best_cov
        else:
            lv = [c[1].count(1) for c in ch]
            if min(lv) == 0:                            # R3: a child with no leaf children
                rule, val = "R3", min(sum(cap(p, t) for p in c[1]) for c in ch if c[1].count(1) == 0)
            elif max(lv) >= 2:                          # R4, duplicate case: forced duplicate leaf -> smaller formula
                rule, val = "R4", ba[k - 1]
            else:                                       # R4, complementary case: inside R1 u R2
                rule, val = "R4", sum(cap(p, t) for c in ch for p in c[1] if p != 1)
        if rec is not None:
            rec[rule] = max(rec.get(rule, 0), val)
        return max(ba[k - 1], val)

    BA, RULEMAX = {}, {}
    for t, K in (("Z", 6), ("O", 5)):
        ba = [0]
        for k in range(1, K + 1):
            rec = {}
            cands = [bd(s, t, ba, rec) for op in ("and", "or") for s in shapes(k, op)] if k > 1 else [0]
            ba.append(max([ba[-1]] + cands))
            RULEMAX[(t, k)] = rec
        BA[t] = ba
    table2 = {("Z", 2): {"R1": 0, "R2": 0}, ("Z", 3): {"R1": 0, "R2": 8},
              ("Z", 4): {"R1": 8, "R2": 12, "R4": 8}, ("Z", 5): {"R1": 12, "R2": 18, "R4": 12},
              ("Z", 6): {"R1": 18, "R2": 20, "R3": 24, "R4": 24, "R5": 27},
              ("O", 2): {"R1": 0, "R2": 0}, ("O", 3): {"R1": 0, "R2": 0},
              ("O", 4): {"R1": 0, "R2": 4, "R4": 0}, ("O", 5): {"R1": 4, "R2": 6, "R4": 4}}
    check(all(RULEMAX[key] == val for key, val in table2.items()), "largest value of each rule per leaf count (Table 2)")
    check(BA["Z"][1:] == [0, 0, 8, 12, 18, 27], "upper bounds cap_Z(1..6) <= 0, 0, 8, 12, 18, 27")
    check(BA["O"][1:] == [0, 0, 0, 4, 6], "upper bounds cap_O(1..5) <= 0, 0, 0, 4, 6")
    # matching witnesses (lower bounds)
    na = lambda i: aff(1 << i, 1)
    wits = [("Z", 3, AND(na(0), na(1), na(2)), 8),
            ("Z", 4, AND(na(5), na(0), OR(na(1), na(4))), 12),
            ("Z", 5, AND(na(5), OR(na(0), na(3)), OR(na(1), na(4))), 18),
            ("Z", 6, AND(OR(na(0), na(3)), OR(na(1), na(4)), OR(na(2), na(5))), 27),
            ("O", 4, AND(aff(1), aff(8), na(1), na(2)), 4),
            ("O", 5, AND(na(5), aff(1), aff(8), OR(na(1), na(4))), 6)]
    for t, k, f, val in wits:
        tb = table(f, VT, full)
        check(nleaves(f) == k and tb & ~TGT[t] & full == 0 and popcount(tb) == val == BA[t][k],
              "witness attains cap_%s(%d) = %d" % (t, k, val))
    z, o = BA["Z"], BA["O"]
    for s in range(2, 10):
        for i in range(1, s // 2 + 1):
            check(z[i] == 0 or z[i] + z[s - i] < 36, "AND-root split (%d,%d) cannot cover the 36 zeros" % (i, s - i))
            check(o[i] == 0 or o[i] + o[s - i] < 28, "OR-root split (%d,%d) cannot cover the 28 ones" % (i, s - i))
    check(z[3] + z[6] == 35 and z[4] + z[5] == 30 and o[4] + o[5] == 10, "tightest splits: 8 + 27 = 35 < 36, 12 + 18 = 30, 4 + 6 = 10 < 28")
    info("cap_Z(1..6) = %s, cap_O(1..5) = %s; hence L(IP_3) >= 10, and L(IP_3) <= 12" % (z[1:], o[1:]))


# ---------------------------------------------------------------------------
# Part II.  Parity Karchmer-Wigderson rectangles and the census of X o IP_2
# ---------------------------------------------------------------------------

def rect(N1, F, half):
    """Largest v-monochromatic rectangle from #ones N1 and F = sum_{H=1} (-1)^{v.y}; each side has 'half' points."""
    o0, o1 = (N1 + F) // 2, (N1 - F) // 2
    return max(o0 * (half - o1), o1 * (half - o0))


def census_tests():
    header("Part II, Sec. 13: parity-KW rectangles, bent gadgets, and the 254 x 4095 census of X o IP_2")
    for m in (1, 2, 3, 4):
        N = 4 ** m
        f = [ip_val(y, m) for y in range(N)]
        F = fwht_int(f)
        N1 = F[0]
        q, s_ = 4 ** (m - 1), 2 ** (m - 1)
        splits = {tuple(sorted(((N1 + F[v]) // 2, (N1 - F[v]) // 2))) for v in range(1, N)}
        check(splits == {(q - s_, q)}, "IP_%d: every v != 0 splits the ones as {q - s, q} (unordered)" % m)
        ratios = {Fr(rect(N1, F[v], N // 2), N1 * (N - N1)) for v in range(1, N)}
        check(ratios == {Fr(s_ * (s_ + 1), N - 1)}, "IP_%d: max rectangle fraction = 2^(m-1)(2^(m-1)+1)/(4^m - 1)" % m)
        info("m = %d: rectangle fraction %s" % (m, Fr(s_ * (s_ + 1), N - 1)))
    for m in range(1, 60):
        s_ = 2 ** (m - 1)
        r = Fr(s_ * (s_ + 1), 4 ** m - 1)
        check(r - Fr(1, 4) == Fr(2 ** (m + 1) + 1, 4 * (4 ** m - 1)) and r > Fr(1, 4), "fraction - 1/4 = (2^(m+1)+1)/(4(4^m-1)) > 0")
        check(m == 1 or r < Fr(2 ** (m - 2) * (2 ** (m - 2) + 1), 4 ** (m - 1) - 1), "fractions decrease to 1/4")
    # gadget indicator transforms on 12 bits: block i = bits 4i..4i+3 = (a0, a1, b0, b1)
    g16 = [ip_val(y, 2) for y in range(16)]
    gv = [g16[y & 15] | (g16[(y >> 4) & 15] << 1) | (g16[(y >> 8) & 15] << 2) for y in range(4096)]
    Ihat = [fwht_int([1 if gv[y] == g else 0 for y in range(4096)]) for g in range(8)]
    Ablk = [[sum((1 - 2 * (popcount(y & v) & 1)) for y in range(16) if g16[y] == b) for b in (0, 1)] for v in range(16)]
    check(Ablk[0] == [10, 6] and all(Ablk[v] == [2 * (1 - 2 * ip_val(v, 2)), -2 * (1 - 2 * ip_val(v, 2))] for v in range(1, 16)),
          "block transforms: A(.;0) = (10, 6), A(b; v) = 2 sigma(v) (-1)^b with sigma(v) = (-1)^(alpha.beta)")
    check(all(Ihat[g][v] == Ablk[v & 15][g & 1] * Ablk[(v >> 4) & 15][(g >> 1) & 1] * Ablk[(v >> 8) & 15][(g >> 2) & 1]
              for g in range(8) for v in range(4096)), "brute-force 4096-point transforms factor over the three blocks")
    nblk = [sum(1 for i in range(3) if (v >> (4 * i)) & 15) for v in range(4096)]
    LOC = [v for v in range(1, 4096) if nblk[v] == 1]
    CRS = [v for v in range(1, 4096) if nblk[v] > 1]
    check(sum(1 for v in range(1, 4096) if nblk[v] == 1) == 45, "45 local parities and 4050 cross-gadget parities")
    classes = {}
    for v in range(1, 4096):
        key = (tuple(Ihat[g][v] for g in range(8)), nblk[v] == 1)
        classes.setdefault(key, v)
    p = Fr(3, 8)
    check(Fr(popcount(sum(1 << y for y in range(16) if g16[y])), 16) == p, "p = Pr[IP_2 = 1] = 3/8")

    def deriv(X, T):
        """E over the coordinates outside T (each 1 w.p. 3/8) of the finite difference of X along T."""
        tot = Fr(0)
        for g in range(8):
            if any((g >> i) & 1 for i in T):
                continue
            w = Fr(1)
            for i in range(3):
                if i not in T:
                    w *= p if (g >> i) & 1 else 1 - p
            d = 0
            for S in range(1 << len(T)):
                gg = g
                for j, i in enumerate(T):
                    if (S >> j) & 1:
                        gg |= 1 << i
                d += (-1) ** (len(T) - popcount(S)) * ((X >> gg) & 1)
            tot += w * d
        return tot
    cnt = {"local": 0, "tie": 0, "cross": 0}
    ties, wins = [], {}
    n_pairs = 0
    for X in range(1, 255):
        N1 = sum(((X >> g) & 1) * Ihat[g][0] for g in range(8))
        best = {True: (-1, 0), False: (-1, 0)}
        for (vec, loc), v in classes.items():
            F = sum(((X >> g) & 1) * vec[g] for g in range(8))
            T = [i for i in range(3) if (v >> (4 * i)) & 15]
            sig = [1 - 2 * ip_val((v >> (4 * i)) & 15, 2) for i in range(3)]
            ana = Fr(4096) * deriv(X, T)
            for i in T:
                ana *= Fr(-sig[i], 8)
            check(ana == F, "analytic formula F(v) = 4096 prod_{i in T}(-sigma_i/8) d_T X(3/8)")
            R = rect(N1, F, 2048)
            check(4 * R == 4096 * (N1 + abs(F)) - (N1 * N1 - F * F), "R(v) = 1024 (N1 + |F|) - (N1^2 - F^2)/4")
            if R > best[loc][0]:
                best[loc] = (R, abs(F))
        Fd = fwht_int([(X >> gv[y]) & 1 for y in range(4096)])       # direct transform of X o IP_2
        check(Fd[0] == N1, "direct transform: number of ones")
        dl = max(abs(Fd[v]) for v in LOC)
        dc = max(abs(Fd[v]) for v in CRS)
        check((dl, dc) == (best[True][1], best[False][1]), "direct 4096-point transform agrees with the class computation")
        check((rect(N1, dl, 2048), rect(N1, dc, 2048)) == (best[True][0], best[False][0]), "R is increasing in |F|")
        n_pairs += 4095
        rl, rc = best[True][0], best[False][0]
        if rl > rc:
            cnt["local"] += 1
        elif rl == rc:
            cnt["tie"] += 1
            ties.append(X)
        else:
            cnt["cross"] += 1
            wins[X] = (rc, rl, N1, best[True][1], best[False][1])
    check(cnt == {"local": 244, "tie": 8, "cross": 2}, "census: 244 strict local, 8 ties, 2 strict cross-gadget winners")
    check(sorted(ties) == sorted([0x96, 0x69, 0x66, 0x99, 0x5A, 0xA5, 0x3C, 0xC3]), "ties: the 8 affine X depending on >= 2 gadgets")
    check(sorted(wins) == [22, 233], "cross winners: EXACTLY_1 (0x16) and its negation (0xE9)")
    for X in (22, 233):
        rc, rl, N1, Floc, Fcross = wins[X]
        check((rc, rl, Fr(rc, rl), Floc, Fcross) == (1091328, 1074560, Fr(8526, 8395), 40, 56),
              "EXACTLY_1: R_cross / R_local = 1091328 / 1074560 = 8526/8395, |F| = 56 vs 40")
    check(wins[22][2] == 1800 and abs(deriv(22, [0])) == Fr(5, 64) and abs(deriv(22, [0, 1])) == Fr(7, 8)
          and abs(deriv(22, [0, 1, 2])) == 3, "EXACTLY_1: N1 = 1800, |d_1| = 5/64, |d_2| = 7/8, |d_3| = 3 (|F| = 40, 56, 24)")
    check(all((1 - p) * (1 - 3 * p) == deriv(22, [0]) for _ in [0]) and 1 - 3 * p == Fr(-1, 8),
          "d_1 EXACTLY_1 (p) = (1 - p)(1 - 3p): nearly vanishes at p = 3/8")
    info("(X, v) pairs evaluated: %d; classes of parities: %d" % (n_pairs, len(classes)))


def composition_remarks_tests():
    header("Part II, Sec. 13: composed formulas below L_DM(X) * L(IP_m) (raw outer size)")
    VT3 = var_tables(3)
    S3 = dm_family({VT3[i] for i in range(3)} | {255 ^ VT3[i] for i in range(3)} | {0, 255}, 10)
    size_of = {}
    for k in range(10, 0, -1):
        for g in S3[k]:
            size_of[g] = k
    for c in (0, 255):
        size_of[c] = 0
    hist = {}
    for g in range(256):
        hist[size_of[g]] = hist.get(size_of[g], 0) + 1
    check(len(size_of) == 256 and hist == {0: 2, 1: 6, 2: 24, 3: 64, 4: 30, 5: 80, 6: 32, 8: 16, 10: 2},
          "raw De Morgan sizes of all 256 three-variable functions")
    check(size_of[0x66] == 4 and size_of[0x96] == 10 and size_of[0x60] == 5, "L_DM(XOR_2) = 4, L_DM(XOR_3) = 10, L_DM((g0+g1) g2) = 5")
    # (g0 XOR g1) AND g2 composed with IP_2 blocks (block i = bits 4i..4i+3 = (a0, a1, b0, b1))
    f4 = remap(ip_base(4), [0, 1, 4, 5, 2, 3, 6, 7])
    f2 = remap(ip_base(2), [8, 9, 10, 11])
    f = AND(f4, f2)
    VT12 = var_tables(12)
    full = (1 << 4096) - 1
    g16 = [ip_val(y, 2) for y in range(16)]
    target = sum(1 << y for y in range(4096)
                 if (g16[y & 15] ^ g16[(y >> 4) & 15]) & g16[(y >> 8) & 15])
    check(table(f, VT12, full) == target and nleaves(f) == 29, "((g0 + g1) g2) o IP_2 has a 29-leaf formula")
    for big, Lbig, X, small in ((2, 6, 0x66, 2), (3, 12, 0x96, 2), (4, 23, 0x66, 6), (6, 48, 0x96, 6)):
        check(Lbig < size_of[X] * small, "L(IP_%d) <= %d < L_DM(X) * L(gadget) = %d" % (big, Lbig, size_of[X] * small))
    check(29 < size_of[0x60] * 6 and min(Fr(6, 8), Fr(12, 20), Fr(23, 24), Fr(48, 60), Fr(29, 30)) == Fr(3, 5),
          "29 < 30; smallest ratio 12/20 = 3/5")
    # in the single DM-over-parity model the outer functions are cheap, so no product bound is violated
    A3 = dm_family({lin_table(v, VT3) ^ (255 if c else 0) for v in range(8) for c in (0, 1)}, 2)
    check(0x66 in A3[1] and 0x96 in A3[1] and 0x60 not in A3[1] and 0x60 in A3[2],
          "outer sizes over parity leaves: XOR_2, XOR_3 -> 1 leaf, (g0 + g1) g2 -> 2 leaves")
    check(all(outer * inner <= comp for outer, inner, comp in ((1, 2, 6), (1, 2, 12), (1, 6, 23), (1, 6, 48), (2, 6, 29))),
          "single-model products 2, 2, 6, 6, 12 never exceed the composed sizes 6, 12, 23, 48, 29")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter_ns()
    header("Zero-float AST self-audit")
    bad = ast_zero_float_audit()
    for b in bad:
        print("    VIOLATION: " + b)
    if bad:
        print("AUDIT FAILED")
        sys.exit(1)
    info("no float literals, no true division, no float()/round()/pow() calls, no float-valued library calls")
    for fn in (walk_tests, delayed_walk_tests, series_tests, reconstruction_tests, numeric_lemma_tests,
               target_tests, xor_subtree_tests, ip_upper_tests, ip2_exact_tests, ip3_lower_bound_tests,
               census_tests, composition_remarks_tests):
        t1 = time.perf_counter_ns()
        fn()
        info("[%d ms]" % ((time.perf_counter_ns() - t1) // 1000000))
    ms = (time.perf_counter_ns() - t0) // 1000000
    print()
    if FAILURES:
        print("FAILED: %d of %d checks (%d ms)" % (len(FAILURES), N_CHECKS[0], ms))
        sys.exit(1)
    print("ALL %d CHECKS PASSED (%d ms)" % (N_CHECKS[0], ms))
    sys.exit(0)


if __name__ == "__main__":
    main()
