#!/usr/bin/env python3
"""Exact, zero-float verification script for the paper

    Smooth Signed-Fourier Potentials, Additive Spectral-Norm Formula Bounds,
    and Exact Quadratic Lower Bounds Over Affine Leaves   (G. Naik, December 2026)

Pure Python 3 standard library.  All arithmetic is exact (int and Fraction).
Logarithms, square roots and the constant e are enclosed in certified dyadic
intervals (atanh series with explicit remainder bounds, integer square roots,
factorial series with a tail bound).  Identities between logarithms are checked
exactly as linear forms in the logarithms of primes.  Entropy (in)equalities are
checked exactly through integer powers.

Run:   python3 -B -W error verify.py
"""

import ast
import sys
import time
from fractions import Fraction as Fr
from math import isqrt


# =============================================================================
# 0. Self-audit: no float or complex literals, no float()/complex() calls,
#    no true division operator, no negative literal exponents, no float math.
# =============================================================================
def self_audit():
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    allowed_imports = {"ast", "sys", "time", "fractions", "math"}
    allowed_math = {"isqrt"}
    banned_calls = {"float", "complex", "pow", "eval", "exec", "round"}
    problems = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            problems.append("float or complex literal at line %d" % line)
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            problems.append("true division at line %d" % line)
        elif (isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Pow)
              and isinstance(getattr(node, "right", getattr(node, "value", None)), ast.UnaryOp)):
            problems.append("negative literal exponent at line %d" % line)
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in banned_calls:
            problems.append("banned call %s at line %d" % (node.func.id, line))
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name not in allowed_imports:
                    problems.append("banned import %s at line %d" % (alias.name, line))
        elif isinstance(node, ast.ImportFrom):
            if node.module not in allowed_imports:
                problems.append("banned import from %s at line %d" % (node.module, line))
            if node.module == "math":
                for alias in node.names:
                    if alias.name not in allowed_math:
                        problems.append("banned math function %s at line %d" % (alias.name, line))
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
            problems.append("math attribute access at line %d" % line)
    if problems:
        print("SELF-AUDIT FAILED")
        for p in problems:
            print("  " + p)
        sys.exit(1)
    return len(src.splitlines())


# =============================================================================
# 1. Basic exact utilities
# =============================================================================
def rdiv(a, b):
    """exact rational a/b without the division operator"""
    b = Fr(b)
    if b == 0:
        raise ZeroDivisionError("rdiv by zero")
    return Fr(a) * Fr(b.denominator, b.numerator)


def require(cond, what):
    if not cond:
        print("FAILED: " + what)
        sys.exit(1)


COUNT = [0]


def ok(group, text):
    COUNT[0] += 1
    print("  [ok] %s: %s" % (group, text))


MASK64 = (1 << 64) - 1


class Rng:
    """deterministic xorshift64 generator (integers only)"""

    def __init__(self, seed):
        self.s = ((seed * 0x9E3779B97F4A7C15) + 0x632BE59BD9B4E019) & MASK64 or 1

    def nxt(self):
        x = self.s
        x ^= (x << 13) & MASK64
        x ^= x >> 7
        x ^= (x << 17) & MASK64
        self.s = x
        return x

    def below(self, n):
        return self.nxt() % n

    def rint(self, a, b):
        return a + self.below(b - a + 1)

    def choice(self, seq):
        return seq[self.below(len(seq))]


def popc(x):
    return bin(x).count("1")


def dec(q, digits=6):
    """decimal string of a rational (for printing only)"""
    q = Fr(q)
    sgn = "-" if q < 0 else ""
    q = abs(q)
    scale = 10 ** digits
    n = (q.numerator * scale) // q.denominator
    return "%s%d.%0*d" % (sgn, n // scale, digits, n % scale)


# =============================================================================
# 2. Certified interval arithmetic
# =============================================================================
G = 160      # fixed-point bits for logarithms and square roots
PREC = 120   # outward rounding of interval endpoints


def _floor_dy(q):
    return Fr((q.numerator << PREC) // q.denominator, 1 << PREC)


def _ceil_dy(q):
    return Fr(-((-q.numerator << PREC) // q.denominator), 1 << PREC)


class I:
    """closed interval [lo, hi] with rational endpoints"""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        require(isinstance(lo, (int, Fr)) and isinstance(hi, (int, Fr)), "interval endpoints must be exact")
        lo, hi = Fr(lo), Fr(hi)
        require(lo <= hi, "interval with lo > hi")
        if lo.denominator > (1 << PREC):
            lo = _floor_dy(lo)
        if hi.denominator > (1 << PREC):
            hi = _ceil_dy(hi)
        self.lo, self.hi = lo, hi

    def __add__(s, o):
        o = _I(o)
        return I(s.lo + o.lo, s.hi + o.hi)

    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        o = _I(o)
        return I(s.lo - o.hi, s.hi - o.lo)

    def __rsub__(s, o):
        return _I(o) - s

    def __mul__(s, o):
        o = _I(o)
        c = (s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi)
        return I(min(c), max(c))

    __rmul__ = __mul__

    def recip(s):
        require(s.lo > 0, "reciprocal of a non-positive interval")
        return I(rdiv(1, s.hi), rdiv(1, s.lo))

    def div(s, o):
        return s * _I(o).recip()

    def absmax(s):
        return max(abs(s.lo), abs(s.hi))


def _I(x):
    return x if isinstance(x, I) else I(x)


def certainly_le(x, y):
    return _I(x).hi <= _I(y).lo


def certainly_lt(x, y):
    return _I(x).hi < _I(y).lo


def _atanh_fixed(num, den):
    """integers (lo, hi) with lo <= 2^G atanh(num/den) <= hi, for 0 <= num/den <= 1/3"""
    require(0 <= 3 * num <= den, "atanh argument out of range")
    if num == 0:
        return 0, 0
    zl = (num << G) // den
    zh = -((-(num << G)) // den)
    n2, d2 = num * num, den * den
    ql = (n2 << G) // d2
    qh = -((-(n2 << G)) // d2)
    lo = hi = 0
    tl, th = zl, zh
    k = 1
    while th > 1:
        lo += tl // k
        hi += -((-th) // k)
        tl = (tl * ql) >> G
        th = -((-(th * qh)) >> G)
        k += 2
    # tail: sum_{j >= current} z^(2j+1)/(2j+1) <= (scaled th)/k * 1/(1-z^2) <= th*9/(8k)
    hi += -((-(th * 9)) // (8 * k)) + 1
    return lo, hi


_l2lo, _l2hi = _atanh_fixed(1, 3)
LN2_FIX = (2 * _l2lo, 2 * _l2hi)
_LN_CACHE = {}


def ln(q):
    """certified interval for the natural logarithm of a positive rational"""
    q = Fr(q)
    r = _LN_CACHE.get(q)
    if r is not None:
        return r
    require(q > 0, "logarithm of a non-positive number")
    a, b = q.numerator, q.denominator
    k = a.bit_length() - b.bit_length()
    an, bn = (a, b << k) if k >= 0 else (a << -k, b)
    if an < bn:
        k -= 1
        an, bn = (a, b << k) if k >= 0 else (a << -k, b)
    require(bn <= an < 2 * bn, "log range reduction")
    lo, hi = _atanh_fixed(an - bn, an + bn)
    if k >= 0:
        L, H = k * LN2_FIX[0] + 2 * lo, k * LN2_FIX[1] + 2 * hi
    else:
        L, H = k * LN2_FIX[1] + 2 * lo, k * LN2_FIX[0] + 2 * hi
    r = I(Fr(L, 1 << G), Fr(H, 1 << G))
    _LN_CACHE[q] = r
    return r


def ln_I(x):
    x = _I(x)
    return I(ln(x.lo).lo, ln(x.hi).hi)


def _sqrt_lo(q):
    q = Fr(q)
    require(q >= 0, "sqrt of a negative number")
    return Fr(isqrt((q.numerator << (2 * G)) // q.denominator), 1 << G)


def _sqrt_hi(q):
    q = Fr(q)
    require(q >= 0, "sqrt of a negative number")
    m = -((-(q.numerator << (2 * G))) // q.denominator)
    s = isqrt(m)
    if s * s < m:
        s += 1
    return Fr(s, 1 << G)


def sqrt_I(x):
    x = _I(x)
    return I(_sqrt_lo(x.lo), _sqrt_hi(x.hi))


def e_interval():
    s, f = Fr(0), 1
    for k in range(0, 31):
        if k > 0:
            f *= k
        s += Fr(1, f)
    return I(s, s + Fr(1, f * 30))   # tail sum_{k>=31} 1/k! <= 1/(30! * 30)


SQRT2 = sqrt_I(2)
SQRT3 = sqrt_I(3)
KAPPA = sqrt_I(9 + 6 * SQRT3) * Fr(1, 2)
LAMBDA = KAPPA + 2
EE = e_interval()
INV_E = EE.recip()
LN2 = ln(2)
LN3 = ln(3)
CSTAR = LAMBDA + 1 + 2 * INV_E
C_CL = SQRT2 * (INV_E + LN3) * (1 + I(2).div(1 - sqrt_I(Fr(2, 3))))


# =============================================================================
# 3. Fourier analysis, potentials and exact log-linear forms
# =============================================================================
def fwht(vals):
    """normalized Fourier coefficients  hat h(g) = 2^-N sum_x h(x) (-1)^(g.x)"""
    h = [Fr(v) for v in vals]
    n = len(h)
    step = 1
    while step < n:
        for i in range(0, n, 2 * step):
            for j in range(i, i + step):
                x, y = h[j], h[j + step]
                h[j], h[j + step] = x + y, x - y
        step *= 2
    inv = Fr(1, n)
    return [x * inv for x in h]


def specnorm(vals):
    return sum(abs(c) for c in fwht(vals))


def sq(v):
    return sum(c * c for c in v)


def psi_hat(uh, vh):
    """smooth potential Psi(u,v) from Fourier vectors, as an interval"""
    U2, V2 = sq(uh), sq(vh)
    if U2 == 0 or V2 == 0:
        return I(0)
    iU2, iV2 = rdiv(1, U2), rdiv(1, V2)
    tot = I(0)
    for a, b in zip(uh, vh):
        z = a * b
        if z != 0:
            tot = tot + ln(a * a * iU2 + b * b * iV2) * z
    return tot


def phi_list(zs):
    """signed entropy sum z ln|z| of a list of rationals, as an interval"""
    tot = I(0)
    for z in zs:
        if z != 0:
            tot = tot + ln(abs(z)) * z
    return tot


def phi_hat(uh, vh):
    return phi_list([a * b for a, b in zip(uh, vh)])


_FACT = {}


def factor(n):
    require(1 <= n < 10 ** 10, "factor: argument too large")
    r = _FACT.get(n)
    if r is not None:
        return r
    res, m, p = {}, n, 2
    while p * p <= m:
        while m % p == 0:
            res[p] = res.get(p, 0) + 1
            m //= p
        p = 3 if p == 2 else p + 2
    if m > 1:
        res[m] = res.get(m, 0) + 1
    _FACT[n] = res
    return res


def loglin(terms):
    """sum of c*ln(r) over (c, r), as an exact linear form in logarithms of primes"""
    out = {}
    for c, r in terms:
        c, r = Fr(c), Fr(r)
        if c == 0:
            continue
        require(r > 0, "loglin of a non-positive number")
        for p, e in factor(r.numerator).items():
            out[p] = out.get(p, 0) + c * e
        for p, e in factor(r.denominator).items():
            out[p] = out.get(p, 0) - c * e
    return {p: v for p, v in out.items() if v != 0}


def lin_value(form):
    """interval value of a log-linear form"""
    tot = I(0)
    for p, c in form.items():
        tot = tot + ln(p) * c
    return tot


# =============================================================================
# 4. Formulas, truth tables and certificate routings
# =============================================================================
class Nd:
    __slots__ = ("kind", "kids", "eta", "c", "tt")

    def __init__(self, kind, kids=(), eta=None, c=0, tt=None):
        self.kind, self.kids, self.eta, self.c, self.tt = kind, list(kids), eta, c, tt


def aff(eta, c=0):
    return Nd("leaf", (), eta, c, None)


def gen_leaf(tt):
    return Nd("leaf", (), None, 0, tt)


def AND(*k):
    return Nd("and", k)


def OR(*k):
    return Nd("or", k)


def XOR(*k):
    return Nd("xor", k)


_AFF = {}


def aff_mask(eta, c, N):
    key = (eta, c, N)
    m = _AFF.get(key)
    if m is None:
        m = 0
        for x in range(1 << N):
            if (popc(eta & x) + c) & 1:
                m |= 1 << x
        _AFF[key] = m
    return m


def full_mask(N):
    return (1 << (1 << N)) - 1


def leaf_mask(nd, N):
    return nd.tt if nd.tt is not None else aff_mask(nd.eta, nd.c, N)


def tt_eval(nd, N, memo):
    if nd.kind == "leaf":
        t = leaf_mask(nd, N)
    elif nd.kind == "and":
        t = full_mask(N)
        for k in nd.kids:
            t &= tt_eval(k, N, memo)
    elif nd.kind == "or":
        t = 0
        for k in nd.kids:
            t |= tt_eval(k, N, memo)
    elif nd.kind == "xor":
        t = 0
        for k in nd.kids:
            t ^= tt_eval(k, N, memo)
    else:
        raise ValueError(nd.kind)
    memo[id(nd)] = t
    return t


def leaves_of(nd):
    out, st = [], [nd]
    while st:
        w = st.pop()
        if w.kind == "leaf":
            out.append(w)
        else:
            st.extend(reversed(w.kids))
    return out


def count_gates(nd, kinds):
    if nd.kind == "leaf":
        return 0
    return (1 if nd.kind in kinds else 0) + sum(count_gates(k, kinds) for k in nd.kids)


def clone(nd):
    if nd.kind == "leaf":
        return Nd("leaf", (), nd.eta, nd.c, nd.tt)
    return Nd(nd.kind, [clone(k) for k in nd.kids])


def negate(nd, N):
    """De Morgan dual with complemented leaves: computes the complement"""
    if nd.kind == "leaf":
        if nd.tt is not None:
            return gen_leaf(full_mask(N) ^ nd.tt)
        return aff(nd.eta, nd.c ^ 1)
    require(nd.kind in ("and", "or"), "negate expects a De Morgan formula")
    return Nd("or" if nd.kind == "and" else "and", [negate(k, N) for k in nd.kids])


def binarize(nd):
    if nd.kind == "leaf":
        return clone(nd)
    kids = [binarize(k) for k in nd.kids]
    if len(kids) == 1:
        return kids[0]
    while len(kids) > 2:
        kids = [Nd(nd.kind, kids[:2])] + kids[2:]
    return Nd(nd.kind, kids)


def sign_list(mask, N):
    return [-1 if (mask >> x) & 1 else 1 for x in range(1 << N)]


def ind_list(mask, N):
    return [(mask >> x) & 1 for x in range(1 << N)]


def routing(root, N, rng, det):
    """a random fractional (or deterministic) certificate routing"""
    S = 1 << N
    memo = {}
    out = tt_eval(root, N, memo)
    a0 = [Fr((out >> x) & 1) for x in range(S)]
    c0 = [Fr(1 - ((out >> x) & 1)) for x in range(S)]
    labels, lv = {}, []
    stack = [(root, a0, c0)]
    while stack:
        w, a, c = stack.pop()
        labels[id(w)] = (w, a, c)
        if w.kind == "leaf":
            lv.append((w, a, c))
            continue
        k = len(w.kids)
        kt = [memo[id(ch)] for ch in w.kids]
        mass = a if w.kind == "or" else c
        want = 1 if w.kind == "or" else 0
        sh = [[Fr(0)] * S for _ in range(k)]
        for x in range(S):
            if mass[x] == 0:
                sh[0][x] = Fr(1)
                continue
            el = [j for j in range(k) if ((kt[j] >> x) & 1) == want]
            require(len(el) > 0, "no eligible child")
            if det:
                sh[rng.choice(el)][x] = Fr(1)
            else:
                wts = [rng.rint(0, 3) for _ in el]
                if sum(wts) == 0:
                    wts[0] = 1
                tot = sum(wts)
                for j, wt in zip(el, wts):
                    sh[j][x] = Fr(wt, tot)
        for j in range(k):
            if w.kind == "or":
                stack.append((w.kids[j], [sh[j][x] * a[x] for x in range(S)], c))
            else:
                stack.append((w.kids[j], a, [sh[j][x] * c[x] for x in range(S)]))
    return memo, labels, lv


def rand_formula(rng, N, nleaves, general, kinds=("and", "or")):
    items = []
    for _ in range(nleaves):
        if general and rng.below(2) == 0:
            items.append(gen_leaf(rng.below(1 << (1 << N))))
        else:
            items.append(aff(rng.below(1 << N), rng.below(2)))
    while len(items) > 1:
        r = min(len(items), rng.rint(2, 3))
        picked = [items.pop(rng.below(len(items))) for _ in range(r)]
        items.append(Nd(rng.choice(kinds), picked))
    return items[0]


def ip_mask(m):
    N = 2 * m
    msk = 0
    for x in range(1 << N):
        if popc((x & ((1 << m) - 1)) & (x >> m)) & 1:
            msk |= 1 << x
    return msk


# ---- the explicit inner-product formulas --------------------------------------
def ip2_formula(vm):
    a1, a2, b1, b2 = (1 << vm[0]), (1 << vm[1]), (1 << vm[2]), (1 << vm[3])
    return AND(OR(aff(a1), aff(a2)), OR(aff(b1), aff(b2)), OR(aff(a1 | b2), aff(a2 | b1)))


IP3_U = [("b1", "b2", "b3"), ("a1", "a3", "b2"), ("a1", "a3", "b1", "b2", "b3")]
IP3_V = [("a1", "a2", "a3", "b1", "b2"), ("a2", "a3", "b1", "b2", "b3"), ("a2", "a3", "b1")]
IP3_NAMES = ["a1", "a2", "a3", "b1", "b2", "b3"]


def ip3_formula(vm):
    pos = {nm: (1 << vm[i]) for i, nm in enumerate(IP3_NAMES)}

    def form(names):
        e = 0
        for nm in names:
            e ^= pos[nm]
        return e
    t1 = OR(*[AND(aff(pos["a%d" % j]), aff(pos["b%d" % j])) for j in (1, 2, 3)])
    t2 = OR(*[AND(aff(form(IP3_U[j])), aff(form(IP3_V[j]))) for j in range(3)])
    return AND(t1, t2)


def xor_compose(h, k, N):
    return OR(AND(clone(h), negate(k, N)), AND(negate(h, N), clone(k)))


def ip_formula(m, vm, N):
    if m == 1:
        return AND(aff(1 << vm[0]), aff(1 << vm[1]))
    if m == 2:
        return ip2_formula(vm)
    if m == 3:
        return ip3_formula(vm)
    m1, m2 = (m + 1) // 2, m // 2
    vm1 = vm[0:m1] + vm[m:m + m1]
    vm2 = vm[m1:m] + vm[m + m1:2 * m]
    return xor_compose(ip_formula(m1, vm1, N), ip_formula(m2, vm2, N), N)


def L_rec(m):
    if m <= 3:
        return (0, 2, 6, 12)[m]
    return 2 * L_rec((m + 1) // 2) + 2 * L_rec(m // 2)


# =============================================================================
# A. One-variable sections: Hessian formula, SOS identity, kappa, Sturm
# =============================================================================
def bp(*terms):
    r = {}
    for c, i, j in terms:
        r[(i, j)] = r.get((i, j), 0) + Fr(c)
    return {k: v for k, v in r.items() if v != 0}


def bpadd(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}


def bpscale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def bpsub(p, q):
    return bpadd(p, bpscale(q, -1))


def bpmul(p, q):
    r = {}
    for (i1, j1), v1 in p.items():
        for (i2, j2), v2 in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, 0) + v1 * v2
    return {k: v for k, v in r.items() if v != 0}


def bpd1(p):
    return {(i - 1, j): v * i for (i, j), v in p.items() if i > 0}


def bpd2(p):
    return {(i, j - 1): v * j for (i, j), v in p.items() if j > 0}


def ptrim(p):
    p = [Fr(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(p, q):
    n = max(len(p), len(q))
    return ptrim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)])


def pscale(p, c):
    return ptrim([c * a for a in p])


def psub(p, q):
    return padd(p, pscale(q, -1))


def pmul(p, q):
    if not p or not q:
        return []
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return ptrim(r)


def pder(p):
    return ptrim([i * p[i] for i in range(1, len(p))])


def peval(p, x):
    r = Fr(0)
    for c in reversed(p):
        r = r * x + c
    return r


def prem(p, q):
    p, q = ptrim(p), ptrim(q)
    while p and len(p) >= len(q):
        c = rdiv(p[-1], q[-1])
        p = psub(p, [Fr(0)] * (len(p) - len(q)) + pscale(q, c))
    return p


def sturm_real_roots(p):
    seq = [ptrim(p), pder(p)]
    while seq[-1]:
        r = prem(seq[-2], seq[-1])
        if not r:
            break
        seq.append(pscale(r, -1))

    def sgn(c):
        return (c > 0) - (c < 0)

    def changes(signs):
        s = [x for x in signs if x != 0]
        return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])
    plus = [sgn(q[-1]) for q in seq if q]
    minus = [sgn(q[-1]) * (-1 if (len(q) - 1) % 2 else 1) for q in seq if q]
    return changes(minus) - changes(plus)


class Q3:
    """numbers a + b*sqrt(3) with rational a, b"""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a + o.a, s.b + o.b)

    def __mul__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a * o.a + 3 * s.b * o.b, s.a * o.b + s.b * o.a)

    def __eq__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return s.a == o.a and s.b == o.b

    def power(s, n):
        r = Q3(1)
        for _ in range(n):
            r = r * s
        return r


def h_of(s):
    return rdiv(2 * s * (3 + s * s), (1 + s * s) ** 2)


def group_A():
    g = "A"
    t2, d2 = bp((1, 2, 0)), bp((1, 0, 2))
    Q = bpadd(t2, d2)
    P = bp((2, 2, 1))                                    # 2 t^2 d
    # d/dt [2t^2 d/(t^2+d^2)] = 4 t d^3/(t^2+d^2)^2
    require(bpsub(bpmul(bpd1(P), Q), bpmul(P, bpd1(Q))) == bp((4, 1, 3)), "derivative of 2t^2d/Q")
    # phi'' = 2td/Q + 4td^3/Q^2 = 2td(t^2+3d^2)/Q^2
    lhs = bpadd(bpmul(bp((2, 1, 1)), Q), bp((4, 1, 3)))
    require(lhs == bpmul(bp((2, 1, 1)), bp((1, 2, 0), (3, 0, 2))), "phi'' common denominator")
    rng = Rng(11)
    for _ in range(200):
        s = Fr(rng.rint(-60, 60), rng.rint(1, 17))
        d = Fr(rng.rint(1, 40), rng.rint(1, 9)) * rng.choice([1, -1])
        t = s * d
        val = rdiv(2 * t * d * (t * t + 3 * d * d), (t * t + d * d) ** 2)
        require(val == rdiv(2 * s * (3 + s * s), (1 + s * s) ** 2), "homogeneous form in s = t/d")
        require(abs(h_of(s)) < 3, "|phi''| < 3 at a sample point")
    ok(g, "phi_d'' = 2td/(t^2+d^2) + 4td^3/(t^2+d^2)^2 = 2s(3+s^2)/(1+s^2)^2 (polynomial identities, 200 points)")
    # mixed partial of phi(a,b) = ab ln(a^2+b^2): rational parts agree with the stated form
    # d/db[b lnQ + 2a^2 b/Q] = lnQ + 2b^2/Q + (2a^2 Q - 2a^2 b * 2b)/Q^2  vs  lnQ + 2a^2/Q + 2b^2(b^2-a^2)/Q^2
    A2, B2 = bp((1, 2, 0)), bp((1, 0, 2))
    Qab = bpadd(A2, B2)
    left = bpadd(bpmul(bp((2, 0, 2)), Qab), bpsub(bpmul(bp((2, 2, 0)), Qab), bp((4, 2, 2))))
    right = bpadd(bpmul(bp((2, 2, 0)), Qab), bpmul(bp((2, 0, 2)), bpsub(B2, A2)))
    require(left == right, "mixed partial derivative identity")
    r = Fr(1, 1 << 80)
    val = ln(2 * r * r) + 1                                # mixed partial at a = b = r
    require(certainly_lt(val, -100), "mixed partial tends to -infinity")
    ok(g, "mixed partial = ln(a^2+b^2) + 2a^2/Q + 2b^2(b^2-a^2)/Q^2; equals ln(2r^2)+1 < -100 at r = 2^-80")
    # SOS identity (eq:sos)
    lhs = psub(pscale(pmul([1, 0, 1], [1, 0, 1]), 3), pmul([0, 2], [3, 0, 1]))
    rhs = padd(padd(pmul(pscale([0, 0, 1], 3), pmul([Fr(-1, 3), 1], [Fr(-1, 3), 1])),
                    pscale(pmul([Fr(-9, 17), 1], [Fr(-9, 17), 1]), Fr(17, 3))), [Fr(24, 17)])
    require(lhs == rhs == ptrim([3, -6, 6, -2, 3]), "SOS identity")
    ok(g, "3(1+s^2)^2 - 2s(3+s^2) = 3s^2(s-1/3)^2 + (17/3)(s-9/17)^2 + 24/17 = 3s^4-2s^3+6s^2-6s+3")
    # h'(s) numerator
    num = psub(pmul(pder(pmul([0, 2], [3, 0, 1])), pmul([1, 0, 1], [1, 0, 1])),
               pmul(pmul([0, 2], [3, 0, 1]), pder(pmul([1, 0, 1], [1, 0, 1]))))
    inner = psub(pmul([3, 0, 3], [1, 0, 1]), pmul([0, 4], [0, 3, 0, 1]))
    require(num == pscale(pmul([1, 0, 1], inner), 2), "quotient rule for h'")
    require(inner == ptrim([3, 0, -6, 0, -1]) == psub([12], pmul([3, 0, 1], [3, 0, 1])), "h' numerator")
    ok(g, "h'(s) = 2(3-6s^2-s^4)/(1+s^2)^3 = 2(12-(s^2+3)^2)/(1+s^2)^3")
    # kappa in closed form, exactly in Q(sqrt 3)
    s2 = Q3(-3, 2)                                         # sigma_*^2 = 2 sqrt3 - 3
    require(s2 + 1 == Q3(-2, 2) and s2 + 3 == Q3(0, 2), "1+s^2 = 2(sqrt3-1), 3+s^2 = 2 sqrt3")
    require(Q3(-1, 1).power(4) == Q3(28, -16) and Q3(7, -4) * Q3(7, 4) == Q3(1), "(sqrt3-1)^4 = 4(7-4sqrt3)")
    lhs = Q3(4) * s2 * (s2 + 3).power(2)
    rhs = Q3(Fr(9, 4), Fr(6, 4)) * (s2 + 1).power(4)
    require(lhs == rhs, "h(sigma_*)^2 = (9+6 sqrt3)/4")
    require((s2 + 3).power(2) == Q3(12), "h'(sigma_*) = 0")
    require(17320508 ** 2 < 3 * 10 ** 14 < 17320509 ** 2, "sqrt3 decimal bounds")
    k2lo = (9 + 6 * Fr(17320508, 10 ** 7)) * Fr(1, 4)
    k2hi = (9 + 6 * Fr(17320509, 10 ** 7)) * Fr(1, 4)
    require(Fr(484807620, 10 ** 8) <= k2lo and k2hi < Fr(484807636, 10 ** 8), "kappa^2 decimal bounds")
    require(Fr(22018, 10000) ** 2 == Fr(484792324, 10 ** 8) and Fr(22019, 10000) ** 2 == Fr(484836361, 10 ** 8),
            "2.2018^2 and 2.2019^2")
    require(Fr(484792324, 10 ** 8) < Fr(484807620, 10 ** 8) and Fr(484807636, 10 ** 8) < Fr(484836361, 10 ** 8),
            "2.2018 < kappa < 2.2019")
    require(certainly_lt(Fr(22018, 10000), KAPPA) and certainly_lt(KAPPA, Fr(22019, 10000)), "kappa interval")
    require(certainly_lt(LAMBDA, Fr(42019, 10000)) and certainly_lt(LAMBDA, Fr(4202, 1000)), "Lambda < 4.2019")
    ok(g, "kappa = (1/2)sqrt(9+6sqrt3) at s^2 = 2sqrt3-3 (exact in Q(sqrt3)); 2.2018 < kappa < 2.2019; "
          "Lambda = 2+kappa in [%s, %s]" % (dec(LAMBDA.lo, 7), dec(LAMBDA.hi, 7)))
    # Sturm certificates and h(2/3)
    for c, expect_roots in ((Fr(2203, 1000), False), (Fr(2201, 1000), True)):
        quart = psub(pscale(pmul([1, 0, 1], [1, 0, 1]), c), pmul([0, 2], [3, 0, 1]))
        nroots = sturm_real_roots(quart)
        require((nroots > 0) == expect_roots, "Sturm count at c = %s" % dec(c, 3))
    require(h_of(Fr(2, 3)) == Fr(372, 169) and Fr(372, 169) > Fr(2201, 1000), "h(2/3) = 372/169 > 2.201")
    for k in range(0, 400):
        s = Fr(k, 50)
        require(h_of(s) ** 2 * 4 <= 9 + 6 * SQRT3.lo or h_of(s) <= Fr(22018, 10000), "h <= kappa on grid")
    ok(g, "Sturm: c(1+s^2)^2-2s(3+s^2) has no real root at c=2.203 and a real root at c=2.201; h(2/3)=372/169")
    require(Fr(2) + 3 == 5, "elementary constant")
    ok(g, "gate-split constant: 2 + 3 = 5 from |phi''| < 3, sharpened to Lambda = 2 + kappa < 4.2019")


# =============================================================================
# B. Split lemma
# =============================================================================
def split_sides(parts, v):
    """(LHS interval, RHS-without-Lambda interval) of the split lemma"""
    S = len(v)
    u = [sum(p[x] for p in parts) for x in range(S)]
    vh = fwht(v)
    uh = fwht(u)
    lhs = sum((psi_hat(fwht(p), vh) for p in parts), I(0)) - psi_hat(uh, vh)
    V = sqrt_I(sq(vh))
    rhs = V * (sum((sqrt_I(sq(fwht(p))) for p in parts), I(0)) - sqrt_I(sq(uh)))
    return lhs, rhs


def group_B():
    g = "B"
    rng = Rng(23)
    count, worst = 0, Fr(0)
    for trial in range(160):
        N = 3 if trial % 2 == 0 else 4
        S = 1 << N
        k = rng.rint(2, 3)
        signed = trial % 4 == 3
        parts = []
        for _ in range(k):
            if signed:
                parts.append([Fr(rng.rint(-3, 4)) for _ in range(S)])
            else:
                parts.append([Fr(rng.rint(0, 4)) for _ in range(S)])
        v = [Fr(rng.rint(-3, 3)) for _ in range(S)]
        u = [sum(p[x] for p in parts) for x in range(S)]
        if sq(fwht(v)) == 0 or sq(fwht(u)) == 0 or any(sq(fwht(p)) == 0 for p in parts):
            continue
        lhs, rhs = split_sides(parts, v)
        if rhs.lo <= 0:
            continue
        require(certainly_le(I(lhs.absmax()), LAMBDA.lo * rhs), "split lemma on a random instance")
        worst = max(worst, rdiv(lhs.absmax(), rhs.lo))
        count += 1
    require(count >= 120, "enough split instances")
    ok(g, "split lemma certified on %d random splits on F_2^3 and F_2^4 (some with signed parts and U>0); "
          "largest ratio <= %s" % (count, dec(worst, 4)))
    lhs, rhs = split_sides([[Fr(853), Fr(823)], [Fr(629), Fr(601)]], [Fr(396), Fr(420)])
    mag_lo = lhs.lo if lhs.lo > 0 else -lhs.hi
    require(mag_lo > 0 and rhs.lo > 0 and certainly_lt(Fr(3195, 1000) * rhs, I(mag_lo)), "adversarial ratio > 3.195")
    require(certainly_lt(I(lhs.absmax()), Fr(3196, 1000) * rhs), "adversarial ratio < 3.196")
    require(certainly_le(I(lhs.absmax()), LAMBDA.lo * rhs), "adversarial instance obeys Lambda")
    ok(g, "explicit split on F_2^1: u1=(853,823), u2=(629,601), v=(396,420) has ratio in [%s, %s], inside (3.195, 3.196)"
       % (dec(rdiv(mag_lo, rhs.hi), 4), dec(rdiv(lhs.absmax(), rhs.lo), 4)))


# =============================================================================
# C. Routings, telescoping, master inequality and additive bound
# =============================================================================
def proportional(f, g):
    x0 = None
    for x in range(len(g)):
        if g[x] != 0:
            x0 = x
            break
    if x0 is None:
        return False
    return all(f[x] * g[x0] == g[x] * f[x0] for x in range(len(g))) and f[x0] * g[x0] > 0


def group_C():
    g = "C"
    rng = Rng(37)
    n_form = n_split = n_det = n_eq = 0
    for trial in range(110):
        N = 3 if trial % 2 == 0 else 4
        S = 1 << N
        det = trial % 3 == 0
        root = rand_formula(rng, N, rng.rint(2, 6), general=True)
        memo = {}
        out = tt_eval(root, N, memo)
        if out == 0 or out == full_mask(N):
            continue
        memo, labels, lv = routing(root, N, rng, det)
        X1 = [x for x in range(S) if (out >> x) & 1]
        X0 = [x for x in range(S) if not (out >> x) & 1]
        # routing invariants
        for (w, a, c) in labels.values():
            F = memo[id(w)]
            for x in range(S):
                require(a[x] == 0 or ((out >> x) & 1 and (F >> x) & 1), "support of a_w")
                require(c[x] == 0 or (not (out >> x) & 1 and not (F >> x) & 1), "support of c_w")
        for x in X1:
            for y in X0:
                require(sum(a[x] * c[y] for (_, a, c) in lv) == 1, "sum_i a_i(x)c_i(y) = 1")
                if det:
                    require(sum(1 for (_, a, c) in lv if a[x] * c[y] == 1) == 1, "unique common leaf")
        P, Qp = Fr(len(X1), S), Fr(len(X0), S)
        qs, ps = [], []
        for (w, a, c) in lv:
            q = rdiv(sum(a[x] ** 2 for x in X1), len(X1)) * rdiv(sum(c[y] ** 2 for y in X0), len(X0))
            p = rdiv(sum(a[x] for x in X1), len(X1)) * rdiv(sum(c[y] for y in X0), len(X0))
            require(q <= p and p * p <= q, "q_i <= p_i <= sqrt(q_i)")
            if det:
                require(q == p, "q_i = p_i for deterministic routings")
            qs.append(q)
            ps.append(p)
        require(sum(ps) == 1 and sum(qs) <= 1, "sum p_i = 1 and sum q_i <= 1")
        require(certainly_le(1, sum((sqrt_I(q) for q in qs), I(0))), "sum sqrt(q_i) >= 1")
        # potentials at all nodes
        hats = {k: (fwht(a), fwht(c)) for k, (w, a, c) in labels.items()}
        psi = {k: psi_hat(*hats[k]) for k in hats}
        Dn = {k: sqrt_I(sq(hats[k][0]) * sq(hats[k][1])) for k in hats}
        all_trivial = True
        for k, (w, a, c) in labels.items():
            if w.kind == "leaf":
                continue
            kids = [id(ch) for ch in w.kids]
            lhs = sum((psi[j] for j in kids), I(0)) - psi[k]
            rhs = sum((Dn[j] for j in kids), I(0)) - Dn[k]
            moved = 0 if w.kind == "or" else 2
            parts = [labels[j][1 + (0 if moved == 0 else 1)] for j in kids]
            whole = a if moved == 0 else c
            fixed = c if moved == 0 else a
            nz = [p for p in parts if any(t != 0 for t in p)]
            if all(t == 0 for t in fixed) or all(proportional(p, whole) for p in nz):
                continue                       # both sides vanish exactly (V = 0, or homogeneity)
            require(rhs.lo > 0, "strict norm increase at a nontrivial split")
            require(certainly_le(I(lhs.absmax()), LAMBDA.lo * rhs), "split lemma inside a formula")
            all_trivial = False
            n_split += 1
        rid = id(root)
        lhs = psi[rid] - sum((psi[id(w)] for (w, _, _) in lv), I(0))
        rhs = sum((Dn[id(w)] for (w, _, _) in lv), I(0)) - Dn[rid]
        if rhs.lo > 0:
            require(certainly_le(I(lhs.absmax()), LAMBDA * rhs), "telescoping lemma")
        else:
            require(all_trivial, "telescoping: degenerate only if every split is trivial")
        ent = psi[rid].div(sqrt_I(P * Qp))
        omega_sum = I(0)
        add_sum = I(0)
        for (w, a, c), q in zip(lv, qs):
            Bi = specnorm(sign_list(memo[id(w)], N))
            require(Bi >= 1, "B_i >= 1")
            if Bi == 1:
                om = LAMBDA
            else:
                om = LAMBDA + 1 + 2 * INV_E + EE * ln(Bi)
            omega_sum = omega_sum + om * sqrt_I(q)
            add_sum = add_sum + (1 + ln(Bi)) * sqrt_I(q)
        _, _, eform, _, _, _, _ = root_forms(out, N)
        if not eform:
            # f affine: E(f) = 0 exactly, and sum omega_i sqrt(q_i) >= Lambda sum sqrt(q_i) >= Lambda exactly
            require(all(p * p <= q for p, q in zip(ps, qs)) and sum(ps) == 1, "equality case")
            n_eq += 1
        else:
            require(certainly_le(LAMBDA + ent, omega_sum), "master inequality")
        require(certainly_le((LAMBDA + ent).div(CSTAR), add_sum), "additive inequality, first form")
        n_form += 1
        n_det += det
    require(n_form >= 70 and n_split >= 100, "enough formulas")
    ok(g, "%d random formulas on F_2^3 and F_2^4 with general leaves (%d deterministic routings): supports, "
          "sum_i a_i c_i = 1, q_i <= p_i <= sqrt(q_i), sum q_i <= 1, sum sqrt(q_i) >= 1" % (n_form, n_det))
    ok(g, "split lemma at %d gates, telescoping, master inequality (%d exact equality cases with affine f) "
          "and the additive bound on all of them" % (n_split, n_eq))


# =============================================================================
# D. Root identity, inner product spectrum, comparison and correlation lemma
# =============================================================================
def root_forms(fmask, N):
    S = 1 << N
    u = ind_list(fmask, N)
    v = [1 - t for t in u]
    uh, vh = fwht(u), fwht(v)
    P, Qp = Fr(sum(u), S), Fr(sum(v), S)
    fh = fwht(sign_list(fmask, N))
    s = [fh[gm] ** 2 * Fr(1, 4) for gm in range(S)]
    U2, V2 = sq(uh), sq(vh)
    require(uh[0] == P and vh[0] == Qp and U2 == P and V2 == Qp, "root: hat u(0), hat v(0), U^2, V^2")
    for gm in range(1, S):
        require(uh[gm] == -fh[gm] * Fr(1, 2) and vh[gm] == fh[gm] * Fr(1, 2), "root: hat u, hat v")
    require(sum(s[1:]) == P * Qp, "Parseval: sum s = PQ")
    psi_terms, phi_terms, ent_terms = [], [], []
    for gm in range(S):
        z = uh[gm] * vh[gm]
        if z == 0:
            continue
        arg = rdiv(uh[gm] ** 2, U2) + rdiv(vh[gm] ** 2, V2)
        if gm == 0:
            require(arg == 1, "argument 1 at frequency 0")
        else:
            require(z == -s[gm] and arg == rdiv(s[gm], P * Qp), "argument s/PQ at nonzero frequencies")
            ent_terms.append((s[gm], rdiv(P * Qp, s[gm])))
        psi_terms.append((z, arg))
        phi_terms.append((z, abs(z)))
    return loglin(psi_terms), loglin(phi_terms), loglin(ent_terms), P, Qp, uh, vh


def group_D():
    g = "D"
    rng = Rng(41)
    for N in (2, 3, 4):
        for _ in range(12):
            fm = rng.below(1 << (1 << N))
            if fm == 0 or fm == full_mask(N):
                continue
            a, b, c, P, Qp, uh, vh = root_forms(fm, N)
            require(a == b == c, "root identity Psi = Phi = sum s ln(PQ/s)")
            require(certainly_le(0, lin_value(c)), "root value nonnegative")
    ok(g, "root identity Psi(root) = Phi(root) = sum s ln(PQ/s), exactly as log-linear forms (random f, N = 2,3,4)")
    for m in (1, 2, 3, 4):
        N = 2 * m
        fm = ip_mask(m)
        fh = fwht(sign_list(fm, N))
        for x in range(1 << N):
            sig, tau = x & ((1 << m) - 1), x >> m
            require(fh[x] == Fr(-1 if popc(sig & tau) & 1 else 1, 1 << m), "IP spectrum")
        a, b, c, P, Qp, _, _ = root_forms(fm, N)
        require(P * Qp == (1 - Fr(1, 4 ** m)) * Fr(1, 4), "PQ for IP")
        require(a == loglin([((1 - Fr(1, 4 ** m)) * Fr(1, 4), 4 ** m - 1)]), "closed form for IP")
    ok(g, "IP_m (m <= 4): hat f(s,t) = 2^-m (-1)^(s.t), PQ = (1-4^-m)/4, Psi = ((1-4^-m)/4) ln(4^m-1) exactly")
    for m in range(1, 61):
        ent = sqrt_I(1 - Fr(1, 4 ** m)) * ln(4 ** m - 1) * Fr(1, 2)
        require(certainly_le(LN2 * m - Fr(1, 2), ent), "E(IP_m) >= m ln2 - 1/2")
    require(certainly_lt((ln(4) + Fr(4, 3)) * Fr(1, 4), 1), "(ln4 + 4/3)/4 < 1")
    require(certainly_le(ln(Fr(4, 3)), Fr(1, 3)), "ln(1/(1-eps)) <= eps/(1-eps) at eps = 1/4")
    ok(g, "normalized entropy of IP_m >= m ln 2 - 1/2 for m <= 60; (ln4+4/3)/4 < 1")
    # comparison lemma, Fourier lemma (d) and (e), correlation lemma
    cnt = 0
    for _ in range(40):
        N = 3
        S = 8
        msk = rng.below(1 << S)
        u = [Fr(rng.rint(0, 3)) if (msk >> x) & 1 else Fr(0) for x in range(S)]
        v = [Fr(rng.rint(0, 3)) if not (msk >> x) & 1 else Fr(0) for x in range(S)]
        uh, vh = fwht(u), fwht(v)
        if sq(uh) == 0 or sq(vh) == 0:
            continue
        require(sum(a * b for a, b in zip(uh, vh)) == 0, "sum z = E uv = 0")
        diff = psi_hat(uh, vh) - phi_hat(uh, vh)
        require(certainly_le(I(diff.absmax()), 2 * INV_E * sqrt_I(sq(uh) * sq(vh))), "comparison lemma")
        cnt += 1
    ok(g, "comparison |Psi - Phi| <= (2/e)UV on %d random pairs with disjoint supports" % cnt)
    for N in (2, 3):
        S = 1 << N
        affs = set()
        for eta in range(S):
            for c in (0, 1):
                affs.add(aff_mask(eta, c, N))
        for fm in range(1 << S):
            B = specnorm(sign_list(fm, N))
            require(B >= 1 and ((B == 1) == (fm in affs)), "B >= 1 with equality iff affine")
    for _ in range(30):
        N = 4
        rho = rng.rint(1, 4)
        forms = [(rng.below(16), rng.below(2)) for _ in range(rho)]
        V = full_mask(N)
        for eta, c in forms:
            V &= full_mask(N) ^ aff_mask(eta, c, N)
        if V == 0:
            continue
        size = popc(V)
        codim = {16: 0, 8: 1, 4: 2, 2: 3, 1: 4}[size]
        require(specnorm(ind_list(V, N)) == 1, "spectral norm of a subspace indicator")
        if codim >= 1:
            require(specnorm([1 - 2 * t for t in ind_list(V, N)]) == 3 - Fr(4, 2 ** codim), "3 - 2^(2-rho)")
    ok(g, "spectral norm: B >= 1, with equality exactly for the 2^(N+1) affine signs (all f, N = 2,3); "
          "||1_V||_A = 1 and ||1-2*1_V||_A = 3 - 2^(2-rho)")
    tested = 0
    for m, b in ((2, 2), (3, 3)):
        N = 2 * m
        S = 1 << N
        gm = ip_mask(m)
        gsign = sign_list(gm, N)
        for trial in range(25):
            flips = 0
            for _ in range(trial % (S >> 3)):
                flips |= 1 << rng.below(S)
            fm = gm ^ flips
            fs = sign_list(fm, N)
            c = abs(rdiv(sum(a * bb for a, bb in zip(fs, gsign)), S))
            cbar = c - Fr(1, 2 ** b)
            if cbar <= 0:
                continue
            u = ind_list(fm, N)
            P = Fr(sum(u), S)
            require(4 * P * (1 - P) >= cbar * cbar, "4PQ >= cbar^2")
            _, _, form, _, _, _, _ = root_forms(fm, N)
            ent = lin_value(form).div(sqrt_I(P * (1 - P)))
            bound = cbar * cbar * Fr(1, 4) * (LN2 * b - ln(rdiv(2, cbar * cbar)))
            require(certainly_le(bound, ent), "Fourier entropy under correlation")
            tested += 1
    ok(g, "correlation lemma E(f) >= (cbar^2/4)(b ln2 - ln(2/cbar^2)) and 4PQ >= cbar^2 on %d perturbations "
          "of IP_2, IP_3" % tested)


# =============================================================================
# E. The leaf lemma: matrix algebra, zero-coordinate cancellation, strip bounds
# =============================================================================
def unit_phase(rng):
    p, q = rng.rint(-9, 9), rng.rint(-9, 9)
    if p == 0 and q == 0:
        p = 1
    n = p * p + q * q
    return (Fr(p * p - q * q, n), Fr(2 * p * q, n))


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def leaf_case(lmask, u, v, N, rng, stats):
    S = 1 << N
    ls = sign_list(lmask, N)
    lh = fwht(ls)
    B = sum(abs(c) for c in lh)
    for x in range(S):
        require(u[x] == 0 or ls[x] == -1, "u supported in {l = -1}")
        require(v[x] == 0 or ls[x] == 1, "v supported in {l = 1}")
    uh, vh = fwht(u), fwht(v)
    U2, V2 = sq(uh), sq(vh)
    if U2 == 0 or V2 == 0:
        return False
    A = [[lh[gm ^ gp] for gp in range(S)] for gm in range(S)]
    for gm in range(S):
        require(sum(abs(t) for t in A[gm]) == B, "row sums equal B")
        for gq in range(S):
            require(sum(A[gm][gp] * A[gp][gq] for gp in range(S)) == (1 if gm == gq else 0), "A^2 = I")
        require(sum(A[gm][gp] * uh[gp] for gp in range(S)) == -uh[gm], "A alpha = -alpha")
        require(sum(A[gm][gp] * vh[gp] for gp in range(S)) == vh[gm], "A beta = beta")
    require(sum(a * b for a, b in zip(uh, vh)) == 0, "<alpha, beta> = 0")
    K = [gp for gp in range(S) if uh[gp] != 0]
    J = [gm for gm in range(S) if vh[gm] != 0]
    # G(0) * UV = sum_{gm in J, gp in K} A u v = 0
    require(sum(A[gm][gp] * uh[gp] * vh[gm] for gm in J for gp in K) == 0, "G(0) = 0")
    # UV * G'(0) from the full double sum, as an exact log-linear form
    terms = []
    for gm in J:
        for gp in K:
            cf = A[gm][gp] * uh[gp] * vh[gm]
            if cf == 0:
                continue
            terms += [(cf, abs(uh[gp])), (-cf * Fr(1, 2), U2), (-cf, abs(vh[gm])), (cf * Fr(1, 2), V2)]
    full = loglin(terms)
    phi_form = loglin([(a * b, abs(a * b)) for a, b in zip(uh, vh) if a * b != 0])
    require(full == phi_form, "UV G'(0) = Phi(u,v) exactly")
    # zero-coordinate cancellation
    for gp in K:
        if gp in J:
            continue
        total = uh[gp] * sum(A[gm][gp] * vh[gm] for gm in J)
        require(total == 0, "coefficient of ln|alpha| vanishes on K minus J")
        if any(A[gm][gp] * uh[gp] * vh[gm] != 0 for gm in J):
            stats["nontrivialK"] += 1
    for gm in J:
        if gm in K:
            continue
        total = -vh[gm] * sum(A[gm][gp] * uh[gp] for gp in K)
        require(total == 0, "coefficient of ln|beta| vanishes on J minus K")
        if any(A[gm][gp] * uh[gp] * vh[gm] != 0 for gp in K):
            stats["nontrivialJ"] += 1
    # strip bounds with rational unit phases (Pythagorean points)
    for _ in range(6):
        om_a = {gp: unit_phase(rng) for gp in K}
        om_b = {gm: unit_phase(rng) for gm in J}
        z0 = (Fr(0), Fr(0))
        z1 = (Fr(0), Fr(0))
        zm = (Fr(0), Fr(0))
        for gm in J:
            sb = 1 if vh[gm] > 0 else -1
            for gp in K:
                if A[gm][gp] == 0:
                    continue
                sa = 1 if uh[gp] > 0 else -1
                ph = cmul(om_a[gp], om_b[gm])
                c0 = A[gm][gp] * uh[gp] * vh[gm]
                c1 = A[gm][gp] * uh[gp] * abs(uh[gp]) * rdiv(sb, U2)
                cm = A[gm][gp] * vh[gm] * abs(vh[gm]) * rdiv(sa, V2)
                z0 = (z0[0] + c0 * ph[0], z0[1] + c0 * ph[1])
                z1 = (z1[0] + c1 * ph[0], z1[1] + c1 * ph[1])
                zm = (zm[0] + cm * ph[0], zm[1] + cm * ph[1])
        require(z0[0] ** 2 + z0[1] ** 2 <= U2 * V2, "|G| <= 1 on the imaginary axis")
        require(z1[0] ** 2 + z1[1] ** 2 <= B * B, "|G| <= B on Re w = 1")
        require(zm[0] ** 2 + zm[1] ** 2 <= B * B, "|G| <= B on Re w = -1")
    UV = sqrt_I(U2 * V2)
    ph = lin_value(phi_form)
    ps = psi_hat(uh, vh)
    if B == 1:
        require(phi_form == {} and loglin([(a * b, rdiv(a * a, U2) + rdiv(b * b, V2))
                                             for a, b in zip(uh, vh) if a * b != 0]) == {},
                "affine leaf: Psi = Phi = 0 exactly")
        stats["affine"] += 1
    else:
        require(certainly_le(I(ph.absmax()), (1 + EE * ln(B)) * UV), "|Phi| <= (1 + e ln B) UV")
        require(certainly_le(I(ps.absmax()), (1 + 2 * INV_E + EE * ln(B)) * UV), "|Psi| <= (1+2/e+e ln B) UV")
        stats["general"] += 1
    return True


def group_E():
    g = "E"
    rng = Rng(53)
    stats = {"nontrivialK": 0, "nontrivialJ": 0, "affine": 0, "general": 0}
    N, S = 4, 16
    # structured cases: l = sign of an AND of two parities, u, v indicators of subspaces
    done = 0
    while done < 12:
        e1, e2, e3 = rng.below(S), rng.below(S), rng.below(S)
        c1, c2, c3 = rng.below(2), rng.below(2), rng.below(2)
        Vm = (full_mask(N) ^ aff_mask(e1, c1, N)) & (full_mask(N) ^ aff_mask(e2, c2, N))
        Wm = aff_mask(e1, c1, N) & (full_mask(N) ^ aff_mask(e3, c3, N))
        if Vm == 0 or Wm == 0 or popc(Vm) != 4 or popc(Wm) != 4:
            continue
        lmask = Vm
        u = [Fr((Vm >> x) & 1) for x in range(S)]
        scale = rng.rint(1, 3)
        v = [Fr(((Wm >> x) & 1) * scale) for x in range(S)]
        if leaf_case(lmask, u, v, N, rng, stats):
            done += 1
    for _ in range(24):
        lmask = rng.below(1 << S)
        u = [Fr(rng.rint(0, 3)) if (lmask >> x) & 1 else Fr(0) for x in range(S)]
        v = [Fr(rng.rint(0, 3)) if not (lmask >> x) & 1 else Fr(0) for x in range(S)]
        leaf_case(lmask, u, v, N, rng, stats)
    for _ in range(8):
        lmask = aff_mask(rng.rint(1, S - 1), rng.below(2), N)
        u = [Fr(rng.rint(0, 3)) if (lmask >> x) & 1 else Fr(0) for x in range(S)]
        v = [Fr(rng.rint(0, 3)) if not (lmask >> x) & 1 else Fr(0) for x in range(S)]
        leaf_case(lmask, u, v, N, rng, stats)
    require(stats["nontrivialK"] > 0 and stats["nontrivialJ"] > 0, "zero-coordinate cancellation exercised")
    ok(g, "A symmetric, A^2 = I, row sums B, A alpha = -alpha, A beta = beta, <alpha,beta> = 0, G(0) = 0 "
          "(%d general and %d affine leaves on F_2^4)" % (stats["general"], stats["affine"]))
    ok(g, "UV G'(0) = Phi(u,v) exactly; zero-coordinate coefficients vanish identically "
          "(%d + %d nontrivial cancellations)" % (stats["nontrivialK"], stats["nontrivialJ"]))
    ok(g, "strip bounds |G| <= 1 (Re w = 0) and |G| <= B (Re w = +-1) at rational unit phases; "
          "|Phi| <= (1+e ln B)UV and |Psi| <= (1+2/e+e ln B)UV; Psi = Phi = 0 at affine leaves")


# =============================================================================
# F. Numerical constants
# =============================================================================
def group_F():
    g = "F"
    require(certainly_lt(2 * INV_E, Fr(7358, 10000)) and certainly_lt(CSTAR, Fr(59378, 10000)), "C_* < 5.9378")
    require(certainly_lt(Fr(42019, 10000) + 1 + Fr(7358, 10000), 6) and certainly_lt(CSTAR, 6), "C_* < 6")
    require(certainly_le(EE, CSTAR), "e <= C_*")
    ok(g, "C_* = Lambda + 1 + 2/e in [%s, %s] < 5.9378 < 6, and e <= C_*" % (dec(CSTAR.lo, 5), dec(CSTAR.hi, 5)))
    require(certainly_lt(Fr(6931, 10000), LN2) and certainly_lt(Fr(8122, 10 ** 6), LN2 * Fr(9, 768))
            and Fr(8122, 10 ** 6) > Fr(1, 124) and 124 ** 2 == 15376, "9 ln2/768 > 1/124")
    require(Fr(32, 9) ** 2 <= 256 and Fr(3, 4) ** 2 * Fr(1, 24) * Fr(1, 2) == Fr(9, 16 * 24 * 2), "b-threshold algebra")
    ok(g, "9 ln 2/768 > 0.008122 > 1/124, 124^2 = 15376, (32/9)^2 <= 256")
    require(certainly_lt(Fr(16494, 10 ** 5), LN2.div(LAMBDA)) and 37 * Fr(16494, 10 ** 5) ** 2 > Fr(10065, 10000),
            "ln2/Lambda > 1/sqrt(37)")
    require(certainly_lt(Fr(1, 2), LAMBDA), "Lambda > 1/2")
    for m in range(1, 301):
        ent = sqrt_I(1 - Fr(1, 4 ** m)) * ln(4 ** m - 1) * Fr(1, 2)
        val = 1 + ent.div(LAMBDA)
        require(certainly_lt(Fr(m * m, 37), val * val), "IP lower bound m^2/37")
    ok(g, "ln2/Lambda > 0.16494 > 1/sqrt(37); m^2/37 < (1 + E(IP_m)/Lambda)^2 for m <= 300")
    require(certainly_lt((8 * LAMBDA).div(LN2), Fr(485, 10)) and certainly_lt(sqrt_I(Fr(485, 10)), 7),
            "sqrt(8 Lambda/ln2) < 7")
    require(certainly_lt(I(Fr(1, 8)), (2 - SQRT2) * (2 - SQRT2)), "2^(-3/2) < 2 - sqrt2")
    for m in range(2, 40):
        # 2^-m + 2^(1/2 - m/4) <= 2^(1 - m/4)  <=>  2^(-3m/4) <= 2 - sqrt2 ; check via 4th powers
        require(certainly_le(I(Fr(1, 2 ** (3 * m))), ((2 - SQRT2) * (2 - SQRT2)) * ((2 - SQRT2) * (2 - SQRT2))),
                "correlation constant")
    ok(g, "8 Lambda/ln 2 < 48.5 < 49; 2^-m + 2^(1/2-m/4) <= 2^(1-m/4) for m >= 2")
    require(certainly_lt(Fr(4804, 10000), LN2 * LN2) and certainly_lt(CSTAR * CSTAR, Fr(3526, 100))
            and Fr(4804, 10000) * 75 > Fr(3526, 100), "(ln2)^2/C_*^2 > 1/75")
    wmax = CSTAR + EE * LN3
    require(certainly_lt(wmax * wmax * Fr(1, 180), LN2 * LN2), "1/180 example")
    ok(g, "(ln 2)^2 > 0.4804, C_*^2 < 35.26, 0.4804/35.26 > 1/75; (ln2)^2/(C_*+e ln3)^2 > 1/180")
    require(certainly_lt(INV_E + LN3, Fr(14666, 10000)) and certainly_lt(SQRT2, Fr(141422, 10 ** 5))
            and certainly_lt(sqrt_I(Fr(2, 3)), Fr(8165, 10000)), "decimal bounds for C_cl")
    require(1 + rdiv(2, 1 - Fr(8165, 10000)) < Fr(118992, 10000), "1 + 2/(1-0.8165) < 11.8992")
    require(Fr(14666, 10000) * Fr(141422, 10 ** 5) * Fr(118992, 10000) < Fr(2469, 100), "product < 24.69")
    require(certainly_lt(C_CL, Fr(2469, 100)) and certainly_le(C_CL + 1, 26) and certainly_le(EE, 26), "C_cl < 25")
    ok(g, "C_cl = sqrt2 (1/e + ln3)(1 + 2/(1-sqrt(2/3))) in [%s, %s] < 24.69 < 25" % (dec(C_CL.lo, 4), dec(C_CL.hi, 4)))


# =============================================================================
# G. Upper bounds: explicit formulas, the isometry, the recursion, the circuit
# =============================================================================
def group_G():
    g = "G"
    # IP_1
    affs1 = {aff_mask(eta, c, 2) for eta in range(4) for c in (0, 1)}
    require(ip_mask(1) not in affs1, "IP_1 is not affine")
    f = ip_formula(1, [0, 1], 2)
    require(tt_eval(f, 2, {}) == ip_mask(1) and len(leaves_of(f)) == 2, "IP_1 with 2 leaves")
    # IP_2: six leaves; zero set is the union of three planes
    f2 = ip2_formula([0, 1, 2, 3])
    require(tt_eval(f2, 4, {}) == ip_mask(2) and len(leaves_of(f2)) == 6, "IP_2 with 6 leaves")
    planes = []
    a_zero = [x for x in range(16) if x & 3 == 0]
    b_zero = [x for x in range(16) if x >> 2 == 0]
    third = [x for x in range(16) if (x & 1) == ((x >> 3) & 1) and ((x >> 1) & 1) == ((x >> 2) & 1)]
    planes = [set(a_zero), set(b_zero), set(third)]
    zeros = {x for x in range(16) if not (ip_mask(2) >> x) & 1}
    require(all(len(p) == 4 for p in planes) and planes[0] & planes[1] == planes[0] & planes[2]
            == planes[1] & planes[2] == {0}, "three planes meeting in 0")
    require(planes[0] | planes[1] | planes[2] == zeros and len(zeros) == 10, "zero set of IP_2")
    ok(g, "L(IP_1) = 2; the 6-leaf formula computes IP_2; its zero set is three planes, 12-3+1 = 10 points")
    # IP_3: the linear map, the isometry, the expansion and the table
    pos = {nm: i for i, nm in enumerate(IP3_NAMES)}

    def lin(names, x):
        return sum((x >> pos[nm]) & 1 for nm in names) & 1
    images = set()
    for x in range(64):
        u = [lin(IP3_U[j], x) for j in range(3)]
        v = [lin(IP3_V[j], x) for j in range(3)]
        images.add(tuple(u + v))
        ipx = popc((x & 7) & (x >> 3)) & 1
        require(sum(u[j] * v[j] for j in range(3)) & 1 == ipx, "isometry IP_3(Mx) = IP_3(x)")
    require(len(images) == 64, "M is bijective")
    f3 = ip3_formula([0, 1, 2, 3, 4, 5])
    require(tt_eval(f3, 6, {}) == ip_mask(3) and len(leaves_of(f3)) == 12, "IP_3 with 12 leaves")

    def polymul(p, q):
        r = set()
        for m1 in p:
            for m2 in q:
                r ^= {m1 | m2}
        return r

    def lin_poly(names):
        return {frozenset([nm]) for nm in names}

    def P(*monos):
        r = set()
        for mo in monos:
            r ^= {frozenset(mo.split("*")) if mo != "1" else frozenset()}
        return r
    sb = ["a1*b1", "a1*b2", "a1*b3"]
    exp = [
        P(*["a%d*b%d" % (j, k) for j in (1, 2, 3) for k in (1, 2, 3)], "b1", "b2", "b1*b3", "b2*b3"),
        P("a1*a2", "a1*a3", "a2*a3", "a3", *sb, "a2*b2", "a3*b1", "a3*b3", "b2", "b1*b2", "b2*b3"),
        P("a1*a2", "a1*a3", "a2*a3", "a3", "a1*b1", "a2*b1", "a2*b2", "a2*b3", "a3*b2", "a3*b3",
          "b1", "b1*b2", "b1*b3"),
    ]
    total = set()
    for j in range(3):
        prod = polymul(lin_poly(IP3_U[j]), lin_poly(IP3_V[j]))
        require(prod == exp[j], "expansion of u_%d v_%d" % (j + 1, j + 1))
        total ^= prod
    require(total == P("a1*b1", "a2*b2", "a3*b3"), "sum u_j v_j = sum a_j b_j")
    table = [("011", "011", "001", "100"), ("011", "111", "100", "011"), ("101", "101", "000", "110"),
             ("101", "111", "111", "000"), ("110", "110", "001", "010"), ("110", "111", "100", "000"),
             ("111", "011", "010", "000"), ("111", "101", "000", "001"), ("111", "110", "010", "101")]
    pts = []
    for x in range(64):
        a, b = x & 7, x >> 3
        if popc(a & b) == 2:
            pts.append(x)
    require(len(pts) == 9, "nine points with exactly two a_j b_j = 1")
    seen = set()
    for (sa, sb_, su, sv) in table:
        x = 0
        for i, ch in enumerate(sa):
            x |= int(ch) << i
        for i, ch in enumerate(sb_):
            x |= int(ch) << (3 + i)
        u = "".join(str(lin(IP3_U[j], x)) for j in range(3))
        v = "".join(str(lin(IP3_V[j], x)) for j in range(3))
        require(u == su and v == sv, "table row (%s,%s)" % (sa, sb_))
        require(all(not (su[j] == "1" and sv[j] == "1") for j in range(3)), "T_3(Mx) = 0 on the table")
        seen.add(x)
    require(seen == set(pts), "table lists exactly the nine points")
    ok(g, "IP_3: M bijective, IP_3(Mx) = IP_3(x), the three expansions over F_2, the 9-row table, 12 leaves")
    # recursive composition, checked on all inputs
    for m in range(1, 7):
        N = 2 * m
        fm = ip_formula(m, list(range(N)), N)
        require(tt_eval(fm, N, {}) == ip_mask(m), "composed formula for IP_%d" % m)
        require(len(leaves_of(fm)) == L_rec(m), "leaf count for IP_%d" % m)
        neg = negate(fm, N)
        require(tt_eval(neg, N, {}) == full_mask(N) ^ ip_mask(m), "negation of a DM o XOR formula")
    ok(g, "XOR composition (h & ~k) | (~h & k): formulas for IP_1..IP_6 with 2, 6, 12, 24, 36, 48 leaves, "
          "checked on all inputs")
    for m in range(2, 301):
        require(L_rec(m) <= 2 * m * m - 2, "L(IP_m) <= 2m^2 - 2")
    for t in range(0, 7):
        m = 3 * 2 ** t
        require(3 * L_rec(m) <= 4 * m * m, "4/3 m^2")
        if t >= 1:
            m2 = 2 ** t
            require(2 * L_rec(m2) <= 3 * m2 * m2, "3/2 m^2")
    ok(g, "recursion: L(IP_m) <= 2m^2-2 (2 <= m <= 300), <= (4/3)m^2 at m = 3*2^t, <= (3/2)m^2 at m = 2^t")
    # the O(m) circuit of the remark
    for m in range(1, 6):
        N = 2 * m
        full = full_mask(N)
        lit = [aff_mask(1 << i, 0, N) for i in range(N)]
        gates = 0
        pk = lit[0] & lit[m]
        npk = (full ^ lit[0]) | (full ^ lit[m])
        gates += 2
        for k in range(1, m):
            pi = lit[k] & lit[m + k]
            npi = (full ^ lit[k]) | (full ^ lit[m + k])
            pk, npk = (pk & npi) | (npk & pi), (pk & pi) | (npk & npi)
            gates += 2 + 6
        require(pk == ip_mask(m) and npk == full ^ ip_mask(m) and gates <= 8 * m, "circuit for IP_m")
    ok(g, "the circuit (P_k, not P_k) computes IP_m and its complement with at most 8m gates (m <= 5)")


# =============================================================================
# H. Spectral norms of gadgets
# =============================================================================
def cells(nd, N):
    """cell partition of Lemma gadgets (d): list of (cellmask, eta, c)"""
    full = full_mask(N)
    if nd.kind == "leaf":
        return [(full, nd.eta, nd.c)]
    left, right = cells(nd.kids[0], N), cells(nd.kids[1], N)
    out = []
    for (C1, e1, c1) in left:
        for (C2, e2, c2) in right:
            C = C1 & C2
            if C == 0:
                continue
            if nd.kind == "xor":
                out.append((C, e1 ^ e2, c1 ^ c2))
                continue
            one = C & aff_mask(e1, c1, N)
            zero = C & (full ^ aff_mask(e1, c1, N))
            if nd.kind == "and":
                if zero:
                    out.append((zero, 0, 0))
                if one:
                    out.append((one, e2, c2))
            else:
                if zero:
                    out.append((zero, e2, c2))
                if one:
                    out.append((one, 0, 1))
    return out


def is_affine_set(C, N):
    pts = [x for x in range(1 << N) if (C >> x) & 1]
    return all((C >> (x ^ y ^ z)) & 1 for x in pts for y in pts for z in pts)


def group_H():
    g = "H"
    rng = Rng(61)
    N = 4
    full = full_mask(N)
    for _ in range(40):
        k = rng.rint(1, 4)
        conj = full
        for _ in range(k):
            conj &= aff_mask(rng.below(16), rng.below(2), N)
        for t in (conj, full ^ conj):
            require(specnorm(sign_list(t, N)) < 3, "AND/OR of affine literals has B < 3")
    ok(g, "(a) AND and OR of affine literals: B < 3 (40 random cases)")

    def pdt(depth):
        if depth == 0 or rng.below(3) == 0:
            return ("leaf", rng.below(2)), 1
        eta = rng.rint(1, 15)
        l0, n0 = pdt(depth - 1)
        l1, n1 = pdt(depth - 1)
        return ("q", eta, l0, l1), n0 + n1

    def pdt_eval(t, x):
        while t[0] == "q":
            t = t[3] if popc(t[1] & x) & 1 else t[2]
        return t[1]
    for _ in range(40):
        t, lam = pdt(3)
        msk = sum(1 << x for x in range(16) if pdt_eval(t, x))
        require(specnorm(sign_list(msk, N)) <= lam, "PDT bound")
    ok(g, "(b) parity decision trees: B <= number of leaves (40 random trees)")
    for _ in range(30):
        k = 3
        M = [rng.below(16) for _ in range(k)]
        h = rng.below(1 << (1 << k))
        msk = 0
        for x in range(16):
            y = sum(((popc(M[i] & x) & 1) << i) for i in range(k))
            if (h >> y) & 1:
                msk |= 1 << x
        B = specnorm(sign_list(msk, N))
        require(B * B <= 2 ** k, "functions of k linear forms")
    bent2 = [0b0011, 0b0101]
    for M in ([1, 2], [3, 5], bent2):
        msk = sum(1 << x for x in range(16) if (popc(M[0] & x) & 1) and (popc(M[1] & x) & 1))
        require(specnorm(sign_list(msk, N)) == 2, "bent function of 2 forms: B = 2")
    require(specnorm(sign_list(ip_mask(2), 4)) == 4, "IP_2 is bent on F_2^4: B = 4")
    ok(g, "(c) functions of k linear forms: B <= 2^(k/2); bent cases attain 2 (k = 2) and 4 (IP_2, k = 4)")
    for _ in range(40):
        nleaves = rng.rint(2, 6)
        f = binarize(rand_formula(rng, N, nleaves, general=False, kinds=("and", "or", "xor")))
        t = count_gates(f, ("and", "or"))
        cl = cells(f, N)
        msk = tt_eval(f, N, {})
        union = 0
        for (C, eta, c) in cl:
            require(union & C == 0, "cells disjoint")
            union |= C
            require(is_affine_set(C, N), "cell is an affine subspace")
            require((msk & C) == (aff_mask(eta, c, N) & C), "function affine on the cell")
        require(union == full and len(cl) <= 2 ** t, "at most 2^t cells")
        require(specnorm(sign_list(msk, N)) <= 2 ** t, "B <= 2^t")
    ok(g, "(d) AND/OR/XOR formulas over affine leaves with t AND/OR gates: <= 2^t affine cells, B <= 2^t")


# =============================================================================
# I. The cluster decomposition (second proof)
# =============================================================================
class TN:
    __slots__ = ("A", "C", "kids", "parent", "leaf", "mu", "hA", "hC", "lvs")


def build_T(w, labels, N):
    _, a, c = labels[id(w)]
    S = 1 << N
    A = C = 0
    for x in range(S):
        require(a[x] in (0, 1) and c[x] in (0, 1), "deterministic masses")
        A |= int(a[x]) << x
        C |= int(c[x]) << x
    if A == 0 or C == 0:
        return None
    t = TN()
    t.A, t.C, t.parent, t.leaf, t.kids = A, C, None, None, []
    if w.kind == "leaf":
        t.leaf = w
        return t
    kids = [k for k in (build_T(ch, labels, N) for ch in w.kids) if k is not None]
    require(len(kids) >= 1, "a nonempty rectangle has a nonempty child")
    if len(kids) == 1:
        return kids[0]
    require(len(kids) == 2, "binary formula")
    k1, k2 = kids
    part_or = k1.C == k2.C == C and k1.A & k2.A == 0 and k1.A | k2.A == A
    part_and = k1.A == k2.A == A and k1.C & k2.C == 0 and k1.C | k2.C == C
    require(part_or or part_and, "children rectangles partition the parent rectangle")
    t.kids = kids
    for k in kids:
        k.parent = t
    return t


def t_nodes(t):
    out, st = [], [t]
    while st:
        z = st.pop()
        out.append(z)
        st.extend(z.kids)
    return out


def cl_norm(cl):
    if cl[0] == "D" and cl[2].parent is cl[1]:
        z, z2 = cl[1], cl[2]
        sib = z.kids[0] if z.kids[1] is z2 else z.kids[1]
        return ("F", sib)
    return cl


def cl_leaves(cl):
    if cl[0] == "F":
        return cl[1].lvs
    return cl[1].lvs - cl[2].lvs


def cl_kernel(cl, S):
    z = cl[1]
    d = [z.hA[gm] * z.hC[gm] for gm in range(S)]
    if cl[0] == "D":
        z2 = cl[2]
        d = [d[gm] - z2.hA[gm] * z2.hC[gm] for gm in range(S)]
    return d


def split_cluster(cl, area):
    m = area(cl)
    if cl[0] == "F":
        z = cl[1]
        if not z.kids:
            return None, []
        zs = z
        while True:
            nxt = [k for k in zs.kids if 3 * k.mu > 2 * m]
            if not nxt:
                break
            require(len(nxt) == 1, "at most one heavy child")
            zs = nxt[0]
        if not zs.kids:
            require(zs is not z, "A1 moves at least once")
            return "A1", [("F", zs), cl_norm(("D", z, zs))]
        zp = max(zs.kids, key=lambda k: k.mu)
        return "A2", [("F", zp), cl_norm(("D", z, zp))]
    z, z2 = cl[1], cl[2]
    path = [z2]
    while path[-1] is not z:
        path.append(path[-1].parent)
    path.reverse()
    k = len(path) - 1
    require(k >= 2, "difference cluster with at least two side subtrees")
    sides = [(path[j].kids[0] if path[j].kids[1] is path[j + 1] else path[j].kids[1]) for j in range(k)]
    acc, js = Fr(0), None
    for j in range(k):
        acc += sides[j].mu
        if 2 * acc >= m:
            js = j
            break
    parts = [("F", sides[js])]
    if js >= 1:
        parts.append(cl_norm(("D", path[0], path[js])))
    if js <= k - 2:
        parts.append(cl_norm(("D", path[js + 1], path[k])))
    return "B", parts


def cluster_check(root, N, rng, name, stats):
    S = 1 << N
    root = binarize(root)
    memo = {}
    out = tt_eval(root, N, memo)
    require(out != 0 and out != full_mask(N), "nonconstant")
    memo, labels, lv = routing(root, N, rng, True)
    T = build_T(root, labels, N)
    nodes = t_nodes(T)
    for z in nodes:
        z.mu = Fr(popc(z.A) * popc(z.C), 4 ** N)
        z.hA = fwht(ind_list(z.A, N))
        z.hC = fwht(ind_list(z.C, N))
    for z in reversed(nodes):
        z.lvs = frozenset([id(z)]) if not z.kids else z.kids[0].lvs | z.kids[1].lvs
    P, Qp = Fr(popc(out), S), Fr(S - popc(out), S)
    require(T.mu == P * Qp, "root rectangle has area PQ")
    leafnodes = {id(z): z for z in nodes if not z.kids}
    require(sum(z.mu for z in leafnodes.values()) == P * Qp, "leaf rectangles partition the root")

    def area(cl):
        a = sum(leafnodes[i].mu for i in cl_leaves(cl))
        require(a == (cl[1].mu if cl[0] == "F" else cl[1].mu - cl[2].mu), "cluster area")
        return a
    # build the cluster tree
    tree = []          # entries: (cluster, parent index)
    todo = [(("F", T), -1)]
    children = {}
    while todo:
        cl, par = todo.pop()
        idx = len(tree)
        tree.append((cl, par))
        if par >= 0:
            children.setdefault(par, []).append(idx)
        rule, parts = split_cluster(cl, area)
        if rule is None:
            require(len(cl_leaves(cl)) == 1, "terminal clusters are single leaves")
            continue
        m = area(cl)
        require(2 <= len(parts) <= 3, "two or three parts")
        lsets = [cl_leaves(p) for p in parts]
        require(all(len(s) >= 1 for s in lsets) and sum(len(s) for s in lsets) == len(cl_leaves(cl))
                and frozenset().union(*lsets) == cl_leaves(cl), "parts partition the cluster")
        ar = [area(p) for p in parts]
        if rule == "A1":
            require(3 * ar[0] > 2 * m and 3 * ar[1] < m, "rule A1 areas")
        elif rule == "A2":
            require(all(m <= 3 * a <= 2 * m for a in ar), "rule A2 areas")
        else:
            require(all(2 * a <= m for a in ar[1:]), "rule B segment areas")
        stats["splits"] += 1
        for p in parts:
            todo.append((p, idx))
    # rank-two bound, defect lemma, decay, charging, theorem
    ker = [cl_kernel(cl, S) for (cl, _) in tree]
    mvals = [area(cl) for (cl, _) in tree]
    phis = []
    for d, m in zip(ker, mvals):
        s1 = sum(abs(t) for t in d)
        require(s1 * s1 <= 2 * m, "rank-two bound")
        phis.append(phi_list(d))
    cdef = SQRT2 * (INV_E + LN3)
    for par, kids in children.items():
        for gm in range(S):
            require(ker[par][gm] == sum(ker[k][gm] for k in kids), "kernels add up")
        lhs = phis[par] - sum((phis[k] for k in kids), I(0))
        rhs = cdef * sum((sqrt_I(mvals[k]) for k in kids), I(0))
        require(certainly_le(I(lhs.absmax()), rhs), "first-order defect lemma")
    for idx, (cl, par) in enumerate(tree):
        if par < 0 or tree[par][1] < 0:
            continue
        if len(cl_leaves(cl)) > 1:
            require(3 * mvals[idx] <= 2 * mvals[tree[par][1]], "area decay")
            stats["decay"] += 1
    lhs = sum((sqrt_I(mvals[i]) for i in range(1, len(tree))), I(0))
    leaf_sum = sum((sqrt_I(z.mu) for z in leafnodes.values()), I(0))
    require(certainly_le(lhs, (1 + I(2).div(1 - sqrt_I(Fr(2, 3)))) * leaf_sum), "charging lemma")
    # the theorem
    _, _, form, _, _, _, _ = root_forms(out, N)
    ent = lin_value(form).div(sqrt_I(P * Qp))
    rhs = I(0)
    rhs26 = I(0)
    for z in leafnodes.values():
        Bi = specnorm(sign_list(leaf_mask(z.leaf, N), N))
        pi = rdiv(z.mu, P * Qp)
        extra = I(0) if Bi == 1 else 1 + EE * ln(Bi)
        rhs = rhs + sqrt_I(pi) * (C_CL + extra)
        rhs26 = rhs26 + sqrt_I(pi) * (1 + ln(Bi)) * 26
        lt = leaf_mask(z.leaf, N)
        require(all(not (z.A >> x) & 1 or (lt >> x) & 1 for x in range(S)), "a_i supported in {l_i = -1}")
        require(all(not (z.C >> x) & 1 or not (lt >> x) & 1 for x in range(S)), "c_i supported in {l_i = 1}")
    require(certainly_le(ent, rhs) and certainly_le(ent, rhs26), "cluster theorem")
    stats["formulas"] += 1
    stats["clusters"] += len(tree)


def group_I():
    g = "I"
    rng = Rng(71)
    stats = {"formulas": 0, "clusters": 0, "splits": 0, "decay": 0}
    for m in (1, 2, 3, 4):
        N = 2 * m
        for rep in range((3, 3, 2, 1)[m - 1]):
            cluster_check(ip_formula(m, list(range(N)), N), N, rng, "IP_%d" % m, stats)
    n_rand = 0
    while n_rand < 30:
        N = 3
        f = rand_formula(rng, N, rng.rint(3, 7), general=True)
        out = tt_eval(f, N, {})
        if out == 0 or out == full_mask(N):
            continue
        cluster_check(f, N, rng, "random", stats)
        n_rand += 1
    ok(g, "cluster trees for %d deterministic routings (IP_1, ..., IP_4 and random formulas with general "
          "leaves): %d clusters, %d splits by rules A1/A2/B" % (stats["formulas"], stats["clusters"],
                                                               stats["splits"]))
    ok(g, "rank-two bound (exact), first-order defect lemma, area decay (%d chains), charging lemma, "
          "and the cluster theorem with C_cl and with the constant 26" % stats["decay"])


# =============================================================================
# J. Causal verification on a bipartite supply graph
# =============================================================================
def Ex(keys):
    """n^n / prod c^c  =  2^(n H) for the uniform distribution on n points"""
    n = len(keys)
    cnt = {}
    for k in keys:
        cnt[k] = cnt.get(k, 0) + 1
    den = 1
    for c in cnt.values():
        den *= c ** c
    return Fr(n ** n, den)


def run_protocol(msgs, out_proc, out_fn, priv):
    st = {p: {"priv": priv[p], "recv": {}} for p in priv}
    Z = []
    for e, (s, r, w, fn) in enumerate(msgs):
        val = tuple(fn(st[s]))
        require(len(val) == w and all(b in (0, 1) for b in val), "message width")
        st[r]["recv"][e] = val
        Z.append(val)
    return out_fn(st[out_proc]), tuple(Z)


def enumerate_protocol(procs, demands, msgs, out_proc, out_fn):
    slots = [(dn, p) for (dn, u, v) in demands for p in (u, v)]
    accepted = []
    total_diag = 0
    for mask in range(1 << len(slots)):
        priv = {p: {} for p in procs}
        for i, (dn, p) in enumerate(slots):
            priv[p][dn] = (mask >> i) & 1
        diag = all(priv[u][dn] == priv[v][dn] for (dn, u, v) in demands)
        acc, Z = run_protocol(msgs, out_proc, out_fn, priv)
        require(not acc or diag, "soundness: no non-diagonal input is accepted")
        if diag:
            total_diag += 1
            if acc:
                accepted.append(({dn: priv[u][dn] for (dn, u, v) in demands}, Z))
    return accepted, total_diag


def toy_protocol():
    Ls, Rs = (0, 1, 2), (3, 4, 5)
    demands = [("a1", 0, 1), ("a2", 1, 2), ("b1", 3, 4), ("c1", 0, 3), ("c2", 2, 5)]
    msgs = [
        (3, 0, 1, lambda s: (s["priv"]["b1"],)),
        (4, 0, 1, lambda s: (s["priv"]["b1"],)),
        (0, 3, 2, lambda s: (s["priv"]["a1"] ^ (s["recv"][0][0] & s["priv"]["c1"]), s["priv"]["c1"])),
        (1, 3, 1, lambda s: (s["priv"]["a1"],)),
        (1, 4, 1, lambda s: (s["priv"]["a2"],)),
        (2, 4, 1, lambda s: (s["priv"]["a2"],)),
        (2, 5, 1, lambda s: (s["priv"]["c2"],)),
        (3, 0, 1, lambda s: (int((s["recv"][2][0] ^ (s["priv"]["b1"] & s["recv"][2][1])) == s["recv"][3][0]
                                 and s["recv"][2][1] == s["priv"]["c1"]),)),
        (4, 0, 1, lambda s: (int(s["recv"][4][0] == s["recv"][5][0]),)),
        (5, 0, 1, lambda s: (int(s["recv"][6][0] == s["priv"]["c2"]),)),
    ]

    def out_fn(s):
        r = s["recv"]
        return (r[0][0] == r[1][0]) and r[7][0] == 1 and r[8][0] == 1 and r[9][0] == 1 and \
            (r[0][0] | s["priv"]["c1"]) == 1
    return Ls, Rs, demands, msgs, 0, out_fn


def relay_protocol(Ls, Rs, demands):
    rl, rr = Ls[0], Rs[0]
    out_proc = Ls[-1]
    msgs, checks = [], {p: [] for p in Ls + Rs}
    for (dn, u, v) in demands:
        if u in Ls and v in Ls or u in Rs and v in Rs:
            relay = rr if u in Ls else rl
            e1 = len(msgs)
            msgs.append((u, relay, 1, (lambda dn: lambda s: (s["priv"][dn],))(dn)))
            msgs.append((v, relay, 1, (lambda dn: lambda s: (s["priv"][dn],))(dn)))
            checks[relay].append((("recv", e1), ("recv", e1 + 1)))
        else:
            le, re_ = (u, v) if u in Ls else (v, u)
            e1 = len(msgs)
            msgs.append((le, re_, 1, (lambda dn: lambda s: (s["priv"][dn],))(dn)))
            checks[re_].append((("recv", e1), ("priv", dn)))

    def verdict(p, s):
        good = True
        for x, y in checks[p]:
            vx = s["recv"][x[1]][0] if x[0] == "recv" else s["priv"][x[1]]
            vy = s["recv"][y[1]][0] if y[0] == "recv" else s["priv"][y[1]]
            good = good and vx == vy
        return int(good)
    phase2 = {}
    for p in Ls:
        if p != out_proc:
            phase2.setdefault(rr, []).append(len(msgs))
            msgs.append((p, rr, 1, (lambda p: lambda s: (verdict(p, s),))(p)))
    final = []
    for p in Rs:
        final.append(len(msgs))
        msgs.append((p, out_proc, 1, (lambda p: lambda s: (verdict(p, s) & int(all(
            s["recv"][e][0] == 1 for e in phase2.get(p, []))),))(p)))

    def out_fn(s):
        return verdict(out_proc, s) == 1 and all(s["recv"][e][0] == 1 for e in final)
    return msgs, out_proc, out_fn


def group_J():
    g = "J"
    # algebra of the theorem
    rng = Rng(83)
    for _ in range(200):
        p = Fr(rng.rint(1, 50), 100)
        d, t, dl = Fr(rng.rint(0, 40)), Fr(rng.rint(0, 40)), Fr(rng.rint(0, 60), 7)
        lhs = 2 * p * d + 2 * p * (1 - p) * t - 2 * p * dl + p * (1 - 2 * p) * d - 2 * p * dl
        require(lhs == p * (3 - 2 * p) * d + 2 * p * (1 - p) * t - 4 * p * dl, "combination identity")
        require(rdiv(lhs, 2 * p * (1 - p)) == t + rdiv((3 - 2 * p) * d, 2 * (1 - p)) - rdiv(2 * dl, 1 - p),
                "division by 2p(1-p)")
        require(2 * p * (1 - p) * (d + t - dl) + 2 * p * p * (d - dl) == 2 * p * d + 2 * p * (1 - p) * t - 2 * p * dl,
                "minimization over h_a")
        require(2 * p * (1 - p) * (d + t - dl) - (2 * p * d + 2 * p * (1 - p) * t - 2 * p * dl)
                == 2 * p * p * (dl - d), "gap 2p^2(delta - d) when delta > d")
    for n in range(2, 61):
        p = Fr(1, n)
        B = 1
        d, t = 2 * n * (n - 1) * B, 2 * n * n * B
        W = t + rdiv((3 - 2 * p) * d, 2 * (1 - p))
        require(rdiv((3 - 2 * p), 2 * (1 - p)) == Fr(3 * n - 2, 2 * (n - 1)), "coefficient at p = 1/n")
        require(rdiv(W, 2 * n * n) == Fr(5, 2) - Fr(1, n), "per-arc bound 5/2 - 1/n")
        require(rdiv(t + rdiv(d, 1 - p), 2 * n * n) == 2, "cut-only bound 2B")
    require(Fr(5, 2) - Fr(1, 4) == Fr(9, 4), "9/4 at n = 4")
    p = Fr(1, 2)
    require(rdiv(3 - 2 * p, 2 * (1 - p)) == 2 and rdiv(2, 1 - p) == 4, "p = 1/2 coefficients")
    ok(g, "algebra: combination and minimization identities, w >= (5/2 - 1/n)B for n <= 60 (9B/4 at n = 4), "
          "cut-only bound 2B, coefficients 2 and 4 at p = 1/2")
    # the explicit protocol
    Ls, Rs, demands, msgs, out_proc, out_fn = toy_protocol()
    procs = Ls + Rs
    ends = {dn: (u, v) for (dn, u, v) in demands}
    accepted, total_diag = enumerate_protocol(procs, demands, msgs, out_proc, out_fn)
    n = len(accepted)
    require(total_diag == 32 and n == 24, "24 of 32 diagonal inputs accepted")
    W = sum(w for (_, _, w, _) in msgs)
    require(W == 11, "total width")
    kind = {dn: ("L" if u in Ls and v in Ls else "R" if u in Rs and v in Rs else "T") for (dn, u, v) in demands}
    Lnames = [dn for (dn, _, _) in demands if kind[dn] == "L"]
    Rnames = [dn for (dn, _, _) in demands if kind[dn] == "R"]
    Tnames = [dn for (dn, _, _) in demands if kind[dn] == "T"]
    l, r, t = len(Lnames), len(Rnames), len(Tnames)
    d = l + r
    ratio = Fr(n, 2 ** (d + t))                    # 2^-delta
    # cut determination for all 64 cuts
    for X in range(1 << len(procs)):
        inX = {p: (X >> i) & 1 for i, p in enumerate(procs)}
        sep = [dn for (dn, u, v) in demands if inX[u] != inX[v]]
        cutm = [e for e, (s, rr, _, _) in enumerate(msgs) if inX[s] != inX[rr]]
        seen = {}
        for vals, Z in accepted:
            key = tuple(Z[e] for e in cutm)
            q = tuple(vals[dn] for dn in sep)
            require(seen.setdefault(key, q) == q, "cut transcript determines separated demands")
    ok(g, "explicit protocol (6 processors, nonlinear mask, W = 11): sound on all 1024 inputs, accepts 24 of 32 "
          "diagonal inputs; every one of the 64 cut transcripts determines the separated demands")
    rows = [(vals, Z) for vals, Z in accepted]

    def col(f):
        return [f(vals, Z) for vals, Z in rows]
    Lv = col(lambda vals, Z: tuple(vals[x] for x in Lnames))
    Rv = col(lambda vals, Z: tuple(vals[x] for x in Rnames))
    Tv = col(lambda vals, Z: tuple(vals[x] for x in Tnames))
    Zv = col(lambda vals, Z: Z)
    p = Fr(1, 3)
    prodQ, prodC, prodCY = Fr(1), Fr(1), Fr(1)
    for A in Ls:
        LA_names = [dn for dn in Lnames if A in ends[dn]]
        LA = col(lambda vals, Z: tuple(vals[x] for x in LA_names))
        Y1 = list(zip(LA, Rv, Tv))
        first_total = Fr(1)
        for B in Rs:
            RB_names = [dn for dn in Rnames if B in ends[dn]]
            RB = col(lambda vals, Z: tuple(vals[x] for x in RB_names))
            Y2 = list(zip(Lv, RB, Tv))
            Xs = {A, B}
            cutm = [e for e, (s, rr, _, _) in enumerate(msgs) if (s in Xs) != (rr in Xs)]
            sep = [dn for (dn, u, v) in demands if (u in Xs) != (v in Xs)]
            C = col(lambda vals, Z: tuple(Z[e] for e in cutm))
            Qv = col(lambda vals, Z: tuple(vals[x] for x in sep))
            Y = list(zip(LA, RB, Tv))
            CY = list(zip(C, Y))
            require(Ex(C) * Ex(Y) >= Ex(Qv) * Ex(CY), "H(C) >= H(Q) + H(C | L_A, R_B, T)")
            bound = Fr(1)
            for e, (s, rr, _, _) in enumerate(msgs):
                prev = [z[:e] for z in Zv]
                Me = [z[e] for z in Zv]
                if s in Ls and s != A and rr == B:
                    fac = rdiv(Ex(list(zip(Me, prev, Y1))), Ex(list(zip(prev, Y1))))
                    bound *= fac
                    first_total *= fac
                elif s in Rs and s != B and rr == A:
                    bound *= rdiv(Ex(list(zip(Me, prev, Y2))), Ex(list(zip(prev, Y2))))
            require(rdiv(Ex(CY), Ex(Y)) >= bound, "causal chain-rule lower bound")
            prodQ *= Ex(Qv)
            prodC *= Ex(C)
            prodCY *= rdiv(Ex(CY), Ex(Y))
        # averaged over B, the first sum equals p H(Z | L_A, R, T) = p H(L | L_A, R, T)
        for e, (s, rr, _, _) in enumerate(msgs):
            if not (s in Ls and s != A):
                prev = [z[:e] for z in Zv]
                Me = [z[e] for z in Zv]
                require(Ex(list(zip(Me, prev, Y1))) == Ex(list(zip(prev, Y1))), "zero conditional entropy")
        require(first_total == rdiv(Ex(list(zip(Zv, Y1))), Ex(Y1)) == rdiv(Ex(list(zip(Lv, Y1))), Ex(Y1)),
                "causal step identity")
        require(rdiv(Ex(list(zip(Lv, Y1))), Ex(Y1)) >= Fr(2) ** (n * (l - len(LA_names))) * ratio ** n,
                "H(L | L_A, R, T) >= l - delta - |L_A|")
    require(prodQ >= Fr(2) ** (n * (6 * d + 4 * t)) * ratio ** (6 * n), "E H(Q) >= 2pd + 2p(1-p)t - 2p delta")
    require(prodC <= Fr(2) ** (4 * n * W), "E H(C) <= 2p(1-p)W")
    require(prodCY >= Fr(2) ** (n * d) * ratio ** (6 * n), "E H(C | Y) >= p((1-2p)d - 2 delta)")
    require(Fr(2) ** (4 * (W - t) - 7 * d) >= ratio ** 12, "theorem for the explicit protocol")
    ok(g, "entropy inequalities of the proof (exact, via integer powers) for all 9 sampled pairs at p = 1/3: "
          "cut split, causal lower bound, causal identity, E H(Q), E H(C), E H(C|Y) and the final bound")
    # relay protocols (tightness for bipartite internal demands)
    inst = [((0, 1), (2, 3), [("p", 0, 1), ("q", 2, 3), ("r", 0, 2), ("s", 1, 3), ("t", 1, 2)]),
            ((0, 1, 2), (3, 4), [("p", 0, 1), ("q", 1, 2), ("r", 3, 4), ("s", 0, 3), ("u", 2, 4)])]
    for Ls2, Rs2, dem in inst:
        msgs2, op, of = relay_protocol(Ls2, Rs2, dem)
        acc, tot = enumerate_protocol(Ls2 + Rs2, dem, msgs2, op, of)
        require(len(acc) == tot, "relay protocol accepts every diagonal input")
        dd = sum(1 for (_, u, v) in dem if (u in Ls2) == (v in Ls2))
        tt = len(dem) - dd
        W2 = sum(w for (_, _, w, _) in msgs2)
        require(W2 == tt + 2 * dd + len(Ls2) + len(Rs2) - 1 and W2 >= tt + 2 * dd, "relay width")
    ok(g, "relay protocols on two instances: sound, complete, W = t + 2d + |V_L| + |V_R| - 1")


# =============================================================================
def main():
    t0 = time.perf_counter_ns()
    nlines = self_audit()
    print("verify.py: self-audit passed (%d lines; no floats, no true division, no float math)" % nlines)
    print("interval constants: Lambda in [%s, %s], C_* in [%s, %s], C_cl in [%s, %s]"
          % (dec(LAMBDA.lo, 6), dec(LAMBDA.hi, 6), dec(CSTAR.lo, 6), dec(CSTAR.hi, 6), dec(C_CL.lo, 4),
             dec(C_CL.hi, 4)))
    groups = [("A", "one-variable sections, SOS identity, kappa, Sturm", group_A),
              ("B", "split lemma", group_B),
              ("C", "routings, telescoping, master inequality", group_C),
              ("D", "root identity, inner product, comparison, correlation lemma", group_D),
              ("E", "leaf lemma", group_E),
              ("F", "numerical constants", group_F),
              ("G", "upper bounds", group_G),
              ("H", "spectral norms of gadgets", group_H),
              ("I", "cluster decomposition", group_I),
              ("J", "causal verification", group_J)]
    for key, title, fn in groups:
        t1 = time.perf_counter_ns()
        print("[%s] %s" % (key, title))
        fn()
        print("      (%d ms)" % ((time.perf_counter_ns() - t1) // 1000000))
    print("ALL %d CHECKS PASSED in %d ms" % (COUNT[0], (time.perf_counter_ns() - t0) // 1000000))
    return 0


if __name__ == "__main__":
    sys.exit(main())
