"""Numerical test of the four statements of `Draft.lean` (design: `proposal.md`).
Run: python3 test_circuit.py [processes]

Every gate is the operator that the Lean definition describes, applied to single basis words. What a gate
does (R1, R2, "exactly once") is decided from the letters of the word on its run and from nothing else.
The right sides are computed separately, with dense tensors, from the formulas of the statements.

A word is a tuple of m bins, a bin is a tuple with one entry for each label, None or (offset, letter).
A state is a dict word -> amplitude. The letter j0 is 0 and Omega = b_0.

Not literal: `sum = 1` in createOp is tested up to 1e-9. H = C^d with d = 2, 3 has no unitary H -> H (x) H,
so W, W', S are here unitaries from an auxiliary C^(d*d) to H (x) H. Only products W' W^* enter.
"""
import itertools
import multiprocessing
import os
import sys
import time
from fractions import Fraction as F
from math import sqrt

os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np  # noqa: E402

rng = np.random.default_rng(20261222)
R1, SWAP = True, False  # switches of the negative controls


# ---------------------------------------------------------------- general
def haar(d):
    q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
    return q * (np.diag(r) / abs(np.diag(r)))


def arc(m, k, a):
    """cyclicArc m k a"""
    return [(a + r) % m for r in range(k)]


def in_pair_window(m, j, jj):
    """InPairWindow j jj"""
    return jj in arc(m, 4, 2 * (j // 2))


def add(st, w, z):
    if z != 0:
        st[w] = st.get(w, 0) + z


def dist(s, t):
    return sqrt(sum(abs(s.get(w, 0) - t.get(w, 0)) ** 2 for w in s.keys() | t.keys()))


def norm(s):
    return sqrt(sum(abs(z) ** 2 for z in s.values()))


def even(i): return 2 * i
def odd(i): return 2 * i + 1
def interleave(u, v): return tuple(x for p in zip(u, v) for x in p)


# ---------------------------------------------------------------- words and fibres
def partial_word(m, x, e):
    """partialWord x e; x l is None or (bin, offset)"""
    return tuple(tuple((x[l][1], e[l]) if x[l] is not None and x[l][0] == j else None
                       for l in range(len(x))) for j in range(m))


def fibre(m, x, zeta):
    """wordFibre at the places x"""
    st = {}
    for e in np.ndindex(*zeta.shape):
        add(st, partial_word(m, x, e), zeta[e])
    return st


def apply2(zeta, s, t, u):
    """placePair s t (u) on a dense tensor"""
    d = zeta.shape[0]
    z = np.tensordot(u.reshape(d, d, d, d), zeta, axes=((2, 3), (s, t)))
    return np.moveaxis(z, (0, 1), (s, t))


def apply1(zeta, s, a):
    return np.moveaxis(np.tensordot(a, zeta, axes=(1, s)), 0, s)


# ---------------------------------------------------------------- gates
def shown_once(u, run, l):
    """the place at which the word u on the run shows l, if it shows l exactly once"""
    ps = [(j, u[k][l][0]) for k, j in enumerate(run) if u[k][l] is not None]
    return ps[0] if len(ps) == 1 else None


def pair_gate(st, m, a, pairs, d):
    """pairGate: windowOp with T_c = product over the list of runPairOp, z = 1.
    pairs = list of (s, t, U), U(q, q') a matrix. The product acts from the right."""
    run, first = arc(m, 4, a), arc(m, 2, a)
    out, cache = {}, {}
    for w, z in st.items():
        u = [w[j] for j in run]
        L = len(u[0])
        letters, bad = [0] * L, False  # e in E_c: letter j0 = 0 where the mask shows nothing
        for l in range(L):
            es = {u[k][l][1] for k in range(4) if u[k][l] is not None}
            bad |= len(es) > 1  # a doubled label with two letters: not of the form u(c, e)
            letters[l] = min(es, default=0)
        if bad:
            add(out, w, z)
            continue
        mask = tuple(tuple(None if v is None else v[0] for v in b) for b in u)
        if mask not in cache:
            act = []
            for s, t, U in pairs:
                q, qq = shown_once(u, run, s), shown_once(u, run, t)
                if q is not None and qq is not None and (q[0] in first or not R1):
                    act.append((s, t, U(q, qq)))
            cache[mask] = act
        vec = {tuple(letters): z}
        for s, t, U in reversed(cache[mask]):
            new = {}
            for e, y in vec.items():
                for f in range(d * d):
                    ee = list(e)
                    ee[s], ee[t] = divmod(f, d)
                    add(new, tuple(ee), y * U[f, e[s] * d + e[t]])
            vec = new
        for e, y in vec.items():
            ww = list(w)
            for k, j in enumerate(run):
                ww[j] = tuple(None if v is None else (v[0], e[l]) for l, v in enumerate(u[k]))
            add(out, tuple(ww), y)
    return out


def put(w, t, y, v):
    ww = list(w)
    b = list(ww[y[0]])
    b[t] = v
    ww[y[0]] = tuple(b)
    return tuple(ww)


def create_op(st, m, a, i, N, near, alpha):
    """runCreateOp: createOp for t = 2i+1 with pairAmplitude 2i, 2(i+1), relation R1 and near.
    The unitary on the run is 1 - |delta_u - psi_u><delta_u - psi_u|, summed over u in the domain."""
    run, first = arc(m, 4, a), arc(m, 2, a)
    s, ss, t = even(i), even((i + 1) % N), odd(i)
    out, cache = {}, {}

    def amplitudes(u):  # u: the word on the run with t removed; None if it is not in the domain
        q, qq = shown_once(u, run, s), shown_once(u, run, ss)
        if q is None or qq is None or not (q[0] in first or not R1) or not near(q, qq):
            return None
        if (q, qq) not in cache:
            am = {y: z for y, z in alpha(q, qq).items() if y[0] in run}
            cache[q, qq] = am if abs(sum(abs(z) ** 2 for z in am.values()) - 1) < 1e-9 else None
        return cache[q, qq]

    for w, z in st.items():
        u = [w[j] for j in run]
        at = [(j, u[k][t]) for k, j in enumerate(run) if u[k][t] is not None]
        if len(at) == 0:
            am = amplitudes(u)
            if am is None:
                add(out, w, z)
            else:
                for y, c in am.items():
                    add(out, put(w, t, y, (y[1], 0)), z * c)
        elif len(at) == 1 and at[0][1][1] == 0:
            y0 = (at[0][0], at[0][1][0])
            w0 = put(w, t, y0, None)
            am = amplitudes([w0[j] for j in run])
            add(out, w, z)
            if am is not None and y0 in am:
                c = z * am[y0].conjugate()
                add(out, w0, c)
                for y, cc in am.items():
                    add(out, put(w0, t, y, (y[1], 0)), -c * cc)
        else:
            add(out, w, z)
    return out


def creation_gate(st, m, a, N, near, alpha):
    for i in reversed(range(N)):
        st = create_op(st, m, a, i, N, near, alpha)
    return st


def layers(st, m, gate):
    """the runs from 4p, then those from 4p + 2; rounding errors are dropped after each gate"""
    for r in (0, 1):
        for p in range(m // 4):
            st = {w: z for w, z in gate(st, (4 * p + 2 * r) % m).items() if abs(z) > 1e-14}
    return st


# ---------------------------------------------------------------- parent isometry
def child_place(n, g, gg, m, M, p, c):
    """childPlace m hg p c"""
    P = M * (p[0] * g + p[1]) + c
    return (P // gg % m, P % gg)


def spread_options(M, gg, v):
    """all (x0, x1) with a nonzero spreadEntry M v (x0, x1), and the entry"""
    if v is None:
        return [((None, None), 1.0)]
    o, e = v
    return ([(((oo, e), None), 1 / sqrt(M)) for oo in range(gg) if oo // M == o] +
            [((None, (oo, e)), 1 / sqrt(M)) for oo in range(gg) if (gg + oo) // M == o])


def parent_isometry(st, n, gg, M, N):
    """product over the parents of spreadMatrix M evenLabel"""
    out = {}
    for w, z in st.items():
        opts = [spread_options(M, gg, w[p][l // 2] if l % 2 == 0 else None)
                for p in range(n) for l in range(2 * N)]
        for ch in itertools.product(*opts):
            amp, bins = z, []
            for p in range(n):
                part = ch[2 * N * p:2 * N * (p + 1)]
                for _, c in part:
                    amp *= c
                bins += [tuple(x[0] for x, _ in part), tuple(x[1] for x, _ in part)]
            add(out, tuple(bins), amp)
    return out


# ---------------------------------------------------------------- module 3
def circuit(st, m, N, near, alpha, G, K, d):
    """the eight layers after the parent isometry"""
    move = lambda par: [(even((i - 1) % N), even(i), lambda q, qq, i=i: G(i, q, qq))
                        for i in range(N) if i % 2 == par]
    ins = [(even(i), odd(i), lambda q, y, i=i: K(i, q, y)) for i in range(N)]
    st = layers(st, m, lambda s, a: creation_gate(s, m, a, N, near, alpha))
    for par in ((1, 0) if SWAP else (0, 1)):
        st = layers(st, m, lambda s, a: pair_gate(s, m, a, move(par), d))
    return layers(st, m, lambda s, a: pair_gate(s, m, a, ins, d))


def fill(zeta):
    """fillSlots evenLabel (b j0)"""
    N, d = zeta.ndim, zeta.shape[0]
    out = np.zeros((d,) * (2 * N), complex)
    for e in np.ndindex(*zeta.shape):
        out[interleave(e, (0,) * N)] = zeta[e]
    return out


def move_pass(zeta, G):
    """movePass: the even i act first"""
    N = zeta.ndim
    for par in (0, 1):
        for i in reversed([i for i in range(N) if i % 2 == par]):
            zeta = apply2(zeta, (i - 1) % N, i, G(i))
    return zeta


def insert_pass(zeta, K):
    for i in reversed(range(zeta.ndim // 2)):
        zeta = apply2(zeta, even(i), odd(i), K(i))
    return zeta


def rhs3(x, zeta, n, g, gg, M, alpha, G, K):
    N, m, out = len(x), 2 * n, {}
    for c in itertools.product(range(M), repeat=N):
        xx = [child_place(n, g, gg, m, M, x[i], c[i]) for i in range(N)]
        mov = fill(move_pass(zeta, lambda i: G(i, xx[(i - 1) % N], xx[i])))
        for ch in itertools.product(*[alpha(xx[i], xx[(i + 1) % N]).items() for i in range(N)]):
            y = [v[0] for v in ch]
            amp = M ** (-N / 2) * np.prod([v[1] for v in ch])
            for w, z in fibre(m, interleave(xx, y), insert_pass(mov, lambda i: K(i, xx[i], y[i]))).items():
                add(out, w, amp * z)
    return out


class Rule:
    """a random relation inside the pair window that contains given pairs, and random normalised
    amplitudes in the pair window, supported on at most `size` places; off `near` they are garbage"""

    def __init__(self, m, g, size, must=()):
        self.m, self.g, self.size, self.must, self.n, self.a = m, g, size, set(must), {}, {}

    def near(self, q, qq):
        if (q, qq) not in self.n:
            self.n[q, qq] = in_pair_window(self.m, q[0], qq[0]) and \
                ((q, qq) in self.must or rng.random() < .5)
        return self.n[q, qq]

    def alpha(self, q, qq):
        if (q, qq) not in self.a:
            ys = [(j, o) for j in arc(self.m, 4, 2 * (q[0] // 2)) for o in range(self.g)]
            ys = [ys[k] for k in rng.permutation(len(ys))[:self.size]]
            v = rng.normal(size=len(ys)) + 1j * rng.normal(size=len(ys))
            v /= np.linalg.norm(v) * (1 if self.near(q, qq) else 2)
            self.a[q, qq] = dict(zip(ys, v.tolist()))
        return self.a[q, qq]


def random_gates(d):
    cache = {}

    def G(*key):
        if key not in cache:
            cache[key] = haar(d * d)
        return cache[key]
    return G


def random_zeta(d, N):
    z = rng.normal(size=(d,) * N) + 1j * rng.normal(size=(d,) * N)
    return z / np.linalg.norm(z)


def random_chain(n, N):
    """parents p_i with p_(i+1) in {p_i, p_i + 1}, cyclically"""
    while True:
        p = [int(rng.integers(n))]
        for _ in range(N - 1):
            p.append((p[-1] + int(rng.integers(2))) % n)
        if (p[0] - p[-1]) % n in (0, 1):
            return p


def case3(n, g, M, N, size, d=2, x=None):
    assert M * g % 2 == 0
    m, gg = 2 * n, M * g // 2
    x = x or [(p, int(rng.integers(g))) for p in random_chain(n, N)]
    ch = [[child_place(n, g, gg, m, M, p, c) for c in range(M)] for p in x]
    must = [(q, qq) for i in range(N) for q in ch[i] for qq in ch[(i + 1) % N]]
    rule, G, K = Rule(m, gg, size, must), random_gates(d), random_gates(d)
    zeta = random_zeta(d, N)
    st = parent_isometry(fibre(n, x, zeta), n, gg, M, N)
    lhs = circuit(st, m, N, rule.near, rule.alpha, G, K, d)
    rhs = rhs3(x, zeta, n, g, gg, M, rule.alpha, G, K)
    return dist(lhs, rhs), abs(norm(lhs) - 1), len(rhs)


# ---------------------------------------------------------------- reports
FAILED, LINES = [], []


def report(name, val, tol=1e-9, extra=""):
    ok = val < tol
    if not ok:
        FAILED.append(name)
    LINES.append(f"{'ok  ' if ok else 'FAIL'} {name}: {val:.1e} {extra}")


def must_fail(name, val):
    ok = val > 1e-2
    if not ok:
        FAILED.append(name)
    LINES.append(f"{'ok  ' if ok else 'FAIL'} control, must be large: {name}: {val:.2f}")


# ---------------------------------------------------------------- module 1
MODULE1 = [(4, 1, 4, 2), (4, 3, 5, 2), (8, 2, 6, 2), (12, 1, 4, 3), (16, 2, 6, 2)]


def test_module1(*case):
    for m, g, L, d in [case]:
        worst = 0
        for _ in range(12):
            x = [(int(rng.integers(min(m, 6))), int(rng.integers(g))) for _ in range(L)]
            perm = [int(v) for v in rng.permutation(L)]
            pairs = [(perm[2 * k], perm[2 * k + 1]) for k in range(int(rng.integers(1, L // 2 + 1)))]
            U = random_gates(d)
            zeta = random_zeta(d, L)
            gates = [(s, t, lambda q, qq, k=k: U(k, q, qq)) for k, (s, t) in enumerate(pairs)]
            lhs = layers(fibre(m, x, zeta), m, lambda s, a: pair_gate(s, m, a, gates, d))
            r = zeta
            for k, (s, t) in reversed(list(enumerate(pairs))):
                if in_pair_window(m, x[s][0], x[t][0]):
                    r = apply2(r, s, t, U(k, x[s], x[t]))
            worst = max(worst, dist(lhs, fibre(m, x, r)))
        report(f"module 1, m={m} g={g} labels={L} d={d}", worst)


# ---------------------------------------------------------------- module 2
MODULE2 = [(2, 2, 1), (4, 3, 1), (2, 2, 2), (4, 1, 2), (4, 2, 3), (2, 1, 3), (4, 1, 4)]


def test_module2(*case):
    for n, g, N in [case]:
        m, worst = 2 * n, 0
        for _ in range(10):
            q = [(2 * p + int(rng.integers(2)), int(rng.integers(g))) for p in random_chain(n, N)]
            rule = Rule(m, g, 4, [(q[i], q[(i + 1) % N]) for i in range(N)])
            e = [int(v) for v in rng.integers(2, size=N)]
            lhs = layers({partial_word(m, interleave(q, [None] * N), interleave(e, [0] * N)): 1.0},
                         m, lambda s, a: creation_gate(s, m, a, N, rule.near, rule.alpha))
            rhs = {}
            for ch in itertools.product(*[rule.alpha(q[i], q[(i + 1) % N]).items() for i in range(N)]):
                add(rhs, partial_word(m, interleave(q, [v[0] for v in ch]), interleave(e, [0] * N)),
                    np.prod([v[1] for v in ch]))
            worst = max(worst, dist(lhs, rhs))
        report(f"module 2, n={n} g={g} N={N}", worst)


# ---------------------------------------------------------------- unitarity
def gram_defect(words, gate):
    """max |G^* G - 1| on the span of the words; also reports if the span is not invariant"""
    import scipy.sparse as sp
    idx = {w: k for k, w in enumerate(words)}
    r, c, v = [], [], []
    for w in words:
        for ww, z in gate({w: 1.0}).items():
            r.append(idx[ww]), c.append(idx[w]), v.append(z)  # KeyError: not invariant
    A = sp.csr_matrix((v, (r, c)), shape=(len(words),) * 2)
    E = sp.identity(len(words))
    return max(abs(A.conj().T @ A - E).max(), abs(A @ A.conj().T - E).max())


def test_unitary():
    m, g, d, N = 8, 1, 2, 2
    a = 6  # a run over the seam
    # each of the four labels absent or once in the run: 9^4 words
    per = [None] + [((j, 0), e) for j in arc(m, 4, a) for e in range(d)]
    words = [partial_word(m, [v and v[0] for v in vs], [v and v[1] for v in vs])
             for vs in itertools.product(per, repeat=2 * N)]
    U = random_gates(d)
    rule = Rule(m, g, 3)
    ins = [(0, 1, lambda q, y: U(0, q, y)), (2, 3, lambda q, y: U(1, q, y))]
    for par, i in (("even", 0), ("odd", 1)):
        mv = [(even((i - 1) % N), even(i), lambda q, y, i=i: U(2 + i, q, y))]
        report(f"unitary, {par} move, labels missing or once, {len(words)} words",
               gram_defect(words, lambda s: pair_gate(s, m, a, mv, d)))
    report("unitary, insertion, same words", gram_defect(words, lambda s: pair_gate(s, m, a, ins, d)))
    report("unitary, creation, same words",
           gram_defect(words, lambda s: creation_gate(s, m, a, N, rule.near, rule.alpha)))
    # two labels, all words on the run, also with doubled labels: 9^4 words
    bins = list(itertools.product([None, (0, 0), (0, 1)], repeat=2))
    words = []
    for bs in itertools.product(bins, repeat=4):
        w = [(None, None)] * m
        for j, b in zip(arc(m, 4, a), bs):
            w[j] = b
        words.append(tuple(w))
    report(f"unitary, pair gate, all {len(words)} words of two labels",
           gram_defect(words, lambda s: pair_gate(s, m, a, ins[:1], d)))
    report("unitary, creation with N=1, same words",
           gram_defect(words, lambda s: creation_gate(s, m, a, 1, rule.near, rule.alpha)))


# ---------------------------------------------------------------- module 3
MODULE3 = [(2, 1, 2, 2, 3), (2, 2, 2, 2, 4), (4, 2, 2, 2, 8), (4, 1, 4, 2, 5), (4, 2, 1, 2, 4),
           (2, 2, 3, 2, 3), (6, 4, 1, 2, 4), (2, 1, 2, 4, 2), (4, 1, 2, 4, 2), (2, 2, 1, 4, 4), (4, 2, 1, 4, 3)]


def test_module3(*c):
    worst = [0, 0, 0]
    for _ in range(6 if c[3] == 2 else 1):
        worst = [max(p) for p in zip(worst, case3(*c))]
    report("module 3, n=%d g=%d M=%d N=%d, support %d" % c, worst[0], extra=f"up to {worst[2]} words")
    report("  norm", worst[1])


def test_module3_other():
    report("module 3, d=3, n=2 g=2 M=2 N=2", case3(2, 2, 2, 2, 3, d=3)[0])
    report("module 3, both labels in one parent", case3(4, 2, 2, 2, 4, x=[(1, 0), (1, 1)])[0])


def control(r1, swap, *case):
    global R1, SWAP
    R1, SWAP = r1, swap
    must_fail(f"module 3 {case} " + ("without R1" if not r1 else "odd moves before even moves"),
              case3(*case, x=[(1, 0), (1, 1)] if not r1 and case[3] == 2 else None)[0])
    R1, SWAP = True, False


# ---------------------------------------------------------------- module 4: the law, the rule, the frames
def grid_point(n, g, p):
    """gridPoint, in [0, 1)"""
    return (F(p[0], n) + F(p[1], n * g)) % 1


def circle_norm(u):
    u = u % 1
    return min(u, 1 - u)


def cut_jitter(q, k): return F(1, 64 * q * 4 ** k)
def hat(eps, u): return sqrt(max(F(0), 1 - circle_norm(u) / eps) / eps)


def cut_law(xi, q, k, x):
    """cutLaw xi (cutJitter q) k x"""
    if k == 0:
        return np.prod([hat(cut_jitter(q, 0), x[i] - x[0] - xi[i]) for i in range(1, len(x))])
    u = x[0::2]
    return cut_law(xi, q, k - 1, u) * np.prod(
        [hat(cut_jitter(q, k), x[2 * i + 1] - u[i] - circle_norm(u[(i + 1) % len(u)] - u[i]) / 2)
         for i in range(len(u))])


def sample_config(xi, q, k, n, g):
    """a random configuration of places with nonzero amplitude at stage k"""
    L = n * g

    def near_point(c, eps):  # a random grid point at distance < eps of c
        lo, hi = c - eps, c + eps
        ks = [j for j in range(int(lo * L) - 1, int(hi * L) + 2) if lo < F(j, L) < hi]
        return F(ks[int(rng.integers(len(ks)))], L) % 1
    x0 = F(int(rng.integers(L)), L)
    x = [x0] + [near_point(x0 + v, cut_jitter(q, 0)) for v in xi[1:]]
    for j in range(1, k + 1):
        x = list(interleave(x, [near_point(x[i] + circle_norm(x[(i + 1) % len(x)] - x[i]) / 2,
                                           cut_jitter(q, j)) for i in range(len(x))]))
    return [divmod(int(v * L), g) for v in x]


def near_rule(q, k, n, m, gg, p, pp):
    """nearRule: the t of the definition is the difference in [0, 1), since the bounds are in (0, 1/2]"""
    t = (grid_point(m, gg, pp) - grid_point(m, gg, p)) % 1
    return F(3, 4 * q * 2 ** k) <= t <= F(1, n)


def mid_amplitude(eps, m, gg, p, pp):
    """midAmplitude, the nonzero values"""
    L = m * gg
    a, b = grid_point(m, gg, p), grid_point(m, gg, pp)
    c = a + circle_norm(b - a) / 2
    out = {}
    for j in range(int((c - eps) * L) - 1, int((c + eps) * L) + 2):
        v = hat(eps, F(j, L) - c)
        if v:
            out[divmod(j % L, gg)] = v / sqrt(L)
    return out


# 3 n <= 4 q 2^k, otherwise no places are near; equality for the second and the fifth
RULE = [(2, 0, 2, 1), (3, 0, 4, 1), (1, 1, 2, 1), (2, 1, 4, 1), (3, 1, 8, 1), (17, 0, 8, 1), (18, 1, 16, 1)]


def test_rule(*case):
    """isCreationRule_nearRule, for all pairs of places if the grid has less than 2000"""
    for q, k, n, f in [case]:
        m, L = 2 * n, 64 * q * 4 ** (k + 1) * f
        if L % m:
            L *= m
        gg, cnt, worst, bad = L // m, 0, 0, 0
        starts = range(L) if L < 2000 else rng.integers(L, size=60).tolist() + [0, L - 1, gg - 1, 2 * gg - 1]
        for u in starts:
            p = divmod(int(u), gg)
            lo, hi = -(-3 * L // (4 * q * 2 ** k)), L // n
            for t in range(lo, hi + 1) if L < 2000 else sorted({lo, hi, *rng.integers(lo, hi + 1, size=30).tolist()}):
                pp = divmod((int(u) + t) % L, gg)
                assert near_rule(q, k, n, m, gg, p, pp)
                am = mid_amplitude(cut_jitter(q, k + 1), m, gg, p, pp)
                cnt += 1
                worst = max(worst, abs(sum(v * v for v in am.values()) - 1))
                bad += (not in_pair_window(m, p[0], pp[0])) + sum(not in_pair_window(m, p[0], y[0]) for y in am)
        if cnt == 0:
            FAILED.append(f"rule, q={q} k={k} n={n}: no near pairs")
        report(f"rule, q={q} k={k} n={n} grid {L}: {cnt} near pairs, sum of squares", worst)
        report("  places outside the pair window", bad, .5)


def test_gaps_near():
    """nearRule_childPlace for the reference cuts of `gaps`"""
    refs = [([F(i, 18) for i in range(18)], 18)]
    steps = [59] * 7 + [25] + [59] * 4 + [25] * 2 + [59] * 4  # gaps at both ends of [1/39, 1/16)
    refs.append(([F(sum(steps[:i]), 960) for i in range(18)], 39))
    for mm, q in ((20, 40), (24, 60)):  # random gaps in [1/q, 1/16)
        while True:
            c = sorted(rng.choice(np.arange(1, 960), size=mm - 1, replace=False).tolist())
            xi = [F(0)] + [F(v, 960) for v in c]
            gaps = [b - a for a, b in zip(xi, xi[1:] + [F(1)])]
            if min(gaps) >= F(1, q) and max(gaps) < F(1, 16):
                break
            c = np.full(mm, 1.0) + rng.uniform(-.2, .2, size=mm)  # a perturbed equidistant partition
            c = np.round(np.cumsum(c / c.sum()) * 960).astype(int)
            xi = [F(0)] + [F(int(v), 960) for v in c[:-1]]
            gaps = [b - a for a, b in zip(xi, xi[1:] + [F(1)])]
            if min(gaps) >= F(1, q) and max(gaps) < F(1, 16):
                break
        refs.append((xi, q))
    for xi, q in refs:
        for k in (0, 1, 2, 3):
            for n in {2, 8 * 2 ** k}:
                g, bad, cnt = 64 * q * 4 ** k * 3 // n, 0, 0
                M = 8
                m, gg = 2 * n, M * g // 2
                assert n * g % (64 * q * 4 ** k) == 0 and m * gg % (64 * q * 4 ** (k + 1)) == 0
                for _ in range(4):
                    x = sample_config(xi, q, k, n, g)
                    if k < 2:
                        assert cut_law(xi, q, k, [grid_point(n, g, p) for p in x]) != 0
                    for i in range(len(x)):
                        for c, cc in itertools.product((0, M - 1), repeat=2):  # t is monotone in both
                            cnt += 1
                            bad += not near_rule(q, k, n, m, gg, child_place(n, g, gg, m, M, x[i], c),
                                                 child_place(n, g, gg, m, M, x[(i + 1) % len(x)], cc))
                report(f"children near, m0={len(xi)} q={q} k={k} n={n}: {cnt} pairs, not near", bad, .5)


class Frames:
    """W, W', S arbitrary, r arbitrary with r_u Omega = Omega (hom: a homomorphism)"""

    def __init__(self, d, hom):
        self.d, self.hom, self.w, self.f = d, hom, random_gates(d), {}

    def r(self, u):
        u, d = u % 1, self.d
        if self.hom:
            return np.diag(np.exp(2j * np.pi * float(u) * np.arange(d)))
        if u not in self.f:
            self.f[u] = np.eye(d, dtype=complex)
            self.f[u][1:, 1:] = haar(d - 1)
        return self.f[u]

    def T(self, a, u, b, v):
        """transitionGate (a u) (b v) = b_v a_u^*, a, b names of families"""
        return self.w(b, v % 1) @ self.w(a, u % 1).conj().T

    def framed(self, T, u, v, uu, vv):
        """framedGate r T u v uu vv"""
        return np.kron(self.r(-uu), self.r(-vv)) @ T @ np.kron(self.r(-u), self.r(-v)).conj().T


def place_all(zeta, a):
    for l in range(zeta.ndim):
        zeta = apply1(zeta, l, a(l))
    return zeta


def cut_step(fr, x, z, zeta):
    """cutStep W W' S Omega x z"""
    zeta = fill(move_pass(zeta, lambda i: fr.T("W", x[i], "V", z[even(i)])))
    return insert_pass(zeta, lambda i: fr.T("S", z[odd(i)], "V", z[odd(i)]))


def move_gate(fr, i, x, xx, p, pp):
    """moveGate: x, xx the old points under the new points p, pp"""
    T = fr.T("W", xx, "V", pp)
    return fr.framed(T, x, xx, p, pp) if i % 2 == 0 else fr.framed(T, p, pp, p, pp)


def test_frames():
    """Ins Fill Mov (r(-x) ...) = (r(-z) ...) cutStep, for arbitrary points"""
    for N, d, hom in [(2, 2, True), (2, 3, False), (4, 2, True), (4, 2, False), (4, 3, False)]:
        fr = Frames(d, hom)
        pt = lambda: F(int(rng.integers(10 ** 6)), 10 ** 6)
        x, xx, y = [[pt() for _ in range(N)] for _ in range(3)]
        z, zeta = interleave(xx, y), random_zeta(d, N)
        lhs = place_all(zeta, lambda l: fr.r(-x[l]))
        lhs = fill(move_pass(lhs, lambda i: move_gate(fr, i, x[i - 1], x[i], xx[i - 1], xx[i])))
        lhs = insert_pass(lhs, lambda i: fr.framed(fr.T("S", y[i], "V", y[i]), xx[i], y[i], xx[i], y[i]))
        rhs = place_all(cut_step(fr, x, z, zeta), lambda l: fr.r(-z[l]))
        report(f"frames, N={N} d={d}, r {'homomorphism' if hom else 'arbitrary'}", np.linalg.norm(lhs - rhs))


def moving_fibre(fr, m, g, x, zeta):
    """movingFibre r b B x zeta"""
    return fibre(m, x, place_all(zeta, lambda l: fr.r(-grid_point(m, g, x[l]))))


MODULE4 = [(4, 4, 0, 2, 256, 2, True, None), (4, 4, 0, 2, 256, 2, False, None),
           (2, 2, 1, 2, 512, 2, False, None), (2, 2, 1, 2, 256, 4, True, 40)]


def test_module4(*case):
    """IsCutRefinement for the circuit with the concrete rule and gates, the whole circuit. The gaps are
    1/4 instead of < 1/16, so hlt fails; n = 2 makes up for it, since only gap <= 1/n is used."""
    global SWAP
    for m0, q, k, n, g, M, hom, take in [case]:
        xi = [F(i, m0) for i in range(m0)]
        m, gg, d = 2 * n, M * g // 2, 2
        N = len(xi) * 2 ** k
        assert n * g % (64 * q * 4 ** k) == 0 and m * gg % (64 * q * 4 ** (k + 1)) == 0
        fr, x, zeta = Frames(d, hom), sample_config(xi, q, k, n, g), random_zeta(d, N)
        assert cut_law(xi, q, k, [grid_point(n, g, p) for p in x]) != 0
        eps = cut_jitter(q, k + 1)
        near = lambda p, pp: near_rule(q, k, n, m, gg, p, pp)
        cache = {}

        def alpha(p, pp):
            if (p, pp) not in cache:
                cache[p, pp] = mid_amplitude(eps, m, gg, p, pp)
            return cache[p, pp]
        # the old place is read off the new place: parentPlace
        old = lambda p: grid_point(n, g, divmod((p[0] * gg + p[1]) // M, g))
        new = lambda p: grid_point(m, gg, p)
        memo = {}

        def G(i, p, pp):
            if (i, p, pp) not in memo:
                memo[i, p, pp] = move_gate(fr, i, old(p), old(pp), new(p), new(pp))
            return memo[i, p, pp]

        def K(i, p, y):
            if ("K", p, y) not in memo:
                memo["K", p, y] = fr.framed(fr.T("S", new(y), "V", new(y)), new(p), new(y), new(p), new(y))
            return memo["K", p, y]
        cs = list(itertools.product(range(M), repeat=N))
        st = parent_isometry(moving_fibre(fr, n, g, x, zeta), n, gg, M, N)
        if take:  # orthogonal terms of the sum over c, a random part of them
            cs = [cs[j] for j in rng.permutation(len(cs))[:take]]
            keep = {tuple(child_place(n, g, gg, m, M, x[i], c[i]) for i in range(N)) for c in cs}
            st = {w: z for w, z in st.items() if tuple(
                next((j, w[j][even(i)][0]) for j in range(m) if w[j][even(i)]) for i in range(N)) in keep}
        rhs = {}
        for c in cs:
            xx = [child_place(n, g, gg, m, M, x[i], c[i]) for i in range(N)]
            pts = [new(p) for p in xx]
            supp = []
            for i in range(N):  # all places y with a nonzero hat
                mid = pts[i] + circle_norm(pts[(i + 1) % N] - pts[i]) / 2
                L = m * gg
                supp.append([(divmod(j % L, gg), hat(eps, F(j, L) - mid)) for j in
                             range(int((mid - eps) * L) - 1, int((mid + eps) * L) + 2) if hat(eps, F(j, L) - mid)])
            for ch in itertools.product(*supp):
                z = interleave(xx, [v[0] for v in ch])
                coeff = 1 / sqrt(M * (m * gg)) ** N * np.prod([v[1] for v in ch])
                vec = cut_step(fr, [grid_point(n, g, p) for p in x], [new(p) for p in z], zeta)
                for w, a in moving_fibre(fr, m, gg, z, vec).items():
                    add(rhs, w, coeff * a)
        name = f"module 4, m0={len(xi)} k={k} n={n} g={g} M={M}, r {'homomorphism' if hom else 'arbitrary'}"
        lhs = circuit(st, m, N, near, alpha, G, K, d)
        report(name, dist(lhs, rhs), extra=f"{len(rhs)} words, norm {norm(lhs):.6f}" +
               (f", {take} of {M ** N} terms c" if take else ""))
        if take is None:
            SWAP = True
            must_fail("  odd moves before even moves", dist(circuit(st, m, N, near, alpha, G, K, d), rhs))
            SWAP = False


JOBS = ([(test_module1, c) for c in MODULE1] + [(test_module2, c) for c in MODULE2] + [(test_unitary, ())] +
        [(test_module3, c) for c in MODULE3] + [(test_module3_other, ())] +
        [(control, c) for c in [(False, False, 4, 2, 2, 2, 4), (False, False, 2, 2, 1, 4, 2),
                                (True, True, 2, 2, 2, 2, 4), (True, True, 2, 2, 1, 4, 2)]] +
        [(test_rule, c) for c in RULE] + [(test_gaps_near, ()), (test_frames, ())] +
        [(test_module4, c) for c in MODULE4])


def run(k):
    """one job, with its own random numbers"""
    global rng
    rng = np.random.default_rng([20261222, k])
    FAILED.clear(), LINES.clear()
    f, args = JOBS[k]
    start = time.time()
    f(*args)
    if time.time() - start > 20:
        LINES.append(f"     ({f.__name__} {args}: {time.time() - start:.0f} s)")
    return list(LINES), list(FAILED)


if __name__ == "__main__":
    failed = []
    with multiprocessing.Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 8) as pool:
        for lines, bad in pool.imap(run, range(len(JOBS)), chunksize=1):
            print("\n".join(lines), flush=True)
            failed += bad
    print("FAILED: " + ", ".join(failed) if failed else "all as expected")
    sys.exit(bool(failed))
