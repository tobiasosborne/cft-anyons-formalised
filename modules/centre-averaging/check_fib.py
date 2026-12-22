"""Test of centre-averaging in the Fibonacci category (non-integer dimensions, F-moves), definitions as typed.
Words are powers of tau. Hom(tau^m, tau^n) is stored by total charge on the left-nested path basis.
Only words with m+n even occur, since the Temperley-Lieb words used below span Hom(tau^m, tau^n) only then (asserted).
Every morphism is composed of 1_w (x) (cup, cap, braid) (x) 1_w', so all associators are the true ones."""
import numpy as np, itertools
phi = (1+5**.5)/2; sq = phi**-.5; rng = np.random.default_rng(2)
F = np.array([[1/phi, sq], [sq, -1/phi]])          # F^{ttt}_t, labels 0 = unit, 1 = tau
Rb = {0: np.exp(-4j*np.pi/5), 1: np.exp(3j*np.pi/5)}   # braiding eigenvalues
def paths(n):
    P = [(0,)]
    for _ in range(n): P = [p+(x,) for p in P for x in ((1,) if p[-1] == 0 else (0, 1))]
    return P
def amp(y, m, z, e):
    """overlap of the path y,m,z through two tau with the pair fusing to e and then with y to z"""
    if e == 0 and y != z: return 0.
    if y == 0: return 1.0 if (m == 1 and e == z) else 0.
    if z == 0: return 1.0 if (m == 1 and e == 1) else 0.
    return F[m, e]
def mat(src, dst, fn):
    A, B = paths(src), paths(dst); return np.array([[fn(p, q) if p[-1] == q[-1] else 0 for p in A] for q in B], complex)
def braid(n, k, s):              # sigma^{+-1} on the strands k, k+1 of tau^n
    r = lambda e: Rb[e] if s > 0 else np.conj(Rb[e])
    return mat(n, n, lambda p, q: sum(r(e)*amp(p[k], q[k+1], p[k+2], e)*amp(p[k], p[k+1], p[k+2], e) for e in (0, 1))
               if p[:k+1] == q[:k+1] and p[k+2:] == q[k+2:] else 0)
def cup(n, k):                   # tau^n -> tau^{n+2}, the pair inserted after k strands, norm^2 = phi
    return mat(n, n+2, lambda p, q: phi**.5*amp(p[k], q[k+1], p[k], 0) if q[:k+1] == p[:k+1] and q[k+2:] == p[k:] else 0)
dag = lambda m: m.conj().T
cap = lambda n, k: dag(cup(n-2, k))
I = lambda n: np.eye(len(paths(n)), dtype=complex)
def shift(ops, l):               # word of elementary operations (kind, strands, position, sign), moved by l strands to the right
    return [(t, k+l, s) for t, k, s in ops]
def ev(ops, n):                  # evaluate on tau^n, first operation first
    M = I(n)
    for t, k, s in ops:
        if t == 'cup': M = cup(n, k) @ M; n += 2
        elif t == 'cap': M = cap(n, k) @ M; n -= 2
        else: M = braid(n, k, s) @ M
    return M, n
def beta(sig, l=0):              # e_tau : X tau -> tau X for the strands X with signs sig; position offset l
    m = len(sig); return [('b', l+k, sig[k]) for k in reversed(range(m))]
def beta_inv(sig, l=0): m = len(sig); return [('b', l+k, -sig[k]) for k in range(m)]
def close(x, y): return np.linalg.norm(x-y) < 1e-10
# conventions: zigzags, standardness, naturality at the cup
assert close(ev([('cup', 1, 0), ('cap', 0, 0)], 1)[0], I(1)) and close(ev([('cup', 0, 0), ('cap', 1, 0)], 1)[0], I(1))
assert close(cap(2, 0) @ cup(0, 0), phi*I(0))
for s in (1, -1):
    assert close(ev([('cup', 1, 0)]+beta([s])+shift(beta([s]), 1), 1)[0], ev([('cup', 0, 0)], 1)[0])
    assert close(braid(3, 0, s) @ braid(3, 1, s) @ braid(3, 0, s), braid(3, 1, s) @ braid(3, 0, s) @ braid(3, 1, s))
def tl(a, b):                    # spanning words of Hom(tau^a, tau^b)
    if a == b == 0: return [[]]
    W = [[]] if a == b else []; todo = [([], a)]; out = []
    for depth in range(1, 5):
        new = []
        for w, n in todo:
            for t in ('cup', 'cap'):
                m = n+2 if t == 'cup' else n-2
                if 0 <= m <= max(a, b)+2:
                    for k in range((n if t == 'cup' else n-2)+1): new.append((w+[(t, k, 0)], m))
        out += [w for w, n in new if n == b]; todo = new
    basis, vec = [], []
    for w in W+out:
        v = ev(w, a)[0].ravel()
        if np.linalg.matrix_rank(np.array(vec+[v]), 1e-9) > len(vec): basis.append(w); vec.append(v)
    assert len(basis) == sum(sum(p[-1] == x for p in paths(a))*sum(p[-1] == x for p in paths(b)) for x in (0, 1))
    return basis
def weight(n): return np.array([phi if p[-1] else 1. for p in paths(n)])
def run(sz, sq_, w2=(1/(1+phi**2), phi/(1+phi**2))):   # w2 = kappa^2 on the lines 1, tau: d_s/D^2
    a, b = len(sz), len(sq_); B = tl(a, b); f = [ev(w, a)[0] for w in B]; m = len(B)
    tr = lambda x, y: np.sum(weight(a)[None, :]*x.conj()*y)       # Tr_a(x^* y)
    G = np.array([[tr(x, y) for y in f] for x in f]); w1, wt = np.sqrt(w2)
    # block s = 1: i = j = w1 f. block s = tau, word b c' c = tau^{b+2}
    after = wt*cup(b, b)
    it = [after @ x for x in f]; jt = []
    before = [('cup', b, 0)] + beta(sq_)                          # b -> b c c' -> c b c'
    for w in B:                                                   # bend: insert R_c, e^z_{c'}, 1_{c'} (x) f, cap, all left of c
        jt.append(wt*ev([('cup', a, 0)] + beta(sz) + shift(w + before, 1) + [('cap', 0, 0)], a)[0])
    jt2 = [wt*ev([('cup', a, 0)] + beta(sz) + shift(w, 1) + beta_inv(sq_), a)[0] for w in B]
    P = [w1**2*x + dag(after) @ y for x, y in zip(f, jt)]
    ii = np.array([[w1**2*tr(x, y) + tr(u, v) for y, v in zip(f, it)] for x, u in zip(f, it)])
    jj = np.array([[w1**2*tr(x, y) + tr(u, v) for y, v in zip(f, jt)] for x, u in zip(f, jt)])
    p = np.linalg.solve(G, np.array([[tr(x, y) for y in P] for x in f]))
    def comm(co):                                                 # centre condition at tau of sum co_k f_k
        l = sum(c_*ev(w + beta(sq_), a+1)[0] for c_, w in zip(co, B)); r = sum(c_*ev(beta(sz) + shift(w, 1), a+1)[0] for c_, w in zip(co, B))
        return (l-r).ravel()
    C = np.array([comm(e) for e in np.eye(m)]).T; dz = m-np.linalg.matrix_rank(C, 1e-9)
    n = np.linalg.norm
    print(f"z={sz} q={sq_} Hom={m} Hom_Z={dz} rank P={np.trace(p).real:.6f} | j=(2) {max(n(x-y) for x, y in zip(jt, jt2)):.1e} "
          f"iso {n(ii-G):.1e} {n(jj-G):.1e} P*-P {n(G@p-dag(G@p)):.1e} P2-P {n(p@p-p):.1e} central {max(n(comm(p[:, k])) for k in range(m)):.1e}")
if __name__ == "__main__":
    for sz, q in [((1,), (1,)), ((1,), (-1,)), ((1, -1), (1, -1)), ((1, -1), (-1, 1)), ((1, 1), (1, 1)), ((1, 1), (1, -1)), ((1, -1), ()),
                  ((1, 1), ()), ((), (1, -1)), ((1, 1, -1), (-1,)), ((1, 1, -1), (1,)), ((1, 1, -1), (-1, 1, 1)), ((1, 1, 1), (1, 1, 1))]: run(sz, q)
    print("negative control, kappa^2 = 1/(1+phi) on both lines:"); run((1, -1), (1, -1), (1/(1+phi),)*2)
