"""Test of centre-averaging in Vec_G x Rep(H) (strict in the Kronecker model), with the definitions as typed:
beta U : X U -> U X, eps : c' c -> 1, R_c = eps^*, eta : 1 -> c c'.  G and H may be nonabelian, so the category is
non-pointed (H), non-symmetric (G) and has simples not isomorphic to their dual (Z3 in S3, omega in A4).
Objects of the centre: a D(G)-module times a D(H)-module, sums of them, conjugated by a random unitary of C."""
import numpy as np, itertools
from numpy.linalg import svd, norm, qr
rng = np.random.default_rng(1)
dag = lambda m: m.conj().T
I = lambda n: np.eye(n, dtype=complex)
def kr(*ms):
    r = np.ones((1, 1), complex)
    for m in ms: r = np.kron(r, m)
    return r
class Grp:
    def __init__(s, elts):
        s.e = elts; s.n = len(elts); ix = {x: i for i, x in enumerate(elts)}
        comp = lambda p, q: tuple(p[q[k]] for k in range(len(q)))
        s.mul = np.array([[ix[comp(x, y)] for y in elts] for x in elts])
        s.one = [i for i in range(s.n) if all(s.mul[i, j] == j for j in range(s.n))][0]
        s.inv = [int(np.where(s.mul[i] == s.one)[0][0]) for i in range(s.n)]
def sgn(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
S3 = Grp(list(itertools.permutations(range(3))))
A4 = Grp([p for p in itertools.permutations(range(4)) if sgn(p) == 1])
Z3 = Grp([(0, 1, 2), (1, 2, 0), (2, 0, 1)]); T1 = Grp([(0,)])
def irreps(gr, sub=None):
    """unitary irreps of a subgroup (list of indices), split off the regular representation"""
    sub = list(range(gr.n)) if sub is None else sub; pos = {g: i for i, g in enumerate(sub)}; m = len(sub)
    L = {g: np.zeros((m, m), complex) for g in sub}
    for g in sub:
        for h in sub: L[g][pos[gr.mul[g, h]], pos[h]] = 1
    out = []; 
    while sum(r[gr.one].shape[0]**2 for r in out) < m:
        A = rng.normal(size=(m, m)) + 1j*rng.normal(size=(m, m)); A = A + dag(A)
        A = sum(L[g] @ A @ dag(L[g]) for g in sub); w, v = np.linalg.eigh(A)
        k = 0
        while k < m:
            l = k
            while l < m and abs(w[l]-w[k]) < 1e-8: l += 1
            V = v[:, k:l]; r = {g: dag(V) @ L[g] @ V for g in sub}
            if all(abs(sum(np.trace(r[g]) * np.trace(o[g]).conj() for g in sub)) < 1e-6 for o in out): out.append(r)
            k = l
    return out
def dmod(gr):
    """simple D(gr)-modules (grade list, action dict): grade of rho(g)x is g k g^-1"""
    res = []; seen = set()
    for r in range(gr.n):
        if r in seen: continue
        cls = {gr.mul[gr.mul[g, r], gr.inv[g]] for g in range(gr.n)}; seen |= cls
        Z = [g for g in range(gr.n) if gr.mul[g, r] == gr.mul[r, g]]
        T = []; cov = set()
        for g in range(gr.n):
            if g not in cov: T.append(g); cov |= {gr.mul[g, z] for z in Z}
        for V in irreps(gr, Z):
            d = V[gr.one].shape[0]; N = d*len(T); act = {}
            for g in range(gr.n):
                M = np.zeros((N, N), complex)
                for i, t in enumerate(T):
                    x = gr.mul[g, t]
                    for j, u in enumerate(T):
                        z = gr.mul[gr.inv[u], x]
                        if z in V: M[j*d:(j+1)*d, i*d:(i+1)*d] = V[z]
                act[g] = M
            res.append(([gr.mul[gr.mul[t, r], gr.inv[t]] for t in T for _ in range(d)], act))
    return res
class Obj:                       # object of C: G-grades, H-action
    def __init__(s, gr, act): s.gr = list(gr); s.act = act; s.n = len(gr)
def tens(G, H, *os):
    r = Obj([G.one], {h: I(1) for h in range(H.n)})
    for o in os: r = Obj([G.mul[x, y] for x in r.gr for y in o.gr], {h: np.kron(r.act[h], o.act[h]) for h in range(H.n)})
    return r
def dual(G, H, o): return Obj([G.inv[x] for x in o.gr], {h: o.act[h].conj() for h in range(H.n)})
def dsum(ms):
    n = sum(m.shape[0] for m in ms); M = np.zeros((n, n), complex); k = 0
    for m in ms: M[k:k+m.shape[0], k:k+m.shape[0]] = m; k += m.shape[0]
    return M
def proj(G, H, f, A, B):         # average of a matrix onto Hom_C(A,B)
    f = f * np.array([[1.0*(x == y) for x in A.gr] for y in B.gr])
    return sum(B.act[h] @ f @ dag(A.act[h]) for h in range(H.n))/H.n
def homs(G, H, A, B):
    M = np.array([proj(G, H, np.eye(1, A.n*B.n, k).reshape(B.n, A.n).astype(complex), A, B).ravel() for k in range(A.n*B.n)])
    u, s, v = svd(M); return [x.reshape(B.n, A.n) for x in v[:sum(s > 1e-9)]]
class Zobj:                      # object of the centre
    def __init__(s, G, H, parts):
        s.G, s.H = G, H
        gr, act, hg, rho = [], {h: [] for h in range(H.n)}, [], {g: [] for g in range(G.n)}
        for (gG, aG), (gH, aH) in parts:
            nG, nH = len(gG), len(gH)
            gr += [x for x in gG for _ in range(nH)]; hg += [y for _ in range(nG) for y in gH]
            for h in range(H.n): act[h].append(np.kron(I(nG), aH[h]))
            for g in range(G.n): rho[g].append(np.kron(aG[g], I(nH)))
        s.o = Obj(gr, {h: dsum(act[h]) for h in act}); s.hg = hg; s.rho = {g: dsum(rho[g]) for g in rho}
        f = rng.normal(size=(s.o.n,)*2) + 1j*rng.normal(size=(s.o.n,)*2)
        w, _, x = svd(proj(G, H, f, s.o, s.o)); s.V = proj(G, H, w @ x, s.o, s.o)
        assert norm(s.V @ dag(s.V) - I(s.o.n)) < 1e-9
    def beta(s, U):              # X U -> U X,  x u -> (k_x u) (rho(g_u^-1) x)
        nx, nu = s.o.n, U.n; M = np.zeros((nu, nx, nx, nu), complex)
        for x in range(nx):
            for u in range(nu):
                M[:, :, x, u] += np.outer(U.act[s.hg[x]][:, u], s.rho[s.G.inv[U.gr[u]]][:, x])
        return kr(I(nu), s.V) @ M.reshape(nx*nu, nx*nu) @ kr(dag(s.V), I(nu))
def run(G, H, pz, pq, weights="dim"):
    DG, DH = dmod(G), dmod(H)
    z = Zobj(G, H, [(DG[i], DH[j]) for i, j in pz]); q = Zobj(G, H, [(DG[i], DH[j]) for i, j in pq]); a, b = z.o, q.o
    irr = irreps(H); simp = [Obj([g]*r[H.one].shape[0], r) for g in range(G.n) for r in irr]
    c = Obj(sum((s.gr for s in simp), []), {h: dsum([s.act[h] for s in simp]) for h in range(H.n)})
    w, _, x = svd(proj(G, H, rng.normal(size=(c.n,)*2)+1j*rng.normal(size=(c.n,)*2), c, c)); Vc = w @ x   # generic v_i
    cd = dual(G, H, c); n = c.n
    eps = I(n).reshape(1, n*n); eta = I(n).reshape(n*n, 1); R = dag(eps)
    d = np.array([s.n for s in simp], float); D2 = sum(d**2)
    ws = np.sqrt(d/D2) if weights == "dim" else np.full(len(d), 1/np.sqrt(sum(d)))    # both give trace(kappa^2) = 1
    ks = Vc @ np.diag(np.concatenate([[x]*s.n for x, s in zip(ws, simp)])) @ dag(Vc)
    # checks of the half-braidings: unitary, multiplicative, natural
    for y in (z, q):
        U, W = simp[-1], simp[len(simp)//2]; UW = tens(G, H, U, W)
        assert norm(y.beta(UW) - kr(I(U.n), y.beta(W)) @ kr(y.beta(U), I(W.n))) < 1e-9
        assert norm(y.beta(c) @ dag(y.beta(c)) - I(n*y.o.n)) < 1e-9
        assert norm(kr(Vc, I(y.o.n)) @ y.beta(c) - y.beta(c) @ kr(I(y.o.n), Vc)) < 1e-9
    after = kr(I(b.n), kr(I(n), ks) @ R)
    before = kr(q.beta(c), I(n)) @ kr(I(b.n), kr(ks, I(n)) @ eta)
    bz = z.beta(cd)
    def bend(f, v): return kr(kr(eps, I(v)) @ kr(I(n), f) @ bz, I(n)) @ kr(I(a.n), R)
    B = homs(G, H, a, b)
    i = [after @ f for f in B]; j = [bend(before @ f, b.n*n) for f in B]; P = [dag(after) @ x for x in j]
    X = [dag(q.beta(cd)) @ kr(I(n), f) @ bz for f in B]
    e2 = max(norm(x - kr(y, ks) @ kr(I(a.n), R)) for x, y in zip(j, X)) if B else 0       # equation (2)
    G_ = lambda x, y: np.array([[np.vdot(s, t) for t in y] for s in x])                   # trace form = Hilbert-Schmidt
    m = len(B); gram = norm(G_(i, i) - I(m)) + norm(G_(j, j) - I(m)); p = G_(B, P)
    back = max(norm(sum(p[r, s]*B[r] for r in range(m)) - P[s]) for s in range(m))
    bq = q.beta(c); zc = z.beta(c)
    cen = lambda f: norm(bq @ kr(f, I(n)) - kr(I(n), f) @ zc)
    C = np.array([(bq @ kr(f, I(n)) - kr(I(n), f) @ zc).ravel() for f in B]).T
    dimZ = m - int(sum(svd(C, compute_uv=False) > 1e-8))
    sv = svd(np.array([x.ravel() for x in i] + [-x.ravel() for x in j]).T, compute_uv=False)
    print(f"G={G.n} H={H.n} dim c={n} a={a.n} b={b.n} Hom={m} Hom_Z={dimZ} rank P={np.trace(p).real:.6f} | j=(2) {e2:.1e}"
          f" iso {gram:.1e} P*-P {norm(p-dag(p)):.1e} P2-P {norm(p@p-p):.1e} central {max(map(cen, P)):.1e} P in Hom {back:.1e}"
          f" sv^2 {sorted(set(np.round(sv**2, 6)))}")
if __name__ == "__main__":
    run(Z3, T1, [(1, 0), (4, 0), (4, 0), (8, 0)], [(4, 0), (8, 0), (0, 0), (3, 0)])
    k = len(dmod(S3)); print("simples of Z(S3), Z(A4):", k, len(dmod(A4)))
    allS = [(x, 0) for x in range(8)]; allA = [(0, x) for x in range(14)]
    run(S3, T1, allS, allS); run(S3, T1, allS, [(2, 0), (5, 0), (5, 0)])
    run(T1, S3, [(0, x) for x in range(8)], [(0, 1), (0, 2), (0, 2), (0, 5)])
    run(T1, A4, allA[:9], [(0, x) for x in (1, 1, 2, 3, 5, 9)])
    run(S3, S3, [(2, 2), (4, 1), (5, 3)], [(2, 2), (4, 1), (4, 1), (0, 0)])
    print("negative control, equal weights with trace(kappa^2)=1:")
    run(T1, A4, allA[:9], [(0, x) for x in (1, 1, 2, 3, 5, 9)], weights="flat")
