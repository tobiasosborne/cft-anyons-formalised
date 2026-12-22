"""Test of probe-seam.wrap, emit, step as typed, in Vec_G (pointed) with punctures from D(G), on rings of N = 2, 3, 4 cells.
The arc operator is computed literally as U^l (T x 1) U^-l with l = N-1, U the inverse of the bend with the half-braiding of z,
so neither periodicity nor covariance is used.  Phase = <expected, got>/<expected, expected>."""
import numpy as np, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "centre-averaging"))
from numpy.linalg import norm
from check_strict import *
def ring(z, X, G, H):
    b = z.beta(dual(G, H, X)); na, nx = z.o.n, X.n                       # a X' -> X' a
    def bend(f, v): return (f.reshape(nx, v, na).transpose(1, 0, 2).reshape(v, nx*na) @ b).reshape(v, na, nx).transpose(0, 2, 1).reshape(v*nx, na)
    def rot(f, v): return (f.reshape(v, nx, na).transpose(0, 2, 1).reshape(v, na*nx) @ dag(b)).reshape(v, nx, na).transpose(1, 0, 2).reshape(nx*v, na)
    return bend, rot
_D = {}
def dm(gr): return _D.setdefault(id(gr), dmod(gr))                  # one labelling of the punctures for all rings
def test(G, pz, pq, cg, N, H=T1):
    D = dm(G); DH = dm(H); mk = lambda p: Zobj(G, H, [(D[i], DH[0]) for i in p]); z, q = mk(pz), mk(pq); a, b = z.o, q.o
    c = Obj(cg, {0: I(len(cg))}); cd = dual(G, H, c); n = c.n; one = Obj([G.one], {0: I(1)})
    A = tens(G, H, b, cd); parts = [b, A, c, one, one, one]                # letters beta0, beta, gamma, v_r, v_l, v_s
    X = Obj(sum((p.gr for p in parts), []), {0: I(sum(p.n for p in parts))}); V = proj(G, H, rng.normal(size=(X.n,)*2)+1j*rng.normal(size=(X.n,)*2), X, X)
    w, _, x = svd(V); V = proj(G, H, w @ x, X, X); k = 0; L = []
    for p in parts: L.append(V[:, k:k+p.n]); k += p.n
    b0, be, ga, vr, vl, vs = L; nx = X.n
    kap = np.diag(rng.uniform(.3, 1, n)); eta = I(n).reshape(n*n, 1)
    before = kr(q.beta(c), I(n)) @ kr(I(b.n), kr(kap, I(n)) @ eta); after = kr(I(b.n), kr(I(n), kap) @ eta)
    B = homs(G, H, a, b)
    if not B: return None
    g = sum((rng.normal()+1j*rng.normal())*x for x in B)
    bend, rot = ring(z, X, G, H); f = g + 0
    # twist check: U^N on words is precomposition with one endomorphism of a, compare with one cell
    def word(first, rest): return kr(first, *rest)
    fill = [vs, vr][:max(N-2, 0)]
    T2 = kr(ga, be) @ before @ dag(kr(vl, b0)); T0 = kr(be, ga) @ after @ dag(kr(b0, vr)); T1_ = kr(vl, ga) @ dag(kr(ga, vr))
    junk = rng.normal(size=(1,)); out = []
    act = lambda T, f: (T @ f.reshape(nx*nx, -1)).reshape(-1, a.n)
    def arc(T, f, l):
        for _ in range(l): f = bend(f, nx**(N-1))                           # U^-l
        f = act(T, f)
        for _ in range(l): f = rot(f, nx**(N-1))
        return f
    src = word(b0, fill + [vl]) @ g; got = arc(T2, src, N-1)
    bzc = z.beta(cd); m = A.n                                                # bend over c with the half-braiding of z
    bc = lambda f, zz: (f.reshape(n, m, a.n).transpose(1, 0, 2).reshape(m, n*a.n) @ zz).reshape(m, a.n, n).transpose(0, 2, 1).reshape(m*n, a.n)
    u = bc(before @ g, bzc); exp = np.einsum
    pw = lambda u, y, us: kr(be, *us[:y], ga, *us[y:])
    def pair(u, y, us):                                                      # (beta x units, gamma at y) applied to u : a -> A c
        return pw(u, y, us) @ u
    e = pair(u, N-2, fill); out.append((np.vdot(e, got)/np.vdot(e, e), norm(got-e)/norm(e)))
    src = word(b0, [vr] + fill) @ g; e = pair(after @ g, 0, fill); out.append((np.vdot(e, arc(T0, src, 0))/np.vdot(e, e), norm(arc(T0, src, 0)-e)/norm(e)))
    if N >= 3:                                                               # step from cell 1 to cell 2
        us = [vr] + fill[:N-3]; us2 = [vl] + fill[:N-3]; got = arc(T1_, pair(u, 0, us), 1); e = pair(u, 1, us2)
        out.append((np.vdot(e, got)/np.vdot(e, e), norm(got-e)/norm(e)))
    # wrapped arc on a pair word: S random on c A, absorption by before^*
    unb = lambda f: (f.reshape(m, n, a.n).transpose(0, 2, 1).reshape(m, a.n*n) @ dag(bzc)).reshape(m, n, a.n).transpose(1, 0, 2).reshape(n*m, a.n)
    cA = tens(G, H, c, A); S = proj(G, H, rng.normal(size=(cA.n,)*2)+1j*rng.normal(size=(cA.n,)*2), cA, cA); W = kr(ga, be)
    u1 = sum(((rng.normal()+1j*rng.normal())*x for x in homs(G, H, a, tens(G, H, A, c))), 0*u); src1 = pair(u1, N-2, fill)
    got = arc(W @ S @ dag(W), src1, N-1); e = pair(bc(S @ unb(u1), bzc), N-2, fill); pr = [norm(got-e)/norm(e)]
    got = arc(kr(vl, b0) @ dag(before) @ dag(W), src1, N-1); e = word(b0, fill + [vl]) @ dag(before) @ unb(u1); pr.append(norm(got-e)/norm(src1))
    # control: no crossing at all in the bend, and the size of the twist of z on the source
    e0 = pair(bc(before @ g, np.array([[1.0*(x0 == x and a1 == a0) for a0 in range(a.n) for x in range(n)] for x0 in range(n) for a1 in range(a.n)], complex)), N-2, fill)
    t = src
    for _ in range(N): t = rot(t, nx**(N-1))
    return out, pr, norm(e0-e if N == 2 else e0 - pair(u, N-2, fill))/norm(u), norm(t-src)/norm(src)
def show(name, *a):
    r = test(*a)
    if r is None: return
    o, pr, c, t = r
    print(name, "N=%d" % a[4], " ".join(f"{k}: phase {p.real:+.10f}{p.imag:+.1e}i err {e:.0e};" for k, (p, e) in zip(("wrap", "emit", "step"), o)), f"wrap_pair err {pr[0]:.0e}; absorb err {pr[1]:.0e} | no-crossing differs {c:.2f}, |U^N-1| on source {t:.2f}")
if __name__ == "__main__":
    for N in (2, 3):
        for i, j in ((4, 4), (4, 5), (8, 8), (7, 6), (1, 2)): show(f"Z3 z={i} q={j}", Z3, [i], [j], [0, 1, 2], N)
        show("Z3 z=1+4+8 q=4+8+3", Z3, [1, 4, 8], [4, 8, 3], [0, 1, 2], N)
        for i, j in ((3, 3), (5, 5), (6, 7), (4, 2)): show(f"S3 z={i} q={j}", S3, [i], [j], [1, 3], N)
    show("Z3 z=4 q=5", Z3, [4], [5], [1], 4)
