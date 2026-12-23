import numpy as np
rng=np.random.default_rng(7)
T=lambda a:np.array([[1,a],[0,1]],complex)
Tp=lambda a:np.array([[1,0],[-a,1]],complex)       # x/(1-ax)
d=lambda s:np.diag([np.exp(s/2),np.exp(-s/2)]).astype(complex)
R=lambda r:np.array([[np.cos(r),np.sin(r)],[-np.sin(r),np.cos(r)]],complex) # rotation by 2r
eq=lambda A,B:min(abs(A-B).max(),abs(A+B).max())
rho=R(np.pi/2); m=0
P=lambda M,x:(M[0,0]*x+M[0,1])/(M[1,0]*x+M[1,1])
# T' = rho T rho^-1 ; boost relations of step 3: Lambda(s)=(dL(s),dR(-s)), D(t) ~ Lambda(-2pi t)
for _ in range(300):
    a,t=rng.normal(size=2); t*=.2; q=2*np.pi*t
    m=max(m,eq(rho@T(a)@np.linalg.inv(rho),Tp(a)))
    L=d(-q); Rr=d(q)
    # Borchers, positive generator family maps W in for a>=0: exp(-2pi t); for lower-half-plane family exp(+2pi t)
    m=max(m,eq(L@T(a)@np.linalg.inv(L),T(np.exp(-q)*a)))      # T_L(a): in, positive
    m=max(m,eq(Rr@T(a)@np.linalg.inv(Rr),T(np.exp(q)*a)))     # T_R(-a): in
    m=max(m,eq(L@Tp(a)@np.linalg.inv(L),Tp(np.exp(q)*a)))     # T'_L(-a): in
    m=max(m,eq(Rr@Tp(a)@np.linalg.inv(Rr),Tp(np.exp(-q)*a)))  # T'_R(a): in, positive
print("step 3 relations, max err",m)
ok=True
for _ in range(3000):
    a=rng.exponential(); x=rng.exponential()
    ok&= P(T(a),x).real>0 and P(Tp(-a),x).real>0 and P(T(-a),-x).real<0 and P(Tp(a),-x).real<0
print("half-line inclusions L: T(a),T'(-a); R: T(-a),T'(a):",ok)
# commuting with which dilation on R if one used dilations delta(s) on both rays: mismatch
# strip
def h(c,l,s=1): return T(s*c)@Tp(-s/l)
def up(M): # M maps closed upper half plane into itself: test via hermitian form  -i(M^* J M - J) >=0
    J=np.array([[0,1],[-1,0]],complex)
    F=lambda M:1j*(M.conj().T@J@M)   # Im of image * |cz+d|^2 *2
    M=M/np.sqrt(np.linalg.det(M))
    D=F(M)-F(np.eye(2))              # Im(Mz)|..|^2 - Im z >= 0 : positive semidefinite up to sign
    ev=np.linalg.eigvalsh((D+D.conj().T)/2)
    return ev
sgn=np.sign(np.sum(up(T(1j)))); print("T(i),T prime(i) evs",sgn*up(T(1j)),sgn*up(Tp(1j)),"T(-i)",sgn*up(T(-1j)))
cnt={'boost':0,'dil':0}; bad={'boost':0,'dil':0}; e2=0
for _ in range(4000):
    c1,l1,c2,l2=rng.exponential(size=4)+.05; t=rng.normal(); th=rng.uniform(0.01,np.pi/2); z=t+1j*th
    kL=h(c1,l1)@h(c2,l2); kR=h(c1,l1,-1)@h(c2,l2,-1)
    for name,zR in(('boost',-z),('dil',z)):
        A=d(z)@kL@d(-z); B=d(zR)@kR@d(-zR)
        cnt[name]+=1
        if (sgn*up(A)).min()<-1e-7*(1+abs(up(A)).max()) or (sgn*up(B)).min()<-1e-7*(1+abs(up(B)).max()): bad[name]+=1
    z=t+1j*np.pi/2
    XL=T(1j*c1)@Tp(1j/l1)@T(1j*c2)@Tp(1j/l2)
    A=d(z)@kL@d(-z); B=d(-z)@kR@d(z)
    e2=max(e2,eq(A,d(t)@XL@d(-t))/abs(A).max(),eq(B,d(-t)@XL@d(t))/abs(B).max())
print("strip: failures",bad,"of",cnt,"; boundary formula rel err",e2)
# heat identity both rays the same matrix
e=0
for s in np.linspace(.01,.99,50):
    r=1j*s; Y=T(1j*np.tanh(s/2))@Tp(1j*np.sinh(s)/2); Ys=Tp(1j*np.sinh(s)/2)@T(1j*np.tanh(s/2))
    e=max(e,eq(R(r),Y@Ys))
print("X^{2s}=Y Y*, err",e)
