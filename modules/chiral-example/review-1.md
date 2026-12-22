# Independent mathematical review of the chiral example

The target has a paper proof with the repairs below. The largest omissions concern the parity of the split implementer,
continuity for diffeomorphism families, and the Hardy-space action of Möbius lifts. Use $\perp_{\mathbb R}$ for real
orthogonality and $K'$ for the symplectic complement. Inner products are conjugate-linear in the first entry. Field
identities are on full Fock space before restriction.
[Proposal](/home/tobiasosborne/Projects/cft-anyons-formalised/modules/chiral-example/proposal.md:55)

## 1. Even duality — complete after repair

- **Minor, §3.2 steps 1–2.** The verified criterion needs von Neumann algebras $M,N$ on $H$, $N\subseteq M'$ and
  cyclicity of Ω for $M$. Use bicommutants on even Fock space. Real orthogonal fields anticommute, so the even words
  commute across the two spaces. For real orthogonal $v_1,\ldots,v_{2n}$, reversal gives $(-1)^{n(2n-1)}=(-1)^n$,
  canceled by conjugating $i^n$. Expanding $c(v)=a^*(v)+a(v)$ on Ω gives the leading wedge and terms with $k$
  contractions, each a signed product of $k$ imaginary inner products times the remaining wedge. After multiplication
  by $i^n$ their coefficients are real multiples of $i^{n-k}$. Start at $1\Omega$ and subtract all lower terms by real
  induction. Real Gram–Schmidt expresses any simple wedge from $V$ as a real multiple of an orthogonal wedge, with
  dependent wedges zero. Since $V+iV$ is dense, the complex span of these vectors is dense in each even degree. Finite
  even-degree sums give the needed cyclicity.
  [Verified commutant criterion](/home/tobiasosborne/Projects/cft-anyons-formalised/lean/CftAnyons/Results/Nets/RealCommutantCriterion.lean:184)

- **Minor, §3.2 steps 3–4.** For $m\ge1$ let $A_m,B_m$ be the **closed real spans** of simple $m$-wedges of $K,K'$.
  Both complex spans are dense because $K,K'$ are cyclic. Here $K'=(iK)^{\perp_{\mathbb R}}$ is standard because real
  orthogonal complementation interchanges cyclicity and separation. Wedge inner products between $A_m,B_m$ are real by
  the determinant formula. Thus $B_m\subseteq A_m'$, and a vector in $A_m\cap iA_m$ is complex-orthogonal to $B_m$.
  This gives standardness of $A_m$, including in infinite dimension. Prove $B_m=A_m'$ by induction from $m=1$. If ζ is
  real orthogonal to $A_m+iB_m$, define $\langle Tu,x\rangle=\langle\zeta,x\wedge u\rangle$. Exterior multiplication by
  $x$ is bounded with norm at most $\|x\|$ in the usual normalization, so $T$ is bounded and antilinear. The two
  orthogonalities give $TA_{m-1}\subseteq K^{\perp_{\mathbb R}}$ and $TB_{m-1}\subseteq (K')'=K$. Step 4 with the
  induction equality gives $T=0$, so ζ vanishes on simple wedges. Since $iB_m$ is closed inside
  $A_m^{\perp_{\mathbb R}}$, the resulting density of $A_m+iB_m$ gives the induction equality.

  In step 4, for $x\in K_1$, $x-qx\in K_1'$, so $Tx\perp_{\mathbb R}T(x-qx)$. For $x\in iK_1$, use $x-px\in iK_1'$ and
  antilinearity. The two inequalities iterate to $\|Tpx\|\le\|Tp(pqp)^nx\|$. With $S=pqp$, equality in the projection
  norm inequalities shows $\ker(1-S)=K_1\cap iK_1=0$. Thus $1-S$ has dense range by self-adjointness. The positive
  contraction inequality gives $\|S^n(1-S)y\|^2\le\|S^ny\|^2-\|S^{n+1}y\|^2\to0$, then $S^n\to0$ strongly by density.
  Hence $T$ kills $K_1$ and vanishes by antilinearity and cyclicity. The wedge induction uses all positive degrees. The
  criterion uses only $m=2n$ since its vectors lie in $H$. For $V^{\perp_{\mathbb R}}=-iK'$ the extra wedge factor at
  degree $2n$ is $(-1)^n$. Factoring out the common unitary $i^n$ leaves $A_{2n}+iB_{2n}$. At degree zero use Ω and
  $i\Omega$.

## 2. One-particle subspaces — proof complete

- **Nit, §3.2 opening and standardness.** Write $F=e^{\pi it}f$ for the real antiperiodic section. The coefficients of
  $F$ at $n+1/2$ are $\widehat f(n)$ and reality gives $\widehat f(-n-1)=\overline{\widehat f(n)}$. Parseval with
  normalized turn measure and free choice of the positive coefficients give κ as an onto real isometry. Real orthogonal
  complementation of support subspaces is complementation of supports by indicators. Interior complementation drops
  finitely many endpoints. For two arcs with disjoint closures, the support subspace is the real orthogonal direct sum
  of the two. If $w$ is complex-orthogonal to the support subspace under κ, testing against real $F$ makes
  $\sum_{n\ge0}\overline{w_n}e^{2\pi i(n+1/2)t}$ vanish there. Multiplying by $e^{-\pi it}$ gives a periodic function
  with nonnegative Fourier support. Use smooth periodic approximate identities with shrinking supports. Their
  convolutions vanish on a fixed smaller arc and extend holomorphically to the disk, continuously to its boundary. The
  product of finitely many rotated copies vanishes on the whole boundary, hence identically. The identity theorem gives
  zero for the function, and passage to the $L^2$ limit gives $w=0$. This proves cyclicity for the region and its
  complement. Any $w\in V\cap iV$ is complex-orthogonal to the cyclic $V^{\perp_{\mathbb R}}$, proving separation,
  including when a region meets ∞.

## 3. Strong additivity — complete after repair

- **Minor, §3.3 lines 87–88.** Choose compactly supported $h_i$ by density and the cyclicity of $V_{I_1}$ in $h$.
  Choose a repelling point outside $\overline I$, and use a projective chart sending it to ∞ and $p$ to 0. Dilations by
  ε preserve each side as a subset and shrink the supports to $p$. Cauchy–Schwarz on the shrinking supports gives weak
  convergence of both vectors to zero. Their complex inner product λ is preserved by the Möbius action in point 7. The
  CAR give $[c(a)c(b),c(v)]=2(b,v)_{\mathbb R}c(a)-2(a,v)_{\mathbb R}c(b)$. Every weak operator cluster point of the
  bounded products is scalar by full Fock irreducibility. The vacuum expectation fixes that scalar at λ because
  `c(v)Ω = v` in degree one. Multiplication on either side by fixed fields is weak operator continuous, giving the
  mixed pair on H after division by λ. A removed point is null, so expanding the pairs gives the whole algebra. The
  chart also works at the original ∞.

## 4. Implementers — complete after repair

- **Minor, §3.3 lines 90–93, vacuum and constant.** Set $b_j=(c_2(Re_j)+i c_2(Rie_j))/2$ on target Fock space. The CAR
  give commuting projections $n_j=b_j^*b_j$, and $\|b_j\Omega_2\|=\|R_-e_j\|$. For finite sets,
  $0\le 1-\prod(1-n_j)\le\sum n_j$. Decreasing projections converge strongly to the intersection projection since
  squared distances telescope. A tail with sum below 1 has nonzero projection of $\Omega_2$. Keep the vector when $b_j$
  kills it and otherwise apply $b_j$. Nilpotence and anticommutation retain all earlier kernels. On the resulting
  normalized vacuum, finite ordered $b_j^*$-words form an orthonormal family by the CAR. Its closed span is invariant
  under all fields by surjectivity of $R$, hence is the whole target by irreducibility. Ordinary Fock irreducibility
  follows because a commutant operator preserves the common annihilator kernel, the vacuum line, and hence is scalar on
  all creation words. The basis map implements $R$. The all-mode projection is onto the new vacuum line and gives
  $1-|\langle\Omega_2,U\Omega\rangle|^2\le\sum_j\|R_-e_j\|^2$. The constant is 1 for the stated $R_-$, attained by
  conjugating the complex coordinate of a single mode. For an even implementer the factor improves to $1/2$: the
  occupation number on the complement of the new vacuum line is at least two in the even sector.

- **Major, §3.3 lines 92–96, continuity and lifts.** Apply the overlap to relative transformations $R_0^{-1}R_s$
  tending strongly to 1 with antilinear part tending to zero in Hilbert–Schmidt norm. Choose phases to get convergence
  on the vacuum. Intertwining gives convergence on finite field words by $\|c(v)\|=\|v\|$, then on all vectors by
  unitarity. The relative Hilbert–Schmidt claim follows from the commutator product rule with multiplication by i and
  finite-rank approximation for a fixed Hilbert–Schmidt operator times a bounded strongly adjoint-convergent family on
  the right. Every implementer has definite parity by uniqueness applied to $\Gamma_2 U\Gamma_1$. Near the identity the
  nonzero overlap forces even parity. The path $(1-u)\operatorname{id}+u\phi$ of positive-derivative lifts lets this
  argument propagate evenness to every smooth diffeomorphism. Use inverse pullback by $\phi^{-1}$ with multiplier
  $\sqrt{(\phi^{-1})'}$. This transports supports forward. Shifting the lift by an integer $k$ changes the orthogonal
  map by $(-1)^k$, implemented by $\Gamma^k$, so implementers on $H$ are projectively lift-independent. Composition,
  uniqueness and support transport give D3 and D1. Over the connected fixed complementary arc the lift is a constant
  integer shift with derivative 1. The sign therefore cancels on pairs. Haag duality gives D2.

- **Minor, §3.3 lines 94–95.** Write $b=2\pi(s\phi'-r)$ and $L=r+|s|$. Two integrations by parts give, up to sign, an
  integral with amplitude $a''/b^2-3a'b'/b^3-ab''/b^3+3a(b')^2/b^4$. Endpoints cancel by periodicity and
  $s-r\in\mathbb Z$. Use $|b|\ge cL$ and $|b'|+|b''|\le CL$, so every term is $O(L^{-2})$. There are $L$ pairs at each
  integer $L$. For the exact D0 families use compactness of a turn and finite-order consequences of joint `ContDiffAt`
  to obtain uniform derivative bounds and a positive lower bound near $s_0$ relative to $S$. The supplied lifts each
  differ from an increasing smooth lift by a constant integer. Inverse bounds follow from the inverse identity.
  Coefficient continuity and the summable majorant give Hilbert–Schmidt continuity. Strong pullback continuity follows
  from smooth test sections and unitarity. An $O(L^{-1})$ bound alone gives a divergent majorant.

## 5. Split — complete after repair

- **Major, §3.3 lines 99–100.** Choose disjoint compact bump supports in one gap component. Use localized cosine and
  sine with integral frequencies $N$ in the real antiperiodic picture. For $P_+$ the positive half-integer Fourier
  projection, the error $i\kappa(\varphi\cos)-\kappa(\varphi\sin)$ has norm $\sqrt2\|P_+(\varphi e^{-2\pi iNt})\|$ by
  the conjugate in κ, tending to zero by the Fourier tail. Both norms tend to $\|\varphi\|/\sqrt2$ and the real cross
  inner product tends to zero. Normalize and real Gram–Schmidt within each pair, choosing $N$ for errors at most
  $2^{-n}$. Separate pairs are real orthogonal by support. Define $J_Wg_n=g'_n,\ J_Wg'_n=-g_n$ on the closed real span
  $W$. Both columns of $J|_W-J_W$ per pair have the same error norm, where $J=i$ and $J_W$ is included into $h$. The
  difference and both off-diagonal blocks of $J$ are Hilbert–Schmidt, the second block following by skew-adjointness.
  Set $D=J_W\oplus P_{W^\perp}J|_{W^\perp}$, a Hilbert–Schmidt perturbation of $J$. Choose the hotel complex-linear for
  $J_W$ by bijecting complex bases of $W$ and $W\oplus h$. The real isometry $T$ extending by the identity into the
  first copy on $W^\perp$ intertwines $D$ with $D\oplus J$. Thus $TJ-(J\oplus J)T$ is Hilbert–Schmidt.

- **Major, §3.3 lines 101–103.** Compose as $R=\mathrm{rotation}\circ T$. Point 4 handles the smooth multiplication
  coefficients. The Hilbert–Schmidt ideal property handles the composite. Both input regions lie in $W^\perp$, giving
  $(f,0)$ on $V_{I'}$ and $(0,f)$ on $V_J$. The graded tensor fields are $c(f)\otimes1$ and $\Gamma\otimes c(f)$, so
  even pairs act in their respective factors. $U_R H$ can be either total parity sector. For example, reflection in the
  real hyperplane orthogonal to a unit gap vector in the first copy fixes the two prescribed images and has odd
  implementer $\Gamma c(g)$ in the full graded representation. In the sector that occurs, identify the second odd
  component with the even space by $c(g)$ with real unit $g\in V_{J'}$, and use identity on the second even component.
  This gives $\mathcal F\otimes H$. First-factor even operators preserve first parity and commute with this
  identification. Second-factor even local operators commute with $c(g)$. Thus $1\otimes B(H)$ contains the transported
  $A(J)$ and commutes with the transported $A(I')$. Transfer back and use Haag duality. Flip factors for the
  `IsTypeIFactor` witness.

## 6. Finite index — complete after repair

- **Minor, §3.3 lines 105–108.** With the bounded-gap identification in point 7, $w^2=-1$ and $w$ normalizes both gap
  algebras. A unit field conjugates its own support space by the line reflection and negates disjoint fields. Thus
  $\operatorname{Ad} w$ is involutive on $M$, and its fixed points commute with the gap algebras and $w$. These
  generate all the even gap pairs by $(c(a)c(f_3))w(c(f_4)c(b))=c(a)c(b)$ for $a\in V_3,b\in V_4$. Point 1 gives the
  fixed algebra $P=\mathcal E(V_1\oplus V_2)$. Use $J=I_2$, $I=I_1'$ in point 5 to construct $v$. An odd implementer
  times a unit gap field becomes even and reverses both signs, retaining their opposition. Hence $\operatorname{Ad}v$
  fixes $N$ pointwise and negates a unit mixed pair $u$. Its square fixes the generators of $P$. The algebra of finite
  words lies in $N+Nu$ since $u$ normalizes $N$. The average lands in $N$ on these words and hence on $P$ by weak
  operator continuity. This proves the claimed image directly. Each average is positive, contractive, additive,
  complex-linear, adjoint preserving and bimodular over its fixed algebra. Fixed left and right multiplications are
  pointwise continuous, giving `IsNormalOn` for both averages and their composite. The composite fixes $N$, takes $M$
  into $N$, and for $x\ge0$ satisfies $E_2 E_1(x)\ge E_1(x)/2\ge x/4$.

## 7. Exact Lean hypotheses — complete after repair

- **Major, §4 rows 119–123.** `ProperArc` is open, connected and has nonempty complementary interior. `compl` uses that
  interior. `circleTurnPoint` assigns turn $1/2$ to ∞. Support inclusion gives isotony, including at ∞, and the CAR
  give locality even for touching endpoints. For the missing honest Möbius action take $q(t)=(\sin\pi t,\cos\pi t)$,
  the projective column used by the Cayley coordinate. Normalize $gq(t)$ to a unit vector to get the lift modulo two
  turns. Its derivative is $\|gq(t)\|^{-2}$ by determinant one. Use the inverse action and its half-density to act on
  sections. In the complex coordinate $w=e^{\pi it}$, write the inverse matrix action as
  $w\mapsto \alpha w+\beta\bar w$, with $|\alpha|^2-|\beta|^2=1$. For $z=w^2$ the weighted pullback of $w^{2n+1}$
  equals $w(\alpha z+\beta)^n/(\bar\alpha+\bar\beta z)^{n+1}$. Its periodic factor is holomorphic past the closed disk.
  Applying the same argument to the inverse proves Hardy-space invariance in both directions. The induced one-particle
  complex unitary gives honest second quantization, strongly continuous by testing smooth sections and then finite
  wedges. The central $-1$ acts by parity, so the even action descends continuously to PSL with its quotient topology.
  Support transport proves the conjugation equality for every arc. The unit vacuum is fixed and locally cyclic by point
  1, hence globally cyclic. Inverse pullback of a positive mode rotates by $e^{-i\theta(n+1/2)}$ and κ conjugates it.
  The even energies are nonnegative integers, proving the actual negative-integer character test, which quantifies over
  all real θ.

- **Minor, §4 rows 124–132 and conclusion.** `IsRotationCovariant` includes zero, addition, one turn, strong
  continuity, vacuum invariance and covariance. All follow from `LocalMobiusNet.toCircleNet_isRotationCovariant`. Its
  parameter $x$ is in turns, whereas `stripUnitary X t` equals $U(\mathrm{mobiusRot}\ t)$ with $t$ in radians. The
  actual symbol $z e^{-it\log\|z\|}$ is zero at 0 and diagonalizes with value $e^{-E_S}e^{it E_S}$ at $z=e^{-E_S}$. The
  diagonal unitary solves the equation and the dense range of $X$ gives uniqueness. The diagonal yields all
  `NetDynamics` fields, including unit and fixed vacuum and commutation for every rotation. For the actual
  `extendedTraceNorm`, Bessel and Cauchy–Schwarz bound any finite orthonormal matrix test of $X^t$ by
  $\sum_S e^{-tE_S}\le\prod_{n\ge0}(1+e^{-t(n+1/2)})$ for each $t>0$. Haag duality uses interior complementation.
  Strong additivity quantifies over every point and every covering pair, which must be the two connected components in
  either order. D0 is for arbitrary $S\subseteq\mathbb R^n$ and coefficient moduli. D1–D3, and the all-arcs split
  quantifier with $\overline{J}\subseteq I$, are covered in points 4–5. In `twoArcDual`, bounded means ∞ outside the
  **closure** of the test arc. Such test arcs lie in one gap because they are open and connected. In the gap containing
  ∞, cut there by strong additivity and exhaust each half by compactly contained bounded intervals. Their support
  projections converge strongly, giving algebra generation by norm approximation of pairs. The finite gap has the same
  exhaustion. Thus the joined algebras of all allowed tests are the two gap algebras. The index quantifier additionally
  requires both input arcs bounded and their closures disjoint, exactly the geometry used in point 6.
  `IsCompletelyRationalVacuumNet` bundles dynamics, rotation, Haag duality, strong additivity, implementers, split and
  index. `IsRationalVacuumNet` replaces the index field by `HasChargeCancellation`, which asks for a transportable
  localized partner and an isometry intertwining the composite with the identity on all bounded test algebras. Use the
  existing implication, which also supplies separability from the heat. The scratch target asks for a noncommuting pair
  **in each arc**. For three real orthonormal vectors $x,y,z$ supported there, $[c(x)c(y),c(y)c(z)]=2c(x)c(z)$ is
  nonzero on $H$.
  [Rationality implication](/home/tobiasosborne/Projects/cft-anyons-formalised/lean/CftAnyons/Results/Fusion/UniformInverseCompletelyRational.lean:58)
