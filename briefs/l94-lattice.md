# L94, the lattice side: rows, coverage, categorical objects, a cut into modules

Research sub-agent report for the advisor, 2026-12-21. Read-only. Upstream `~/Projects/cft-anyons` at a19ec78; every
row below is `reviewed` in its register. Formalised repo at d661d84. "Verified" means status `verified` in
`modules/*/module.toml`. Equation numbers are those of the source file named.

Files read: `research/uniform-inverse.md` (L94) and review, `notes/inverse.md`, `net-vector-lattice.md` (L41),
`universal-site.md` (L48), `periodic-bank.md` (W18), `net-vector-limit.md` (L42), `physical-time.md` (L57),
`dimer-conformal.md` §§1, 3–4 (W36), all with reviews; `net-finite-bins.md` (L40), `anyon-bank.md` (W10) §§1–2,
`mobile-sweep.md` §3 (L14), `sparse-sweep.md` §§2–4 (L15) for the inputs. Not read in full: L7, L8, L10 (their
coverage is taken from the module notes), L38, L39, L76, L62 (net side).

**Errata (advisor, 2026-12-21), found by the review `audits/2026-12-21-unit-site.md`. They concern this reading, not
the source.**
- §4.2 module 2: an arc operator that preserves the all-code space need not commute with the local unused
  projections (a swap of two identical blocks does not). The module requires commutation with the code projection
  of each block.
- §4.2 module 3: the bound $c^M$ fails at $M=0$ for a puncture with two unit copies. It is stated for $0<M$ or
  with a prefactor.
- §4.2 module 26 and §1.2: with $X=\bigoplus_ss$ the site of L48 needs rank at least two; in rank one
  $X=1^{\oplus2}$, as L48 §1 says.
- Unit chart, "K6 with Sh $=S_N$" (found by the tranche unit-code, `modules/unit-chart/proposal.md`): on the whole
  spin space this is false, because $S_N$ need not preserve the first sparse prefix space (with $R=2$ and data
  active at $0$ and $N-1$, the prefix active–blank is allowed and its shift active–active is not). L41 uses $S_N$
  only on the final code. K6 is stated with Sh $=S_N$ on the intersection of the prefix spaces and the identity on
  its orthogonal complement.

---------------------------------------------------------------------------------------------------------------

## 1. The rows

### 1.1 L41, `net-vector-lattice.md` (conditional review by Gemini 4 Neon, accept, no repair)

**Hypotheses** (§1 and the review, §1).
- H1. $\mathcal C$ a unitary fusion category. Site $Y=FD$ with $D$ a lift to $Z(\mathcal C)$ with unitary half-braiding.
- H2. Central vacancy: an isometry $i:1\to Y$ with $e^D_W(i\otimes1_W)=1_W\otimes i$ (the W18 §1 definition).
- H3. Unbounded unit multiplicity in powers of $Y$. The review reads it as: some $a\ge1$ with
  $\dim\mathrm{Hom}_{\mathcal C}(1,Y^{\otimes a})\ge2$; with H2 this gives $\dim\mathrm{Hom}(1,Y^{\otimes m})\ge2^{\lfloor m/a\rfloor}$.
  "No requirement of generating the entire centre is made." A site may represent a fixed word of slots.
- H4. The L40 data at stage $k$: $n=n_k=32\cdot2^k$, $S_k$, cyclic self-adjoint $K_k$ on $S_k^{\otimes n}$
  ($K_k=T_kDP_kT_k^*+c_k(1-T_kT_k^*)$, L40 §4), $T_k$ with L40 (2), circuit $L_k$ with L40 (3) (one pair isometry per
  parent, then at most 16 layers of unitaries on at most 14 child bins), L40 (4), L40 (5), and the complementary heat
  bound $(\dim S_k)^ne^{-tc_k}\to0$ of L40 §4.
- H5. Schedule: $N=nR$, $N\ge\max(2n,(\dim S_k)^n)$, $N>\|K_k\|$; $N$ blocks of $m_N=O(\log N)$ sites;
  $\mathcal K_k=\mathrm{Hom}(1,Y^{\otimes m_NN})$; successive sizes with $R'\in R\mathbb Z$ and $2m_{N'}R'>m_NR$.
  Review: $R\ge2$ follows; L15's prefix condition $T_1=W$ holds; $s_N=N^2$ dominates
  $N+\log(2+D_N)+N$ for large $k$.
- H6. L14–L15 at the unit source only: unit trial $q=1$, trivial hopping phase, probe $c=1$; L7 path with $i=j=1$
  (scalar kernel of multiplicity one). L15 sparse data space $\mathcal D$ with right shift $S_N$; L14 (2) with $s_N=N^2$.

**Outputs.**
- (1) [§2] $E_0$ inserts the spins at blocks $0,R,\dots,(n-1)R$, blanks elsewhere, in $\mathcal D$;
  $K'=E_0K_kE_0^*+N(1-E_0E_0^*)$, $[K',S_N^R]=0$ since $S_N^RE_0=E_0S_n$. The final collecting head at $j-1$ for a
  mark at $j$ carries $S_N^{-j}K'S_N^j$ (1). Depends on the head site mod $R$ only; in physical coordinates the
  effective matrix is exactly $K'$ at every mark. Gaps, hopping, prefactors and norm bounds as in L15; range at
  most two blocks; polynomial strength.
- (2) [§2] $C_k:S_k^{\otimes n}\to\mathcal K_k$ places spins by $E_0$ and tensors the uniform one-mark wave on $N$
  positions. For the actual sum $\mathsf H_k$: $U^RC_k=C_kS_n$ and
  $\|e^{-t\mathsf H_k}-C_ke^{-tK_k}C_k^*\|_1\to0$ ($t>0$). Real times agree on the images in norm, uniformly on compact
  time intervals. A spin matrix on consecutive groups has a lift of the same norm, acting on the active registers,
  identity on marks, zero off the local code; it and its adjoint act on $C_k$ without leakage, also through the seam.
- (3) [§3] Group code $S_k\otimes L_R$, $L_R=\mathbb C|\varnothing\rangle\oplus\bigoplus_{r<R}\mathbb C|r\rangle$. W18 with
  $m_NR$ retained sites at the start of every parent pair, vacancies elsewhere: isometry $v$, map $\iota$,
  $\iota(a)_1v=va_1$ (item 4). Mark isometry $|r\rangle\mapsto q^{-1/2}\sum_{x=qr}^{q(r+1)-1}|x\rangle$, $q=2R'/R$.
  Pair gates by unitary extension of an identification of two unit subobjects; remaining L40 gates on child group
  codes. $V_{k+1,k}=G_1v$, $\alpha_k=\mathrm{Ad}\,G\circ\iota$:
  $\alpha_k(a)_1V_{k+1,k}=V_{k+1,k}a_1$ on all of $\mathcal K_k$, $V_{k+1,k}C_k=C_{k+1}L_k$.
- (4) [§4] A collar of $120/n$ per end per step whenever the enlarged window is proper; total future collar per end
  $\le240/n_k$ from a large $k$ on.

**Takes from.** L40 (2)–(5), §4 heat bound; L14 §3 (2) and its polar steps; L15 §1 ($\mathcal D$, $E_s$, $S_N$), §2
(restricted head, $m_N=O(\log N)$, $s_N=N^2$), not §3's coherent $E$; L7 §3 at $i=j=1$; W18 items 2, 4, 5, 7;
A1 at $z=1$ (trivial seam phase on unit subobjects); A2 item 1.

**Review additions.** (a) Explicit split $Y^{\otimes m_N}=L_{\rm code}\oplus U_{\rm unused}$, local positive
$P^{(j)}_{\rm unused}$ commuting with all terms; on the unused sector $s_N^{54}C\ge s_N^{54}$ dominates
$O(s_N^{21})+O(N^6)$. (b) $\dim\mathcal K_k\le d_Y^{m_NN}$, omitted heat $e^{O(N\log N)}e^{-ctN^{36}}\to0$.
(c) $\mathrm{Tr}\,e^{-tK'}=\mathrm{Tr}\,e^{-tK_k}+(\dim\mathcal D-(\dim S_k)^n)e^{-tN}$ is bounded uniformly in $k$
(L40 §4), which the trace-norm Duhamel step (L8 §2) needs. (d) Mark isometry is isometric also for odd $R$.
(e) Seam gates: A1 at $z=1$ acts on unit-subobject tensor products by $f_1\otimes f_2\mapsto f_2\otimes f_1$, zero seam
phase. (f) Collar arithmetic $16\cdot13/(2n)=104/n$ (source writes $16\cdot14$); $\le105/n<120/n$. (g) Schedule note:
L57 §4 needs $N>c_k$; $N>\|K_k\|$ gives it only when $1-T_kT_k^*\ne0$. (h) Objections: no bound on $\dim S_k$;
the category plays no dynamical role ("ordinary qubits $Y=1^{\oplus2}$ in Vec run the identical spin program");
couplings $N^{108}$, no Lieb–Robinson velocity.

### 1.2 L48 §1, `universal-site.md` (review by Opus 5.5, accept with two repairs)

**Hypotheses.** $\mathcal C$ unitary fusion; $F:Z(\mathcal C)\to\mathcal C$ forgetful, $I$ its left adjoint; the unitary
centre (L26 §1), "a unitary model of $I(X)$ exists because the unitary centre is the centre" (review 1); left and
right adjoints of $F$ agree on objects by semisimplicity (review 1). Literature: ENO Prop. 5.4, p. 21.

**Outputs.**
- (1) $D=I(X)$, $Y=FD\cong\bigoplus_{s\in\mathrm{Irr}}s\otimes X\otimes s^*$, with a unitary identification. If
  $1\subset X$ then $D$ contains the central unit by adjunction; choose an isometric inclusion (the central vacancy).
  Trivial category: $X=1^{\oplus2}$.
- (2) $I(X\otimes FT)\cong I(X)\otimes T$ for $T\in Z(\mathcal C)$; $D^{k+1}\cong I(X\otimes Y^k)$. If $Y^k$ contains
  every simple, $D^{k+1}$ contains every central simple. $[D^2:1]=[X\otimes Y:1]\ge[Y:1]\ge\mathrm{rank}\,\mathcal C$
  (bound repaired by the review). If $D^h$ contains every simple and $D^\ell$ two units, $D^{h+j\ell}$ has
  $\ge2^j$ copies of each central simple; the vacancy pads. One may take $X$ the sum of all simples.

**L94 ⟨1⟩1 takes** only: a central unit in $D$ (vacancy) and $\ge2$ ordinary unit copies in a power of $Y$ (review of
L94: "Forgetting the half-braiding gives the required ordinary unit multiplicities"). For nontrivial $\mathcal C$ this is
already $[Y:1]\ge\mathrm{rank}\,\mathcal C\ge2$ from (1); for trivial $\mathcal C$, $Y=1^{\oplus2}$.
§§2–3 (grading support, pure particles) are not used by L94.

### 1.3 W18, `periodic-bank.md` (Opus 5.5 referee, second reading Sonnet 5.5; register row via `upstream.py --row W18`)

**Hypotheses.** $\mathcal C$ unitary fusion, strict, standard solutions (S) and transpose (T) of A1 with
$(f^\vee)^*=(f^*)^\vee$ (Penneys Prop. 3.9 (1)); $Y$ with isometry $i:1\to Y$; $D=(Y,e^D)$ with unitary
half-braiding; central vacancy only for item 4 and the intertwining of item 7; a cyclic slot word with $N\ge1$
retained, $K\ge0$ detail slots; $E=D^{\otimes K}$; $K_{z,n}=\mathrm{Hom}(F(z),Y^{\otimes n})$ with trace form;
$\mathfrak A_n=\bigoplus_{w\text{ simple},K_{w,n}\ne0}B(K_{w,n})$ acting on every $K_{z',n}$ through orthonormal
resolutions (natural families); $\mathcal A_n(I)=U^{j-1}(\mathrm{End}(Y^{\otimes m})\otimes1)U^{1-j}$ for $m<n$ cells.
$\Psi^{(p)}_z=(L_Y)^{-k(p)}\Psi^{w^{(p)}}_z(L^z_Y)^p$, $\Psi^u_z=b_E\circ\beta_u$, $b_E(k)=(1\otimes\bar R_E^*)(k\otimes1)$,
$\iota(T)_z=\Psi^{(0)*}_zT\Psi^{(0)}_z$.

**Outputs.** Lemma 0: $e'_X=(e_{\bar X})^\vee$ is a unitary half-braiding on $\bar E$, $R_E,\bar R_E$ central; it is
the dual in $Z(\mathcal C)$. Items:
1. $\Psi^{(p)}_z$ unitary, natural in $z$; $K_{z,M}\cong\bigoplus_wK_{w,N}\otimes\mathbb C^{N_w}$,
   $N_w=\dim\mathrm{Hom}_{Z}(w\otimes E,z)$; no dimension weights.
2. $\iota:\mathfrak A_N\to\mathfrak A_M$ unital injective $*$-homomorphism, $\iota(T)_z=\bigoplus_{w,\alpha}T_w$;
   injectivity needs only $K\ge0$.
3. $\Psi^{(p)}_z(f)=\Psi^{(0)}_z(f)F(\chi_p)$, $\chi_p$ unitary in $\mathrm{Aut}_Z(z\otimes\bar E)$; (a) retained cell
   first: $\chi_{p+1}=\chi_p$ exactly; (b) detail first: $\chi_{p+1}=\chi_p\chi$. $\iota$ does not depend on $p$.
   Monodromy $\chi_M=(\theta_z^{-1}\otimes1)\theta_{z\bar E}$, scalar $\omega_w/\omega_z$ on channel $w$.
4. With central vacancy, $\iota(T)_z(v\circ g)=v\circ T_z(g)$, $v$ places $i$ at detail slots.
5. $\iota(\mathcal A_N(I))\subset\mathcal A_M(\tilde I)$ for a coarse arc of $m<N$ sites, $\tilde I$ the fine hull of its
   retained cells and the details between them, also through either seam; disjoint images commute.
6. Periodic words: $\iota(U^tTU^{-t})=U^s\iota(T)U^{-s}$.
7. $G$ a product of $\ell$ layers of arc unitaries of width $\le g$: $\iota_G=\mathrm{Ad}\,G\circ\iota$ unital injective,
   $\iota_G(\mathcal A_N(I))\subset\mathcal A_M(\tilde I^+)$ ($\ell(g-1)$ cells per side, if proper),
   $\iota_G(T)Gv=GvT$ under item 4's hypothesis.

**Takes from.** A1 (1)–(4), (S), (T); A2 (1); W10 (3) slide lemma, (4) vacuum slice $\beta_wv_w=1\otimes i^{\otimes K}$,
(5) padding formula; Penneys Prop. 3.9 (1).

**Review.** Lemma 0, monodromy and item 6 were referee additions, confirmed by the second reading. Injectivity
without vacancy. Item 5 for non-product $T_0$ needs A1 (3) and A1 (2) with $X=Y^{\otimes m}$, and $k(p)=k_m$ only
mod $N$ (second reading). Not examined: mirror convention, left bend through $R_E$, details crossing. Diagnostic in
$\mathrm{Vec}_G$ only (trivial associator, dimensions one).

**L41 uses** items 2, 4, 5, 7 (and 3 inside the proof of 5). Not items 1's multiplicity formula, 3's monodromy, 6.

### 1.4 L42, `net-vector-limit.md` (conditional review by Gemini 4 Neon, accept, no repair)

**Hypotheses** (§1). Net $A,H,\Omega,D,R$ of L38–L41 with L40 §1 spectral data ($D\ge0$, simple vacuum at 0,
$\mathrm{Tr}e^{-tD}<\infty$). Abstractly:
- F1. Finite-dimensional $\mathcal K_k$, isometries $V_{k+1,k}$, finite unital algebras $\mathfrak A_k$ acting as the full
  matrix algebra on the designated component, unital injective $*$-maps intertwined as in L41 (3).
- F2. Geometric locality on each ring; support growth bounded per end by collars of summable length.
- F3. Partial isometries $\Lambda_k:H\to\mathcal K_k$, initial projections $P_k\uparrow1$; (1):
  $\sum_k\|V_{k+1,k}\Lambda_k-\Lambda_{k+1}P_k\|<\infty$, $\|e^{-t\mathsf H_k}-\Lambda_ke^{-tD}\Lambda_k^*\|_1\to0$.
- F4. (2): for $a\in A(I)$, $I\Subset I_+$, local representatives $a_k$ in $I_+$, $\sup_k\|a_k\|_{\mathfrak A}<\infty$,
  $a_k\Lambda_k\xi-\Lambda_ka\xi\to0$ and the same for adjoints.
- F5. Haag duality and inner continuity of $A$.
- Instantiation: $\Lambda_k=C_kT_k$; L40 (4) + L41 (3) give (1) first part; L41 (2) + L40 §4 trace bound the second;
  L40 (5) + L41 spin lifts give (2).

**Outputs.**
- §1: $\mathcal G=\varinjlim\mathcal K_k$, $j_k$; $\sigma$ well defined, $j_l\mathcal K_l$ reducing; $j_k\Lambda_k\to J$
  strongly, isometric; $P=JJ^*$; $\sigma$ irreducible (every nonzero vector cyclic), not necessarily faithful.
- §2 (3): $j_ke^{-t\mathsf H_k}j_k^*\to Je^{-tD}J^*$ in trace norm. Ground vectors $\to J\Omega$ after phases; vacuum
  states converge; $(\mathcal G,\sigma,J\Omega)$ is the GNS space.
- §2 (4): if the full natural families of heats are bounded in $\sigma$ uniformly in $k$ at fixed $t$, then
  $\sigma(e^{-t\mathsf H_k})\to Je^{-tD}J^*$ strongly. "Bound for L41": on the all-code subspace of every simple
  source the energy is $1_{\mathrm{Hom}(Fz,1)}\otimes(\text{neutral})$ by the unit bend; on the unused subspace
  $\ge s_N^{54}-O(\cdot)$; hence a common lower bound.
- §2: support of $Je^{-tD}J^*$ is $P$; strong limit $P$ at $t\to0$. Real times on the support; bare rotations
  $(U^R)^{q_k}\to JR(u)$ on $JH$ when $q_k/n_k\to u$, also for the represented families. No limit on $P^\perp$.
- §3 (5): $\mathcal M(I)$ the vN algebra generated by stage elements whose later images are eventually supported in a
  fixed compact subarc of $I$; $J^*\mathcal M(I)J=J^*(\mathcal M(I)\cap\{P\}')J=A(I)$, proper open arc $I$.

**Review additions.** Explicit irreducibility proof via the $C^*$-quotient (rank-one partial isometry in the
designated summand); the last-head term $B$ also commutes with $P_{\rm unused}$ (added to the bound); the uniform
bound is essential because W18 item 2 mixes coarse sectors $w\ne1$ into the fine neutral component; the lower
inclusion uses WOT cluster points in the bounded ball and normality of $X\mapsto J^*XJ$ on
$\mathcal M(I)\cap\{P\}'$; L41 §4 collars include wrapped arcs via W18 items 5 and 7.

### 1.5 L57, `physical-time.md` (conditional review by Gemini 4 Neon, accept, no repair)

**Hypotheses.** §1: $\mathcal G,j_k,\sigma,Q_k=j_kj_k^*\uparrow1$; isometric intertwining; both estimates of L42 (1);
family Hamiltonians bounded below uniformly in $\sigma$ and on the designated component (shift by a common scalar).
§4 additionally: the L40–L41 tower, L8 §2, L14 §3, L15, and $N>c_k$.

**Outputs.** (1) $\|j_k\Lambda_k-JP_k\|\le\sum_{\ell\ge k}\delta_\ell$; (2) $U_k(t)J\xi,\tilde U_k(t)J\xi\to JU(t)\xi$
locally uniformly, $U_k=j_ke^{it\mathsf H_k}j_k^*$, $\tilde U_k=\sigma(e^{it\mathsf H_k})$, $\tilde U_kQ_k=U_k$.
§2: for uniformly bounded $A_k$ with (3) $A_kJ\xi\to Ja\xi$, $A_k^*J\xi\to Ja^*\xi$, Heisenberg translates satisfy (3)
with $U(t)aU(-t)$; fixed products converge with adjoints; failure for non-reducing $\sigma(A)$ (extra term
$J^*\sigma(A)(1-P)\sigma(B)J$). §3 (4): one sequence $\epsilon_k\downarrow0$ with $\int fW_k(\epsilon_ku)du\to P$ strongly,
also adjoint; (5): averaged probes converge to $JU(t)(J^*AJ)U(-t)\xi$; products with independent averages.
§4: $\epsilon_k=1/n_k$ suffices given (6): an isometry $B_k:P_kH\to\mathcal K_k$ with
$\|B_k-\Lambda_k|_{P_kH}\|\to0$, $\|B_k^*\mathsf H_kB_k-D|_{P_kH}\|\to0$, $\mathsf H_k\ge cn^2$ on
$\mathrm{ran}(B_k)^\perp$; last polar step $(c_k-\sqrt{c_k}-\eta)\|X\|\le\eta$, $\|V-L\|=O(\eta/c_k)$. §5: Gibbs
correlations in trace norm; ground-state correlations.

**Review additions.** Shift bookkeeping; explicit diagonal choice of $\epsilon_k$; slow-escape attack (fixed
$\epsilon_k=1/n_k$ would fail without (6)); three-stage polar audit with $\eta=O(N^{-12})$, $B_k=V_{12}V$,
$\mathsf H_k\ge\frac12n^2$ off the band; §4 conditional on $N>c_k$.

### 1.6 W36, Lemma 6 and Proposition 8 only (`dimer-conformal.md` §4; review by Fable 5.2, accepted)

Setting (§1): $S=\mathbb R/2\pi\mathbb Z$; $a_R=t-x$, $a_L=t+x$; $E=\mathbb R^2/\langle\delta\rangle$,
$\delta(a_R,a_L)=(a_R-2\pi,a_L+2\pi)$; $\tilde O_{\tilde I}=(-\tilde I)\times\tilde I$; $\tilde G=D_R\times D_L$ acting
factorwise; $\widetilde{\mathrm{M\ddot ob}}^2\subset\tilde G$.

**Lemma 6.** A double cone is the image $O$ of a box $P=(p_R,q_R)\times(p_L,q_L)$, both lengths in $(0,2\pi)$.
(1) The preimage of $O$ is the disjoint union of the $\delta^kP$; $O_1\subset O_2\Rightarrow P_1\subset\delta^kP_2$.
(2) Every double cone is $gO_I$ for any given $I$ and some $g\in\widetilde{\mathrm{M\ddot ob}}^2$.
(3) $O'$ is the image of $(q_R-2\pi,p_R)\times(q_L,p_L+2\pi)$; $O_I'=O_{I'}$, $(gO)'=g(O')$. Pure geometry.

**Proposition 8.** For every double cone $O$,
$A(O)=\bigvee\{e^{isK}B(J)e^{-isK}:\overline{O_J+s}\subset O\}$. Hypotheses: Theorem 7's net
$A(gO_I)=U(g)B(I)U(g)^*$ (needs N1–N5, V1–V3), N3 (generation by small arcs), $U(\tau_s,\tau_s)=[e^{isK}]$ (R10 B2).
The geometric core: with clearance $d$ of $g\overline{\tilde O_{\tilde I_1}}$ from $\partial P$, sides $<d/4$, $\eta<d/4$,
the equal-sided box with corner $(u_R-\eta,u_L-\eta)$ and side $\ell$ lies in $P$ and is
$\tilde O_{\tilde J}$ translated in time by $s=\frac12(u_R+u_L-2\eta+\ell)$.

**L94 ⟨1⟩5 uses** Lemma 6 (2) and the geometric core of Proposition 8 ("null coordinate formula"), not Proposition 8
itself: its net hypotheses are replaced by the L94 full input (two lifted Möbius groups, cylinder time $D$,
strong additivity, inner continuity of $B$). The review of L94 confirms this reading.

---------------------------------------------------------------------------------------------------------------

## 2. Coverage

Legend: **V** verified module (id.output); **Abs** verified only in abstract form, with the hypotheses that are not
discharged for the actual ring; **—** no module.

| Row | Needed by L41 / L94 lattice | V | Abs (undischarged) | — |
|---|---|---|---|---|
| A1 | (1) unitary bend; (2) naturality in $X$ and in the source; (3) $L_YL_X=L_{X\otimes Y}$; (4) full turn; (S),(T) | bend-unitary.{unitary,covariance,source,compose}; bend-full-turn.full_turn; ring-rotation-power.{isometry,power,source}; spherical-trace.*; standard-duals-exist.exists | — | identification $\tau_z=\theta_z^{-1}$ (cited NS Lemma 2.7; used by W18 monodromy only, not by L41); dagger property $(f^\vee)^*=(f^*)^\vee$ of Penneys 3.9 (1) (W18 Lemma 0): not an output of spherical-trace |
| A2 | (1) arc operators, locality, adjoint, periodicity; translation-invariant sums | ring-locality.{shift,plain,periodic,commute,adjoint}; lattice-annulus.setting; cyclic-hamiltonian; annulus-heat | per puncture $z$ only | arc algebras as subalgebras of a natural-family algebra; $WAW^*\in\mathcal A(J\cup J')$ for overlapping arcs (W18 item 7 proof); period-$R$ Hamiltonians (ring-hamiltonian has period one cell; see 4.3) |
| W10 | (3) slide lemma, (4) vacuum slice $\beta_wv_w=1\otimes i^{\otimes K}$, (5) padding formula | — (fock-functor, fock-minors, exterior-inner cover only the Hilbert-space part of items 1–2) | — | items 3, 4, 5 entirely |
| W18 | Lemma 0; items 2, 4, 5, 7 (3 inside 5) | — | — | everything |
| L7 | §3 (6) at $i=j=1$, $\sigma=\sqrt2$ (unit source only) | clock-gap.{kernel,gap,complement}; clock-words; unit-clock-code.scalar | — | L7 for non-unit or non-simple punctures (not needed by L41/L94) |
| L8 | §2 (3), (4): polar isometry, compression, heat and real-time comparison | polar-isometry; low-band-compression; low-band-heat; effective-heat; exp-perturbation; bottom-energies; trace-norm; spectral-gap | — | §3 (not needed) |
| L10 | §2 (1)–(3), §3 (4), (5) at $p=1$, $\theta=1$ | hardcore-hopping; hardcore-ring-bound; coherent-mark-gap; hopping-compression; program-compression; coherent-idle.{rotation,distance}; selector-hopping | K4, K6 for the actual ring | — |
| L14 | §2 (1); §3 (2) with $s_N=N^2$ and the unused-summand sector; (3) | clock-gap-spin; selector-path; selector-sectors; reducing-sector; two-stage-band; two-stage-heat; selector-assembly.{heat,evolution} (finite $n$); selector-unit-limit.unit_limit | K1–K6 for the actual ring; selector-unit-limit is only the unit-only code with every word space $=S$, $Y_k=S$, $s_n=n+\log(2+\dim)+\|K_n\|$ | unused-summand sector (no module mentions it; selector-sectors defers it to selector-assembly, whose outputs live on the word space only); embedding of letters in $Y^{\otimes m_N}$; limit with $s_N=N^2$ |
| L15 | §1; §2 with prefix branch $Y_k$; $m_N=O(\log N)$; §4-type local lifts | sparse-prefixes; sparse-code.{spaces,embedding}; clock-gap-spin (prefix $Y_k$); offset-code (coherent $E$); principal-root | selector-assembly with $Y_k$ the prefix spaces (finite $n$) | a limit module in the L15 form; single offset $E_0$ (L41 replaces §3's coherent $E$); §4 local operators ("not covered", offset-code notes) |
| L40 (input of L41) | $S_k,K_k,T_k,P_k,L_k$ with (1)–(5), §4 heat bound | — | — | everything (net side, class (c)) |
| L41 | (1), (2), (3), §4 | — | offset-code.{energy,heat} and coherent-idle.rotation give pieces in abstract form | everything as stated |
| L42 | §1 $J$; §1 $\sigma$, irreducibility; §2 (3); ground vectors, GNS; (4); real times; rotations; §3 (5) | vector-limit.{isometry,tower}; vector-heat-limit.{heat,heat_limit,represented}; tower-heat-limit.tower; ground-vector-limit.{isolated,ground,states,unique}; represented-agreement.dynamics | (4) needs the uniform $\sigma$-bound as hypothesis ("Bound for L41" not proved); heats need a common shift $c$ | $\sigma$ and its irreducibility; GNS identification (cyclicity of $J\Omega$); bound for L41; bare rotations; §3 (5) |
| L48 §1 | central vacancy and unit growth (⟨1⟩1) | — (generating-site-reduction is K10 on fusion rings, takes lift data as hypothesis) | — | everything; no induction functor |
| L57 | (1), (2), §2 products, (4), (5), §3 products, §4 (6) and $\epsilon_k=1/n_k$, §5 | vector-limit.isometry (gives (1) with $m=k$); represented-agreement.{agree,dynamics,full_output}; time-resolution.resolution; averaged-probes.{average,exists}; ground-correlations.expectation; heat-trace.{limit,scalar}; output-words (products) | all stated for an abstract `HeatLimit` | §4 entirely: (6) from L41 data, last polar step, width $1/n_k$ |

Notes on the table.
- What L41 needs of L7/L10/L14 is the unit-only code. That code is verified abstractly (unit-clock-code, selector-unit-
  limit). What is missing is the **bridge** from $\mathrm{Hom}(1,Y^{\otimes m_NN})$ to the word space (K1–K6 for the
  actual ring), the unused sector, and the L15 form of the limit.
- No verified module needs the semisimplicity of $Z(\mathcal C)$, the induction functor, or natural families.

---------------------------------------------------------------------------------------------------------------

## 3. Categorical objects for the actual statements of L41 and L94

| Object | Source definition | `db/definitions` / `lean/CftAnyons/Defs` | Mathlib v4.36.0 |
|---|---|---|---|
| Unitary fusion category | W18 §1, A1: strict, standard solutions (S) | `unitary-fusion-category` = `CategoryTheory.IsUnitaryFusionCategory` (Defs/FusionCategory.lean); `semisimple-category`, `finite-linear-category`, `dagger-*`, `positive-dagger`, `standard-solution`, `standard-duals`, `trace-form`, `transpose`, `categorical-trace`; orthogonal decompositions (module orthogonal-decomposition) | `MonoidalCategory`, `Preadditive`, `Linear`, `MonoidalPreadditive/Linear`, `Rigid/Basic` (`ExactPairing`, duals), Schur's lemma (`Preadditive/Schur.lean`). No semisimple class, no dagger category, no pivotal or spherical structure, no fusion category |
| Drinfeld centre | W18 §1: $(a,e)$, unitary $e$, $F$, braiding $c_{z,w}=e^z_{F(w)}$ | `unitary-half-braiding` (`HalfBraiding.IsUnitary`), `unitary-centre`, `unitary-centre-adjoint`; ForMathlib/CategoryTheory/CenterLinear.lean (additive structure on homs), HalfBraidingUnit.lean, EndSimple.lean | `Monoidal/Center.lean`: `HalfBraiding`, `Center`, `forget` (monoidal, reflects isos), `braiding`, `BraidedCategory (Center C)`, `ofBraided`. **No** left adjoint $I$ of `forget`, no rigidity or semisimplicity of the centre, no dual half-braiding (W18 Lemma 0), no linear/dagger structure |
| Lift $D$ and central vacancy | W18 §1; L41 §1 | not found | — |
| Site $Y=FI(X)$ of L48 | L48 (1) | not found; `lift-data` (fusion-ring level, K10) only | no induction functor, no ENO Prop. 5.4 |
| Ring spaces $\mathrm{Hom}(1,Y^{\otimes M})$ and $\mathrm{Hom}(F(z),Y^{\otimes M})$ | W18 §1 with trace form | `ring-hilbert-space` = `Center.RingSpace z a' Y M := z.1 ⟶ tensorPow Y M` with the trace-form inner product (any $z$, so the central puncture is covered); `tensor-power`, `tensor-power-iso`, `trace-form-space` | — |
| Rotation, arc operators, Hamiltonian | A1, A2 (1) | `ring-rotation`, `arc-operator` (`arcOp`, per $z$), `cyclic-arc`, `ring-hamiltonian` (sum of $M$ rotates of one $B\in\mathrm{End}(Y^{\otimes k})$, period one cell), `vacuum-energy`, `ring-generator`, `annulus-operator`, `momentum-projection` | — |
| Natural families $\mathfrak A_n$ and arc subalgebras $\mathcal A_n(I)$ | W18 §1 | not found | `CStarAlgebra`, `StarAlgHom`; no inductive limit of $C^*$-algebras found (not needed, see 4.2) |
| Unital local embeddings $\iota$, $\alpha_k=\mathrm{Ad}\,G\circ\iota$ | W18 items 2, 5, 7; L41 (3) | not found; abstract `observable-tower` (`StageTower.Observables`: $\alpha_k$ unital injective, $\pi_k$, intertwining; no locality, no surjectivity of $\pi_k$) | — |
| Gathering $\beta_u$, bend $b_E$, $\Psi^{(p)}$ | W10 (3), W18 §1 | `bend-map`, `left-bend`, `bend-equivalence` exist for $L_X$; $\beta_u$, $b_E$ not found | — |
| Intertwining isometries $v$, $V_{k+1,k}$ | W18 item 4, L41 §3 | abstract `stage-tower` (`StageTower.V`); concrete not found | — |
| Unit code (letter embeddings as orthonormal unit copies) | L14 §3, L41 §§2–3 | not found; abstract `word-space`, `clock-path-chart` (K2), `clock-selector`, `mark-hopping`, `coherent-idle-embedding`, `sparse-prefix-space`, `coherent-offset` | — |
| Hamiltonians $\mathsf H_k$, range $\le2$ blocks | L14 (2), L41 §2 | abstract: `clock-selector`, `mark-hopping`, `block-diagonal` | — |
| Proper arcs, nets | L42 §3, L94 | `proper-circle-arc` (`ProperArc`, `compl`, `ofIoo`), `local-mobius-net` (chiral only; per the nets strand ruling it does not fit the full case), no Haag duality, inner continuity, strong additivity, split | `VonNeumannAlgebra` (Analysis/VonNeumannAlgebra/Basic.lean), WOT (`→WOT`); **no** WOT compactness of the closed ball found |
| Cylinder geometry | W36 §1, Lemma 6 | not found | no universal cover of PSL(2,ℝ) |

Additional facts the actual statements need and that are not in the project: (i) $Z(\mathcal C)$ semisimple with
finitely many simples (Müger; ENO) — only if $\mathfrak A_n$ is defined as $\bigoplus_w B(K_{w,n})$; (ii) the dual
half-braiding (W18 Lemma 0) and Penneys 3.9 (1); (iii) a dimension bound $\dim\mathrm{Hom}(F(z),Y^{\otimes M})\le c^M$.

---------------------------------------------------------------------------------------------------------------

## 4. A cut into formalisable statements

### 4.1 The smallest honest model of the ring

**Recommended: the actual ring, with the site by hypotheses.** Use `RingSpace` as it is, with
- the site given by a lift $D$ (unitary half-braiding), an isometric centre morphism $1_Z\to D$ (central vacancy),
  and some $a$ with $\dim\mathrm{Hom}(1,Y^{\otimes a})\ge2$ (H1–H3 of L41);
- natural families defined as bounded families $(T_z)$ over all objects $z$ of `Center C` with unitary half-braiding,
  natural under precomposition by centre morphisms. This needs **no** semisimplicity of the centre:
  - W18 item 2: $\iota(T)_z=\Psi_z^*T_{z\otimes\bar E}\Psi_z$ is natural because $\Psi$ is; injectivity: if $T_w\ne0$ take
    $z=w\otimes E$ and the centre morphism $1_w\otimes\bar R_E:w\to w\otimes E\otimes\bar E$ (a positive multiple of an
    isometry) to see $T_{z\otimes\bar E}\ne0$.
  - The designated projection to $z=\mathbf 1$ is onto $B(K_{1,n})$: for $x\in B(K_{1,n})$ put
    $T_z(f)=\sum_\alpha x(fv_\alpha)v_\alpha^*$ over an orthonormal basis of $\mathrm{Hom}_Z(1,z)$; naturality holds because
    every map $z'\to1$ vanishes on the complement of the unit-isotypic part (dagger and positivity only).
  - The uniform lower bound of L42 §2 holds on every $K_{z,M}$ directly (code part $\cong\mathrm{Hom}(F(z),1)\otimes$
    word space; unused part dominated), so no decomposition of $z$ is needed.

  The price: $\mathfrak A_n$ is not finite-dimensional; L42 never uses finite dimension of $\mathfrak A_n$, only the
  designated full matrix summand.
- L40 data as a hypothesis structure (class (c)).

What is lost against the source: nothing in the neutral statement. The L48 site becomes an instance, proved later.
Note (doubt 1): $D=1_Z\oplus1_Z$ satisfies H1–H3 in every $\mathcal C$, so the neutral statement holds with $Y=1^{\oplus2}$.

**Alternative, as in the carrier strand:** an abstract family of finite-dimensional spaces with the word-space
decomposition and unused sector, K1–K6, a dimension bound, and an abstract local observable tower (arc subalgebras,
locality, collars, surjective designated $\pi_k$) as hypotheses. All of L41 (1)–(3) and §4 then become class (a).
Lost: that the hypotheses hold for $\mathrm{Hom}(1,Y^{\otimes M})$ of any $\mathcal C$ (unit-bend triviality, W18
through the seam), i.e. the whole "fusion rings of $\mathcal C$" content. Since L41 uses only unit copies, the analytic
content is unchanged; the categorical content is exactly 4.2 items 2, 3, 9–12.

### 4.2 Modules in dependency order

Classes: (a) finite-dimensional or abstract operator theory, provable now; (b) needs a categorical definition first
(named); (c) rests on a net-side input (L38–L40, L76), which enters as a hypothesis. "(b-light)" means only unit
copies, the unit object of the centre and existing definitions plus at most one small new definition.

Definitions first (orchestrator):
- D1 `central-vacancy`: a lift $D$ with unitary half-braiding and an isometric centre morphism $1_Z\to D$.
- D2 `unit-copies`: an orthonormal family $\iota_b:1\to X$ ($\iota_b^*\iota_c=\delta_{bc}$).
- D3 `natural-family-algebra` (with designated projection) and `arc-subalgebra` of it.
- D4 `gathering-map` $\beta_u$ and `detail-bend` $b_E$ (W10 (3), W18 §1).
- D5 nets: `haag-dual`, `inner-continuous`, `compactly-inside` on `ProperArc`; `cell-arc` (angular arc of a run of
  cells on a ring of $M$ cells).
- D6 `finite-spin-tower` (the L40 output as a structure: $n_k$, $S_k$, $K_k$, $T_k$, $P_k$, circuit $L_k$ with layer
  bounds, (1)–(5), §4 trace bound). Class (c) for its existence.
- D7 (for W36 only) `lifted-mobius-pair`, `cylinder-double-cone`.

Modules (inputs: existing ids in plain text, proposed ones in brackets):

1. **unit-isotypic-unitary** (b-light; D2). Two orthonormal families of unit copies of equal size in $X$ extend to a
   unitary in $\mathrm{End}(X)$ mapping one to the other, identity on the complement of the unit-isotypic part.
   Inputs: orthogonal-decomposition, spherical-trace.positive. (L41 §3 pair gates.)
2. **unit-code-ring** (b-light; D2). For any unitary $z$ and letter embeddings by unit copies in $Y^{\otimes m}$: the map
   $\mathrm{Hom}(F(z),1)\otimes\bigotimes_j\mathrm{Mult}(w_j)\to K_{z,nm}$ is isometric with orthogonal ranges per word;
   $U^m$ is the cyclic word shift with trivial phase (naturality of $e^z$ at unit copies); an arc operator of a
   morphism that preserves the code acts on letter spaces as the matching operator; local unused projections
   commute with code-preserving arc operators; the unused part is their sum. Inputs: bend-unitary, ring-rotation-power,
   ring-locality, lattice-annulus.
3. **ring-dimension-bound** (b-light). $\dim\mathrm{Hom}(F(z),Y^{\otimes M})\le c_{Y,z}^M$. Inputs: orthogonal-decomposition.
4. **unit-chart** (b-light). The actual neutral ring with the unit-only letters of L14/L15 satisfies K1–K6 of
   selector-assembly with $\sigma=\sqrt2$, $\theta=1$, $p=1$, $Y_k$ the sparse prefix spaces, $Sh=S_N$, and K5 with
   equal blocks $K'$ (the readout $S_N^{-j}$ of L41 (1) is the chart at mark $j$). Inputs: [2], unit-clock-code,
   sparse-code, clock-words, clock-path-chart (def).
5. **single-offset-program** (a). For an isometry $E_0$ with $T^RE_0=E_0S_n$ and $[K,S_n]=0$:
   $K'=E_0KE_0^*+\lambda(1-E_0E_0^*)$ is self-adjoint, commutes with $T^R$, has the heat identity and trace formula of
   offset-code.heat, and its eigenvalues below $\lambda$ are those of $K$ (for $\lambda>\|K\|$). Inputs: offset-code,
   sparse-code.embedding, bottom-energies.band.
6. **sparse-selector-limit** (a). The L15-form analogue of selector-unit-limit: general word spaces with K1–K6 as
   hypotheses, $Y_k$ prefix spaces, $s_N\ge N+\log(2+\dim)+\|K'\|$ (so $s_N=N^2$ is allowed), program $K'_N$ with
   $\|K'_N\|\le N$ and uniformly bounded heat traces; outputs: trace-norm heat convergence on the word space, real-time
   comparison, **and** the band isometry with the three properties of L57 (6) relative to the program
   ($\|B-D\|\to0$, $\|B^*\mathsf KB-K_0\|\to0$, $\mathsf K\ge c\,s_N^{18}$ off the band). Inputs: selector-assembly,
   two-stage-band, two-stage-heat, effective-heat, sparse-code.
7. **unused-sector** (a). On a reducing subspace where $C\ge1$: $\mathsf K\ge A_1-\|A_2(G-b)+B\|$; heat contribution
   $\le\dim\cdot e^{-t(\cdots)}$. Inputs: reducing-sector, trace-norm.
8. **neutral-ring-heat** (b-light + c; D1, D2, D6). L41 (1)–(2) on $\mathrm{Hom}(1,Y^{\otimes m_NN})$: definition of
   $\mathsf H_k$ as a period-$R$ ring Hamiltonian with terms on two blocks (expressible with `ring-hamiltonian` for the
   cell object $Y^{\otimes m_NR}$), $U^RC_k=C_kS_n$, trace-norm heat convergence, real time. Inputs: [3]–[7],
   coherent-idle.rotation, D6.
9. **all-puncture-lower-bound** (b-light; D3). L42 §2 "Bound for L41": $\inf_{k,z}\min\mathrm{spec}(\mathsf H_k|_{K_z})>-\infty$
   over all unitary $z$, hence $\sup_k\|\sigma(e^{-t\mathsf H_k})\|<\infty$. Inputs: [2], [7], [8].
10. **unit-spin-lift** (b-light). L41 §2 last paragraph (L15 §4 with mark registers): for a spin matrix $A$ on $m$
    consecutive groups a morphism $\hat A$ whose arc operators have norm $\le\|A\|$ on every $K_{z,M}$,
    $\widehat{A^*}=\hat A^*$, and $\hat A_{[j]}C_k=C_kA_{[j]}$, also through the seam. Inputs: [2], ring-locality.
11. **dual-half-braiding** (b; centre duals). W18 Lemma 0. Needs $(f^\vee)^*=(f^*)^\vee$: prove it (spherical-trace has
    the ingredients) or bless Penneys Prop. 3.9 (1) as a truth. Inputs: spherical-trace, transpose (def).
12. **bank-gathering** (b; D4). W10 (3) slide lemma, (4) $\beta_wv_w=1\otimes i^{\otimes K}$ under central vacancy, (5)
    padding formula. Inputs: unitary-half-braiding (def), [D1].
13. **bank-cut-independence** (b; D3, D4). W18 item 1 without the multiplicity formula (unitarity and naturality of
    $\Psi^{(p)}$) and item 3 (a), (b) with $\chi$ unitary in $Z(\mathcal C)$ (Yoneda). Monodromy deferred.
    Inputs: [11], [12], bend-unitary, ring-rotation-power.
14. **bank-embedding** (b; D3). W18 items 2 (with the injectivity argument of 4.1), 4, 5, 7.
    Inputs: [12], [13], ring-locality.
15. **refinement-step** (b + c; D6). L41 (3): $V_{k+1,k}=G_1v$, $\alpha_k=\mathrm{Ad}\,G\circ\iota$ with both identities.
    Inputs: [1], [2], [10], [14], D6.
16. **angular-collars** (a for the arithmetic, b for the arc form). L41 §4: per-step collar $\le c/n$ from the layer
    counts and W18 item 7; total $\le2c/n_k$ under doubling. Inputs: [14], [15].
17. **lattice-vector-tower** (b + c). L41 assembled into L42's hypotheses: a `stage-tower` and `observable-tower` with
    surjective designated $\pi_k$, arc subalgebras with locality and collars, L42 (1) and (2), uniform lower bound.
    Inputs: [8], [9], [10], [15], [16], vector-limit.tower, D6.
18. **observable-limit-irreducible** (a). L42 §1: for an observable tower with dense union of $j_l\mathcal K_l$ and
    surjective $\pi_l$, the represented operators $\sigma_k(a)$ on $\mathcal G$ are well defined, reduced by every
    $j_l\mathcal K_l$, compatible with $\alpha$, and their union acts irreducibly. No inductive-limit algebra is needed.
    Inputs: observable-tower (def).
19. **vacuum-gns** (a). L42 §2: vacuum states on stage elements converge to the state of $J\Omega$, and $J\Omega$ is cyclic.
    Inputs: [18], ground-vector-limit.{ground,states}.
20. **bare-rotation-limit** (a). L42 §2: from $U^RC_k=C_kS_n$, $S_nT_k=T_kR(1/n)$ and strong continuity of $R$,
    $j_k(U^R)^{q_k}j_k^*J\xi\to JR(u)\xi$ when $q_k/n_k\to u$, also for represented families. Inputs: represented-agreement.agree.
21. **eventual-support-algebra** (a after D5). L42 (5) for an abstract local tower. Needs in ForMathlib: WOT compactness
    of the closed ball of $B(H)$ (not found in Mathlib) and Kaplansky density (ForMathlib/KaplanskyDensity.lean exists);
    the normality step can be replaced by Kaplansky plus a WOT cluster point. Inputs: [18], vector-limit.
22. **concrete-time-resolution** (a). L57 §4: (6) implies (4) with $\epsilon_k=1/n_k$ and the heats at inverse
    temperature $1/n_k$ converge strongly to $P$; with the last polar step. Inputs: low-band-compression,
    polar-isometry, exp-perturbation, time-resolution (form of (4)), averaged-probes (uses a given resolution).
23. **lattice-time-width** (b + c). L41 data satisfy (6) when $N>c_k$. Inputs: [6], [8], [22], D6.
24. **lattice-vacuum-limit** (b + c). The lattice half of L94: given D1 and D6 (and the net hypotheses of D5 for (5)),
    there are $\mathcal K_k=\mathrm{Hom}(1,Y^{\otimes M_k})$, $\mathsf H_k$ of range two blocks, $\alpha_k$, $V_k$ with
    L94's three displayed limits, real times on $P\mathcal G$, products of reducing representatives with adjoints,
    and averaged products. Inputs: [17]–[23], tower-heat-limit, vector-heat-limit.represented, represented-agreement,
    averaged-probes, ground-correlations, heat-trace.
25. **site-existence** (b-light; D1). Every unitary fusion category has a lift satisfying H1–H3: $D=1_Z\oplus1_Z$
    (needs a biproduct of two copies of the unit in the centre with its half-braiding). Optional.
26. **induced-site** (b, heavy: induction functor $I$, ENO Prop. 5.4 as a truth, unitary centre = centre). L48 §1 with
    $X=\bigoplus_s s$: central vacancy and $[Y:1]\ge\mathrm{rank}\,\mathcal C$. Only for the intended site.
27. **cylinder-geometry** (a after D7). W36 Lemma 6 (1)–(3) and the box formula of Proposition 8 with the fine
    subdivision of L94 ⟨2⟩2. The generation statement of L94 ⟨1⟩5 is then (c): it needs the full net of L76 §1.

Dependency order: D1–D6; 1, 2, 3, 5, 7, 11, 18, 20, 22, 27 in parallel; then 4, 10, 12; 6, 13; 8, 14; 9, 15; 16;
17, 19, 21, 23; 24. 25 and 26 are independent of the chain.

### 4.3 Remarks on fit with existing definitions
- `ring-hamiltonian` has period one cell; L41's $\mathsf H_k$ has period $R$ blocks. Take the cell object
  $Y_{\rm cell}=Y^{\otimes m_NR}$ and $B\in\mathrm{End}(Y_{\rm cell}^{\otimes2})$; state the two-block range separately.
- `heat-limit` and tower-heat-limit need $0\le X_k\le1$ injective: use $e^{-t(\mathsf H_k+c)}$ with one common
  $c$ (vector-heat-limit review); [9] supplies $c$.
- `observable-tower` must gain (or [17] must add) surjectivity of the designated $\pi_k$, arc subalgebras and collars.
- selector-assembly's outputs are only `heat` and `evolution`; L57 (6) needs the band isometry, which two-stage-band
  has inside its proof. [6] should export it.

---------------------------------------------------------------------------------------------------------------

## 5. Doubts

1. **The neutral L94 statement does not force a nontrivial site.** $D=1_Z\oplus1_Z$ has a central vacancy and two
   unit copies in $Y=1^{\oplus2}$, in every $\mathcal C$; L41 then runs on qubits (L41 review, objection 2; L94 §2:
   "works even without the centre identification"). L94's statement ("There is a fixed site $Y$ from $\mathcal C$",
   rings $\mathrm{Hom}(1,Y^{\otimes M_k})$) is true and is met trivially. L94 ⟨1⟩1 chooses $Y=FI(\bigoplus s)$, but
   nothing in the vacuum theorem uses that choice. Not a gap; the advisor should decide whether the formal L94
   fixes the L48 site (then [26] is on the critical path) or quantifies over sites satisfying H1–H3 (then [25] or
   any instance suffices). Worth telling the upstream thread, since the slogan suggests more.
2. **Unused-summand sector.** L14 §2 and L15 §2 say "unused summands ... are handled exactly as in L14"; only the
   L41 and L42 reviews write the argument. No verified module covers it: selector-sectors defers it to
   selector-assembly, and selector-assembly's outputs live on the word space. The heat bound for that sector needs a
   ring dimension bound ([3]); the L41 review uses $d_Y^{m_NN}$ (FP dimension), which the project cannot state (no
   existence of FP dimensions). Any $c^M$ suffices.
3. **selector-unit-limit is weaker than L41 needs** in four ways: every word space is $S$ (not the actual letter
   spaces), $Y_k=S$ (L14 form, not L15's prefix spaces), $s_n$ is fixed to the formula (L41 uses $s_N=N^2$), and the
   program sits as $(Z/\delta^2)K_n$ on the final head of an L14 branch. selector-assembly at finite $n$ is general
   enough; a new limit module ([6]) is needed.
4. **offset-code is for L15 §3's coherent $E$**; L41 deliberately uses one offset $E_0$ instead (period one coarse
   cell). The heat identity holds for any isometry, but no output states it for $E_0$; [5].
5. **Schedule:** L41 requires $N>\|K_k\|$, L57 §4 requires $N>c_k$; they differ when $1-T_kT_k^*=0$ (L41 review).
   The L94 assembly must impose $N>c_k$.
6. **Collar constant.** L41 writes $16\cdot14/(2n)$; the review $16\cdot13/(2n)$. Both are below $120/n$. Harmless.
7. **L42 (4) needs a bound on the full natural family**, which with families over all central $z$ is a sup over all
   punctures. The L42 review argues per simple $w$. With the definition of 4.1 the argument must be made for every
   unitary $z$; it goes through (code part $\mathrm{Hom}(F(z),1)\otimes$ words), but it is not literally the source's.
8. **L42 (5) lower inclusion** uses WOT cluster points in a bounded ball and the normal compression; Mathlib v4.36.0
   has neither WOT compactness of the closed ball (not found) nor the weak closedness of a normal image. These are
   ForMathlib items or a different proof (Kaplansky plus a cluster point still needs compactness).
9. **W18 Lemma 0** rests on Penneys Prop. 3.9 (1), $(f^\vee)^*=(f^*)^\vee$; spherical-trace does not state it. Either
   prove it or bless the truth. W18's second reader tested only pointed categories with trivial associator.
10. **W18 as stated uses $\mathfrak A_n=\bigoplus_wB(K_{w,n})$ over simple $w$**, which needs $Z(\mathcal C)$ semisimple
    (literature, not in the project). The variant of 4.1 avoids it; I checked injectivity and the designated surjection
    by hand only (above), not by a prover. Unclear whether the advisor prefers to state W18 literally.
11. **L94 ⟨1⟩5 cites W36 Proposition 8**, whose hypotheses (N1–N5, V1–V3) are the dimer net's, not the L94 full input.
    Only the geometric core transfers; the L94 review says so ("in W36's geometry"). The full-case cone algebras also
    need $U(\tau_s,\tau_s)\propto e^{isD}$ as part of the input (L94 review: "supplied covariance of physical cylinder
    time"); L94 §1 lists only "covariant under the two lifted Möbius groups" and "$D$ the generator of cylinder time".
    Make the identification an explicit hypothesis.
12. **L41 (2) real time** is stated "in norm on compact time intervals"; selector-assembly.evolution gives
    $\|e^{-it\mathsf K}D-De^{-itK_0}\|\le2\eta+|t|\varepsilon$, which suffices. No doubt, recorded for the assembly.
13. **Arc geometry.** L42 §3 needs cells placed at angles: L41's groups have angular width $1/n_k$ and are refined into
    child pairs in the same window. The project's `ProperArc` lives on the real projective line via a Cayley map;
    a cell-to-arc map (D5) is needed and has no source definition beyond "fraction of the circumference".
14. **Steps I could not check in detail:** L41 §2's claim that the first two polar steps of L14 §3 transfer
    "verbatim" with the position-dependent head (the review asserts it; selector-assembly's K5 with equal blocks $K'$
    in chart coordinates is how I read it, see [4]); and whether L41's mark register $L_R$ is compatible with K2's chart
    for words whose mark sits on a group's first block (the review's "no mark–spin collision" paragraph says the two
    letters $R$ and $B^0_1$ are orthogonal unit summands both carrying $W$).
15. **Not checked:** L7, L8, L10 texts (coverage from module notes), L38–L40 reviews, L76, L62.
