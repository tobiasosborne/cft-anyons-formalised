# L94, the continuum side: L38, L39, L40, L62 §§1–2, L76

*Research note for the advisor, 2026-12-21. Read-only analysis of `~/Projects/cft-anyons` at `a19ec78`
(the five studies and their reviews last changed at `4c44034`). Sources: `research/net-junction.md` (L38),
`net-random-cuts.md` (L39), `net-finite-bins.md` (L40), `chiral-cells.md` (L62), `rational-time-zero.md` (L76),
each with `research/reviews/<same>.md`; consumers `uniform-inverse.md` (L94), `net-vector-lattice.md` (L41),
`net-vector-limit.md` (L42), `physical-time.md` (L57). Nothing here is proved. "Review" means the signed
independent review of that row.*

---

## 1. Per row

### L38 — tensor cells with local insertion of cuts (review: Gemini 4 Neon, accept with 3 repairs in §4)

**Standing hypotheses (§1), as stated.** $A$ a net on $\mathbb R/\mathbb Z$ on a separable Hilbert space $H$ with unit vacuum $\Omega$, and:

- H1 irreducible (no further definition given; the review uses $(\bigvee_J A(J))'=\mathbb C1$);
- H2 every interval algebra is a type III factor;
- H3 $\Omega$ cyclic and separating for every interval algebra;
- H4 inner continuity; H5 strong additivity; H6 the split property (no definition given in the source; it is used in the form "$A(I_a)\vee A(I_b)\cong A(I_a)\bar\otimes A(I_b)$ for two intervals with disjoint closures");
- H7 Haag duality $A(I)'=A(I')$;
- H8 two-interval duality, equation (1): for four nonempty successive intervals $I_1,\dots,I_4$ partitioning the circle up to endpoints, $(A(I_2)\vee A(I_4))'=A(I_1)\vee A(I_3)$;
- H9 strongly continuous projective unitary covariance $U(g)$ of $\mathrm{Diff}_+(S^1)$ (smooth, orientation preserving) with **local implementers**: $\operatorname{supp}g\Subset I\Rightarrow U(g)\in A(I)$;
- H10 genuine rotations $R(x)$, $x\in\mathbb R/\mathbb Z$, fixing $\Omega$, with $R(1)=1$; **no sign condition on momentum**;
- convention: normal representations and spatial tensor products of von Neumann algebras throughout.

Two "elementary facts" proved in §1: (F1) the split isomorphism for two separated intervals whose union has open complement is spatial (standard form); (F2) every nonzero normal unital representation of a type III interval factor on a separable space is unitarily equivalent to the given one.

**Outputs.**
- (2): with $l=1/8$, $r_0=1/128$, $J=(-r_0,r_0)$, a unitary $W:H\to H\otimes H$ with $\operatorname{Ad}W(a)=a\otimes1$ on $A((-l,-r_0))$, $=1\otimes a$ on $A((r_0,l))$, and $\operatorname{Ad}W(A(J))\subset A(J)\bar\otimes A(J)$.
- §2: a family $W_{x,r}$, $0<r\le r_0$, Borel in $r$, with (review) $(R(u)\otimes R(u))W_{x,r}R(-u)=W_{x+u,r}$; on the middle interval the conjugation depends only on the affine coordinate change.
- §3: for a cyclic list $P$ of cuts with all gaps $<1/16$ and $r_x=\tfrac1{16}\min(x-x_-,x_+-x)$, a locally normal representation $\pi_P$ of $A$ on $H^{\otimes P}$: single copy on cell cores, $\operatorname{Ad}W_{x,r_x}$ on $(x-2r_x,x+2r_x)$, extended to all proper arcs by (3) $a\mapsto V^*\pi_{\rm chart}(U(g)aU(g)^*)V$.
- §3 "Existence of a vacuum copy": an isometry $H\to H^{\otimes P}$ intertwining the vacuum representation with $\pi_P$. **This is the only use of (1).**
- §4: shrinking gate (4) $(U(f)\otimes U(f))\pi_P(U(f))^*$; insertion gate $W_{x,r_x}T_x$ with $T_x=R(x)T_0(R(-x)\otimes R(-x))$ (repair 1); together they carry $\pi_P$ exactly to $\pi_{P'}$ for a refinement $P'$, and carry any vacuum intertwiner (with fresh $\Omega$'s) to a new one. Gates for distinct cuts commute; different old cells use disjoint copies.
- §4 "Local dependence": transformations Borel in the ordered cut positions (repair 3 for open arcs) and covariant under simultaneous rotation; the representation of a fixed local observable uses only the cuts whose cells and neighbouring gaps determine its charts.

**From earlier rows:** none.

**Review repairs/scope.** (R1) $T_x$ rotated on all factors (was only on the first). (R2) $f$ in (4) compactly supported, explicit two-parameter Borel family, identity gate at $r'=r$. (R3) measurability on open arcs via inner continuity, Kaplansky density and normality, reducing to $I_0\Subset I$. Scope: cannot be applied to a chiral net with $\mu>1$ because of (1); all objects are non-effective existence choices; vacuum vector depends on refinement history.

### L39 — coherent random partitions (review: Gemini 4 Neon, accept, no repair)

**Hypotheses.** L38 §1 with the repaired L38 §4. Data: $n_k=32\cdot2^k$ bins; $m=128$ colours of independent homogeneous Poisson processes of intensity 1; initial event $E$: each colour has one point and $|x_i-(x_0+i/m)|_{\mathbb R/\mathbb Z}<1/(10m)$ for $1\le i<m$ (gaps in $(0.8/m,1.2/m)$); at stage $j\ge1$ a new colour of intensity $4(j+1)^2n_j$; no further conditioning.

**Outputs.**
- §1: $D_k$, one identical separable space per bin, with the $L^2$-sections over the **unconditioned** law $\cong D_k^{\otimes n_k}$ (fibres $\bigotimes_{x\in P_k}H$); moving coordinates ($R(-x)$ at cut $x$); rotation by $1/n_k$ acts as the cyclic shift $S_k$.
- (1): $J(P+u)R(u)=R(u)^{\otimes P}J(P)$ for the vacuum intertwiners $J(P_k)$ of $\pi_{P_k}$, at every stage.
- (2): $\mathcal T_k:H\to D_k^{\otimes n_k}$, $(\mathcal T_k\xi)(P_k)=\frac{1_E}{\sqrt{\Pr E}}(\bigotimes_{x}R(-x))J(P_k)\xi$; a linear isometry with $S_k\mathcal T_k=\mathcal T_kR(1/n_k)$.
- (3): $\Pr(\text{stage }k\text{ not good}\mid E)\le p_k=2n_ke^{-2(k+1)^2}$ ($k\ge1$), $p_0=0$; "good" = all gaps $\le1/n_k$.
- (4): isometries $V_k:D_k^{\otimes n_k}\to D_{k+1}^{\otimes2n_k}$ = one isometry per parent bin followed by a fixed number of layers of local unitaries (review: at most 16 layers, each a product of unitaries on windows of 14 child bins, grouped mod 8), with $\|V_k\mathcal T_k-\mathcal T_{k+1}\|\le2\sqrt{p_k}$ and $\sum\sqrt{p_k}<\infty$.
- (5): for $a\in A(I)$, $I\Subset I_+$, for large $k$ operators $a_k$ on the bins in $I_+$, $\|a_k\|\le\|a\|$, $\|a_k\mathcal T_k-\mathcal T_ka\|\le2\|a\|\sqrt{p_k}$, same with adjoints; review: $(a_k)^*=(a^*)_k$.

**From L38:** §2 affine localisation and $W_{x,r}$ (for $J(P_0)$); §3 $\pi_P$ and **one** vacuum isometry $J_*$ at the reference partition $p_i=i/m$; §4 gates (4) and $W_{x,r_x}T_x$, their rotation covariance, Borel dependence and local dependence (for (5)).

**Review.** No repair. Notes: (i) $V_k$ never tests $E$ or global goodness; (ii) finite truncation in L40 destroys exact shift covariance of the circuit but not of the code; (iii) $D_k$ keeps colour labels so histories stay orthogonal (needed for $\mathcal T_k$ isometric).

### L40 — finite spins (review: Gemini 4 Neon, accept, no repair)

**Hypotheses (§1).** $H,R$ of L38 and:
- S1 $D\ge0$ self-adjoint; S2 $\ker D=\mathbb C\Omega$ ("simple vacuum at zero"); S3 $D$ commutes with $R$; S4 $\operatorname{Tr}e^{-tD}<\infty$ for every $t>0$;
- data: increasing finite-rank joint spectral cutoffs $P_k\uparrow1$ containing $\Omega$, exhausting every bounded energy range; $\varepsilon_k=2^{-k-8}$; $D_k,\mathcal T_k,V_k,p_k$ of L39.

**Outputs.**
- (1): a finite-dimensional $S_k\subset D_k$ (same at every bin), $Q_k$ = projection on $S_k^{\otimes n}$, $\|(1-Q_k)\mathcal T_kP_k\|\le\varepsilon_k$.
- (2): $T_k$ = polar isometry of $Q_k\mathcal T_kP_k$ (zero off $P_k$): $T_k^*T_k=P_k$, $S_nT_k=T_kR(1/n)$, $\|T_k-\mathcal T_kP_k\|\le2\varepsilon_k$ (review: $\le\varepsilon_k+\varepsilon_k^2$).
- (3): circuit isometry $L_k:S_k^{\otimes n}\to S_{k+1}^{\otimes2n}$, a pair isometry per parent then $\le16$ layers of unitaries on $\le14$ child bins, $\|(L_k-V_k)|_{S_k^{\otimes n}}\|\le\varepsilon_k$; $S_{k+1}$ chosen inductively (also for (1) at $k+1$).
- (4): $\|L_kT_k-T_{k+1}P_k\|\le3\varepsilon_k+2\varepsilon_{k+1}+2\sqrt{p_k}=:\delta_k$, $\sum\delta_k<\infty$ (review: $<0.54$).
- (5): $\widehat a_k$ = compression of the L39 $a_k$ to $S_k^{\otimes n}$, support in $I_+$, $\|\widehat a_k\|\le\|a\|$, and $\|\widehat a_kT_k\xi-T_ka\xi\|\to0$, $\|\widehat a_k^*T_k\xi-T_ka^*\xi\|\to0$ for every $\xi\in H$ (**full output norm**).
- §4: $K_k=T_kDP_kT_k^*+c_k(1-T_kT_k^*)$, $c_k=(2+n\dim S_k+\|DP_k\|)^2$; commutes with the cyclic shift; complementary heat trace $\le(\dim S_k)^ne^{-tc_k}\to0$; on $T_kH$ heat is exactly $T_ke^{-tD}T_k^*$; momentum $p$ has shift eigenvalue $e^{2\pi ip/n}$ eventually. (Review adds $e^{itK_k}T_k\xi=T_ke^{itD}\xi$.)

**From L39:** (2) $\mathcal T_k$ and $S_k\mathcal T_k=\mathcal T_kR(1/n_k)$; (4) $V_k$ with its circuit structure and the $2\sqrt{p_k}$ bound; (5) the lifts; (3) $p_k$ only through (4).

**Review.** No repair. Notes: S4 + S3 make bounded energy projections finite-rank and $R$-invariant; the polar step needs no eigenbasis choice in degenerate rotation eigenspaces; $L_k$ does not commute with the shift; no rate in $\xi$ in (5).

### L62 §§1–2 — a cell absorbs a chiral charge (review: Claude Opus 5.5, accept §§1–3 after 2 repairs)

**Hypotheses (§1, repaired).** $A$ a nontrivial irreducible **completely rational** chiral net on the circle, separable vacuum space $H_0$; the local diffeomorphism covariance of L38 (H9); **positive-energy Möbius covariance** (repair 1; in §§1–2 used only through KLM modular PCT (4)); all other L38 §1 hypotheses **except** (1). $\lambda=\pi_P$ of L38 §§2–3 (constructed before (1) is used). A cell $(x,y)$, $C=(x+r_x,y-r_y)$, $K=(x-r_x,y+r_y)$.

**Outputs.**
- (1): for a DHR sector $\rho$ localised compactly in $C$ and a unitary $u$ transporting it to an arc disjoint from $\overline K$ (so $u\rho(a)u^*=a$ on $A(K)$, and $u$ commutes with the two middle algebras), with $T=u^*$ on copy $x$: $T\lambda(a)T^*=\lambda(\rho(a))$. Line convention: cut the circle away from $\overline K$, prove on relatively compact line intervals, extend across the cut by normality and strong additivity.
- §2: $\lambda$ restricted to the line is DHR (repair 2: via F2 and KLM Prop. 50/Cor. 51), has an irreducible finite-statistics summand $X$ (KLM Cor. 39); with $\bar X$ localised in $C$, $\lambda\bar X\supset X\bar X\supset\mathrm{id}$; by (1) $\lambda$ contains the vacuum: an isometry $W$ intertwining vacuum and $\lambda$ on the line and on the circle.
- (2): $\lambda(a)T^*W=T^*W\rho(a)$ for every localised $\rho$: every sector occurs in $\lambda$.

**From earlier rows:** L38 §1 (F2), §§2–3 ($\pi_P$, chart structure: copy $x$ is used only through $A(K)$, each middle maps into $A(m)\bar\otimes A(m)$ on its two copies). L39 only in §3 (not reviewed here; not needed by L94).

**Review checks/scope.** Either order of $X,\bar X$ works (from $\lambda(a)S=S\rho_X(a)$ and $R\in(\mathrm{id},\rho_X\eta)$, $SR\in(\mathrm{id},\lambda\eta)$). KLM's "Proposition 59" is Corollary 59 in v2. Multiplicities in $\lambda$ undetermined; existence only.

### L76 — finite two-interval index suffices (review: Claude Opus 5.5, accept as an existence result, 1 repair)

**Hypotheses (§1).** Time-zero net $B$ of a full theory with all L38 §1 hypotheses **except** (1): irreducible, type III, cyclic separating, inner continuity, strong additivity, split, **single-interval** Haag duality, H9 local spatial diffeomorphisms, H10 rotations. Plus:
- I1 finite two-interval index for separated intervals;
- W1 in a real-line chart, $M=B((0,\infty))$; commuting strongly continuous one-parameter unitary groups $U_+,U_-$ with nonnegative generators fixing $\Omega$; $T(s)=U_+(s)U_-(-s)$ implements spatial translation by $s$ on the line;
- W2 for $s\ge0$: $U_+(s)MU_+(-s)\subset M$ and $U_-(s)M'U_-(-s)\subset M'$;
- the spectral hypotheses S1–S4 of L40 §1; the neutral carrier assumptions of L41.

**Outputs.**
- §2: with $J$ the modular conjugation of $(M,\Omega)$ (also of $M'$): $JU_\pm(s)J=U_\pm(-s)$, $JT(s)J=T(-s)$; $JB((a,\infty))J=B((-\infty,-a))$ (repair: uses $M'=B((-\infty,0))$); $J$ implements $x\mapsto-x$ on bounded intervals; $T(c)JT(-c)$ is the modular conjugation of $B((c,\infty))$. The line restriction is irreducible and Haag dual on bounded intervals; with I1, split and strong additivity it satisfies KLM Def. 8 and KLM (4). No positivity for $T$.
- §3: at the reference partition, $\lambda$ (L38 §§2–3 before the slice) contains a finite-statistics summand $X$ (KLM Cor. 39); localise $\eta\simeq\bar X$ in a core, transport by $u$ off $\overline K$; $u$ commutes with the **full** algebras $B(m_x),B(m_y)$; $u^*$ on that copy conjugates $\lambda$ to $\lambda\eta$ on the line; $\lambda\eta\supset X\bar X\supset\mathrm{id}$; hence a vacuum isometry for $\lambda$, extended to the circle by normality, inner continuity and strong additivity at infinity.
- §1 composite: L39–L42 and L57 then hold unchanged (only the initial vacuum choice changes).
- §4: index formula $[B(F)':B(E)]=(s_+s_-/d^2)^{k-1}$ for finite local extensions of a product of two rational rays.

**From earlier rows:** L38 §1 (F2) and §§2–3; L62 §§1–2 (the transport step); L39 §2 (one initial choice); L40 §1; L41; L42; L57; HJ18 §2 (only §4).

**Review.** Repair: names single-interval duality in §2. Scope: existence only; L46/L47 slice still needs index one. "Trivial ray": $U_-=1$ makes W2's second inclusion trivial; with $s_-=1$ reduces to finite chiral extensions, agreeing with L62. $Z_{00}=1$ needed for local irreducibility and L40's simple vacuum. Where two-interval duality was used: only L38 §3 vacuum copy, used once by L39 §2; L40, L41, L57 use no duality; L42 uses single-interval duality for the upper inclusion.

---

## 2. Literature inputs

Numbered T1–T19. "Form used" is what the proof consumes; nothing below is quoted from the literature by me.
Each needs a `db/truths/` entry read from the source before use.

| # | Result | Where used | Reference as the source gives it | Form used |
|---|---|---|---|---|
| T1 | Uniqueness of standard form (spatiality of isomorphisms) | L38 §1 F1; §2 construction of $W$ | none in L38 ("by standard form"); review: "Haagerup's uniqueness of standard form", no citation | the split iso $A(I_a)\vee A(I_b)\to A(I_a)\bar\otimes A(I_b)$, both sides with cyclic separating vectors, is $\operatorname{Ad}$ of a unitary $H\to H\otimes H$ |
| T2 | Split property ⇒ tensor product isomorphism | L38 §1, §2, §3 slice; L76 §1 (as hypothesis) | none; split never defined | $A(I_a)\vee A(I_b)\cong A(I_a)\bar\otimes A(I_b)$, $ab\mapsto a\otimes b$, normal, for separated intervals |
| T3 | Normal reps of a $\sigma$-finite type III factor on separable space are equivalent to a given faithful one (proof sketched in L38 §1 F2) | L38 §3 (vacuum copy); L62 §2 (DHR criterion); L76 §3 | none; ingredients: cyclic decomposition, vector representatives of normal states in standard form, equivalence of nonzero projections in a countably decomposable type III factor, Tomita commutation for $A(I)'\bar\otimes B(\ell^2)$ | every nonzero normal unital rep of $A(I)$ on a separable space is unitarily equivalent to the identity rep |
| T4 | Tomita commutation theorem $(M\bar\otimes N)'=M'\bar\otimes N'$ | L38 §2 last line of (2); F2 | none in source; review names it | $\operatorname{Ad}W(A(J))\subset(A(J')\bar\otimes A(J'))'=A(J)\bar\otimes A(J)$ with Haag duality |
| T5 | Local continuous sections of $U(H)\to PU(H)$ (Borel phases) | L38 §2, §4; L39 §2 | none ("Borel choices of phases ... from local sections"); review: "admits local SOT-continuous sections over any second-countable base" | Borel or continuous choice of unitary lifts along a one/two-parameter family |
| T6 | Slice maps on $M_1\bar\otimes M_3$ | L38 §3 vacuum copy | none ("slice $u$ against a normal functional") | $(\mathrm{id}\otimes\varphi)$ is a normal $M_1$-bimodule map; some $\varphi$ gives nonzero slice |
| T7 | Countable family of orthogonal isometries with $\sum s_js_j^*=1$ in a type III factor | L38 §4 ($T_0$) | none | exists in $A(I)$ for an interval disjoint from $(-l,l)$ |
| T8 | Kaplansky density | L38 §4 (measurability, repair 3) | none | already verified here as `kaplansky-density` |
| T9 | Von Neumann density / generation, normality | throughout L38, L62, L76 ("by generation", "by normality") | none | agreement of normal *-homs on a generating set extends; project has `strong-density` |
| T10 | Poisson point processes: void probabilities, independent superposition, restriction/splitting of bins, a.s. no coincidences | L39 §1, §3 | none ("by binomial expansion") | law on a bin of length $a$, intensity $\lambda$: $e^{-a\lambda}(a\lambda)^r/r!$ on count $r$, then iid uniform positions |
| T11 | Direct integrals of separable Hilbert spaces; Fubini; measurable fields of unitaries | L39 §1 ($D_k^{\otimes n_k}$), §3 ("measurable unitary of that one window") | none; review: "Fubini's theorem for separable Hilbert direct integrals" | $L^2$ sections with fibres $\bigotimes_{x\in P}H$ over the product law factor as $D_k^{\otimes n_k}$; measurable fields of unitaries give unitaries |
| T12 | KLM Definition 8 (complete rationality) | L62 §1 (input); L76 §2 (verified for the line restriction) | [Kawahigashi, Longo, Müger, arXiv:math/9903104v2](https://arxiv.org/pdf/math/9903104v2#page=10), Def. 8, p. 10 | split, strong additivity, finite $\mu$-index for the net on $\mathbb R$ (exact clauses not stated in the source; review mentions "(d)" for the index) |
| T13 | KLM (4), modular PCT | L62 §1 (from positive-energy Möbius, attributed to KLM p. 11); L76 §2 (from two half-sided inclusions) | KLM (4), p. 11 | per L76 review: for every endpoint $c$, $T(c)JT(-c)$, the modular conjugation of $B((c,\infty))$, implements $x\mapsto 2c-x$ on the net. Exact wording not in the source |
| T14 | KLM Corollary 39 | L62 §2; L76 §3 | KLM Cor. 39, p. 27 | a (DHR) representation of a completely rational net with (4), on a separable space, has an irreducible summand of finite statistical dimension; needs Def. 8, (4), separability (L62 review; proof uses KLM Thm 33, Prop. 36, App. C, "Proposition 59" = Cor. 59 in v2) |
| T15 | KLM Prop. 50 and Cor. 51 | L62 §2 (repair 2) | KLM p. 38 | a representation of the line net equivalent to the vacuum on the complement of each bounded interval is equivalent to a transportable localised endomorphism; review adds KLM (21), Haag duality on $\mathbb R$ |
| T16 | Conjugates and rigidity: $X\bar X\supset\mathrm{id}$; conjugate $j\rho j$ | L62 §2 ("by rigidity"); L76 §3 | "by rigidity": no reference; review: "Conjugates $j\rho j$ also come from PCT (p. 11)" | an isometry $R\in(\mathrm{id},\rho_X\eta)$ for $\eta\simeq\bar X$ localised in any given interval |
| T17 | Transportability: transporter unitary $u$ with $u\eta(\cdot)u^*=\eta'$ | L62 §1; L76 §3 | none beyond "transportable" (L76 §3: "moving the interval gives transportability") | $u$ unitary with $u\eta(a)=\eta'(a)u$, $\eta'$ localised off $\overline K$ |
| T18 | Borchers' theorem | L76 §2 | [Longo, Lectures on Conformal Nets II, Thm 6.3.1, p. 93](https://www.mat.uniroma2.it/~longo/Lecture-Notes_files/LN-Part2.pdf#page=10) | $U$ strongly continuous, positive generator, $U(s)\Omega=\Omega$, $U(s)MU(-s)\subset M$ for $s\ge0$, $\Omega$ cyclic separating ⇒ $JU(s)J=U(-s)$ (and the companion $\Delta^{it}$ relation, unused) |
| T19 | Tomita's theorem $JMJ=M'$, $J_M=J_{M'}$; covariance of modular data under unitaries fixing $\Omega$ | L76 §2 | "Tomita's theorem", no reference | $JMJ=M'$; $T(c)JT(-c)=J_{T(c)MT(-c)}$ |

Count: **19** (T8, T9 are already in the library; T12–T15 are four locators in one paper; T18 is the only cited theorem outside KLM).

Not used anywhere in these five rows: Bisognano–Wichmann by name (L62 obtains modular PCT "from positive-energy Möbius covariance" citing only KLM (4) p. 11; the implication itself carries **no reference**), half-sided modular inclusions (Wiesbrock) — only Borchers is used, Reeh–Schlieder (assumed as H3; L76 review: "The Reeh–Schlieder property for half-lines is L38's cyclicity and separation"), existence of conditional expectations, KLM's $\mu$-index computation (only in L76 §4, unneeded). Positive translation generator in the chiral case of L94 ⟨1⟩2: **no reference given** (L94 only says "take the positive line translations").

---

## 3. What L94 needs from each row

L94 ⟨1⟩2–⟨1⟩5 and L41, L42 §§1–3, L57 §§1–3 consume:

| Row | Needed | Not needed for L94 |
|---|---|---|
| L38 | §1 hypotheses H1–H7, H9, H10 (H5, H4, H7 again in L42 §3 and ⟨2⟩1); F2 (for the DHR step); §2 (2) and $W_{x,r}$; §3 $\pi_P$ **without** the vacuum copy; §4 gates, refinement, Borel/local dependence, rotation covariance (all consumed by L39) | H8 and the §3 vacuum copy (replaced by L76 §3 at finite index; index one is a special case); F1 only inside (2) |
| L39 | (1), (2) with $S_k\mathcal T_k=\mathcal T_kR(1/n_k)$, (4) with its circuit structure (pair isometry + $\le16$ layers of width 14), (5) with adjoints; (3) only via (4). The reference isometry $J_*$ is now the L76/L62 one | nothing beyond these; the per-bin spaces enter L40 only through $\mathcal T_k$, $V_k$, $S_k$, product projections |
| L40 | (2) $T_k^*T_k=P_k$ and $S_nT_k=T_kR(1/n)$ (L41: $K_k$ cyclic; L42 §2 rotations); (3) $L_k$ and its circuit (L41 §3 gates, L41 §4 collars); (4) $\delta_k$ (L42 (1) first part via L41 (3)); (5) (L42 (2)); §4 $K_k$, cyclicity, $\|K_k\|$ and $\dim S_k$ (L41 §1 sizes), complementary trace estimate and exact heat on $T_kH$ (L42 (1) second part), $e^{itK_k}T_k=T_ke^{itD}$ (L42 §2 real times) | §4 momentum eigenvalue sentence (bare rotations of L42 §2 are not in L94's output); the "matrix inclusion" remark after (4); L57 §4 (concrete width $1/n$, uses L40 band data) is explicitly not required (L94 review ⟨1⟩4) |
| L62 | chiral case only: the mechanism (1) (also used inside L76 §3), and §2 with $\rho=\mathrm{id}$: one vacuum isometry at the reference partition | (2) for $\rho\ne\mathrm{id}$ (every sector), all of §3 (sector codes, used by L68 not L94). In fact L94 ⟨1⟩2 takes the chiral vacuum from L76 with $U_-=1$; L62 §2 is cited as an independent check |
| L76 | §2 (reflection, KLM Def. 8 and (4) for the line restriction), §3 (vacuum isometry); §1 hypotheses W1–W2, I1 | §4 index formula and examples |

L42 also needs, from L38 §1, **Haag duality and inner continuity** (L42 §1 last line; §3 upper inclusion). ⟨1⟩5 needs strong additivity, inner continuity, isotony and 2D Möbius covariance of the full net (W36), not these rows.

---

## 4. A cut into formalisable statements

Principle: one structure `CyclicVectorCode` (the L39 interface) carries everything L40 needs from the
infinite-dimensional construction. L40 then becomes class (a). The construction of the code (L38, L39)
and the vacuum choice (L62, L76) are cut so that the operator algebra is (a) and the net geometry,
KLM and Borchers enter as named hypotheses. Modules in dependency order.

**Layer A: the vacuum choice (L76 §§2–3, L62 §§1–2).**

1. `half-line-reflection` — (a), with T18 and T19 as hypotheses. Let $M\subseteq B(H)$ be a von Neumann algebra, $J$ an antiunitary with $JMJ=M'$, $U_\pm$ one-parameter unitary groups with $JU_\pm(s)J=U_\pm(-s)$, $T(s)=U_+(s)U_-(-s)$, and a family $B(\cdot)$ on half-lines with $T(s)B(I)T(-s)=B(I+s)$, $B((0,\infty))=M$, $B((-\infty,0))=M'$. Then $JT(s)J=T(-s)$ and $JB((a,\infty))J=B((-\infty,-a))$; if moreover $B((a,b))=B((a,\infty))\cap B((-\infty,b))$, then $JB((a,b))J=B((-b,-a))$. Inputs: T18 (gives $JU_\pm J$ from W1–W2), T19. Note: the reflection identity does not need $[U_+,U_-]=0$; only the group property of $T$ does.
2. `line-interval-duality` — (b): net properties "Haag duality" and "strong additivity at infinity" (§5). Statement: $B((a,b))=B((a,\infty))\cap B((-\infty,b))$, and the line restriction is irreducible. Proof elementary from the definitions (commutant of a join is the intersection of commutants).
3. `single-cell-transport` — (b), the L62 (1) / L76 §3 identity. Abstract form: $\mathcal K$ Hilbert, $\iota:B(H)\to B(\mathcal K)$ a unital *-hom (copy $x$), $\lambda$ a locally normal representation of the line net on $\mathcal K$ with (i) $\lambda(a)=\iota(a)$ for $a\in B(C)$, (ii) $\lambda(B(m))\subseteq\iota(B(m)')'$ for the two middles $m$, (iii) $\lambda(B(L))\subseteq\iota(B(H))'$ for intervals $L$ disjoint from $\overline K$; $u$ unitary with $u\eta(a)=\eta'(a)u$, $\eta=\mathrm{id}$ off $C$, $\eta'=\mathrm{id}$ on $B(K)$. Then $T=\iota(u^*)$ satisfies $T\lambda(a)T^*=\lambda(\eta(a))$ for all line-local $a$. Needs definitions: locally normal representation, localised endomorphism, strong additivity. The tensor structure is replaced by (ii)–(iii), which is all the proof uses. **This is where the abstraction must be checked**: (ii) is L38's "$\operatorname{Ad}W(A(J))\subset A(J)\bar\otimes A(J)$", and for $B$ an extension net the L76 point "$u$ commutes with the full $B(m)$" is exactly (ii) with $B$ in place of a subnet.
4. `vacuum-from-conjugate` — (a). $T$ unitary with $T\lambda(a)T^*=\lambda(\eta(a))$; $S$ isometry with $\lambda(a)S=S\rho(a)$; $R$ isometry with $\rho(\eta(a))R=Ra$. Then $W=T^*SR$ is an isometry with $\lambda(a)W=Wa$. Three lines of algebra; it is the whole of the final step of L62 §2 and L76 §3.
5. `reference-vacuum-copy` — (c). The pasted representation at the reference partition contains the vacuum: assemble 3–4 with hypotheses T3 (λ is DHR on the line), T15, T14 (summand $\rho_X$ with $S$), T16 (conjugate $\eta$ in $C$ with $R$), T17 (transporter $u$). In Lean these enter as one hypothesis per theorem, stated on $\lambda$ directly. Recommendation: state the KLM consequence as a single hypothesis "λ, restricted to the line, has a subrepresentation equivalent to a localised endomorphism $\rho$ that has a conjugate localisable in every interval", so that neither the $\mu$-index nor DHR statistics needs a Lean definition.

**Layer B: the infinite-dimensional code (L38 §§2–4, L39).** None of these is near the library; each needs vN tensor products, $\mathrm{Diff}_+(S^1)$ projective covariance or Poisson direct integrals.

6. `two-copy-transition` — (c): T1, T2, T4, H9, H7. Output L38 (2) and $W_{x,r}$ with rotation covariance.
7. `pasted-representation` — (c)/(b): L38 §3 (3), extension by fragmentation; needs H9, H5, normality, the chart construction. The source's argument relies on concrete differential topology (fragmentation of diffeomorphisms, chart length $\epsilon$); it would not survive an abstraction to "some representation with the chart properties" without restating (3) as a definition.
8. `refinement-gates` — (b)/(c): L38 §4, gates (4) and $W_{x,r_x}T_x$ carry $\pi_P$ to $\pi_{P'}$; T7 for $T_0$; Borel and local dependence (T5, T8).
9. `poisson-code` — (c): L39 §§1–2, $D_k$, $\mathcal T_k$, (1)–(2); T10, T11, and module 5's output as the reference isometry.
10. `bad-event-bound` — (a): $E$ a projection, $(1-E)A=(1-E)B$, $\|EA\|,\|EB\|\le c$ ⇒ $\|A-B\|\le2c$. Used for L39 (4) and (5).
11. `poisson-tail` — (a) for the arithmetic ($\sum_k\sqrt{2\cdot32\cdot2^ke^{-2(k+1)^2}}<\infty$ and $\sum\delta_k<\infty$ with $\varepsilon_k=2^{-k-8}$); the probability bound (3) itself is (b) with T10 (Mathlib has the Poisson distribution, not Poisson point processes).
12. `local-refinement-circuit` — (b): L39 (4), from 8, 9, 10, 11.
13. `local-cut-lifts` — (b): L39 (5), from 7, 8, 10.

**Interface.** 14. `cyclic-vector-code` — a **definition** (b), the output of 9, 12, 13 as L40 consumes it: Hilbert spaces $\mathcal D_k$ with a cyclic shift $S_k$ (unitary), isometries $\mathcal T_k:H\to\mathcal D_k$ with $S_k\mathcal T_k=\mathcal T_kR(1/n_k)$; isometries $V_k$ in a prescribed local circuit form with $\sum\|V_k\mathcal T_k-\mathcal T_{k+1}\|<\infty$; increasing product projections $Q^{(m)}_k\uparrow1$ commuting with $S_k$, from finite-dimensional one-bin subspaces; lifts $a_k$ with (5). Its existence for the L94 input is the single continuum hypothesis of the vector half, until 6–13 are done. "Local" requires bin-indexed tensor structure: either a finite-dimensional-only interface (bins as `TensorPower` of a Hilbert space, not in Mathlib in infinite dimension) or abstract subalgebras $\mathfrak B(X)$ indexed by sets of bins with compression maps. **This is the main place the abstraction is strained**: L41 §3 needs $L_k$ as concrete gates on 14 child bins of $S_{k+1}$, and L42 needs supports.

**Layer C: L40, all (a) on the interface.** Operators on Hilbert spaces, finite-rank projections; $D$ enters only as a bounded operator on the finite-rank $P_kH$ and through the heat $X=e^{-tD}$, as the library already does (`heat-limit`, `energy-band`).

15. `uniform-subspace-cutoff` — (a), L40 (1): for $Q^{(m)}\uparrow1$ strongly and finite-rank $P$, $\exists m$, $\|(1-Q^{(m)})\mathcal TP\|\le\varepsilon$. (That $q_m^{\otimes n}\uparrow1$ on a tensor power is part of 14.)
16. `covariant-polar-code` — (a), L40 (2): $\mathcal T$ isometry, $P$ finite-rank, $Q$ projection, $\|(1-Q)\mathcal TP\|\le\varepsilon<1$, unitaries $R,S$ with $S\mathcal T=\mathcal TR$, $[S,Q]=0$, $[R,P]=0$. Then $T=\mathrm{polar}(Q\mathcal TP)$ has $T^*T=P$, $QT=T$, $ST=TR$, $\|T-\mathcal TP\|\le\varepsilon+\varepsilon^2$. Extends the verified `polar-isometry` (finite-dimensional ambient, no symmetry); here the ambient is infinite-dimensional but $\operatorname{ran}\mathcal TP+\operatorname{ran}Q\mathcal TP$ is finite-dimensional.
17. `cutoff-bands` — (a): $P_k$ = energy bands of the heat $X$ at thresholds $\downarrow0$: finite rank (trace class), contain $\Omega$, commute with $R$, increase to $1$ strongly ($X$ injective). Replaces "joint spectral cutoffs"; the momentum statement is dropped (§3).
18. `strong-gate-approximation` — (a), L40 §2: a unitary $u$ and finite-rank projections $F_j\uparrow1$ admit unitaries $u_j$ preserving $\operatorname{ran}F_j$, identity on its complement, $u_j\to u$ strongly; a finite product of uniformly bounded strongly convergent sequences converges strongly; strong convergence on a finite-dimensional domain is norm convergence. Gives L40 (3). The pair isometry part uses `polar-isometry`.
19. `finite-code-comparison` — (a), L40 (4): the four-term identity of the L40 review, $\|L_kT_k-T_{k+1}P_k\|\le\delta_k$.
20. `full-output-lifts` — (a), L40 (5): from $\|a_k\mathcal T_k-\mathcal T_ka\|\to0$ (and adjoints), $\|a_k\|\le\|a\|$, $Q_kT_k=T_k$, $\|T_k-\mathcal T_kP_k\|\to0$, $P_k\uparrow1$: $\widehat a_k=Q_ka_kQ_k$ satisfies full-output convergence with adjoints.
21. `spin-energy` — (a), L40 §4: finite-dimensional $\mathcal K$, $T$ with $T^*T=P$, bounded self-adjoint $D_P\ge0$ on $PH$ commuting with $R$; $K=TD_PT^*+c(1-TT^*)$ commutes with $S$ when $ST=TR$; $e^{-tK}=Te^{-tD_P}T^*+e^{-tc}(1-TT^*)$; $\|e^{-tK}-Te^{-tD_P}T^*\|_1\le\dim\mathcal K\,e^{-tc}$; $e^{itK}T=Te^{itD_P}$.
22. `code-stage-tower` — (a), the L94 ⟨1⟩3 joint: from 16–21 and L41 (2)–(3) as hypotheses, $\Lambda_k=C_kT_k$ forms a `StageTower` with the heat hypothesis of the verified `tower-heat-limit` and the lift hypothesis L42 (2). Belongs to the L41/L42 strand; listed because it fixes exactly what layer C must output.

Where the source's argument does not survive the abstraction:
- L38 (3) and the chart bookkeeping (7, 8) are geometric constructions, not lemmas; the "local dependence" of L38 §4 and the window geometry of L39 §3 (bins $\pm3$ parents, grouping mod 8) must be restated as properties of explicit finite data before Lean can use them.
- L39's code space is a direct integral of infinite tensor products; Lean has neither. Interface 14 hides it, at the cost of one big hypothesis.
- The DHR step (5) uses KLM through statements about the line quasilocal algebra and sectors; module 3 works only after "locally normal representation" and "localised endomorphism" exist as definitions.

---

## 5. Definitions the library would need

| Term | Source definition | Mathlib / library |
|---|---|---|
| net on the circle without Möbius covariance | L38 §1: isotonous local assignment $I\mapsto A(I)$ on $\mathbb R/\mathbb Z$ | library `LocalMobiusNet` **bundles positive-energy Möbius covariance**; the full-case time-zero net has spatial rotations with signed momentum (L38 §1, L76 §2), so it is not a `LocalMobiusNet`. Needs a plain `CircleNet` that `LocalMobiusNet` could extend. Arcs: `ProperArc` on `OnePoint ℝ` (open, connected, nonempty complement interior, matching the L94 review's "proper arcs with nonempty open complement") |
| irreducible | not defined; review: $(\bigvee_JA(J))'=\mathbb C1$ | `net-vacuum-uniqueness` is the invariant-vector form, not this |
| type III factor | not defined | Mathlib: no factors, no type classification |
| cyclic and separating vector | used, not defined | not in Mathlib; easy |
| inner continuity | not defined; used as $A(I)=\bigvee_{J\Subset I}A(J)$ | needs join of vN algebras (Mathlib `VonNeumannAlgebra` is a complete lattice? not checked) |
| strong additivity | not defined; used as $A(I)=A(I_1)\vee A(I_2)$ for $I$ minus a point; "at infinity" on the line | definition needed |
| split property | **not defined in the source**; used in tensor form (T2) | needs type I factors or vN tensor products; neither in Mathlib |
| Haag duality | $A(I)'=A(I')$ | `commutant` exists |
| two-interval duality | L38 (1) | not needed for L94 |
| finite two-interval index | L76 §1 "finite two-interval index for separated intervals"; KLM Def. 8 | Jones–Kosaki index: not in Mathlib. Recommendation: never define; replace by the KLM consequence (module 5) |
| completely rational | KLM Def. 8 | same |
| projective $\mathrm{Diff}_+(S^1)$ covariance with local implementers | L38 H9 | Mathlib has `Diffeomorph`/`ContMDiff` on `AddCircle`; no projective unitary groups. Used only in layer B |
| genuine rotations | $R:\mathbb R/\mathbb Z\to U(H)$, $R(1)=1$, $R\Omega=\Omega$ | `AddCircle` homomorphism to `unitary`; easy |
| dynamics $D$ | S1–S4 | library works with the heat $X=e^{-tD}$ (`heat-limit`, `energy-band`); unbounded generators are not available |
| half-sided inclusion pair | L76 W1–W2 | one-parameter unitary groups: Mathlib has strongly continuous groups only ad hoc; positivity of generator needs spectral theory of unbounded generators — keep only as input to T18 |
| modular conjugation | "the modular conjugation of $(M,\Omega)$" | Tomita–Takesaki not in Mathlib; module 1 needs only an antiunitary with $JMJ=M'$ (`LinearIsometryEquiv` with `starRingEnd`) |
| partition, gaps, radii, core, middle, enlarged cell | L38 §3: $r_x=\frac1{16}\min(x-x_-,x_+-x)$, middles $(x-r_x,x+r_x)$, charts on $(x-2r_x,x+2r_x)$; L62 §1: $C=(x+r_x,y-r_y)$, $K=(x-r_x,y+r_y)$ | elementary |
| pasted representation $\pi_P$ | L38 §3 and (3) | needs locally normal representation on a Hilbert tensor power |
| locally normal representation | not defined ("normal representations ... understood throughout") | not in Mathlib (no normal maps); define as WOT/ultraweak continuity on bounded sets |
| localised / transportable endomorphism, intertwiner space, conjugate | used from KLM, not defined | not in Mathlib |
| bins, cut configurations, event $E$, good stage | L39 §1, §3 | Poisson point processes not in Mathlib (Poisson distribution is) |
| one-bin space $D_k$, code $\mathcal T_k$, moving coordinates | L39 §1–2 | needs direct integrals and Hilbert tensor products: not in Mathlib (Mathlib has the algebraic tensor product of inner product spaces) |
| local circuit | L39 §3, L40 (3): a pair isometry per parent bin, then $\le16$ layers of unitaries on windows of $\le14$ child bins | definition needed; finite-dimensional version is what L41 uses |
| cyclic vector code | module 14 | new |
| finite spin space, product projection, compressed lift, spin energy $K_k$ | L40 §§1, 3, 4 | `polar-isometry`, `extended-trace-norm`, `stage-tower` exist |

---

## 6. Doubts

1. **`LocalMobiusNet` does not fit the full case.** L38 §1 explicitly imposes no sign on momentum; the time-zero net of a 2D theory has spatial rotations without positive energy and is covariant under spatial diffeomorphisms, not a positive-energy $PSL_2$ action. The chiral case fits but still needs $\mathrm{Diff}_+(S^1)$ covariance.
2. **Split is never defined** in L38, L62 or L76, and the equivalence between the intermediate-type-I form and the tensor form (T2) carries no reference. L76's "finite index, split and strong additivity give exactly KLM Def. 8" depends on KLM's own formulation of split, which I have not read.
3. **Positive-energy Möbius ⇒ modular PCT** (L62 §1) is attributed to KLM (4) p. 11; the implication is a Bisognano–Wichmann/Borchers-type theorem and the source gives no reference for it. L94's chiral route avoids it: L76 with $U_-=1$ needs only Borchers (T18) and a positive translation generator, whose positivity in the chiral case is again asserted without reference.
4. **Commutativity of $U_\pm$** (L76 W1) is not needed for $JT(s)J=T(-s)$ (that holds for the product order as written); the L76 review says "because $U_\pm$ commute". Harmless; it is needed for $T$ to be a group.
5. **"Nontrivial"** (L62 §1, L94 inputs): I could not find where nontriviality is used in L38–L76 beyond making type III possible ($H=\mathbb C$ is excluded). Unclear.
6. **Simple vacuum** (L40 S2) is unused inside L40; it is consumed by L42 §2 (ground vector, GNS). Not an error.
7. **"Joint spectral cutoffs"** in L40 §1: jointness is used only for the momentum-eigenvalue sentence of §4, which L94 does not need. Band projections of $e^{-tD}$ suffice for everything else (module 17).
8. **Type III fact F2** needs $A(I)'$ type III too; the review supplies this via Haag duality ($A(I)'=A(I')$). The source's sketch does not say so.
9. **L62 §2 vs L94 ⟨1⟩2.** L94 says the chiral case is "the trivial-ray case of the L76 review and the vacuum choice of L62 §2". The two routes need different positivity: L62 via PCT from positive-energy Möbius (T13), L76 via Borchers (T18). Both reviews accept both; the formalisation should pick the L76 route for both cases so that only T18 enters.
10. **KLM Cor. 39** needs a representation on a separable space with "sectors there transportable localised endomorphisms, infinite dimension allowed" (L62 review). Whether Cor. 39 applies to a reducible, possibly infinite-multiplicity $\lambda$ is asserted by both reviews; I cannot check it without the paper. It is the one literature input every route to the L94 vacuum needs (at finite index), so its truth entry deserves a careful reading.
11. **L38 §3 at index one** uses only H8, T2, T3, T6; at finite index L76 replaces it. L94 states finite index uniformly, so H8 is never needed, but the L38 review's scope line "requires $\mu=1$" is superseded by L76; no conflict, just two statements of scope.
12. **L40 (2) bound.** Source $2\varepsilon_k$, review $\varepsilon_k+\varepsilon_k^2$; consistent.
13. **L39 review on $V_k$ symmetry** says $V_k$ satisfies $S^2_{k+1}V_k=V_kS_k$ exactly; the study only claims the code is exactly cyclic. Unused by L94.
14. **L76 §2 "strong additivity at infinity"** (identifying $B((-\infty,a))\vee B((b,\infty))$ with the algebra of the circle complement arc through $\infty$) is a separate instance of H5 at the point $\infty$; fine on the circle, but in Lean the line chart must be the Cayley chart of `net-cayley` and the arc through $\infty$ a `ProperArc`.
15. Steps I could not follow in detail and did not re-derive: L38 §3 fragmentation and independence of (3) from choices; L39 §3 window geometry (the review checked both numerically and by hand). Neither is needed in class (a).
