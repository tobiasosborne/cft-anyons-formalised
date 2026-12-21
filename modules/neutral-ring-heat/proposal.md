# L41 (1)–(2) on the neutral ring

**Status: open.** No new upstream gap found. The earlier lattice reading of K6
on the entire data space is false. Use the shift on the final sparse code and
the identity on its orthogonal complement, as in `unit-chart.chart`. The
local unused projections require commutation at each block. All the clock
matrices here are lifted by zero on the complement of the local letter words,
with scalar identities and the unused penalty handled separately. The equality
between this local construction and the word-space selector remains open.

L41 requires $N>\|K_k\|$. L57 also requires $N>c_k$, which is independent
of the L41 inequality when the spin complement is zero. The proposed
schedule for the common assembly satisfies both. Only $N>\|K_k\|$ enters
the L41 estimates. The finite spin tower is supplied data. For the heat
output also supply `NetDynamics`, in particular finite heat trace at all
positive times. The schedule takes $n_0\ge2$, which includes L41's
$n_0=32$ and supports the accepted clock chart.

The sources are L41 §§1–2 and the independent review §§1–2 at upstream
`a19ec78`, `research/net-vector-lattice.md` and
`research/reviews/net-vector-lattice.md`. This is the `neutral-ring-heat`
item of `briefs/l94-lattice.md` §4.2, with its errata and doubts 2, 3, 5
and 12, and the assembly notes in `briefs/l94.md`.

## Common inputs and conventions

Let $Y=FD$ come from a `unit-site` in a unitary fusion category. At one stage
write $n=n_k$, $d=d_k$, $R\ge2$, $N=nR\ge d^n$, and
$B=Y^{\otimes m}$, with $m=m_N>0$. Choose a standard solution for $B$
and use the unit standard solution for the source. The chosen orthonormal
copies $b$ in $B$ are indexed by decorated letters, with payloads
`sparse-clock-payload` for `ClockLetter Unit N`. The copies are stage data
chosen once for all gates and comparison maps. Write
$\mathcal K=\operatorname{Hom}(1,B^{\otimes N})$ with the trace inner product.
The canonical unitary reassociation identifies this with
$\operatorname{Hom}(1,Y^{\otimes mN})$. Indices act cyclically and the
rotation $U$ of `ring-rotation` is right shift by one block.

The word Hilbert space $\mathcal W$ is the sum of the
`sparse-clock-word-fibre` spaces. Write $S=\ell^2((\operatorname{Option}
(\mathrm{Fin}\,d))^N)$, $X=T_N\subset S$ for the final
`sparse-prefix-space`, and $E_0\colon\mathrm{SpinWords}(n,d)\to X$
for `sparse-code.embedding` at offset zero. Use the basis correspondence
`ZMod.finEquiv` for the tower's bin indexing. In the ambient data space
$Q=E_0 K E_0^*+N(P_X-E_0 E_0^*)$, writing $E_0$ also for the
inclusion into $S$. Its restriction to $X$ is L41's $K'$.
Put $s=N^2$, $\delta=s^{-1}$, $Z=1+(2N-1)\delta^2$ and
$b_0=2(1-Z^{-1})$. The mark hop has phase one.

## Proposed database entries

The names below refer to definitions in the scratch file. Helpers for single
matrix entries and the numerical normalization can remain private.

| Proposed entry | Lean draft | Definition |
|---|---|---|
| `block-power-iso` | `blockPowerIso` | Canonical associator and unitor from $(Y^{\otimes m})^{\otimes N}$ to $Y^{\otimes mN}$, using `tensorPowIso`. Also used to place the group spin gate on the block ring. |
| `unit-word-gate` | `wordGate` | For a matrix with input index $p$ first, $t_{pq}\mapsto\sum_{p,q}t_{pq}v_qv_p^*$, with $v_p=\texttt{unitWord}(b,p)$. This is the zero-extension expression already used by `unit-spin-lift` and `neutral-chart-bridge.bridge` with $c=0$. |
| `sparse-clock-selector-pair` | `selectorPair` | The adjacency violation diagonal plus the sum of the Gram matrices of the local move rows on the decorated pair. For each move of the underlying letter pair, there is a row for each decorated source pair $x$. The row coefficient at $y$ is $1$ if $y$ has the target letters and ordered concatenated data of $x$, minus the source weight at $y=x$. The weight is $\delta$ from $B_1^0$ and $1$ otherwise. This is the local form of `move-row` with the pair map of `sparse-clock-pair-map`. |
| `sparse-clock-hopping-pair`, `sparse-clock-mark-site` | `hoppingPair`, `markSite` | Minus the two-block idle hop and its adjoint, preserving the data at the two sites. Add the separate one-block diagonal $(2-N^{-2})1_{\rm mark}$ and the ring-wide scalar $N^{-2}\mathbf 1$ to recover `mark-hopping`. |
| `sparse-offset-insert`, `single-offset-program-on-data` | `sparseInsert`, `programOnData` | Continuous basis map induced by `sparse-word` at the supplied offset, and the ambient zero extension $Q$ above at offset zero. Reuse `sparse-code.embedding` and `single-offset-program.energy` for their properties. |
| `sparse-clock-program-site` | `programSite` | A one-block matrix, zero except between payloads of the final $G_{1,N-1}$ letter. At head site $t$, with $j=t+1\pmod N$, its entry from stored data $x$ to $y$ is $(Z/\delta^2)\langle S_N^j y,Q S_N^j x\rangle$. Thus the stored-order energy is $S_N^{-j}K'S_N^j$ before the normalization, while in physical order it is $K'$ for every mark $j$. This is the local summand of `sparse-clock-program`. |
| `neutral-ring-unused-at`, `neutral-ring-selector` | `unusedAt`, `ringSelector` | $P_j=(1-\Pi)_{[j]}$ with `unit-code-sector.sector`'s one-block letter-code projection $\Pi$. The selector $C_{\rm ring}$ is the sum of the $P_j$ plus the `ring-hamiltonian` of the lifted selector pair. |
| `neutral-ring-hopping`, `neutral-ring-return`, `neutral-ring-remainder`, `neutral-ring-hamiltonian` | `ringHopping`, `ringReturn`, `remainder`, `hamiltonian` | $G_{\rm ring}$ is the sum of the mark-site and hopping-pair lifts, with the scalar $N^{-2}\mathbf 1$ included in the remainder. $B_{\rm ring}$ is the sum of the site-dependent program lifts using `arc-operator`. Put $X_{\rm ring}=s^{20}(G_{\rm ring}+(N^{-2}-b_0)\mathbf 1)+B_{\rm ring}$ and $H=s^{54}C_{\rm ring}+X_{\rm ring}$. Read each sum with `ring-operator`. The scalar can be distributed among the $N$ one-block identities. The underlying arc sum is available at arbitrary punctures for item 9. |
| `sparse-word-hamiltonian`, `sparse-neutral-word-map` | `wordHamiltonian`, `wordToRing` | $H_{\rm word}=s^{54}C_{\rm word}+s^{20}(G_{\rm word}-b_0\mathbf 1)+\operatorname{blockDiag}\kappa$, for `clock-selector`, `mark-hopping` (phase one), and `sparse-clock-program` of $Q$. The map $J$ of `neutral-chart-bridge.bridge` sends the basis of decorated words to their `unit-word` morphisms. |
| `neutral-ring-comparison` | `comparison` | On a spin basis word, use offset-zero data at all marks, ordinary idle letter $R$ away from the mark and $B_1^0$ at the mark. Map the resulting $N$ decorated words by $J$ and sum with coefficient $N^{-1/2}$. Equivalently $C_k=J D E_0$, where $D$ is the `coherent-idle-embedding` on $X$. |
| `neutral-group-copies`, `neutral-group-spin-gate`, `cyclic-spin-arc` | `groupCopies`, `spinGate`, `spinArc` | Group copy $(v,r)$ puts $v$ at block zero, blanks at the other blocks, and an idle mark at $r\in\mathrm{Fin}\,R$ or no mark. For a matrix on $a$ groups use `unit-word-gate` of $A\otimes I$ in this group code and reassociate to $aR$ blocks. The corresponding spin operator is $A$ on the cyclically ordered bins $j,\ldots,j+a-1$, tensored with identity outside. |

The block arc sum exposes the two-block range. Grouping $R$ blocks
allows a period-one `ring-hamiltonian` on group cells, with the
one-group contributions and the single inter-group bond collected in a
two-group bond operator. The scratch definitions use the block version so
the block range is explicit.

## Recommended split and statement fields

All Lean output names below are in `CftAnyons.NeutralRingHeat`. The module
IDs in this section are proposed. Cross-references between them are
dependencies of the proposed split.

### `neutral-ring-schedule`

**`reassociate` (`blockPowerIso_isUnitary`).** For every $Y,m,N$, the
canonical reassociation `blockPowerIso` is unitary.
Inputs include `spherical-trace.nested` for standard powers if needed by the
caller. The reassociation uses the monoidal dagger laws and the existing
`tensor-power` unitary isomorphisms.

**`letters` (`letter_count`).** If $n,R\ge2$, $d\ge1$ and
$d^n\le N=nR$, there are at most $4N^3$ decorated letters.
**`schedule` (`exists_schedule`).** Given the unit site and a
`finite-spin-tower` with $2\le n_0$, there exist sequences $R_k,m_k$ and
$L>0$ such that at every stage $R_k\ge2$,
$N_k=n_kR_k\ge d_k^{n_k}$, $N_k>\|K_k\|,c_k$,
$0<m_k\le L(1+\log N_k)$, $R_k\mid R_{k+1}$ and
$2m_{k+1}R_{k+1}>m_kR_k$. At each stage there is a family of orthonormal
unit copies in $Y^{\otimes m_k}$ indexed by the decorated letters.
Each collecting head has at most $R_kd_k^{n_k}\le N_k^2$ choices.
Tensoring the two unit copies at the site's fixed power $a$ gives
$2^q$ copies at $m_k=aq$. The block length can be a multiple of $a$.
Inputs include `sparse-prefixes.card_words`, `unit-site`,
`finite-spin-tower`. A choice of site is supplied by
`site-existence.exists` if needed. The tower can be supplied by
`finite-spin-tower-exists.exists` before invoking this module.
Choose standard block duals using `standard-duals-exist.exists`.

### `neutral-ring-clock`

**`transport`.** Let $K$ be self-adjoint on `SpinWords n d` and $b$
orthonormal. The map $J\colon\mathcal W\to\mathcal K$ is an isometry onto
$\bigcap_{j<N}\ker P_j$. The $P_j$ are commuting orthogonal projections.
The two operators $C_{\rm ring}$ and $X_{\rm ring}$ are self-adjoint,
each commutes with every $P_j$, $\sum_j P_j\le C_{\rm ring}$, and
$HJ=JH_{\rm word}$. The matrix-element equality must include illegal
decorated words and pairs across the seam. Clock edges in the existing
selector are indexed by all exterior words, so grouping them by the
pair and then summing over the exterior word gives the same operator.
Inputs include `neutral-chart-bridge.bridge`, `unit-code-sector.sector`,
`unit-code-sector.gate`, `ring-locality.adjoint`,
`ring-locality.periodic`. Reuse the word-level maps of the `unit-chart`
definition entries.

**`period`.** If $S_n$ is the bin right shift and $K S_n=S_nK$, the
program site matrices at $j,j'$ agree whenever $j\equiv j'\pmod R$,
and $H U^R=U^R H$. Here the site congruence concerns the head site. Its
successor is the mark readout start. All other terms are one-block
translation-periodic. Inputs include `sparse-code.embedding`,
`single-offset-program.sparse`, `single-offset-program.energy`,
`ring-locality.shift`, `ring-locality.periodic`.

### `neutral-ring-idle`

**`bridge` (`idle_bridge`).** For a clock chart with the basis readout
property of `unit-chart.chart`, the ring comparison is
$J D E_0$, where $D$ is the chart's `coherent-idle-embedding` on the
intersection of the sparse branches. The Lean statement inserts the
orthogonal projection onto that intersection after the ambient $E_0$.
**`rotation` (`idle_rotation`).** For orthonormal $b$, $C_k^*C_k=1$
and $U^R C_k=C_k S_n$. The shift moves the mark and the active data
together, and the uniform mark wave is invariant under the mark permutation.
Inputs include `unit-chart.chart` for the basis readout,
`neutral-chart-bridge.bridge`, `sparse-code.spaces`,
`sparse-code.embedding`, `single-offset-program.sparse`,
`coherent-idle.rotation`, `coherent-idle.distance`. Use the latter's
isometry identity for the chart map. The direct basis proof of rotation
uses the shift on $X$.

### `neutral-ring-unused`

**`bound` (`unused_heat`).** In the setting of `transport`, if
$R\ge2$, $n\ge2$ and $N>\|K\|$, then
$\|X_{\rm ring}\|\le 8N s^{20}+4N^6$ and
$H\ge s^{54}/2$ as quadratic forms on $(\operatorname{ran}J)^\perp$.
For $t\ge0$ and any word operator $V$,
$$
 \|e^{-tH}-JVJ^*\|_1
 \le \|e^{-tH_{\rm word}}-V\|_1+
      \dim\mathcal K\,e^{-t s^{54}/2}.
$$
**`tail` (`unused_tail`).** For a fixed site, the tower schedule and
$m_k\le L(1+\log N_k)$, the last term tends to zero at each $t>0$.
Each lifted hop plus its adjoint has norm at most two, and each
head term has norm at most $(Z/\delta^2)N$ on the full ring. The sum of
the mark terms and the scalar bias fit in the stated bound. The categorical
dimension estimate $c^{m_kN_k+1}$ replaces the FP-dimension estimate used
in the upstream review.
Inputs include `neutral-ring-clock.transport`, `single-offset-program.energy`,
`unit-spin-lift.norm`, `unused-sector.sector`,
`ring-dimension-bound.bound`, `neutral-ring-schedule.reassociate`.
Reuse the arc norm estimate for zero-extended gates on one or two blocks.

### `neutral-spin-heat-bound`

**`spin_trace` (`spin_heat_bound`).** Given the finite spin tower and
`NetDynamics`, for every $t>0$ there is $M_t$ such that
$\operatorname{Tr}e^{-tK_k}\le M_t$ for every $k$. The tower field
`exp_neg_K` splits this into a compression of $X^t$ by the partial
isometry $T_k$ and a term bounded by $d_k^{n_k}e^{-tc_k}$.
Inputs include `finite-spin-tower`, `net-dynamics`, `trace-norm.pos`.
Use the finite orthonormal family on `ran T_k` to bound the first trace
by the extended trace norm of $X^t$.

### `neutral-ring-heat`

**`heat`.** In the common setting, stage by stage with the stated
logarithmic block bound, for each $t>0$
$$
 \lim_{k\to\infty}
 \|e^{-tH_k}-C_k e^{-tK_k}C_k^*\|_1=0.
$$
**`evolution`.** With the same stage data, for every $T_0\ge0$
and $\varepsilon>0$ there is $k_0$ such that for every $k\ge k_0$
and $|t|\le T_0$,
$$
 \|e^{itH_k}C_k-C_k e^{itK_k}\|\le\varepsilon.
$$
The real-time output uses the operator norm of the map from the spin space,
without needing a heat trace hypothesis or a logarithmic block bound.
The negative sign of the selector output is converted by $t\mapsto-t$.
The estimate is quantified uniformly even though the stage spaces vary.
Inputs include `neutral-ring-clock.transport`, `neutral-ring-idle.bridge`,
`neutral-ring-unused.bound`, `neutral-ring-unused.tail`,
`neutral-ring-schedule.letters`, `unit-chart.chart`,
`unit-clock-code.scalar`, `sparse-code.spaces`, `sparse-code.embedding`,
`single-offset-program.energy`, `single-offset-program.heat`,
`sparse-selector-limit.heat`, `sparse-selector-limit.evolution`,
`reducing-sector.intertwine`, `trace-norm.norm`, `trace-norm.ideal`.
The heat output also uses `neutral-spin-heat-bound.spin_trace`.

Use `sparse-selector-limit` in its verified uniform $\varepsilon,n_0$
form. Plug in $N_k\to\infty$, $s=N_k^2$, $\sigma=\sqrt2$ and
$K_0=Q$ restricted to the branch intersection $X$. The selector's Lean
$K_0$ is its ambient zero extension. The word dimension is
$(\#\text{decorated letters})^{N_k}$, so
$N_k+\log(2+\dim\mathcal W_k)\le s$ eventually. The chart bounds the
program on the word space by $N_k(Z/\delta^2)\|K'\|\le 2N_k^6$,
which is eventually at most $s^6$. The heat threshold needs a common
lower bound and a **half-time** trace bound on $X$. Positivity of the
tower and the $+N_k$ penalty give lower bound zero. At each positive
time $u$ the trace on $X$ differs from the spin heat trace by at most
$N_k^2 e^{-uN_k}$. Use $u=t/2$ for the threshold and $u=t$ for
the comparison heat. On real times $e^{itK'}E_0=E_0e^{itK}$ exactly.
The unused sector is handled by the ring heat inequality. On real times
$e^{itH_k}J=Je^{itH_{\rm word,k}}$, so no unused-sector estimate is
needed. The verified band output `sparse-selector-limit.band` is for the
later L57 time-width module, which still needs repadding at energy $N_k$
and a band restriction to the single offset.

### `neutral-ring-spin-action`

**`arc_matrix` (`spin_arc_of_support`).** If $O$ is bin-supported on
$a<n$ consecutive bins starting at $j$, there is a local spin matrix
$A$ with $O=A_{[j]}$ and $\|A\|\le\|O\|$. This connects the
tower's `IsBinSupportedOn` field to the lift.
**`lift` (`spin_lift`).** Let $0\le a<n$ and $j\in\mathbb Z$.
The group words $(v,\text{optional mark})$ are orthonormal copies of
the unit. For a spin matrix $A$ on the $a$ groups, the zero-extended
gate satisfies $\widehat{A^*}=\widehat A^*$. At every unitary puncture
its arc operator at block $jR$ has norm at most $\|A\|$. On the
neutral comparison $\widehat A_{[jR]}C_k=C_k A_{[j]}$ and
$\widehat{A^*}_{[jR]}C_k=C_k (A^*)_{[j]}$. The same statement covers
wrapped windows. In particular a mark at block zero uses the $B_1^0$
letter with the active spin as its payload. The neutral arc norm equals
the spin matrix norm when the exterior spin space is nonzero, by the
isometric comparison and the amplification by identity.

Inputs include `unit-spin-lift.norm`, `unit-spin-lift.adjoint`,
`unit-code-ring.orthonormal`, `unit-code-ring.arc`,
`ring-locality.adjoint`, `neutral-ring-idle.rotation`,
`neutral-ring-schedule.reassociate`, and `bin-support`.
Place this after the idle module so that it can supply the observable tower. The choice of actual natural-family
algebra elements and their locality is for the later observable assembly.
