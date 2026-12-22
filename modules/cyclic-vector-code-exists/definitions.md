# Step 4, stage 1: the shared definitions

2026-12-22. For one ruling by the advisor. `Definitions.lean` elaborates without `sorry`, with the standard axioms only. "Lean" = proved there.
"Paper" = argued here only. Repairs R1–R8 of `proposal.md` §3.5 are built in. Not reviewed. Searched `db/definitions/` for word, letter, cut, law, hat,
grid, intertwiner, gate, slot, rotation: none of the notions below exists. Reused: `bin-shift`, `bin-support`, `cyclic-vector-code`,
`hilbert-tensor-power(-basis)`, `tensor-place`, `tensor-pair-place`, `circle-cuts`, `next-cut`, `pasted-representation`,
`circle-net-two-copy-transition`, `circle-net-rotations`. The existing `slot-embedding` (modes) is a different notion.

## Decisions asked for

| | Question | Recommendation |
|---|---|---|
| a | word space | no new definition: any space with a `HilbertBasis` over words, as in `CyclicVectorCode`; the last module takes ℓ² |
| b | where configurations live | labels → $\Circ=\RR/\ZZ$, not lifts; lifts appear only in the statement on gaps |
| b | widths and radii | one natural number $q$ fixes them all |
| c | intertwiner | a predicate on bounded operators; isometry is a separate clause |
| d | $J_k$ | a recursion with values in isometries, over one structure of data |

## (a) Words

| id, Lean | Statement |
|---|---|
| `cut-letter`, `CutLetter ι g I` | For labels $\iota$, $g\in\NN$ and a set $I$: a letter gives for each label either nothing or a pair of an offset in $\upto{g}$ and an element of $I$. |
| `placed-word`, `placedWord x e` | For places $x\colon\iota\to\Zmod{n}\times\upto{g}$ (bin, offset) and $e\colon\iota\to I$, the word whose letter in bin $j$ gives for the label $l$ the pair (offset of $x_l$, $e_l$) if $x_l$ is in bin $j$, and nothing otherwise. |
| `grid-point`, `gridPoint p` | The point $j/n+o/(ng)$ of $\Circ$ for the place $(j,o)$. |
| `word-fibre`, `wordFibre b B x` | For a Hilbert basis $(b_i)_{i\in I}$ of $H$ and a Hilbert basis $B$ of $\mathcal D$ indexed by words of cut letters, the isometry $\HTensorPow{H}{N}\to\mathcal D$ with $b_{e_0}\otimes\dots\otimes b_{e_{N-1}}\mapsto B_{w(x,e)}$. |

*Lean:* `Countable` of the alphabet; `placedWord_injective` (place and letters are read off the word, so ranges for $x\ne x'$ are orthogonal);
`placedWord_shift`, `gridPoint_shift` (one bin is $1/n$ turns, exactly the form of `IsBinShift`); ℓ² of words has the basis.
*Used for:* the code, `spread-isometry`, `cut-circuit`, lifts. *Rejected:* a number in $\Zmod{ng}$ as the place (then the bin and the shift need division);
ℓ² as the definition of $\mathcal D$ (every library lemma is for a `HilbertBasis`, and nothing gets shorter); absolute places (R6).
$I$ must be in `Type`, since `CyclicVectorCode.β` is; for separable $H$ take $I\subseteq\NN$.

## (b) The law

| id, Lean | Statement |
|---|---|
| `cut-count`, `cutCount m k` | $N_0=m$, $N_{k+1}=2N_k$. A recursion, so that $\upto{N_{k+1}}$ is $\upto{2N_k}$ by definition; `cutCount_eq`: $N_k=2^km$. |
| `hat-amplitude`, `hatAmplitude ε u` | $g_\varepsilon(u)=\bigl(\max(0,1-\norm{u}/\varepsilon)/\varepsilon\bigr)^{1/2}$ for $u\in\Circ$, $\norm{u}$ the distance to $0$. |
| `cut-law`, `cutLaw ξ ε k x` | $F_0(x)=\prod_{i\ne0}g_{\varepsilon_0}(x_i-x_0-\xi_i)$ and $F_{k+1}(z)=F_k(x)\prod_i g_{\varepsilon_{k+1}}(y_i-x_i-\tfrac12\norm{x_{i+1}-x_i})$ with $x_i=z_{2i}$, $y_i=z_{2i+1}$, $i+1$ modulo $N_k$. |
| `cut-schedule`, `cutJitter q k`, `cutRadius q k` | $\varepsilon_k=1/(64q4^k)$ and $\rho_k=1/(16q2^k)$. |

*Lean:* `cutLaw_add` (invariance under every rotation, two lines); `continuous_cutLaw`; `cutLaw_zero_ne`; `norm_lt_of_hatAmplitude_ne_zero`; `sum_hat`, Fact C on every
grid $1/L$ with $\varepsilon L\in\NN$, $2\varepsilon\le1$ and at every offset; `cutJitter_mul_grid`.
*Why the circle:* invariance is `add_sub_add_right_eq_sub`; the grid sum is one over the group $\Zmod{L}$, shifted freely; the configurations form a compact space, which the
error estimate needs; there is no seam at label 0 (R8 is empty). With lifts all four need periodicity. Only the gaps want lifts. They are one lemma: if
$F_k(x)\ne0$, there are lifts $\tilde x$ with $\abs{2^k(\NextCut{\tilde x}{i}-\tilde x_i)-\text{reference gap}}\le3/(64q)$ (paper; numerically 0.0468 against 0.0469 at $q=18$, $k<8$).
*Why $q$:* the condition is $1/q\le$ every reference gap. A grid is admissible as soon as $64q4^k\mid L_k$. This gives at once $n_k\mid L_k$ with $n_k=8\cdot2^k$, all $\varepsilon_jL_k\in\NN$,
$h_k\le2^{-k}/(8q)$ (R3) and $h_k+\rho_{k+1}\le\rho_k$. *Rejected:* free sequences with six inequalities; $F_k^2$ as the basic object (the code uses $F_k$).

## (c) Vacuum intertwiner

`vacuum-intertwiner`, `CircleNet.IsVacuumIntertwiner A π S`: Let $A$ be a net on the circle on $H$, $\pi_I\colon\BH{H}\to\BH{K}$ a map for every proper arc $I$. A bounded
$S\colon H\to K$ is a vacuum intertwiner of $\pi$ if $\pi_I(a)S=Sa$ for every proper arc $I$ and every $a\in A(I)$.

*Lean:* the multiples of $\one$ for $\pi_I=\mathrm{id}$. It is by definition the second clause of the outputs `vacuum` and `vacuum_three` of `reference-vacuum-copy`, which
therefore need no change. *Why bounded:* the error estimate applies Fact B to differences $F_k(x)\,\mathrm{Sh}\,J-F_k(x')\,\mathrm{Sh}'J'$, which are not isometries, and intertwiners must form a
linear space. *Rejected:* a structure with isometry; a version for pasted $\pi$ only.

## (d) The family J_k

| id, Lean | Statement |
|---|---|
| `tensor-place-all`, `placeAll u` | $u_0\otimes\dots\otimes u_{n-1}=\prod_i\Place{i}{u_i}$ for unitaries $u_i$ of $H$. |
| `circle-rotation`, `hR.onCircle` | The rotations $R$ as a function on $\Circ$, by $R(1)=\one$. |
| `cut-moves`, `moveGates V V'` | $\prod_i\PairPlace{i-1}{i}{(V'_i\adj{V_i})}$, first all even $i$, then all odd $i$ (R4). |
| `moving-vacuum-data`, `MovingVacuumData A R` | $R$ a rotation group; an even number $m$ of circle cuts $\xi,r$ with $\xi_0=0$, gaps in $[1/q,1/16)$, $r_i\le1/32$ and $\varepsilon_0+\rho_0\le r_i$; transitions $V_i$ there and an isometry $J_*$ that is a vacuum intertwiner of a pasted representation for $\xi,r,V$; for $x\in\Circ$ transitions $W_{k,x}$ of radius $\rho_k$ and unitaries $S_x$ with $S_xa\adj{S_x}=a\otimes\one$ on $A(\TurnArc{x-1/8}{x+1/8})$, both covariant: $W_{k,x+u}R(u)=(R(u)\otimes R(u))W_{k,x}$, same for $S$. |
| `moving-vacuum`, `D.movingVacuum k x` | $J_0(x)=R(x_0)^{\otimes m}\,\mathrm{moves}(V_i\to W_{0,x_i-x_0})\,J_*\,R(-x_0)$; $J_{k+1}(z)=\prod_i\PairPlace{2i}{2i+1}{(W_{k+1,y_i}\adj{S_{y_i}})}\cdot\mathrm{fill}_\Omega\cdot\mathrm{moves}(W_{k,x_i}\to W_{k+1,x_i})\,J_k(x)$. |

*Lean:* $J_k(x)$ is an isometry for **every** $x$, by its type. `movingVacuum_covariant`: $J_k(x+u)R(u)=R(u)^{\otimes N_k}J_k(x)$ for all $k$, $x$ and real $u$, the clause behind the exact shift law.
The trivial net has the data with $m=q=18$. *Paper:* strong continuity; $J_k(x)$ intertwines where $F_k(x)\ne0$. *Not checked:* any non-trivial net.
*Used for:* `moving-vacuum`, the code, `cut-circuit` (it reuses `moveGates` with $x'\ne x$), the final error estimate.
*Rejected:* data as a list of hypotheses (over twenty in each statement); $\pi$ as a field (only its existence is used, `pasted-representation.unique` gives the rest).

**Found on the way.** $r_i\le1/32$ is new against `proposal.md`: gaps below $1/16$ and circle cuts alone allow $r_i$ close to $1/16$, and then after the first moves a
neighbouring middle can leave the shoulder of length $1/8$. The reference radii are free, so this costs nothing, but `exists_code` in `Draft.lean` lacks it.

**May change with the ruling on `refinement-gates`** (marked LOCAL COPY): `transitionGate`, `insertGates`, the labels $2i$, $2i+1$ and the filling with $\Omega$. The filling is proved
here directly on product vectors and does not need the open `exists_extendSlots`. If the names or the normal embedding change, `movingVacuum` changes in names only.
If insertion were done one cut at a time, the recursion would have to change. Stage 2 uses only (a).
