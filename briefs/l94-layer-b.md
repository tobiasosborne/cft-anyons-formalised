# Layer B of L94: how L38 §§2–4 and L39 could be stated in Lean

Design note of the tranche *nets*, 2026-12-21, for the advisor. Nothing here is proved or ruled. Layer B is
`cyclic-vector-code-exists` (`briefs/l94.md`, target 3) minus the vacuum choice: from the supplied net to the
structure `cyclic-vector-code` that the tranche *finite-spins* defines. Sources: `research/net-junction.md` (L38)
§§2–4, `net-random-cuts.md` (L39), their reviews, at a19ec78. Sizes are rough guesses in Lean lines.

## 1. What Layer B has to deliver

The code of L39 (2), (4), (5): spaces $\mathcal D_k^{\otimes n_k}$ with the cyclic shift, isometries
$\mathcal T_k$ with $S_k\mathcal T_k=\mathcal T_kR(1/n_k)$, local circuit isometries $V_k$ with
$\sum_k\|V_k\mathcal T_k-\mathcal T_{k+1}\|<\infty$, and local lifts $a_k$ of each $a\in A(I)$ with adjoints. Its
inputs are the vacuum isometry $J_*$ at the reference partition (Layer A, L76 §3) and three constructions of L38:
the two-copy transition $W_{x,r}$ (§2), the pasted representation $\pi_P$ (§3, without the vacuum copy) and the
refinement gates (§4).

## 2. Pieces, what Mathlib has, what must be built

| Piece | Used in | Mathlib v4.36.0 / library | To build in `ForMathlib` | Size |
|---|---|---|---|---|
| Hilbert tensor product $H\hat\otimes K$, $a\otimes b$, finite powers $H^{\otimes P}$ | everything | algebraic `TensorProduct` with an inner product and isometries (`Analysis/InnerProductSpace/TensorProduct.lean`); `UniformSpace.Completion` is an inner product space (`InnerProductSpace/Completion.lean`); `PiTensorProduct` only with projective/injective seminorms | completion of `E ⊗[ℂ] F`; extension of $a\otimes1$, $1\otimes b$ with $\|a\otimes b\|\le\|a\|\|b\|$; associativity and permutation unitaries of finite powers; $\Omega$-padding isometries | 2–3k |
| von Neumann tensor product $M\bar\otimes N=(M\otimes1\cup1\otimes N)''$ | L38 (2) last line | `VonNeumannAlgebra` (bicommutant only, no lattice, no generated algebra) | definition only; Tomita's commutation theorem stays a hypothesis (T4) | 0.3k |
| normal maps, locally normal representations | §3, F2, L76 §3 | weak operator topology `E →WOT[𝕜] F`; no σ-weak topology, no normal maps | define normality as SOT (or WOT) continuity on bounded sets of each $A(I)$; prove "agree on a generating set ⇒ agree" from `strong-density` and `kaplansky-density` | 0.5–1k |
| local implementers of $\mathrm{Diff}_+(S^1)$ (H9) | §§2–4, L39 §2 | `ContDiffBump`, smooth partitions of unity, manifold `Diffeomorph`, `Circle` as a Lie group; no projective unitary representations | see §3 below | 2–4k |
| pasted representation $\pi_P$, chart extension (3) | §3 | nothing | consistency of (3) by fragmentation and generation; locality; local normality | 3–6k |
| refinement gates (4) and $W_{x,r_x}T_x$ | §4 | nothing | Cuntz isometries $s_j$ (T7) as a hypothesis; the four identities of §4 | 2–3k |
| Borel dependence on cut positions | §4 "local dependence", L39 §3 | Borel σ-algebras, `Measurable`; strong measurability only for Bochner integrands | measurable fields of unitaries via strong measurability of $x\mapsto U(x)\xi$; local sections of $U(H)\to PU(H)$ (T5) as a hypothesis or avoided (§4) | 1.5–3k |
| configuration spaces and Poisson laws on bins | L39 §1, (3) | `poissonPMF`, product measures, `Measure.pi`; no point processes | the law on $\bigsqcup_r(\text{bin})^r$ as count times sorted uniform positions; splitting a bin (binomial identity); void probability for (3) | 1–2k |
| sections $L^2(\text{config},\bigotimes_{x\in P}H)$ and $\mathcal D_k^{\otimes n_k}$ | L39 §1 | vector-valued $L^2$ is a Hilbert space (`MeasureTheory.L2.innerProductSpace`); `lp` Hilbert sums | one-bin space as $\ell^2$-sum over counts and colours of $L^2(\text{simplex},H^{\hat\otimes r})$; the Fubini unitary $L^2(\mu\times\nu,E\hat\otimes F)\cong L^2(\mu,E)\hat\otimes L^2(\nu,F)$ (T11) | 2–4k |
| L39 (3)–(5) on top | L39 §§3–4 | `bad-event-bound`, `poisson-tail` (finite-spins) | windows of 14 bins, residues mod 8, the lifts | 2–3k |

Total of the order of 15–30k lines: several weeks of worker time, which is why it is the long pole.

## 3. The diffeomorphisms

The proofs use $\mathrm{Diff}_+(S^1)$ through four properties only. (D1) covariance
$U(g)A(I)U(g)^*=A(gI)$; (D2) local implementers: $\operatorname{supp}g\Subset I\Rightarrow U(g)\in A(I)$;
(D3) projective multiplicativity $U(g)U(h)\in\mathbb T\,U(gh)$; (D4) enough elements: for nested arcs, a $g$
supported in a given arc that is a prescribed affine map on a subarc (§2 extensions, the dilation $h_r$, the
shrinking $f$), smooth one-parameter families of these with Borel phases, and fragmentation of any $g$ into factors
supported in arcs shorter than $\varepsilon$ (§3).

Proposal: a hypothesis structure `LocalImplementers A G U` over a subgroup `G ≤ OnePoint ℝ ≃ₜ OnePoint ℝ`
with (D1)–(D3), where `G` is the group of orientation-preserving smooth diffeomorphisms of the circle in the
Cayley chart. (D4) is then a theorem about that concrete group, proved once in `ForMathlib` from `ContDiffBump`
and flows of compactly supported vector fields; fragmentation near the identity is the hardest part (1–2k). An
abstract `G` with (D4) assumed would be smaller, but a hypothesis about the richness of a group is not a hypothesis
on the supplied net, so I advise against it. The trivial net with `U = 1` is the example.

## 4. Choices that shrink the work

1. **Genuine representations first.** L39 §2 keeps the phase of a genuine representation; the projective case
   needs a measurable phase choice (T5). Doing the genuine case first removes T5. The chiral case of L94 has a
   genuine positive-energy representation of the cover, the full case only a projective one; say which the star
   needs before anyone builds T5.
2. **Fixed partitions before random ones.** $\pi_P$ and the gates for one fixed finite partition (L38 §§2–4) are
   deterministic and are needed by every route. The Poisson layer (L39) can come last.
3. **Question for upstream, not a claim.** L39 randomises the cuts to get the exact law $S_k\mathcal T_k=
   \mathcal T_kR(1/n_k)$. For equally spaced cuts $i/n_k$ the rotation by $1/n_k$ permutes the cuts, and two vacuum
   intertwiners of $\pi_{P_k}$ differ by an element of the intertwiner space $(\mathrm{id},\pi_{P_k})$, which is a
   phase only when the vacuum has multiplicity one in $\pi_{P_k}$. Whether a deterministic schedule could replace
   the Poisson code at finite index is for upstream; if it could, the direct integrals and T10, T11 disappear.

## 5. Literature inputs as hypotheses on the supplied net (ruling 6)

Each in the form of its conclusion for the supplied net $A$ (a `CircleNet` with the predicates of
`db/definitions/circle-nets.toml`), each with a `db/truths/nets.toml` entry for the theorem it comes from.

- **Spatial split (T1 with T2).** For proper arcs $I_a,I_b$ with disjoint closures whose union has open
  complement, a unitary $W\colon H\to H\hat\otimes H$ with $W\,ab\,W^*=a\otimes b$ for $a\in A(I_a)$,
  $b\in A(I_b)$. This is exactly what L38 (2) uses; "split" itself is never defined.
- **Type III equivalence (T3, F2).** For every arc $I$ and every nonzero unital locally normal $*$-representation
  of $A(I)$ on a separable Hilbert space, a unitary equivalence with the identity representation.
- **Tomita commutation (T4)** for the two algebras $A(J')\bar\otimes A(J')$ on $H\hat\otimes H$ only.
- **Cuntz isometries (T7).** In $A(I)$, for one arc $I$ disjoint from $(-l,l)$, isometries $s_j$ with
  orthogonal ranges and $\sum_js_js_j^*=1$ strongly.
- **Diffeomorphism covariance (H9)** as `LocalImplementers` of §3.
- **Rotations (H10)** as `IsRotationCovariant` (already defined).
- **The replacement of complete rationality.** One hypothesis, *local rigidity of the line restriction*: every
  nonzero locally normal representation $\pi$ of the line restriction on a separable Hilbert space that is unitarily
  equivalent to the vacuum on the complement of each bounded interval contains a transportable localised
  endomorphism $\rho$ (an isometry $S$ with $\pi(a)S=S\rho(a)$) that has a conjugate: for every bounded interval
  $C$ an endomorphism $\eta$ localised in $C$ and an isometry $R$ with $\rho(\eta(a))R=Ra$. This is the conclusion
  of KLM Corollary 39 together with Proposition 50, Corollary 51 and rigidity, which is all that L76 §3 and L62 §2
  take from complete rationality. It does not mention the $\mu$-index or DHR statistics, so neither needs a Lean
  definition, and it puts the open point of doubt 10 (does Corollary 39 cover a reducible representation of
  infinite multiplicity) into the hypothesis, visibly. The trivial net satisfies it with $\rho=\eta=\mathrm{id}$.
  The note of the star then says: by KLM Corollary 39 the hypothesis holds for every completely rational net
  whose line restriction has the modular PCT property (4), and (4) follows from W1–W2 by `half-line-reflection`
  and Borchers (T18). Taken this way, `half-line-reflection` documents that bridge and is not a Lean input of the
  star; Borchers and Tomita then enter no Lean statement. The advisor may prefer the opposite cut (finite index as
  data, Corollary 39 as a hypothesis whose premises include (4)); it needs a Lean definition of the Jones index,
  which Mathlib does not have (several thousand lines).

## 6. Suggested order, if Layer B is started

1. `ForMathlib`: Hilbert tensor products and finite powers; normal maps and locally normal representations.
2. `two-copy-transition` (L38 (2) and $W_{x,r}$), with spatial split, T4 and `LocalImplementers` as hypotheses.
3. `pasted-representation` for one fixed partition, then `refinement-gates`.
4. Only then the probability layer: configuration spaces, Poisson laws, $L^2$ sections, `poisson-code`,
   `local-refinement-circuit`, `local-cut-lifts`.

Each of 2–4 is a module of upstream rows L38 and L39 (both reviewed); none is started without the advisor.
