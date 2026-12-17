# Strands

The advisor owns this file. Each strand has one orchestrator (Opus 5.5) per tranche. `dag.md` has the
status of every module. Upstream labels refer to the register `research/README.md` of cft-anyons.

The upstream owner's guide `~/Projects/cft-anyons/notes/formalisation.md` (upstream commit d907147)
ranks the results, names the exact sections and reviews, and lists what must stay open. Read its rows
for your strand first. Its section "Conventions for new modules" is binding for new database entries.

**Main line.** A1, A2, W10, W18 and L7 give the categorical carrier. L8, L10, L14 and L15 give the finite
clock. With L38 to L40 they meet in L41, then L42 and L57 recover the local algebras and physical time.
HJ18 is the target. The free-fermion line (W42 to W24) and the Virasoro criteria (R, E) are separate
branches with fewer or no external inputs.

Rules for all strands.

- **Slow running (Tobias, 2026-12-17).** Work already running finishes and lands. Nothing new starts until
  the advisor gives your strand a slot.
- **One slot per model class, for the whole project**: one Opus worker, one Sol worker, one Gemini Neon,
  one Muse Wonder Full at any time. The advisor hands out the slots. A slot covers one task. When that task has
  landed, report in a few lines and name your next ready task. Orchestrators do not count as workers, so
  they only integrate and otherwise stay idle. They do no proofs or reviews themselves.
- Stay at or under pace on Claude and Codex. Run `scripts/pace.py` before every start, and start nothing on a
  provider that is at or over pace. cft-anyons shares the quota. Codex may burn at most 15 weekly points per day:
  `scripts/pace.py --codex-start 2026-12-17T05:40:54+00:00 26` shows today's burn.
- A tranche ends when its modules are `verified` or `rejected`, or when nothing can proceed.
  End with a report. The advisor starts the next tranche.
- Take rows in the given order, but never hold a ready module back for a slower one.
- Only rows marked `reviewed` upstream. A row marked conditional keeps its condition as an input.

## Slots and queue

Finished Lean branches get their review first, because nothing can build on them before that.

| | Running | Next, in order |
|---|---|---|
| Opus | free, held until the Claude quota reading is fresh | modes: Lean review of `t3/formalize-fock-dgamma-band-transfer`. carrier: Lean review of `t3/implement-low-band-heat`, `t3/formalize-clock-words-lean` and `t3/coherent-mark-gap-proofs` in one task. modes: Lean of ratio-bank-unitary, ratio-bank-routing and wedge-pairs. fusion: review of ring-locality, lattice-annulus and annulus-heat, then the Lean of A2, then Lean of support-iteration. limits: Lean review of `t3/formalize-four-lean-modules`, then the review of E1. modes: review of ratio-bank-phase |
| Sol | limits: proofs of strip-generator-calculus, strip-transfer, strip-limits (E1) | modes: proofs of bank-layout, ratio-bank-line, ratio-bank-kernel (W43). carrier: Lean of hardcore-ring-bound and hardcore-hopping, first once fock-dgamma is merged. limits: Lean of R3 and A3 |
| Neon | free | Lamport reviews of elementary analysis and combinatorics, never of the category modules. Each review gets a control text with planted errors, and the orchestrator reads along |
| Muse | modes: Lean review of `t3/formalize-fock-dgamma-band-transfer`, a trial | depends on the trial |

## carrier: finite selectors, clocks and spectral comparison

Goal of the strand: the finite part of the main line, up to L41 with the categorical input as hypotheses.

Tranche 1: L8 §2 equation (3) first, the dimension-independent comparison of a perturbed low band, then
the heat comparison of L8 as its own module. L10 §2, the hard-core hopping bound in each mark count. The
scalar, unit-only part of L7, L14 §§2 and 3 and L15 §§1 and 2 (legal words, path kernel and gap, the sweep,
sparse prefixes). No constant may depend on a dimension.

## modes: one-particle waves, banks and Fock space

Goal of the strand: the even Dirac net as the limit of the free hopping chain (W23, W25, W24), then the
paired chain (W31, W36).

Tranche 1: the second-quantisation functor (the category-free part of W10: `V_S` on exterior powers,
functoriality by Cauchy–Binet, isometry, contraction, direct sums), W9 (completing an anchored isometry
to a local bank), W42 items 1 to 5 (the bank of any ratio), W43 first part, W11 one-particle statements.

## limits: criteria for scaling limits and the Virasoro algebra

Goal of the strand: the abstract route from local densities to two commuting Virasoro actions and
their integration (R1, E1, R8 to R13), with every analytic hypothesis explicit.

Tranche 1: R1 and R1′ (Virasoro from Ward identities and locality), R17 and R18 (zeros of energy filters),
R3 (range obstruction), E1 (generators from strip limits), A3 and A4 (annular certification), D1 and D2
(concentration of raw weights). Then L60 and L65, which need no net input.

## fusion: fusion rings, unitary fusion categories and punctured rings

Goal of the strand: the categorical kinematics that the lattice models use, up to the annular
representation A1 and A2 and the anyon banks W10.

Tranche 1: the abstract fusion ring with its Frobenius–Perron character, K2 and K3 (integrality), H1 and
H2 (half-E8 rules, no braiding), K10 (least generating site) at the level of fusion rings. In parallel the
Lean design of unitary fusion categories in `lean/CftAnyons/Defs/`, which the advisor approves before
anything depends on it. Once it is approved, A1, A2, W10, W18 and L7 §§1 to 3 come before K1, K10 and K12,
because the main line needs them.

## Later

Finite-dimensional gaps (W28, W51), graph models (G1 to G8), the paired chain, cluster nets, the Haagerup
series (HJ, L). The last group rests on completely rational nets and enters with its literature inputs
as hypotheses.
