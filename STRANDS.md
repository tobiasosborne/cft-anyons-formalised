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

**One subagent at a time, across all model classes (Tobias, 2026-12-18).** The advisor hands out one task, waits
for it to land, then hands out the next. The model for each task is the one with the most room under pace. The table
is the queue, not a set of parallel slots. Tobias allowed the Muse task to start next to the first Opus task.

There are no separate Lean reviews any more (Tobias, 2026-12-17). The orchestrator checks the statements and
merges. This needs no slot. The two reviews that were running when the rule changed finish and land.

| | Running | Next, in order |
|---|---|---|
| Opus | free. Claude was 1.5 points under pace at 19:49 on 2026-12-18. The next task starts when a provider is at least 2 points under pace | limits: the six E1 definitions in Lean (log-resolvent, strip-generator, strip-unitary, power-domain, smooth-domain, strip-system), from the design the advisor has read; then Sol reviews strip-generator and strip-system before anything builds on them. fusion: Lean of support-iteration. limits: proofs of strip-commutators, strip-words, strip-combinations and commutator-criterion (E1). |
| Sol | free. Codex was 0.9 points under pace at 19:49 on 2026-12-18, with its day nearly used. The Codex day starts at 05:00 UTC | modes: proofs of gevrey-profiles and gevrey-cutoff. All reviewed, none waived. Then Lean of both. limits: Lean of strip-generator-calculus, strip-transfer and strip-limits, after the definitions and their review |
| Neon | free. Two reviews so far, bottom-energies and ratio-bank-kernel (f4ace2e), each with all three planted errors found | Lamport reviews of elementary analysis and combinatorics, never of the category modules. Each review gets a control text with planted errors, and the orchestrator reads along |
| Muse | free. Its week was 1.4 points under pace at 20:00 on 2026-12-18, so nothing more until it has room. Its Lean of gevrey-norm-rules (1cc7e99), gevrey-bump-bound (76fbb1b) and ratio-bank-decay (90a1a32) took 30 to 45 minutes and 3 to 9 weekly points each. Good next tasks: Lean of the eight accepted filter modules of limits (R17, R18). Two Lamport reviews done (gevrey-norm-rules 54d955b, gevrey-bump-bound 464f854), each with all three planted errors found and no false finding | Lean of modules with an accepted proof and their lemmas in place, with a line limit in the brief. ratio-bank-unitary took 31 minutes. ratio-bank-phase took 3.5 hours, more than an hour of it to meet the line limit, and used a large part of a Muse session: check the Muse session window before a long task |

## carrier: finite selectors, clocks and spectral comparison

Goal of the strand: the finite part of the main line, up to L41 with the categorical input as hypotheses.

Tranche 1 is done (339a043): all 15 modules verified. It covers L8 §2 and its heat comparison, L10 §2, and the
scalar, unit-only part of L7, L14 §§2 and 3 and L15 §§1 and 2. The full rows are not proved.

Tranche 2, towards L10 §3, L14 §3 and L15:
1. heat for two nested gaps; 2. reducing sectors; 3. `clock-gap` with a spin factor; 8. L15 §3, removing the
offset multiplicity. These need no categorical input and come first. Then 4. the selector as an operator on the sum
over words (carrier owns it, the advisor sees its database entries first), 5. compressions to the one-mark kernel,
6. the coherent state and its idle replacement, 7. the scaling assembly. No constant may depend on a dimension.

Items 1, 2, 3 and 8 and the bottom energies of L8 are done: seven modules, all verified (8186689). The Lamport
review may be waived for a module that follows the argument of its source in at most 20 steps. Where the source
only states the result, the proof is reviewed. Item 4 is designed and approved (2026-12-18): the space is `PiLp 2 F` with one space per word, the
selector is the violation count plus one square per (word, site, move), and the categorical input is six groups of
hypotheses K1 to K6 with a bundle `ClockPathChart`, which exposes the spin factor so that no constant depends on a
dimension. Carrier writes the interfaces of eight modules: selector-sectors, selector-path, unit-clock-code,
selector-hopping, hopping-compression, program-compression, coherent-idle, selector-assembly. unit-clock-code proves
all hypotheses for the unit-only code, so the chain has an example. K1 to K6 are the target of the fusion strand for
the actual ring space.

The interfaces are on main as `open` (a257807), and the advisor checked the constants of selector-assembly against
L10 §3 and L14 §3. A ninth module, selector-unit-limit, takes the limit for the unit-only code. Proofs in this order:
1. selector-sectors, selector-hopping (with the definitions task in Lean); 2. hopping-compression,
program-compression, coherent-idle; 3. selector-path, unit-clock-code; 4. selector-assembly, selector-unit-limit.
All nine are verified (9bc8882): five proofs waived, four reviewed by Opus. K5 has one block per mark position, because in L10 (4) the program compresses to K only on the coherent
state; L14 has equal blocks.

Categorical input enters as visible hypotheses that the unit-only scalar code satisfies. Fusion proves them
later from A1 and L7 §§1 to 3. The compatibility condition of `clock-gap` is a named input at every use.

Still missing for L10, L14 and L15 as rows: K1 to K6 with the chart for the actual ring space, and the unitary
from its letter part onto the sum over words (fusion); a limit module for the actual code at the powers of L10,
like selector-unit-limit; the twist for the phase in L10 (5). No module covers L7 for a non-simple puncture.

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

From the first audit, with the next Lean task: the trivial local mode system as an `example` next to its
definition, and the local instance `LieRing.ofAssociativeRing` in every new file about brackets of operators.
L60 must not use `spectralSubspaceLE`, which misses the continuous spectrum.

## fusion: fusion rings, unitary fusion categories and punctured rings

Goal of the strand: the categorical kinematics that the lattice models use, up to the annular
representation A1 and A2 and the anyon banks W10.

Tranche 1: the abstract fusion ring with its Frobenius–Perron character, K2 and K3 (integrality), H1 and
H2 (half-E8 rules, no braiding), K10 (least generating site) at the level of fusion rings. In parallel the
Lean design of unitary fusion categories in `lean/CftAnyons/Defs/`, which the advisor approves before
anything depends on it. Once it is approved, A1, A2, W10, W18 and L7 §§1 to 3 come before K1, K10 and K12,
because the main line needs them.

From the first audit (`audits/2026-12-17.md`), before the main line uses A1 and A2 for concrete objects:
two standard pairings of the same objects give the same trace form; an endomorphism of a simple object of the
unitary centre is a scalar. Before more K rows: Frobenius–Perron dimensions exist for every fusion ring; the
fusion ring of a fusion category.

## Later

Finite-dimensional gaps (W28, W51), graph models (G1 to G8), the paired chain, cluster nets, the Haagerup
series (HJ, L). The last group rests on completely rational nets and enters with its literature inputs
as hypotheses.
