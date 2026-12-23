# Strands

The advisor owns this file. Opus orchestrators run tranches in waves, see the rules below. `dag.md` has the
status of every module. Upstream labels refer to the register `research/README.md` of cft-anyons.

The upstream owner's guide `~/Projects/cft-anyons/notes/formalisation.md` (upstream commit d907147)
ranks the results, names the exact sections and reviews, and lists what must stay open. Read its rows
for your strand first. Its section "Conventions for new modules" is binding for new database entries.

**Main line.** A1, A2, W10, W18 and L7 give the categorical carrier. L8, L10, L14 and L15 give the finite
clock. With L38 to L40 they meet in L41, then L42 and L57 recover the local algebras and physical time.
HJ18 is the target. The free-fermion line (W42 to W24) and the Virasoro criteria (R, E) are separate
branches with fewer or no external inputs.

Rules for all strands.

- **North star (Tobias, 2026-12-21).** The uniform inverse theorem, L94. `roadmap.toml` lists what it needs. Work on
  that list comes first; the other lines continue only where a module is already in flight.
- **Waves of orchestrators (Tobias, 2026-12-21).** The advisor starts Opus orchestrators in waves. Each has one
  tranche and a number of worker slots, both named in its task, and it checks statements, merges and lands itself.
  This replaces the rule of two subagents for the whole project (2026-12-19) and the running without orchestrators.
- **Quota (Tobias, 2026-12-22, evening).** Claude has double quota and a reset in hand, to be used before Christmas. The weekly
  pace is no limit. Read `python3 scripts/pace.py` before a dispatch and look at the used share only. Up to 90 per cent of the
  week: go on. From 90: finish what runs, start only short work. From 97: no new worker, land and push what is complete, stop.
  `pace.py` reads a cache that can be hours old: mind its "checked … ago". The advisor reads the live number and writes to all orchestrators at 90 and at 97.
  The advisor tells Tobias at 85, since only Tobias can use the reset. All subagents are Claude Opus 5.6, high or xhigh.
  On 2026-12-23 Tobias wants the quota used up the same day and allows Opus 5.6 only, also for reviews. The thresholds 85, 90 and 97 stay.
- **Crashes.** The machine went down on 2026-12-22. Every worker commits on its branch at least every half hour, also unfinished
  work with a message that says so, and the orchestrator pushes the branch when a worker reports.
- A tranche ends when its modules are `verified` or `rejected`, or when nothing can proceed.
- Take rows in the given order, but never hold a ready module back for a slower one.
- Only rows marked `reviewed` upstream. A row marked conditional keeps its condition as an input.
- There are no separate Lean reviews (Tobias, 2026-12-17). Whoever merges checks the statements.

## Machine

Since 2026-12-19 the work runs on Spiral (WSL). The shared Mathlib `~/.cache/aipm-lean/packages-v4.36.0` was
created there by `lake exe cache get` through `lean/scripts/lake.sh`, after linking it as `setup-worktree.sh`
does. The full gate takes about eight minutes. A Lean worker may copy `lean/.lake/build` of the main checkout
into its worktree to skip the first build.

## Queue

**2026-12-23, wound down in the afternoon (Tobias: start no new work, land and merge what is in flight).** Nothing runs. This is the state to go on from; the entries below it are older.

*Verified on 2026-12-23. The advisor printed the axioms of the headlines of T, G10 and G12 to G18 on main: propext, Classical.choice, Quot.sound only.*
- **The common vacuum theorem in its final form** (`uniform-inverse-finite-index`, aef134e2). It asks four things of a chiral net: unique vacuum, diffeomorphism
  covariance, finite two-interval index for one pair of arcs, trace-class heat. Haag duality (G14), the split property (G15) and strong additivity (G18) are proved.
  The same for finitely many supplied sectors, matched with punctures by their twists only. *index* did not test the two forms with sectors on a net.
- T and its fermion example, the goals G9 to G15, G17 stage 1, G18, and G16 stage 1 (`critical-ising-chain`: the heat of the critical Ising spin chain).

*Where to go on. Read the named file first; it has the state, the branch and the order of the modules.*

| Goal | State | Next step | File |
|---|---|---|---|
| G17, periodic sectors of n fermions | nine modules accepted on paper, statements in Lean on `t3/ramond-multiplet` | three Lean provers, table in the brief | `briefs/g17-multiplet-sectors.md` |
| G20, complete list of sectors | three drafts on main, one on `t3/defect-endomorphism-bound`, none reviewed; the reader proved module 2 and two counts in Lean (`t3/sector-list-bound`) | one review each for modules 1, 2, 4, then Lean; n = 1 first. The advisor confirmed the repaired statements of modules 5, 6 and 8 | `audits/2026-12-23-complete-sector-list-plan.md` §8 |
| G19, category of sectors | `sector-conjugate`, `sector-category` accepted on paper; `sector-subobject` waits for G20 module 1 | `sector-conjugate` in Lean, about 600 lines | `audits/2026-12-23-sector-category-plan.md` §9 |
| G22, full nets | plan read twice, no blocker | definitions in Lean, then modules 1 to 4 (Haag duality at time zero); module 11 is mostly a renaming, start from `briefs/g22-experiments/`. The advisor agrees with *fock*'s proposal to split off the operator parts of modules 2 and 6 | `audits/2026-12-23-full-nets-plan.md` |
| G16, Ising chain, stage 2 | `periodic-sampled-fields` accepted on paper, three modules open | its Lean proof, then `ising-chain-local-limit` | `audits/2026-12-23-ising-chain-plan.md` |
| G8, static Hamiltonians | see the brief | see the brief | `briefs/g8-static.md` |
| G21, central charge | plan and statements by one author, read by nobody else; `t3/central-charge` | a fresh reader, then six decisions of the advisor | `audits/2026-12-23-central-charge-plan.md`, `briefs/g21-reader.md` |

*Also open:* a second audit of the many new modules (the last one is `audits/2026-12-23-library.md`, before G15 and G18); the clean-up of double private lemmas;
one pair of arcs gives all pairs without diffeomorphisms (`audits/2026-12-23-sector-conjugates-review.md`, F1 (b)).

*Lessons.* (1) A sentence about a model is checked against the definitions, not against another review: a false one on the local terms of G8 passed the advisor.
(2) When an example is restated, compare its clauses with the verified one: G20 lost the three that tie the heats to the rotations. (3) Before the gate, look for lemma names
that exist on main already; only the build of the whole library shows a clash.

*Worktrees.* Tobias allowed on 2026-12-23 to delete an untracked `.claude/` in a merged worktree if it is identical to that of the main checkout. Never without the comparison.

State at 09:11 on 2026-12-21: the L94 line is planned and wave 2 runs. `briefs/l94.md` is the plan: the target in
three theorems that compose (a net has a cyclic vector code; a code gives a finite spin tower; a tower and an
admissible site give the rings and the limits), eleven rulings, the interface definitions with their owners, and
the tranches. `roadmap.toml` has 44 items with 51 planned modules; the dashboard shows it with the upstream
register (6 items done, 10 in part, 28 missing). The merge scripts hold one lock from the last merge of main into a
branch to the landing, so several orchestrators can merge. The upstream owner has not answered the questions of the
morning; it now has our findings (the trivial site satisfies the neutral statement, ten literature inputs without a
reference, the open reading of KLM Corollary 39, the hypothesis on cylinder time in L94 ⟨1⟩5) and four questions.

Wave 2 (started 09:11), four Opus orchestrators with two worker slots each, workers GPT-6.2 Sol:

| Tranche | Database files | First modules |
|---|---|---|
| finite-spins | `finite-spins.toml` | `spin-energy`, `covariant-polar-code`, the L40 layer; the definitions `cyclic-vector-code` and `finite-spin-tower` |
| unit-code | `unit-code.toml` | `single-offset-program`, `unused-sector`, `sparse-selector-limit`; the admissible site; the unit code on the ring |
| bank | `bank.toml` | `dual-half-braiding`; the algebra of natural families; W18 items 2, 4, 5, 7 |
| nets | `circle-nets.toml`, truths `nets.toml` | `CircleNet` and its predicates; `half-line-reflection`, `vacuum-from-conjugate`; the truths; `cylinder-geometry` |
| limit | `vacuum-limit.toml` | `observable-limit-irreducible`, `vacuum-gns`, `bare-rotation-limit`, `concrete-time-resolution`; a local observable tower and `eventual-support-algebra` |

Each shared definition comes to the advisor before a module rests on it, is read once independently, and is ruled
on. Next waves: *assembly* (L41, the lattice half, the star) when the interfaces are ruled on; Layer B (L38, L39)
after the design note of the tranche nets.

09:15: wave 1 is finished. refinement-complex, refinement-cohomology and spectral-multiplier are verified (Lean by
Sol, statements checked by the orchestrator, gate at 516 outputs), so 155 modules are verified and
`briefs/lean-drafts.md` holds no draft. The tranche *limit* started in its place. The first shared definitions,
`CircleNet` with its predicates and `cell-arc` (271c6fe), are with an independent reviewer
(`audits/2026-12-21-circle-net.md`).

09:29: rulings so far. (1) `CircleNet`, its predicates, `cell-arc` and `compactly-inside`: accepted with the changes
of the review; one Lean worker writes them with an example for every predicate. (2) `unit-copies`,
`central-vacancy`, `unit-site`: accepted (`audits/2026-12-21-unit-site.md`); the review found three errors of our
lattice reading, none of the source, and they are listed at the top of `briefs/l94-lattice.md`. (3) Complete
rationality enters as one hypothesis on the supplied net, local rigidity of the line restriction (the conclusion
of KLM Corollary 39 with Proposition 50, Corollary 51 and conjugates, with transportability of the conjugate);
`half-line-reflection` is verified as the Lean half of the bridge to modular PCT and is not an input of the core
star. (4) The truths of the tranche nets: 16 blessed, 1 candidate; every one of the ten inputs without a reference
upstream now has a source. (5) Layer B: the design note `briefs/l94-layer-b.md` is in; only its first step, the
Hilbert tensor product and normal maps as general theory, is authorised. Pending: the bank tranche's algebra of
natural families (`audits/2026-12-21-bank-definitions.md`, review running).

09:40: rulings, continued. (6) The bank definitions (punctures with a standard pairing, the ℓ² sum over punctures,
the star algebra of natural families, arc subalgebras, gathering and the transports, the site as a hypothesis):
accepted with all changes of `audits/2026-12-21-bank-definitions.md`. Three were errors of the draft: both rotations
must use the bank's standard pairing (an arbitrary pairing rescales the norm), the cut needs p ≤ M or the lifted
count, and `Defs/` may not import `Results/`, so the definition imposes its equations on T and T† and the simpler
characterisations go to a rules file. One Lean worker writes the definitions, then the three bank modules follow.
Pending, each with an independent review running: the five definitions of local rigidity
(`audits/2026-12-21-local-rigidity.md`; the advisor's reading found that the drafted normality field is
norm-to-strong continuity, which is empty, and the entry's strong-to-strong form is the intended one) and the local
observable tower of the tranche limit (`audits/2026-12-21-local-tower.md`; eventual angular locality as the field
instead of summable collars is the advisor's provisional view). Merged since 09:29: `CircleNet` with `cell-arc`
(5f02d11), `half-line-reflection` and `vacuum-from-conjugate` (dbdd7e7), `single-offset-program` (4ced133),
`dual-half-braiding` (fd58307). Modules: 157 verified, 14 accepted, 4 draft, 0 prose, 9 open.

09:49: rulings, continued. (7) Local rigidity of the line restriction, the one hypothesis that replaces complete
rationality: accepted with the changes of `audits/2026-12-21-local-rigidity.md`. Normality is strong-to-strong
continuity on bounded parts, stated once as `normal-map` (the draft had the norm topology on the source, which every
`*`-homomorphism satisfies). The predicate quantifies over maps on the vacuum space only, without a second space, a
universe restriction or a separability clause; a derived rule serves a representation on any space. The single-map
form of a locally normal representation is for directed families of arcs only: for all arcs of the circle it would
force agreement on the commutant of a two-interval algebra, which a non-trivial sector does not have; the pasted
representation of L38 §3 will need a family-indexed notion. The entry lists the steps of the derivation from KLM
that no blessed truth states. (8) The local observable tower: accepted with the changes of
`audits/2026-12-21-local-tower.md`. Eventual angular locality is the field; the review checked that no use of F2 in
L42 §3 and L57 needs a rate, and derived the two inclusions (5) from the fields on paper. (9) The cylinder
definitions (deck transformations, double cones, time-zero diamonds, causal complement, lifted Möbius maps):
accepted (`audits/2026-12-21-cylinder-geometry.md`, no finding of grade A); the hypothesis of ruling 10 must speak
about the lifted pair, since at one full turn the diagonal pair is a time translation and the spatial pair a deck
transformation. (10) Layer B step 1, the Hilbert tensor product as the completion of Mathlib's algebraic one with
finite powers behind product vectors and placement maps: design accepted; named definitions go under `Defs/`, one
worker builds it. (11) Three database entries changed by the advisor at the request of finite-spins (552f846):
`operator-exponential` for bounded operators on a Hilbert space and `energy-band` stated totally, both as their
Lean declarations always were, so no module is reopened; the truth `mathlib-selfadjoint-spectrum` gains
`IsSelfAdjoint.coe_mem_spectrum_complex`, read in the pinned source. Pending: the interface of the three theorems
(`net-dynamics`, `cyclic-vector-code`, `finite-spin-tower` with the bin definitions, 8eb7832), review running
(`audits/2026-12-21-finite-spin-interfaces.md`). The assembly tranche starts when it is ruled on.

10:00: every interface of the L94 line is ruled on. (12) Bins, circuits, `net-dynamics`, `cyclic-vector-code` and
`finite-spin-tower`: accepted with the changes of `audits/2026-12-21-finite-spin-interfaces.md`. The review compared
every field with L39 and L40 and with what L41, L42 and L57 consume, and checked the signs on a two-level plane-wave
tower (right shift `e^{+2πi/n}`, real time `+itK`). Changes: the prose of `net-dynamics` loses the Casimir shift
(the generator has vacuum energy zero); `depth` and `width` become fields instead of 16 and 14; the bin rules and
the isometry of every circuit are proved with the definitions; the plane-wave tower becomes a Lean example. No new
fields: commutation of the cutoffs with all rotations and with the heat are outputs of `finite-spin-tower-exists`,
and the schedule with the repadding for L57 §4 belongs to the assembly. `briefs/l94.md` has the table of rulings
and nine notes for the assembly, collected from the seven reports. The assembly tranche is not started: Claude is
on pace, and its first modules need the definitions of the other tranches in Lean on main.

10:15: the build queue was the bottleneck (advisor). A merge held the landing lock for a quarter of an hour, and
every landing timed out behind it, because the merge gate, every worker's `check.sh` and every statement check
queued for one reserved slot while the four general slots were idle; the caps dated from the rule of two
subagents. Now: six worker slots, three for the short elaborations of orchestrators, one for the holder of the
landing lock with eight threads (`lean/scripts/lake.sh`, `check.sh`), and the slice at 24 cores and 34 GB
(`lean/infra/cftaf-lean.slice`; the machine has 64 cores and 62 GB, and was at load 5). The queued calls were let
through by hand. Worktrees older than this entry keep the old scripts until they take the two files from main.

10:25: the assembly modules go to the orchestrators that hold their sources, one at a time, instead of a sixth
orchestrator (advisor; Claude is on pace, Codex far behind it). So far: `bank-locality` (W18 4, 5) and an
arc-algebra module (W18 7) to *bank*; `all-puncture-lower-bound` (L42 §2) to *limit*. Planned: `neutral-ring-heat`,
`refinement-step` and `lattice-vector-tower` to *unit-code* after its chart modules; `angular-collars` after the
arc-algebra module; `lattice-time-width` after `neutral-ring-heat`. A fresh orchestrator takes
`lattice-vacuum-limit`, `cylinder-generation` and the star when these are verified and a tranche has ended. On
main since the last entry: the bank definitions (ac885cb), the local observable tower with a non-scalar example
(8943069), and `site-existence`, `line-interval-duality`, the five K4 modules, nine modules of finite-spins and
seven of limit verified. Modules: 179 verified, 10 accepted, 0 draft, 11 open.

10:36: every interface definition of the line is in Lean on main except the Hilbert tensor powers: the bins, circuits,
`NetDynamics`, `CyclicVectorCode` and `FiniteSpinTower` (14a6588, examples without `sorry`), local rigidity
(37e07b9), the local observable tower (8943069), the bank (ac885cb), the cylinder (b9ff960), the unit site. Lean
corrected two things on the way: the compression rule for supported operators holds through the chart of the
sub-alphabet, not for `Q O Q` on the full space (finite-spins), and `tensor-place` needs a complete space (nets).
`finite-spin-tower-exists` has its interface with four helpers; it also concludes that the cutoffs commute with
every rotation and with the heat and that `n k ^ 2 ≤ c k`. `single-cell-transport` and `mobius-lift` are verified.
Still owed by finite-spins, not blocking: the two-level plane-wave tower as a Lean example. Modules:
186 verified, 5 accepted, 0 draft, 15 open.

10:38: **wind-down for quota (advisor).** Claude weekly went from 79% at 09:26 to 83% and is 1.1 points ahead of
pace; five Opus orchestrators burn about five times the pace (the line rises 0.56 points an hour until the reset on
2026-12-22 at 17:00). Codex is at 12%, 3.5 points behind its pace. Bank, unit-code, limit and nets dispatch nothing
new, finish what is in flight through the merge or the landing, send five lines and stop. Finite-spins continues
alone on `finite-spin-tower-exists` and its four helpers, which completes the second of the three theorems. The
tranches resume in the order bank, unit-code, limit, nets as the pace allows, at the latest after the reset. Asked
of Tobias: whether Sol may orchestrate while Claude is at pace.

10:59: the four tranches have stopped; 189 verified, 12 accepted, 3 draft, 2 open. Claude 83%, 0.9 points ahead of
pace. Where each resumes:
- *finite-spins* (running): `alphabet-chart`, `local-gate-approximation`, `pair-step-approximation`,
  `finite-circuit-approximation` and `finite-spin-tower-exists` are accepted; their Lean is next. Owed later: the
  plane-wave tower as a Lean example.
- *bank*: `bank-cut-independence` is being merged (two verified inputs added to its interface by ruling, statement
  unchanged); `bank-embedding` accepted, Lean not started; `natural-arc-algebra` draft, no review; `bank-locality`
  has an interface only.
- *unit-code*: `unit-chart`, `neutral-chart-bridge`, `unit-spin-lift` accepted, Lean not started (the five
  sparse-clock definitions go first); then `neutral-ring-heat`, `refinement-step`, `lattice-vector-tower`.
- *limit*: all nine modules of L42 §§1–3 and L57 §4 verified; `all-puncture-lower-bound` is a draft and needs its
  review (hypotheses against the lattice Hamiltonian), then Lean.
- *nets*: `arc-lifts` and `cylinder-geometry` accepted, Lean not started; `normal-extension` draft, no review, then
  `single-cell-transport` takes it as input. Layer B step 1 is done: the Hilbert tensor product and its powers are
  on main (9bceb8d, 05890af). Steps 2 to 4 wait for the advisor.
For the weekly audit: `BankGathering.lean` sets `backward.isDefEq.respectTransparency.types false` for the whole
file, with a comment; the gate allows it.

11:17: **the second theorem of the line is verified.** `finite-spin-tower-exists` (a945f21): a cyclic vector code of
a net with the dynamics `NetDynamics` gives a `FiniteSpinTower` with the code's `n`, depth and width, whose cutoffs
commute with every rotation and with the heat and whose penalties satisfy `n k ^ 2 ≤ c k`. All fourteen modules of
finite-spins are verified; its orchestrator has ended. No orchestrator is running. Claude 83%, 0.7 points ahead of
pace; the bank tranche resumes when the line has caught up. `bank-cut-independence` is verified (3786371). For the
weekly audit, from the report of finite-spins: unused hypotheses kept in accepted interfaces (two fields of
`NetDynamics`; completeness in `shift_comp_chart`; countability in the gate and pair steps; two isometry
hypotheses of the pair step), and two helper files import `Defs/HilbertTensor` without listing its entries as
inputs.

12:35: the bank tranche runs again, as the only orchestrator. Claude weekly is at 83.0% and on pace (0.1 points
behind at 12:33). Its order: Lean of `bank-embedding`; the review and Lean of `natural-arc-algebra`; the paper proof,
review and Lean of `bank-locality`; then `angular-collars`. All its workers are GPT-6.2 Sol, it acts only on
completions, and it stops dispatching when Claude is more than 0.5 points ahead of pace. The other tranches follow
one at a time in the order unit-code, limit, nets.

12:36: correction to 12:35, and a changed rule (advisor). The meter shows whole percents: Claude went to 84% a
minute after the reading "on pace", which is 0.9 points ahead, and the bank orchestrator rightly dispatched nothing.
A Sol worker costs no Claude while it runs and Codex is 3.7 points behind pace. So the four orchestrators with open
work each took one turn only to dispatch Sol workers, and they handle a completion only when the live Claude line is
at most 0.5 points ahead (nets: not ahead at all); otherwise they send one line "waiting" and the advisor gives the
go. Priority for Claude: unit-code (the critical path of the first theorem), bank, limit, nets. In flight:

| Tranche | Sol workers dispatched at 12:36 |
|---|---|
| unit-code | Lean of the five sparse-clock definitions with `unit-chart`; Lean of `neutral-chart-bridge` and `unit-spin-lift`; paper proof of `neutral-ring-heat` if its interface is written |
| bank | Lean of `bank-embedding`; review of `natural-arc-algebra`; paper proof of `bank-locality` |
| limit | review of `all-puncture-lower-bound` with the two conditions of its cut |
| nets | Lean of `arc-lifts` and `cylinder-geometry`; review of `normal-extension` |

12:46: the pace rule as it now stands (advisor). The meter flips between 83% and 84%, so the gap is known to half a
point at best, and the live tool answers 429 when several agents call it; orchestrators read the cache through
`scripts/pace.py`. Two classes of handling. Cheap steps that put Sol work in flight (accepting after a review with
minors and nits only, one repair order, dispatching a reviewer or a Lean worker, a missing input added to an accepted
interface with no statement changed) run while Claude is at most 1.5 points ahead. Statement checks, merges and new
interfaces run while it is at most 0.5 ahead (nets: not ahead). Standing approval: an accepted interface gains an
input when its Lean file must import a module the interface lacks, statements unchanged, one line to the advisor
afterwards; used so far for `bank-embedding` (`ring-locality.adjoint`) and `natural-arc-algebra`
(`spherical-trace.cyclic`, 5da9e2e). Reviews: `natural-arc-algebra` ACCEPT with one nit, accepted (33bb5c5);
`normal-extension` ACCEPT. Lean branches back within ten minutes and cleared for the statement check and merge:
`t3/natural-arc-algebra` (3dff869) and `t3/formalize-neutral-spin-lift` (c07358b, `neutral-chart-bridge` and
`unit-spin-lift`). The times 12:45 in my messages to the orchestrators were 12:36.

13:08: **wound up at the request of Tobias.** Everything in flight is landed and pushed; no orchestrator and no
worker runs. 205 modules are verified and 2 are open (`angular-collars`, `smeared-products`). Verified since 12:36,
all with Lean by GPT-6.2 Sol and the statement check of the orchestrator: `neutral-chart-bridge` and `unit-spin-lift`
(ad2b726), `unit-chart` with the five sparse-clock definitions (5075769), `natural-arc-algebra` (8ff527d),
`bank-embedding` and `bank-locality` (75186d2), `all-puncture-lower-bound` (fff7238), `normal-extension` (eca2275),
`arc-lifts` and `cylinder-geometry` (1ab9605). Every module that the four tranches had opened is verified. Claude
84%, 0.6 points ahead of pace on the whole-percent meter; Codex 14%, 3.0 behind.

Where each line resumes:

| Tranche | Next |
|---|---|
| unit-code (critical path of theorem 1) | The proposal `modules/neutral-ring-heat/proposal.md` (40b4b94; Lean draft `scratch/unit-code/NeutralRingHeat.lean`): the clock gates, H_k, C_k, the group spin lift, 14 statements in four groups. It needs one independent review and the ruling of the advisor before any interface rests on it; the review started at 12:58 was cancelled at the wind-up and starts again (its task is in the advisor thread). The proposal names the equality of the local ring operators with the word-space selector as open. Then the interfaces, provers and Lean; then `refinement-step` and `lattice-vector-tower`. |
| bank | `angular-collars` is landed open (8cad780) with an interface and an 8-step paper proof by a Sol design worker, neither checked nor reviewed. The orchestrator checks the interface, the advisor rules on the proposed entry `ArcUnitaryLayers`, then review, acceptance and Lean. |
| limit | `lattice-time-width`, after `neutral-ring-heat`. The truths `mathlib-exp-series-calculus` and `mathlib-real-derivative-rules` (340145d) are registered and not yet inputs of `all-puncture-lower-bound`: add them and accept again, statement unchanged. |
| nets | The design of Layer B step 2 was cancelled half-way: four Lean drafts and four notes under `scratch/nets/layer-b-step2/`, unreviewed, compilation unconfirmed. Finish or check them, one independent read, ruling; then the interface of `two-copy-transition` and `reference-vacuum-copy`. Steps 3 and 4 stay closed. |
| finite-spins | The two-level plane-wave tower as a Lean example. |

Then a fresh orchestrator for `lattice-vacuum-limit`, `cylinder-generation` and the star. For the weekly audit:
`BankGathering`, `BankEmbedding` and `BankLocality` set `backward.isDefEq.respectTransparency.types false` for the
whole file; `unit-chart` disables two linters for its theorem; `netCayley_symm_exp` moved from `Defs/CellArc` into the
file of `arc-lifts`. Working pattern of the last half hour, to keep: interfaces drafted by a Sol design worker and
checked by the orchestrator, Lean by Sol, the orchestrator only judges, checks statements and merges. Lean proofs of
modules this size came back within ten minutes, so the Claude pace line, not the provers, set the speed. Open
question to Tobias: whether GPT-6.2 Sol may orchestrate tranches while Claude is at pace.

**2026-12-22, 08:15: wave 3 (Tobias: only Claude Opus 5.6 workers, until Claude is at pace, then stop).** Every
orchestrator, prover, reviewer and Lean worker is Claude Opus 5.6; no Sol, Muse, Gemini or Astra today. Claude weekly
was at 85% used and 94.8% elapsed at the start. The window resets at 17:00, so nothing runs past that.

Pace rule for today, on the Claude weekly gap of `scripts/pace.py`. More than 3 points under pace: work freely within
your slots. Between 3 and 1.5 under: start only what finishes a module already in Lean or in review. Less than 1.5
under: dispatch nothing, land what is finished, leave the rest `open`, `draft` or `accepted`, report and stop.

| Tranche | Slots | Database files | Work, in order |
|---|---|---|---|
| clock | 2 | `unit-code.toml` | `neutral-ring-schedule` and `neutral-spin-heat-bound` at once; the other groups of the `neutral-ring-heat` proposal after its review and ruling |
| bank | 2 | `bank.toml` | `angular-collars`, then the interface of `refinement-step` |
| nets | 2 | `circle-nets.toml`, truths `nets.toml` | Layer B step 2: the five definitions (review, ruling), `two-copy-transition`, the diffeomorphisms of `d4.md`. Steps 3 and 4 stay closed |
| cylinder | 2 | `cylinder.toml` (new) | the net on the cylinder with its hypotheses (review, ruling), `cylinder-generation` |
| audit | 0 | none | the weekly audit, `audits/2026-12-22.md` |

A definition that another tranche will use, or that states a hypothesis on the supplied net, still gets one independent
review and the ruling of the advisor before a module rests on it. The orchestrator starts that review itself and sends
the advisor the report with its recommendation. The two standing approvals of 2026-12-21 hold.

08:29: rulings of the day (advisor). (1) Layer B step 2 (`audits/2026-12-22-two-copy-transition.md`): accepted with both
changes. The supplied phase lift is replaced by projective continuity along jointly smooth finite-dimensional families
(D0), a consequence of the hypothesis of the source, on paper; the measurable phases are then proved and T5 is not
needed. The spatial split loses the clause on the complement, which follows. Modules: `circle-dilations`,
`two-copy-transition` (base, middle_agrees), `two-copy-family`. No non-trivial net has been checked against all
hypotheses together. (2) The weekly audit (`audits/2026-12-22.md`): no A, four B, five C. B1, nothing carries the clock
modules on the ring of blocks to the bank modules on the ring of sites: `ring-of-blocks` (clock), and the dual of a
block is always the nested solution. B2, the Hilbert limit space is a hypothesis everywhere and constructed nowhere:
`hilbert-direct-limit` (clock). B3, the stage algebra is too slow inside `StageTower.Observables`: an irreducible form is
settled in the design of `refinement-step` (bank), which also gets the isometry of vacancy insertion (C4). B4, every net
example is trivial, and on paper no finite-dimensional net but the trivial one satisfies all predicates: the plane-wave
tower gets priority (cylinder). C3 is repaired: `pair-step-approximation` and `local-gate-approximation` list
`hilbert-tensor`, statements unchanged. C1 and C2 wait for the next change of the files concerned.

08:32: rulings, continued (advisor). (3) The net on the cylinder (`audits/2026-12-22-cylinder-net.md`): accepted as on main.
B(I) = A(O_I) is a definition, every hypothesis is in the source or weaker, additivity over small arcs is derived. The
light translations of L76 §1 have no definition yet. In finite dimension every covariant net on the cylinder is constant
(on paper), so the indicator net on L²(ℝ) becomes an example module after `cylinder-generation`. (4) The Hamiltonian on
the ring (`audits/2026-12-22-neutral-ring-heat.md`): accepted with all changes. H is defined at every puncture as a sum
of arc operators on one and two blocks, the neutral one is its value at the unit, the theorem gets the band output that
`lattice-time-width` needs, and the tranche splits into `clock-word-matrix`, `ring-clock-local`, `ring-clock-transport`,
`neutral-ring-idle`, `neutral-ring-unused`, `sparse-word-limit`, `neutral-ring-heat`, `neutral-ring-spin-action` and
`ring-clock-family`. The equality of the word-space selector with the local ring operators holds in the ten cases
computed (N = 2, 3, 4) and is not proved. The tranche clock has four slots now.

08:46: Layer B step 2 is verified (advisor): `circle-dilations` (462d34d), `two-copy-transition` (d8700dc), `two-copy-base`
(99886cf), `two-copy-family` (15f4532). Step 3 is open for one fixed partition: the design of `pasted-representation`,
with a locally normal representation as a compatible family over arcs (one review, then a ruling), and
`circle-fragmentation` as general geometry. Step 4 stays closed. 217 modules are verified.

08:49: ruling (advisor), refinement-step (`audits/2026-12-22-refinement-step.md`): accepted with all changes, nine entries, ten
modules. The towers use an irreducible stage algebra with a star isomorphism to the natural families, so no verified
module changes (audit B3). The abstract interface "isometry, rotation, spin action" to the clock does not suffice: the
word without a mark has all three and the pair step carries it off the range of the next comparison. Needed is the
equation C_k = groupCode g_k (markWave n_k R_k) after regrouping blocks to sites; `lattice-vector-tower` owns it, and the
tranche bank owns that module. Thirteen helper statements of the design are not proved yet. `angular-collars` and
`collar-arithmetic` are verified (2484f3b).

08:55: standing subagent rule and `cylinder` tranche complete (advisor).
- **Standing rule (Tobias, 2026-12-22):** no Gemini or Codex subagents from now on; Claude subagents only (Claude Opus
  5.6). Updated `AGENTS.md`, `STRANDS.md` and `briefs/orchestrator.md`. All running orchestrators and workers were
  already Claude Opus 5.6.
- **Tranche `cylinder` finished (`8d41c87`):** `fine-arc-generation`, `fine-cone-cells`, `cylinder-generation`
  (L94 ⟨1⟩5) and `indicator-cylinder-net` are verified (687 outputs in the gate), and the plane-wave tower example
  (`PlaneWaveTower.lean`, `d515871`) is merged. All definitions of `db/definitions/cylinder.toml` are in Lean
  (`Defs/DoubleCone`, `CylinderNet`, `ChiralCylinderNet`), and `ProperArc.turnArc_of_cut` is public in `Defs/CellArc`.
  Still undefined: the light translations of L76 §1. For the weekly audit: `indicator-cylinder-net` is commutative with
  trivial right ray (does not test locality; hypothesis independence unchecked); the plane-wave example has scalar
  algebras and no gates; `PlaneWaveTower.lean` (661 lines) and `IndicatorCylinderNet.lean` (417 lines) exceed ~400
  lines; `Lp.indicatorCLM` could replace `Lp.indicatorProjection`. Claude weekly at 87% used, 8.2 points under pace.
- **Worktree cleanup:** removed 97 merged worktrees without `--force` (plus their merged branches), freeing ~78 GB
  (disk now 83%, 127 GB free; 8 worktrees kept, including the unmerged `t3/add-roadmap-dashboard-sections` and today's
  active/recent ones). Added post-merge worktree removal to `briefs/orchestrator.md` and notified the three running
  orchestrators.

09:07: ruling (advisor), Layer B step 3 (`pasted-representation`, `audits/2026-12-22-pasted-representation.md`):
accepted. `circle-fragmentation` is verified (`2f8e4cd`, 699 outputs). Six new definitions (`locally-normal-family`,
`short-arc`, `tensor-pair-place`, `next-cut`, `circle-cuts`, `pasted-representation`) accepted as drafted with the
review's six minor changes applied (M1–M6, including `commute_placePair`, `vonNeumannTensor ⊤ ⊤ = ⊤`, M5 closure rules,
and `intertwiner_of_line` as the sole inner-continuity step for L76 §3). Split into `arc-generation` (review waived),
`short-arc-extension` (the design audit, which proved its core outputs in Lean, counts as its one review), and
`pasted-representation` (one independent Lamport review). On paper only so far: `placePair`, `commute_placePair`,
`exists_isPasted`, `commute_place`, `covariant_symm`, `intertwiner_of_line`; no non-trivial net checked. Step 4 and
L38 §4 gates remain closed until step 3 is verified.

10:31: recovery and ruling on `lattice-vector-tower` (advisor).
- **Disruption.** A stop at 09:29 ended the orchestrators of the tranches clock, bank and nets. Their branches were intact. The
  advisor finished them with Opus workers: `neutral-ring-heat` (6bddeb7; the clock tranche is complete), `refinement-step` (70067dd;
  its example lives in finite-dimensional Hilbert spaces, not in a general C), `short-arc-extension` and `pasted-representation`
  (ad52620; the first one after its own review, since the design audit did not cover all of its proof). Layer B step 3 is
  complete. 245 of 246 modules on `main` are verified; `smeared-products` is open.
- **Ruling, `lattice-vector-tower`** (`modules/lattice-vector-tower/proposal.md`, review `audits/2026-12-22-lattice-vector-tower.md`):
  accepted with m1 to m5 and n1 to n5, six definitions and eleven modules. The Lean draft proves all of it without `sorry`; it is not
  on `main`, and nothing counts as proved before its modules are verified. The energy shift δ_k → 0 is internal to the use of
  `tower-heat-limit`. The final statement must also give the limit for the unshifted heats, the period of one coarse cell, the
  self-adjoint two-block terms, the rotation by one group and V_k C_k = C_{k+1} L_k. The draft, with the reviewer's proofs of these
  additions except the self-adjointness of the terms, is on the branch `t3/lattice-vector-tower-draft`.
- **Next.** The eleven modules, then `lattice-time-width` and `lattice-vacuum-limit`. In Layer B, `refinement-gates` (L38 §4) is
  open; step 4 (L39) stays closed.
- **Stop.** Claude is 1.1 points under its weekly pace, so no new worker starts. Nothing is running and no branch waits for a merge.

10:40: work resumes (Tobias: "please keep going. you only have to stop if way over pace"). Until the weekly reset at 17:00 the
orchestrators work on while Claude is at most 3 points over its pace; finished work is landed by 16:30. Three tranches, Claude Opus 5.6
only: bank, the eleven modules of `lattice-vector-tower` (3 workers); clock, `lattice-vacuum-limit`, `lattice-time-width` and a
design note on the star (2 workers); nets, `refinement-gates`, `reference-vacuum-copy` and a design note for L39 (3 workers).

10:54: ruling (advisor), `reference-vacuum-copy` (`audits/2026-12-22-reference-vacuum-copy.md`): accepted with the review's
changes. One new predicate, `HasSpatialArcRepresentations`: every locally normal representation of one A(I) on H is a unitary
conjugation. It is a hypothesis on the supplied net and stands for the type III property of L38 §1. One module, one Lamport review.
Three cuts or more suffice; with two, a cell away from ∞ is needed. No non-trivial net has been checked. Step 4 (L39): the design note
`modules/cyclic-vector-code-exists/proposal.md` replaces the Poisson partitions by a fixed number of labelled cuts on finite grids. This
changes the argument of the source. An independent check runs, and the ruling waits for it. The interface of `lattice-vector-tower` with
its ten helpers is on `main` (0da6a32).

10:59: ruling (advisor), Layer B step 4 (`modules/cyclic-vector-code-exists/proposal.md`, check
`audits/2026-12-22-cyclic-vector-code-design.md`, sound with repairs): the finite construction with repairs R1 to R8 replaces the Poisson
argument of L39. All fields of `CyclicVectorCode` stay, so L94 is unchanged. It is a paper proof and not the argument of L39: every
module says so, and none waives its review. Lost are the explicit error of L39, exact equality on good configurations and one-bin
spaces that depend on H alone. `word-fibres`, `grid-cut-law` and `spread-isometry` are open; modules with gates wait for the ruling on
`refinement-gates`. The cft-anyons thread is informed.

11:06: ruling (advisor), `refinement-gates` (`audits/2026-12-22-refinement-gates.md`): accepted with M1 to M7. The gate W′W* of two
transitions replaces gate (4) of L38 §4; it is not the source's argument and needs strong additivity only. Four modules, a proof and one
review each: `tensor-slot-extension`, `transition-gate-rules`, `cut-change`, `refinement-gates`. Neighbouring gates need not commute, so the
order is even labels, then odd labels, and passes over all cuts do not compose. No non-trivial net has been checked.

11:07: ruling (advisor), the lattice half (`audits/2026-12-22-lattice-vacuum-limit.md`, `audits/2026-12-22-lattice-time-width.md`):
both designs accepted with the changes of the reviews, seven modules and five definitions. `uniform` holds for every unit site, with
the dual chosen before the net, and for the unshifted Hamiltonians. The time width follows without the last polar step of L57 §4, with
η_k → 0 and η_k c_k → ∞ as the only conditions; heats at 1/n_k are not claimed. The star may be stated now with the cyclic vector code as a
hypothesis, as `uniform-inverse-of-code`, after one review of its design. It is a conditional result and does not close L94. On the site
1 ⊕ 1 the rings do not see the category, so the main form is the one for every unit site.

11:09: ruling (advisor), shared definitions of step 4 (`modules/cyclic-vector-code-exists/definitions.md`): accepted, with one
new condition on the reference radii (R9). They are internal to the construction, so Lean judges them and they get no separate
review. On paper only so far: the bounds on the gaps and that J_k(x) intertwines the vacuum where the weight is not zero.

11:09: tranche bank is complete: `lattice-vector-tower` and its ten helpers are verified (8bfcd0d, 789 outputs in the gate). L41 is covered
along the whole tower. That a given net has a finite spin tower is an input there. Claude is at 97 per cent of the week, so no new tranche
starts; clock and nets go on until 99 per cent.

11:32: `lattice-vacuum-limit` with `vacuum-scaling-limit` and `stage-rotation` is verified (7a4d11b). For every unit site there is a
dual such that every net with dynamics, rotation covariance, Haag duality, inner continuity **and a finite spin tower** is lattice
realised. The trivial net is the only net known in the library to satisfy the hypotheses. `reference-vacuum-copy` (99f5473),
`tensor-slot-extension` and `transition-gate-rules` (88d14cd) are verified. Claude is at 98 per cent of the week: one worker each for clock
and nets, stop at 99. After the reset at 17:00 both go on, up to 3 points over the new pace.

18:01: the wave until Christmas starts (Tobias). Quota is no longer held to the weekly pace; the rule above has the thresholds.
Eight Opus orchestrators with two slots each, plan in `briefs/wave-christmas.md`: words, law, vacuum, circuit (the cyclic vector code), star,
hypotheses, examples, site. Lean runs in ten worker slots instead of six and up to 32 cores; the memory cap is unchanged (peak today 6.5 of
38 GB). `cut-codes.toml` is split so that no file has two owners. Git now syncs loose objects to disk, because the crash left empty ones.

18:17: ruling (advisor), `rational-vacuum-net`, the hypotheses of the star on the net: accepted with nine fields
(`audits/2026-12-22-uniform-inverse-design.md`, reader Sol). Irreducibility and inner continuity follow and are no fields. The first final form of the star is
about nets with the properties `split`, `spatial` and `rigid`; that the nets of L94 have them is on paper only. So L94 stays "part" in the roadmap when the star is
verified, until the three bridges (items bridge-split, bridge-spatial, bridge-rigid) are modules. `child-place` and the three spread definitions: accepted.

18:32: ruling (advisor), `spatial` is weakened. `HasSpatialArcFamilies` replaces `HasSpatialArcRepresentations` in `reference-vacuum-copy`,
`moving-vacuum-data-exists`, `cyclic-vector-code-exists` and `rational-vacuum-net`. It follows on paper from Haag duality, split and separability, without type III
(`modules/free-field-net/proposal.md` §4, found by the tranche examples); a module proves it, then the field goes. The ultralocal Bose net may be built as a non-trivial
example once its independent check is positive. It is an example for the hypotheses, not a conformal field theory.

18:36: rulings and the merge gate (advisor). (1) `spatial` leaves the star altogether: for a pasted family the split and the local implementers do its work
(tranche hypotheses, module `pasted-criterion`). This replaces the ruling on `HasSpatialArcFamilies`. `tomita` goes when `tensor-commutation` is on main. Then the
star assumes `split` and `rigid` in conclusion form and nothing else beyond L94. (2) On paper the Virasoro nets with c < 1 satisfy every field
(`audits/2026-12-22-hypotheses-on-a-known-net.md`, reviewed by Sol); `rigid` rests there on one literature proof, KLM Proposition 56. (3) The Lean gate
runs in the worktree of the branch, on exactly the tree that is merged, and most of the building happens before the lock. No check is dropped.

- (18:52) `split`: becomes `HasSplitProperty` once split-arc-algebras and spatial-split-from-split-property are verified. hypotheses does
  their review, Lean and statement check, star keeps the wording. `rigid`: becomes `HasChargeCancellation` once
  rigidity-from-charge-cancellation is verified. No bridge from the index and no light translations module for now
  (modules/uniform-inverse/bridges.md §4). Possible later, not started: split-from-one-pair, two-interval-rigidity.

- (18:58) Truth `trace-class-implies-split` was false as stated: the constant diagonal net on ℂ² has finite trace and no split. It
  gets uniqueness of the vacuum and a new source (Corollary 6.4 of math-ph/0603083). No Lean type is affected. hypotheses has every
  truth about nets tested against that net and the trivial net.

- (19:00) site is complete and gets the design of the second bridge, chiral case (modules/bridge-rigid/design.md): can finite index
  be stated by a conditional expectation with a lower bound, supported word for word by a source. No Lean before a ruling. words does
  rotation-heat and type-one-rigidity for examples; circuit does the Lean of cut-code-lifts.

- (19:16) The independent audit of the star (audits/2026-12-22-star-statement.md): no blocker, the Lean types stay. "Local lattice models on
  fusion rings of 𝒞" must always come with its reading: coefficients computed from the net's energy, only copies of the unit, every net
  on every category, nothing on the locality of the dynamics. star corrects all texts and adds the corollary with real time and products.
  The tranches law, vacuum, circuit, hypotheses and words (first task) are complete; cyclic-vector-code-exists is verified.

- (19:30) `uniform-inverse` is verified with three outputs (fc581301), for nets with the split property and charge cancellation. star is
  closed. site takes the second bridge by route D of modules/bridge-rigid/design.md: finite two-interval index gives charge cancellation
  without literature. Modules expectation-basis, two-interval-growth, decoupled-representation, rigidity-from-finite-index, then
  uniform-inverse-completely-rational, the headline theorem. The star keeps `rigid`, the weaker assumption. Four slots.

- (19:33) examples is done: an ultralocal net with non-commutative arc algebras satisfies every field of IsRationalVacuumNet (bdc00350).
  No conformal field theory, no evidence for the star. It now corrects the texts that called the trivial net the only example, applies the
  star to this net (`ultralocal-lattice-realised`), and later proves index one for it with the definitions of site.

- (20:05) **The headline theorem is verified**: `uniform-inverse-completely-rational` (aeeb3b1b), for completely rational nets with
  trace-class heat, chiral and full, no literature hypothesis; statement, definitions and axioms read on main by the advisor. The five
  literature items that it does not need have left the roadmap; their truths stay in the database. Not covered: the sectors.
  All tranches of the wave are complete; site still corrects the texts that call the second bridge open.

- (20:15) **After the headline theorem (Tobias: yes to all three).** Three studies run, no Lean in the library before a ruling:
  - *literature*: is "finite two-interval index gives conjugates, without covariance" known? Report to
    `audits/2026-12-22-conjugates-from-index-literature.md`. Answer (20:30): not found stated without PCT, but the proofs of KLM give it with
    a page of additions (`audits/2026-12-22-klm-without-pct.md`). Say "adapts KLM, without PCT and without covariance", never "new method".
    By-product on paper: an index bound for ONE pair of arcs implies it for all; make it a module when an example needs it. Thread `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3Ab6ef5761-ea19-4c90-8c1d-29b2ccd45c80`.
  - *sectors*: plan for the chiral theorem with all sectors at punctures, L49 §1 or L68 at upstream 9e443a7, to `briefs/l68.md`, with an
    independent reader. The upstream owner confirms both rows are current, with no known gap. A second star enters `roadmap.toml` after
    the ruling. Thread `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A58091425-9147-49ca-90cd-58f9eb27efdc`.
  - *chiral example*: which genuine chiral net can satisfy every hypothesis in Lean, to `modules/chiral-example/proposal.md`. Thread
    `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A65a18b55-d8b1-49d1-9b50-b5888e67b881`.
    Answer (20:33): the even part of one real fermion, 18 modules, every field with a proof on paper and the core of Haag duality in Lean. The
    advisor checked the induction for duality, the absorption map and the index averages by hand and approved it: `briefs/chiral-example.md`,
    tranches *fock* and *arcs*, a second star in `roadmap.toml`. An independent review of the proposal runs.
  - (20:50) **Sectors ruled on:** `briefs/l68.md` §9. The target is the weaker form T: a finite list of covariant sectors, matched with simple punctures by the
    twist; no category of sectors. A third star. *law* takes the net side, *sectors* the charged letters and the definitions, *site* `centre-averaging`.
    The Hamiltonian waits for the two risk tests.
  - (20:50) The review of the fermion proposal (Sol) has no blocker: all seven points complete, with repairs written out in `modules/chiral-example/review-1.md`.
    *fock* and *arcs* use the repaired arguments. Thread of *arcs*: `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A0b328ff6-b549-43a2-90a5-64826a619df3`; *fock* is the thread of the chiral example.
  - (21:04) **The two risks of the sectors plan are decided:** `one-mark-rotation` verified, `centre-averaging` accepted on paper with constant 1 at every puncture,
    Lean running. L2, L3 and G are open. The row maps of the probe are parameters of the Hamiltonian, so G shrinks to `probe-seam` and `probe-kernel`.
    *sectors* takes L2, *site* the probe, *star* L3. The definitions of the Hamiltonian, D10 and D12 come to the advisor after one reader.
  - (21:04) Chiral example: *arcs* has M5 to M14 and M10 to M13, M17, *fock* M1 to M4, M15, M16. The absorption, for which no source is known, is verified.
  - (21:55) **L68:** milestone (i) verified (`sector-codes-exist`, `sector-spins-exist`), the probe modules verified. The advisor approved the ring Hamiltonian
    (L2) and D10, D12 with one more clause: the lower bound at every puncture, listed or not. The three drafts elaborate together. Lean on L2 is open,
    `sector-clock-chart` goes to *site*. A changed definition comes to the advisor first.
  - (21:55) **Chiral example:** `majorana-duality` verified for every net with the even algebras. The first milestone still needs the net, `majorana-even-net` (Lean).
    Open besides it: `majorana-implementers`, `majorana-split`, `majorana-two-interval` (Lean), then `majorana-completely-rational`.
  - (22:15) **Chiral example complete:** `majorana-completely-rational` verified (landing c2a708bd). All modules M1 to M17 are verified, no literature, standard axioms only.
    An independent audit of the final statement found no blocker and no major finding (audits/2026-12-22-fermion-example.md, §7 has the sentence that may be used outside).
    It is a Möbius-covariant net with implementers of all diffeomorphisms; "conformal net" needs that these extend the Möbius representation, planned as `majorana-diffeo-covariance`. *fock* goes on with the odd part as a charged sector.
  - (22:15) **L68:** tranche N complete (14 modules), L1 complete, D10 and D12 in Lean. The theorem adds the vacuum to the list itself (list Option ι); statement approved in
    modules/sector-definitions/Assembly.lean. No separate full case. J (*law*) accepted on paper. Paper side waits only for the review of `sector-clock-chart` (*site*); then
    lower bound and word limit (Lean: *arcs*), ring heat and lattice limit (*star*), assembly (*sectors*).
  - The old worktree of `t3/add-roadmap-dashboard-sections` is removed; main has had both views since 239fec52.

**2026-12-23, 09:00: work goes on (Tobias), `sector-clock-chart` first.** *site* has the chart, *arcs* the lower bound and the word limit, *star* the
time width, ring heat and lattice limit, *sectors* the assembly of T and its application to the fermion, *fock* `majorana-diffeo-covariance`, *law* a study
of the next goals (`audits/2026-12-23-next-goals.md`). An independent audit of the statement of T runs (`audits/2026-12-23-theorem-t-statement.md`).
09:20: six more goals run, with rulings in `briefs/goals-2026-12-23.md`: *law* the headline theorem for conformal nets in the usual definition, *limit* L83, *star* the critical Ising ring, *multiplet* n real fermions, *sectors* V2, *index* the index and the number of sectors.
10:24: **theorem T (`uniform-inverse-sectors`) and `majorana-sectors-realised` are verified** (bb2525d0; axioms checked on main by the advisor: propext, Classical.choice, Quot.sound). What may be said of T stands in the notes of its module.
New goals: *fock* G10 (fixed points of a finite group), *law* G11 (conformal weight of a sector with a representation of the universal cover), *sectors* G12 (a sector of spin 1/16 of the even part of one real fermion).

**State from which it goes on. Work stopped on 2026-12-22 at 22:28 (Tobias).** The machine was shut down during the last merges; they ran again on the morning
of 2026-12-23 and nothing was lost. No worker runs. The branches below have no worktree; `scripts/regmerge.sh` needs one.

- **Verified in the last merges:** `sector-tower-vacuum`, `sector-interval-algebras` (tranche J complete), `sector-clock-form`, `sector-schedule`,
  `sector-site-code`, `sector-spin-heat`, and the odd part of the fermion: `odd-part-rules`, `majorana-odd-sector`, `minus-one-matching`,
  `graded-minus-one-puncture`.
- *(State of 2026-12-22, superseded: T is verified since 2026-12-23, 10:24, bb2525d0.)* Theorem T (`uniform-inverse-sectors`) was accepted on paper and not proved in Lean. Five modules below it were open, and
  `sector-time-width`, which T does not use. The order:

  | Step | Module | Branch (on origin) | What is missing |
  |---|---|---|---|
  | 1 | `sector-clock-chart` | `t3/sector-clock-chart-lean-proof` a957237f | Helper lemmas proved. The main theorem `exists_sectorPathChart` is neither stated nor proved: first the words idle, sweep, done, branch, then the idle coordinates and the hop at the seam |
  | 2 | `sector-lower-bound` | `t3/sector-lower-bound-lean` c78a3225 | Written, but rests on placeholders; two of the three are now on main (`sector-clock-form`), the third is step 1 |
  | 2 | `sector-word-limit` | `t3/sector-word-limit-lean` e32c05d7 | Real proof work: `Puncture.lean` does not elaborate and has a `sorry` (`exists_wordSector_bounds`); the three outputs are not written. Needs `program-compression.l14_form` as a further input |
  | 3 | `sector-ring-heat` | `t3/sector-ring-heat-prover` 29849dc0 | Proved on placeholders for step 2; this commit has not been built. Merge main, build, statement check, gate |
  | 4 | `sector-lattice-limit` | `t3/sector-lattice-limit` a4cbf408 | Proved on placeholders, builds. Needs step 3; merge main for the real `sector-spin-heat` |
  | any | `sector-time-width` | none | Not started in Lean. Can start against a placeholder for `sector-word-limit.band` |
  | 5 | `uniform-inverse-sectors` | text in `modules/uniform-inverse-sectors/Main.lean` | Of its inputs only `sector-lattice-limit.limit` is not verified. The file itself has never been compiled. `contains` of `sector-interval-algebras` lost the hypothesis `hα` |

  Then an independent audit of the statement of T, and its application to the fermion with its odd part. First elaborate that application with `sorry`
  for T: so far the fit of the hypotheses is checked on paper only.
- **`majorana-diffeo-covariance` is verified** (2026-12-23, merge 7e48e4a8). The even part of the real free fermion has a unique vacuum and is diffeomorphism covariant
  (`diffeomorphism-covariant-net`), so it may be called a conformal net. Still not proved: a central charge, the value of the index, any comparison with a Virasoro net.
- **Two lessons for Lean workers.** `lake.sh env lean FILE` does not set the options of the project and accepts files that the build rejects; only
  `lake.sh build` of the module counts. And run `python3 scripts/db.py check` on the branch before the gate: it finds a forbidden import first.
- Before new work: read the live quota (`pace.py` reads a stale cache), and start the watch on the merge queue.

Threads of this wave, for `t3_thread_send`:

| Tranche | Thread id |
|---|---|
| words (was nets) | `thread:delegated-task:command%3Amcp%3Aec7f43ba-daac-4092-8e7b-85ad0c95d040%3Adelegate-task%3Aad41e8af-cb5f-463b-af72-cff48d8d3812` |
| star (was clock) | `thread:delegated-task:command%3Amcp%3Aec7f43ba-daac-4092-8e7b-85ad0c95d040%3Adelegate-task%3A150ce9fd-fda0-4c8b-9b1b-eaca294bfb0f` |
| law | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3Aac42fc2e-2d0b-4da8-8aad-4624b7754f3c` |
| vacuum | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3A00974b39-9032-4e16-a198-3cd9136df2dc` |
| circuit | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3A1b8323e4-a0db-4b89-9b30-eb70fa9ecbc3` |
| hypotheses | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3A326f346b-b2a9-4dac-812b-de8302675452` |
| examples | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3A822488ef-12be-4ab0-a81b-744f2fa4dd01` |
| site | `thread:delegated-task:command%3Amcp%3Aec8ccef1-41a4-4777-99f2-c5c07545ad30%3Adelegate-task%3A734e3441-719a-4f63-ba82-fef1effdde83` |
| fock (diffeomorphism covariance) | `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A65a18b55-d8b1-49d1-9b50-b5888e67b881` |
| arcs (lower bound, word limit) | `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A0b328ff6-b549-43a2-90a5-64826a619df3` |
| sectors (T, V2) | `thread:delegated-task:command%3Amcp%3A3cb8d87d-a4b7-41c9-a593-2c4a69502275%3Adelegate-task%3A58091425-9147-49ca-90cd-58f9eb27efdc` |
| limit (L83) | `thread:delegated-task:command%3Amcp%3A1c743f82-9655-488e-82b3-ef34470f7434%3Adelegate-task%3A3711b139-0852-4b0b-b56d-8b0ce4048acf` |
| index | `thread:delegated-task:command%3Amcp%3A1c743f82-9655-488e-82b3-ef34470f7434%3Adelegate-task%3A80c35efa-f725-44a4-9b12-73496ce664a9` |
| multiplet (n fermions) | `thread:delegated-task:command%3Amcp%3A1c743f82-9655-488e-82b3-ef34470f7434%3Adelegate-task%3A963368ca-e126-4b20-b706-034d3c931d5a` |
| advisor | `12bb77be-a4a5-4b34-a58a-3529dd76d020` |

12:10: work stopped (Tobias), everything in flight landed.
- **Crash at 11:45.** The machine went down during a merge. Two automatic commits were lost and made again; no proof was lost.
- **Verified since 11:32:** `scaling-limit-products`, `scaling-limit-vacuum`, `short-time-band` (d0f4904), `cut-change`,
  `refinement-gates` (f41d586, 838 outputs in the gate). 267 modules are verified, 6 are open. The lattice half of L94 is verified for a net
  with a finite spin tower as hypothesis; L38 §§3 and 4 are verified without the vacuum copy of the source, with other gates than the source.
- **Open for L94:** the cyclic vector code (step 4). Interfaces of `run-operators`, `word-fibres`, `label-creation` and `grid-cut-law` are on
  `main`; the draft is on the branch `t3/lean-word-fibres`, without `sorry` and not reviewed. Not started: `spread-isometry`, the gap lemma,
  `moving-vacuum`, the circuit, the lifts. That J_k intertwines the vacuum where the weight is not zero is a paper proof only.
- **Next, clock:** `lattice-time-width` (Lamport proof, review, Lean), the review of `modules/uniform-inverse/proposal.md`, then the interface
  `uniform-inverse-of-code`. Drafts on the branch `t3/lattice-vacuum-limit-draft`.
- **Next, nets:** `run-operators`, `word-fibres`, `label-creation`, `grid-cut-law`, `spread-isometry`, the gap lemma, `moving-vacuum`.
- The trivial net is the only net known in the library to satisfy all hypotheses. Nothing runs, and nothing starts without a new message.

09:30: a hypothesis of two verified modules is weakened (advisor). The review of `sparse-selector-limit` showed that
K4 of `hopping-compression` and `selector-assembly`, the hop identity on every spin vector, cannot hold on the
sparse ring of L15 and L41 when the prefix spaces are common to all marks; the source asks for it only on the final
code. K4 now ranges over the intersection of the prefix spaces. Every statement becomes more general, the unit-only
limit is unaffected, and this is a correction of our abstraction, not a gap upstream. The modules that quote K4 are
`accepted` again until one Lean branch with the mechanical change is merged.

State at 08:50 on 2026-12-21: 152 verified, 2 accepted, 1 prose, 1 open, as at the stop last night. Tobias set the
north star L94 this morning. The upstream owner was asked for the minimal chain of L94, the standing hypotheses on
the supplied net, the literature inputs with locators, the definitions that need one fixed form, the stable commits
and an order. Two readers take the chain apart (`scratch/l94/continuum.md`, `scratch/l94/lattice.md`). The closure
of L94 under the register's dependencies has 93 rows, 18 of them with a module; the spine read from the text is
L38 → L39 → L40 → L41 → L42 → L57 with L48, L62 §§1–2, L76 and two statements of W36. `roadmap.toml` is a first
draft of that list. Upstream is at a19ec78 (PR115 and PR116 proposed, no covered row changed).

Wave 1 (started 2026-12-21): one orchestrator finishes the three reconstruction modules in flight; the dashboard
gets the roadmap and the register. The orchestrators for the L94 line start when the chain is fixed.

State at 22:37 on 2026-12-20, when the work stopped for the day (Tobias): 152 verified, 2 accepted
(refinement-complex and refinement-cohomology, Lean next), 1 prose (spectral-multiplier), 1 open (smeared-products,
deferred). The gate reports 497 outputs. Upstream main is at 4cba1e3: no covered row changed. No worker is running.

Late evening of 2026-12-20.
- parity-sector-gap (PR111 §§1–2 and §4 in operator form) is verified: proof by Opus (51 steps), review by Sol
  (ACCEPT, three minors, repaired), Lean by Sol (38b6f37, 461 lines, all five statements the binding ones).
- refinement-complex and refinement-cohomology (PR108 §6 as a complex, PR108.6 (8) and PR108.7 (iii)) are accepted:
  proofs by Opus (16 and 12 steps), one review of both by Opus with the weight on the eight new definitions against
  the source (ACCEPT, one minor: the tower entry now says that the source is an instance only for even sizes
  2k ≤ N₀ < ⋯ < N_L). The review has an explicit instance (L = 2, spaces ℂ², ℂ³, ℂ⁴, dim H² = 8) and the remark that
  the hypotheses of `rank` with unequal N describe the massless exact tower. The unused input
  defect-identities.diagonal was dropped before acceptance.
- spectral-multiplier (PR114.1 §2, the finite spectral part of item 1 and the identity of item 4): notation,
  definition and an interface with eleven outputs, all elaborated. The prose proof by Sol is complete. The prover
  was stopped before the Lamport proof.
- The Lean drafts of the new definitions are in `briefs/lean-drafts.md`.

Next, in this order.
1. Lean of refinement-complex: the prover writes the three definition files from `briefs/lean-drafts.md` and the
   five outputs; at the merge the eight entries go to `project`. Then Lean of refinement-cohomology.
2. spectral-multiplier: the Lamport proof along the prose, one review (new definition), Lean.
3. Tell upstream: PR111 in operator form is verified; the PR108 §6 complex is accepted; strict isolation enters
   only through the hypothesis `hd`; the tower takes Ḋ_k(h) = D_k and Ḋ_k(∂b) = 0 as axioms.
4. PR114.1 items 2 and 4 on the complex (a module spectral-filter on top of spectral-multiplier and the tower),
   item 3 later; the Fourier formula and the L¹ bounds as hypotheses or a later module.
5. PR113.5 (4), the determinant estimate, as three modules. This is a plan of the advisor, read against §5 of
   density-repair.md but not yet checked numerically and without interfaces.
   - power-sum-coefficients, algebra. For a finite family a let c_n be the coefficient of Xⁿ in ∏(1 − a_i X) and
     p_j = Σ a_i^j. Newton: n c_n = −Σ_{j=1}^n p_j c_{n−j}. For a ≥ 0: |c_n| ≤ (Σ a_i)ⁿ/n!. For two families there
     is g with g_0 = 1, n g_n = −Σ_{j=1}^n (p_j − p⁰_j) g_{n−j} and c_n = Σ_k c⁰_{n−k} g_k.
   - exponential-majorants, real inequalities. If γ_0 = 1 and k γ_k = δ Σ_{j=1}^{min(k,K)} γ_{k−j}, then
     Σ_{k≤M} γ_k xᵏ ≤ exp(δ Σ_{j≤K} xʲ/j) for x ≥ 0 (compare derivatives). Σ_{j≤K} Rʲ/j ≤ 2 R^K log(K+1) for
     R ≥ 1, K ≥ 1. Σ_{K<j≤M} xʲ/j! ≤ x^{K+1} eˣ/(K+1)!.
   - power-sum-determinant: (4) for two families and for two positive operators (determinant and power traces in
     an eigenbasis), with R ≥ 1 in place of R ≥ 2 and without P ≥ 1. This replaces the formal exponential of the
     source by recursions, so the modules are reviewed as usual.
   For (5) and the single roots, an idea that is not checked: both polynomials have only positive real zeros, so a
   circle centred on the real axis around a whole cluster can replace the boundary of the σ-neighbourhood. Then
   Cauchy's formula on circles, which Mathlib has, suffices and Rouché's theorem is not needed. Item 1 would then
   carry the supremum of |φ′| over the closed disc, which is weaker than the source and needs upstream's consent.

Evening of 2026-12-20. ground-correlations (0fb24be, proof by Opus, nine steps, review waived, Lean by Sol) and
averaged-probes (cd90308, proof, review and Lean by Opus; the review was ACCEPT with one minor on the notes) are
verified. With them the abstract part of L57 is complete except §4, the concrete width, which needs L40 and L41.
Both Lean statements are the binding ones letter for letter and no Lean proof found a gap.

2026-12-20, 22:07 to 22:10, upstream main at 4cba1e3: upstream was told that PR95 §1 at odd powers, PR108 §6 at one
step and PR108.4 are verified, that PR108.4 ⟨1⟩1 does not use the image condition, and that the two weighted bounds
of PR108.6 need no self-adjoint D as typed. Its answer: the weaker hypotheses of PR108.4 may stay. After
parity-sector-gap take, in this order, all stable and without the lattice: (1) PR108 §6 at fcf0e13: the real cochain
spaces, the differentials and q, q(X_r) = 0, the exact-tower complex and dim H² ≥ L − 1, with one shared density
direction over the whole tower, exact E = 0, matched bottoms, strict isolation and the splitting and derivative
hypotheses explicit; the lower bound is for arbitrary cochains. (2) PR114.1 §2 of homotopy.md at 4cba1e3: (1), (2),
(4), then (3); separate the finite spectral multiplier identities from the Fourier and L¹ estimates; keep Ω > 0,
self-adjoint block operators, a puncture-preserving isometry, skew a and off-block q(c) = c in degree 3, the
two-sided Δ weighting of the error and the defect remainder; at nonzero E it is not an exact complex and the filter is
not a local isometry; distinguish the equal-level projection in (3) from the smooth cutoff. (3) PR113.5 §5 of
density-repair.md at d82bf3d: the determinant estimate (4), then the cluster estimate (5) and single roots; keep
positivity, the trace cap P, K and δ, R/σ and the smallness against c_σ explicit, nonzero eigenvalues only and
multiplicities; cluster sums keep linear accuracy, single levels lose 1/m; the PR112 expansion is not needed.
PR110.5 and PR95.2–3 wait.

2026-12-20, 21:42 to 21:50, upstream main at 4cba1e3 (no covered row changed; PR112 to PR114 landed and do not
change the scopes below): upstream was told that rank-margin and ordered-eigenbasis are verified and how the two
PR108 §6 modules are cut. Its answer: the split and the deferred graded spaces are right. For the puncture
component keep the sector preservation of D, D′ and the vanishing off-block part of A′V − VA as commutation
hypotheses separate from the hypotheses on the projection families. For the rank-one cocycle keep the matched
bottoms separate from the nonzero overlaps. The realignment of the odd powers is right for the gap and the heat
transfer only, without identifying the new isometry with the local one. All three hold in the interfaces. The
queue is unchanged.

2026-12-20, 21:00 to 21:25, upstream main at 261c40b (no covered row changed): upstream was told that the PR111.4
tranche and the abstract PR108.3 (mass-separation, with the change of the difference of the two parity bottoms as
its own output, as upstream asked) are verified with no gap. Asked what follows PR95 §1 without the lattice or the
nets, upstream ranked, all stable: (1) PR108 §6, PR108.6–7 at fcf0e13: the algebraic identities (8) at arbitrary
defect first, then the mass functional and (9); keep the common density variation across all steps, the puncture
blocks, the one-body derivative as an input, nonzero overlaps and matched bottoms distinct, and the lower bound
L − 1 only at the exact matched tower; the abstract signed splitting and its derivative may be inputs. (2) PR108.4
at the same commit: the zero-detail projection estimate separate from the conditional slope comparison; keep the
image condition, the puncture-preserving synthesis, joint coarse nonnegativity and gap, detail cost ≥ 2, the same
selected R puncture at both sizes and the size ratios; the PR108.2 dispersion estimate and slope as explicit
inputs, with the finite-size remainder. (3) PR111 §§1–2 and §4 at 8743be0: lift the verified trace-to-gap result
to finite self-adjoint operators with commuting parity involutions and common subtraction; trace decomposition
separate from R-parity equality, a parity-flipping commuting symmetry only for the latter; the CAR implementation
and (T) as hypotheses. PR110.5 and PR95.2–3 wait for stronger prerequisites.

Upstream's ranking, given at 20:30 on 2026-12-20 by the owner thread (it now advises an Opus team on the
interacting Ising chain; its HEAD was 261c40b). The reviewed statements are stable; the open tuned-mass sketch in
its PLAN is not to be formalised.
1. PR111.4, `research/reconstruction/ising-quartic.md` at 8743be0: the finite two-temperature trace-to-gap
   implication, with (T) and explicit trace margins supplied, the common scalar cancellation and the shifted sector
   bottoms; PR111.1–3 as hypotheses first; the multiscale expansion PR111.5 deferred.
2. PR108 at fcf0e13, `research/reconstruction/refinement-complex.md`: the mass-separation estimate n|μ| ≤ 28 δ, the
   abstract bottom and full-output comparison before any Fourier implementation.
3. PR95 §1, the rank estimate (4) and the odd powers, at 3f1acb2.
4. L41 and L40, to support the width of L57 §4; then L38 and L39.
5. PR109 (5bb58ae) and PR110 (d5f7a65, especially PR110.5) wait for their one-body prerequisites.

The PR111 tranche is verified (2026-12-20, 20:57): PR111.4 for abstract finite spectra (families of real energies
with multiplicity, Z(u) = Σ e^{−uE}), so no operator, trace or puncture enters; ForMathlib
`trace_exp_neg_smul_eq_sum` links Z to the trace of a heat. Upstream was told at 21:00 and confirmed the scope.
- purity-gap (5425451, 20 steps by Sol, review waived, Lean by Sol): PR111.2 (3) and the spectral part of PR111.4
  ⟨1⟩2. Outputs `ground`, `sector`, `gap`, `threshold`, `bottom`.
- trace-margins (1a9afa1, 13 steps by Opus, review waived, Lean by Opus): PR111.4 ⟨1⟩1 for real numbers, with (T)
  in multiplicative form. The prover found the hypothesis Y₋′ ≤ Y₊′ unused; the advisor removed it before
  acceptance. Lean reports that the lower half of (T) for Z_R at s and the upper half at 2s are not used; they are
  kept, because (T) is two-sided.
- trace-gap-stability (8443ed3, 17 steps by Sol, review waived, Lean by Opus): the assembly,
  `CftAnyons.exists_gap_of_trace_margins`. Tested by the advisor on 240000 random spectra before the proof. In Lean
  the family of other sectors over `Option α` of the informal proof is replaced by two uses of purity-gap.gap,
  because the sectors live in different universes.
Not in the tranche: the free values (4) of PR111.2 ⟨1⟩3 and the choice of s₀ and η, the numbers at s = 4, the
counterexample ⟨1⟩5, the pairing of the traces with punctures (PR111.1) and the operator form.

The PR108 tranche, one module (interface 5132a4b, extended c858595 and 76974b7).
- mass-separation (verified 05cbbbe; 29 steps by Opus, review by Sol: ACCEPT with two nits, applied; Lean by Opus,
  all nine statements equal to the interface, no gap and no unused hypothesis; upstream told at 21:14): the part of
  PR108.3 without the band structure, for finite-dimensional K, K′, self-adjoint D, D′, an isometry V and the
  weighted norm ‖(D′V − VD)(1 + |D|)^{−p}‖ ≤ δ, written with the real functional calculus and no new definition.
  Outputs: `weighted`, `near` (an approximate eigenvector in an invariant subspace has an eigenvalue nearby in that
  subspace), `step` (⟨1⟩1), `bottom` (⟨1⟩5), `difference` (the splitting changes by at most the two comparison
  errors; upstream asked for it at 21:02 for splittings with a finite-size remainder), `arithmetic`, `separation`
  (general p, B, G), `numbers` (p = 3, |b_±| ≤ 9/10, other levels ≥ 28/5, δ ≤ 1/2 ⟹ n|μ| ≤ 28 δ) and `vanishing`.
  The band facts of PR108.1–2 and ⟨1⟩2–4 and the splitting (5) are hypotheses.

The second PR95 tranche.
- rank-margin (accepted c6cfc37, interface 2e56e39; proof by Sol, 26 steps, review by Opus: accept, two minors on
  the notes): the rank assertion (4) at the first power. "At most b eigenvalues below w
  in the sector S" is a form bound on the vectors of S orthogonal to a subspace of dimension at most b; `count` and
  `split` are the dictionary to eigenvalues. Outputs `compress`, `tensor`, `step`, `chain`, `count`, `split`.
  The predecessors must be nonnegative, and only one consequence of "the synthesis preserves punctures" is assumed.
  The prover found r > 0 unused in `chain` (w_* ≥ 0 suffices); the advisor removed it before the review.
  The Lean (Opus, c81918f) has the six binding statements; its `tensor` splits B into four terms with the
  projection onto ω instead of the cross terms of the Lamport proof.
- Odd powers, two modules with interfaces 2a7206c: ordered-eigenbasis (accepted; proof by Opus, 33 steps, review
  by Sol: accept, two minors, both repaired in the proof: the expansion now cites `mathlib-parseval` and the
  interpolation polynomial is written out; outputs `basis`, `unique`, `function`,
  `power`, `realign`) and odd-power-refinement (outputs `step`, `first_power`, `gap_chain`, `heat_chain`,
  `heat_bound`; its Lean needs the Lean of ordered-eigenbasis on main). Plan: (a) ordered eigenvalues commute with a monotone function of the operator, so
  (1) at an odd power p gives 1 + λ_j(B) ≤ (1 + ε)^{1/p}(1 + λ_j(D)); (b) such an eigenvalue comparison is realised
  by another isometry Ũ with Ũ†(1 + B)Ũ ≤ (1 + ε)^{1/p}(1 + D) (send the ordered eigenbasis of D to that of B); (c)
  then refinement-gap.chain and refinement-heat.bound apply unchanged with ε̃ = (1 + ε)^{1/p} − 1. The rank estimate
  at odd p needs the same for the restrictions to the sector and is left until upstream asks.

State of the morning of 2026-12-20.

Verified on 2026-12-20, which completes L60 §2 and the warning of §3:
- heat-trace (3cf7d07), thermal-escape-test (1fba7c6), output-from-bands (17774bb), output-words (c89ee2f).
  output-words got five more outputs before its Lean, found by the advisor and confirmed by its review:
  `adjoint`, `reindex`, `sub`, `smul` (closure of full output convergence) and `continuity` (strong continuity of
  t ↦ U_t ξ on any Hilbert space). `band_le_thermalDefect` keeps the hypothesis r ≤ 1 of the reviewed statement,
  which its proof does not use.
- thermal-probe-criterion (8bdabd6), the main theorem `HeatLimit.thermal_probe_criterion`: a `TFAE` of the test
  (2), no escape, full output convergence and the two square limits, for every filter. The proof of (c) ⇒ (a)
  compares with one index close to the limit and needs no continuity of a limit function.
- growing-gap-swap (33f3bd1), `exists_growingGapSwap`: the index is k ∈ ℕ, the operators are named by their values
  on the basis, and the defect tends to 2 for every δ > 0. It is the source's example at β = 1.

- thermal-sectors (0f0dbb8): `HeatLimit.exists_prod` (the direct sum of two heat limits exists, with the block
  form of every field), `thermalDefect_block`, `norm_energyBand_block` and `HeatLimit.transfer_block`, which was
  added after the review: weak limits, no escape and thermal continuity of an off-diagonal block family are those of
  the two-label statement. New definition entry `hilbert-sum-two` (Mathlib's `WithLp 2 (E × F)`).
- eigenvalue-compression (e145412), refinement-gap (50ef3af), refinement-heat-step and detail-number-operator
  (338dfbb), see the reconstruction strand.
- smeared-probe (036943d), with the definition `CftAnyons.smearedProbe` in `Defs/SmearedProbe.lean`.
- refinement-heat (a371fb9), which completes PR95.1 at p = 1, and smeared-convergence (b1035d1), which completes
  L60 §3 for product kernels. Both had one review (ACCEPT, no major) and their Lean statements are the binding
  ones letter for letter. Neither Lean proof found a gap or an unused hypothesis.
- vector-limit (ccd3526), vector-heat-limit (e308bab) and tower-heat-limit (6b98410): L42 §1–§2 in abstract
  form, see the limits strand. Each of the first two had one review (ACCEPT, no major); tower-heat-limit has four
  steps and its review is waived. No Lean proof found a gap.
- ground-vector-limit (ce2dcd6), after one review with a major on the statement and one repair, see the limits
  strand. time-resolution (dd33d2b, one review, ACCEPT) and represented-agreement (7ce8ae8, seven steps, review
  waived): the abstract part of L57 except the averaged probes. All three Lean statements are the binding ones
  letter for letter, and no Lean proof found a gap or an unused hypothesis.

Where L60 stands. §2 and the warning of §3 are verified. §3 was restructured by the advisor on 2026-12-20 (b667d89).
- The definition entry `smeared-probe` is now the single time smearing B(f)ξ = ∫ f(t) B_t ξ dt, as the bounded
  operator W with this property, chosen classically if it exists and 0 otherwise (`CftAnyons.smearedProbe`, to be
  created by the Lean job of the module smeared-probe). A Bochner integral in the operator norm is wrong here: on
  the limit space t ↦ U_t b U_{-t} is only strongly continuous. The old m-fold kernel definition is the new entry
  `smeared-product`. Only the two open modules used the changed entry.
- smeared-probe (verified): existence and ‖B(f)‖ ≤ ‖f‖₁‖B‖, the adjoint, the Lipschitz bound in f,
  ‖B(f)_t − B(f)‖ ≤ ‖B‖ ‖f(· − t) − f‖₁, the continuous symbol m_E(y) = ∫ f(t) e^{-it(E + log y)} dt with
  m_E(0) = 0, and B(f)ξ = m_E(X) B ξ on an eigenvector of energy E, for a heat of finite trace norm. After its
  review three facts that were proved but not stated became outputs or clauses: U_t ζ = e^{-it log y} ζ on an
  eigenvector, the density of the span of the eigenvectors of a heat of finite trace norm, and the integrability in
  the multiplier formula. New general lemma `ForMathlib/CfcEigenvector.lean`: the functional calculus on an
  eigenvector, in any dimension.
- smeared-convergence (verified, `HeatLimit.fullOutput_smearedProbe`): bounded probes with a weak limit, smeared
  against a family of kernels that is totally bounded in L¹(ℝ), converge in full output, for every filter.
  Products of smeared probes and their heat traces then follow from the verified output-words.product and
  heat-trace. This is §3 for product kernels. It has one label; the two-label form uniform in the kernel needs
  two short facts on the direct sum that thermal-sectors does not state (its `transfer` has the parameter type
  `Unit`, and no output gives the block form of a smeared probe).
- smeared-products (open, deferred): general kernels in L¹(ℝ^m). What is left there is the definition
  `smearedProduct` in Lean, Fubini for vector integrals over ℝ^m and the density of sums of product kernels. Its
  interface is the one of 2026-12-19 and must be restated before a proof starts.
- Not written: the criterion between two labels as one statement (thermal-probe-criterion applied to the block
  family through thermal-sectors.transfer).

The tranche after PR95 §1, in upstream's ranking of 21:25 (see "Upstream sync").
- PR95 §1 is done for the first power and for odd powers: rank-margin (edd483c), ordered-eigenbasis (8114bb3) and
  odd-power-refinement (cc02e57, proof and Lean by Sol, 16 steps, review by Opus: accept, one minor, the powers in
  the Lean types needed brackets) are verified. The realigned isometry of the odd powers serves the gap and the
  heat transfer only, never a statement about the original analysis isometry. The rank assertion at odd p is not
  written.
- PR108 §6. defect-identities (398273a, proof and Lean by Opus, 19 steps, review waived) is verified: the
  identities (8) at one step with arbitrary defect E = D′V − VD, the puncture components and the two weighted
  bounds. Lean found `IsSelfAdjoint D` unused in the two bounds (`cfc` is 0 for another D); the advisor removed it
  from the interface and from the branch. mass-functional (453df84, proof by Sol, 18 steps, review waived) is
  accepted: PR108.7 (i), the bound of (ii), (9), the exact case and the prescribed rank-one cocycle, with nonzero
  overlaps and matched bottoms as separate hypotheses. Not written: the relative deformation complex as database
  definitions (graded spaces, d₀, d₁, d₂), q(X_r) = 0 and the lower bound L − 1 of (iii).
- PR108.4. one-sided-comparison (453df84, proof by Opus, 13 steps, review waived) is accepted: the projection
  estimate from rank-margin.step with no excluded subspace, w − e ≤ (9/5) ε, and the bound n|μ| ≤ (2/ς)(a + R) from
  a slope estimate that stays a hypothesis. The image condition of the source is not used in ⟨1⟩1.
- PR111 §§1–2 and §4 for operators. parity-sector-gap (interface 899e7fd, five outputs): the joint eigenbasis of S
  and a parity, the trace decomposition, the vanishing parity trace under a parity-flipping symmetry, the pairing
  of the two R punctures, and the gap from the six traces through trace-gap-stability.stability. All five types
  elaborate in Lean and `gap` was tested on 83343 random spectra. It needs a proof and one real review.

Every new interface statement is now elaborated in Lean with `sorry` before its proof is dispatched
(`scratch/chk.lean`, with `open scoped InnerProduct InnerProductSpace TensorProduct`). This caught powers that did
not parse (`∘L` binds tighter than `^`).

mass-functional (644de49, Lean by Opus) and one-sided-comparison (fb355c6, Lean by Sol) are verified, both with the
binding statements letter for letter and no gap. With them PR108 §6 at one step and PR108.4 are done.

The shared packages. A Lean worker called `lean/scripts/lake.sh --dir lean build` from the repository root at 21:59.
elan then took the default Lean 4.37.1 instead of the pinned 4.36.0 and rebuilt about 100 modules of the shared
package cache while other builds read them. The worker restored them; `lake build --no-build Mathlib` under 4.36.0
reports all 18249 jobs up to date and two gates passed afterwards. `lake.sh` now refuses to run outside `lean/` or
with `--dir` (dece1ca), and `briefs/lean-prover.md` says so.

Upstream's ranking of 22:10 (see "Upstream sync"), after parity-sector-gap:
- PR108 §6 as a complex, at fcf0e13. Database entries 9e927b0: the symbols q, E_l, d_i, C^i and the definitions
  refinement-tower, refinement-defect, puncture-off-diagonal, deformation-cochains-0, deformation-d0, deformation-d1,
  deformation-cochains-2, deformation-d2, all `todo` in Lean. The tower carries the density space U, the divergence
  space B with ∂ : B → U and the responses Ḋ_k as data, with Ḋ_k(h) = D_k and Ḋ_k(∂b) = 0 as axioms. The differentials
  are defined on the full product spaces, C⁰ and C² are real subspaces. Two modules: refinement-complex (d₁ maps into
  C², the two identities (8) for the whole tower, the complex of an exact tower) and refinement-cohomology (PR108.7
  (iii): the mass functionals on coboundaries, the rank-one cocycles with q(X) = 0, and L ≤ rank H² + 1 as
  cardinals). The draft definitions and all eight statements elaborate in Lean. The Lean text of the draft
  definitions goes into the brief of the Lean prover of refinement-complex, who writes
  `Defs/PunctureOffDiagonal.lean`, `Defs/RefinementTower.lean` and `Defs/DeformationComplex.lean`; the entries
  become `project` when that branch is merged.
- PR114.1 §2, `research/reconstruction/homotopy.md` at 4cba1e3: (1), (2), (4), then (3). The finite spectral
  multiplier identities separate from the Fourier and L¹ estimates, which may be hypotheses at first.
- PR113.5 §5, `research/reconstruction/density-repair.md` at d82bf3d: the determinant estimate (4), then the cluster
  estimate (5) and single roots.

Next, in this order.
1. parity-sector-gap: the review, then Lean.
2. refinement-complex and refinement-cohomology: proofs (short, waiver if at most 20 steps each), then Lean with the
   definitions, then the cohomology in Lean.
2a. Interfaces for PR114.1 §2 and PR113.5 §5.
3. smeared-products (general kernels), restated first; the two-label facts for smeared probes.
4. L41, L40, L38, L39 need the lattice or the nets and are not started.
5. Muse Wonder Full is free again from 01:00 on 2026-12-21: use it for reviews first.

The dashboard (`scripts/dashboard.py`, see README) runs as the transient user unit `cftaf-dashboard` and must be
started again after a restart of the machine. It no longer counts the untracked hook folder `.claude/` of a checkout
as uncommitted work, which had listed every merged branch as unmerged (44cda40).

The helpers for checking and merging a Lean branch are tracked since 2026-12-21: `scripts/stcheck.py`,
`scripts/premerge.sh` and `scripts/regmerge.sh` (`briefs/orchestrator.md`). A Claude worktree has
an untracked `.claude/` folder from a hook, which the helpers ignore.

State of the day before.

State at 13:10 on 2026-12-19, when the work stopped for the day (Tobias): 119 verified, 3 accepted, 1 draft, 5 open.
Nothing is running and nothing is unmerged. Verified today, all with Lean by Sol: the seven
strip modules, which complete E1 (strip-generator-calculus, strip-transfer, strip-limits, strip-words,
commutator-criterion, strip-commutators, strip-combinations), the filter modules, which complete R18
(filter-folding, moment-interpolation, binomial-filter, filter-current, odd-moment-locality, filter-zero-order,
staggered-lower-bound, filter-order-bound), gevrey-profiles, gevrey-cutoff, support-iteration, and from the
reconstruction strand finite-bicommutant, domination-inequality (V1), domination-test (V2) and
overlap-continuity (M1), which completes the tranche upstream asked for, and from L65 spreading-phase and
alternating-register with the definition `ReturnRegister`. The definition of a local Möbius-covariant net is on
main (17c65bd), see the strand "nets". An independent
review of the strip definitions is in `audits/2026-12-19-strip-definitions.md`. An output may be stated in a part
of its module's file (83bd0c4).

Also verified today: strong-density (von Neumann's density theorem on finitely many vectors, with its
self-adjoint version, which Mathlib lacks), protected-band and bell-pairs. Accepted and in Lean: finite-records,
kaplansky-density, bounded-rank-projections-vanish. The first form of the finite-records interface was false: it
asked for a register at every l, and none exists for 2 ≤ l ≤ 8, where l⁴ > e^l. The prover found it and stopped.
The interface now has registers for l ≥ l₀, and its outputs words and heat hold for every family of registers with
the stated properties (1976b06). The Lean of protected-band came back with two unused hypotheses, 0 < a and
a ≤ b, that the interface does not state; the advisor removed them at the statement check (5ba5bda).

finite-records is verified too (bae9f45, Lean by Sol, with l₀ = 32 and C = 3), which completes L65. kaplansky-density
and bounded-rank-projections-vanish are verified (1706466, Lean by Sol, with the definitions `IsMinimalProjection`
and `HasRankLE`), which completes D1 as far as its modules go. That was the last Sol job: Codex reached 95% of its
week at 11:00 and upstream was told.

L60 from here on with Muse Wonder Full and Opus. extended-trace-norm is verified (e1dccda): proof, review and
Lean by Muse, whose first Lean job took 28 minutes and passed the gate at once. Accepted, each after one review
with no blocker or major: trace-in-bases (proof and review by Opus, 9a957b7), heat-functions (proof and review by
Opus, ba26d2d) and heat-bands (proof by Muse, review by Opus, 9517208). Interface changes on the way, all before
acceptance: in trace-in-bases the finite-dimensional case ‖X‖_tr = Tr X is its own output `finite`, `few_large`
no longer assumes X ≥ 0, and `trace` states summability in the second basis; in heat-bands the small tail of the
limit heat is a fourth output `limit_tail`, which heat-trace declares. New blessed Mathlib truths, read by the
advisor: `mathlib-trace-orthonormal-basis`, `mathlib-cfc-norm-attained`, `mathlib-cfc-star-nonneg`. None of these
proofs uses a spectral theorem or compactness, and heat-bands does not use injectivity of the heats.

**Muse in both slots, for 2026-12-19 only (advisor).** Claude was 0.8 points under pace at 11:22 after three Opus
jobs, and Codex is spent. Tobias released the Muse quota for the day, so the limit of one Muse subagent at a time
in `AGENTS.md` is lifted for this day: both slots may hold Muse. Opus takes a job only when the pace has room.

trace-in-bases is verified (2b35ad1, Lean by Muse in 50 minutes, about three points of the Muse week). The
definitions `HeatLimit`, with the constant family as an example, and `energyBand` are on main (2dff4d4, by Muse).
heat-trace is accepted (ea6517f; proof and review by Opus, two minors): its outputs now take a real ε with
`ENNReal.ofReal ε`, and `scalar` states the summability of the limit sum. The same ε repair went into the open
interface of smeared-products. New blessed truth: `mathlib-exists-hilbert-basis`.

Since then, at 12:35: heat-functions is verified (bb1c65c, Lean by Muse). The six probe definitions `timeTranslate`,
`thermalDefect`, `HasWeakLimit`, `ThermallyContinuous`, `NoEscape` and `FullOutput` are on main (95b02ca, by Muse, in
the literal forms the advisor wrote from the database); `smearedProduct` comes with its module. Accepted, each after
one review by Opus with nits only: thermal-escape-test (4630352) and output-from-bands (f66a2a9). output-words has
its proof (048dceb, draft) and waits for its review. Interface changes before the proofs, by the advisor: both
outputs of output-from-bands hold for every filter, so `[l.NeBot]` and "nontrivial" are gone; output-words got the
inputs for the strong continuity of the limit unitaries, and `translate` is stated for every real T. New notation
`sinc`, new blessed truth `mathlib-dense-of-orthogonal-trivial`. For the Lean of output-from-bands: first prove that
`energyBand X r` is a star projection for every self-adjoint X and every real r (review-1, nit 1).

heat-bands is verified (98550b2, Lean by Muse, 43 minutes, about eight points of the Muse week, the gate at 369
outputs). That was the last job of the day. Quota at 13:10: Muse 99% of its week (resets in a day and a half), Codex
99%, Claude 55% and 0.1 points over pace. The Muse limit of one subagent at a time in `AGENTS.md` holds again from
the next day on.

Where L60 stands, for whoever continues.
- Verified: extended-trace-norm, trace-in-bases, heat-functions, heat-bands. All thermal definitions are in Lean
  except `smearedProduct`.
- Accepted, Lean next, all inputs on main: heat-trace, thermal-escape-test, output-from-bands. Each brief should
  give the literal statements with the fields `heat`, `limitHeat`, `emb`, `limitEmb`, as the briefs of today did,
  and pass the review on. For output-from-bands, first prove that `energyBand X r` is a star projection for every
  self-adjoint X and real r (review-1, nit 1). heat-trace uses `FullOutput` and `exists_extendedTraceNorm_tail_lt`.
- Draft: output-words (048dceb). It needs its one review, then acceptance.
- Open, proofs next: thermal-probe-criterion (the main theorem, needs output-words), thermal-sectors, smeared-probe,
  smeared-products, growing-gap-swap. The advisor has not yet read these five statements for truth; do that before
  dispatching, as for the others (two of today's interfaces were wrong or loose before their proofs).

Next, in this order. Sol takes the Lean, the proofs and the reviews while Codex is below 95% of its week. Then Opus,
up to the Claude pace, and Muse. A proof is reviewed once, by a separate agent of any model, without a second
round (AGENTS.md, 2026-12-19).

1. limits: statement checks and merges of the three modules in Lean; then L60 (extended-trace-norm first, then
   the twelve modules that rest on it).
2. nets: the first statements over `ProperArc →o VonNeumannAlgebra H` and `LocalMobiusNet`, once the advisor and
   upstream have agreed which rows come first.

The models so far. Neon reviewed bottom-energies and ratio-bank-kernel (f4ace2e), Muse reviewed gevrey-norm-rules
(54d955b) and gevrey-bump-bound (464f854), each with all three planted errors found. A review by either gets a
control text with planted errors, and the advisor reads along. Neon never reviews the category modules. Muse's
Lean of gevrey-norm-rules (1cc7e99), gevrey-bump-bound (76fbb1b) and ratio-bank-decay (90a1a32) took 30 to 45
minutes and 3 to 9 weekly points each. ratio-bank-phase took 3.5 hours, more than an hour of it to meet the line
limit: give Muse a line limit in the brief and check its session window before a long task.

## Upstream sync

2026-12-19, with the owner thread of cft-anyons at b187049. No reviewed row that we cover was retracted or
narrowed. W10 §2 stays pinned at or after 8d02623. After the queue above, upstream wants PR2 §1 (V1, finite
commutant approximation), PR3 §1 (M1, one-sided continuity) and PR2 §2 (V2, ordered limits) first, all pinned at
b187049, with the reviews `research/reviews/reconstruction/vacuum-review.md` and `overlap-review.md`. Then L41,
L40, L42, L57, L38 and L39, the common route to L94. L26 §3 is needed only for the pure Haagerup carrier.

2026-12-19, 08:00, upstream main at 7fc8c2d: PR51, PR58 and PR59 are reviewed. PR59 shows that generator survival
follows from the fixed setup, the joint gap, joint heat growth and preparation (I). For PR2, upstream names the
closure V5 from V4 and the gap, apart from its last implication to generators, as the useful split. No retraction
and no changed scope for earlier rows.

2026-12-19, 10:16, upstream main at d4fb8ac: PR93 and PR94 are published. No retraction and no changed scope for
earlier rows. Upstream was told that V1, V2 and M1 are verified with no gap, which hypotheses their Lean proofs do
not use, and the two rulings of the nets strand (chiral scope, sign of the modular flow). Codex was at 90% of its
week on both sides; the rule stays that whoever first sees 95% tells the other.

2026-12-19, 10:55, upstream main at 476c2fe: PR43 to PR101 are tested upstream. PR100 and PR101 rule out the mobile
bond of PR93 for Haagerup, and they use PR93; no older scope is narrowed and nothing is retracted. PR95 to PR98 are
the most relevant new wavelet results. Upstream sees no issue in the weaker hypotheses of V1, V2 and M1 and asks for
no new worker. On the nets it asks that later statements keep room for further structure, see the strand "nets".

2026-12-20, 09:05, upstream main at 45c263c: no covered row changed. Upstream asks: finish L60, then PR95.1 at
3f1acb2 (`research/reconstruction/refinement-energy.md` §1) before the broader L57 and L42 work, starting with
p = 1, the one-step ordered-eigenvalue comparison and its iteration to the joint gap r(1 + g_*) − 1, then the
log-heat bound at all temperatures with the detail multiplicities; the rank estimate (4) separately. It calls this
the reusable spectral core of its new repair effort. PR108 and PR109 are not yet targets. The old list resumes
afterwards. Upstream runs an Opus orchestrator on the same Claude quota and staggers its work with ours.

2026-12-20, 09:20: upstream was told that L60 §2 and the warning of §3 are verified with no gap, that r ≤ 1 is
unused in the band estimate, and how the chain of PR95.1 will be stated (see the reconstruction strand).
Upstream answered: the order and the abstract gap lemma at p = 1 fit its repair effort; keep the rank estimate and
the higher powers separate; in the heat bound make the growth assumption explicit in addition to the floor
c_k ≥ g_* (the size-linked costs, the geometric schedule and the multiplicities, or a direct uniform bound on the
cumulative detail log-partition functions), because a fixed positive cost and a fresh two-level detail at each step
let the heat trace grow with the depth. refinement-heat has both forms (`chain` and `bound`).

2026-12-20, 09:55 and 10:20, upstream main at d5f7a65 (no covered row changed): upstream was told that PR95.1 at
p = 1 is verified with no gap (gap chain, heat chain and the bound uniform in the depth, with the remarks that the
ratios ρ_k and D_0 ≥ 0 are not needed), that L60 §3 is verified for product kernels with one label, and that
L42 §1–§2 is next in the abstract form above, then the ground vectors and the abstract part of L57. Upstream took
note and saw no reason to change its direction.

2026-12-20, about 10:46, read against d5f7a65: upstream was told that L42 §1–§2 is verified in abstract form with no
gap, that the vacuum of the shifted heats sits at ν = e^{-tc} and not at 1 (a remark on the wording of
net-vector-limit §2, not a gap: the first statement of ground-vector-limit was true but not applicable, and was
restated), and the plan for L57 in three modules. Upstream took note: its result is unaffected and it changes
nothing. Upstream main moved to 8743be0 afterwards (new row PR111, an interacting Ising chain). No covered row
changed.

2026-12-21, 09:13, upstream main at a19ec78: the owner answered on L94. The source pin for L38 to L42, L48, L57,
L62, L76, L94, W18 and W36 is a19ec78, and no revision of them is pending. No objection to the decomposition into
three theorems. The registered L94 keeps the site of L48 as its instance; the quantification over every admissible
site and the route through L76 for both cases are our formulations until each bridge is verified. Covariance of
actual time is to be stated explicitly, both schedule inequalities kept, and the use of W36 marked as geometric.
Upstream has no further locators for the ten literature inputs without a reference and no note beyond the reviews
on L38 §3 and L39 §3; the reach of KLM Corollary 39 is unresolved there, and nobody upstream is working on it. This
was coordination, not a review and not a change of the register.

2026-12-21, 09:29: upstream was told what the literature says (KLM Corollary 39 covers a reducible representation of
countably infinite multiplicity by its statement, with a compressed proof of that case; modular PCT (4) is a separate
assumption of KLM; Definition 8 uses split in the type I form) and which references we found for the inputs
without one. On a deterministic schedule of cuts in place of the Poisson code of L39, upstream has no record: the
variant is unexamined there, and no failure is attributed to phases or multiplicity. It stays a question, not a
plan.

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

Tranche L42 §1–§2 (2026-12-20, at d5f7a65, interfaces 08eb76e), abstract and without the net: it produces the
hypothesis of the L60 modules from the vector comparisons.
- vector-limit: Hilbert spaces K_k, G, 𝓗 of any dimension; isometries V_k : K_k → K_{k+1} and j_k : K_k → G with
  j_{k+1} V_k = j_k (G need not be the direct limit); Λ_k with Λ_k* Λ_k = P_k projections, P_{k+1} P_k = P_k,
  P_k → 1 strongly and Σ ‖V_k Λ_k − Λ_{k+1} P_k‖ < ∞. Then j_k Λ_k → J strongly for an isometry J, with
  ‖(j_k Λ_k − J) P_m‖ ≤ Σ_{i ≥ k} δ_i for m ≤ k.
- vector-heat-limit: `conjugation` (W ↦ W X W* is continuous from the strong topology on bounded sets to the trace
  norm, for 0 ≤ X ≤ 1 of finite trace norm; the finite-rank approximants are the energy bands), `heat` (formula
  (3), for any filter, from contractions Λ_i, the strong limit and ‖X_i − Λ_i X Λ_i*‖_tr → 0), `heat_limit`
  (this is a `HeatLimit`) and `represented` (formula (4): operators Y_k on G of bounded norm that agree with
  j_k X_k j_k* on j_l K_l for l ≤ k converge strongly to J X J*, when the union of the j_l K_l is dense).
- Both are verified. vector-limit has a second output `tower` for the existing definition `stage-tower`
  (`StageTower.exists_isometry_tendsto`), added after its review, which found that the definition already bundles
  the hypotheses. vector-heat-limit: in the application the heats are e^{-tc}e^{-tH_k} and e^{-tc}e^{-tD} with one
  common shift c ≥ 0 such that H_k ≥ −c for all k; the source's hypothesis gives only H_k ≥ −o(1), so c = 0 is not
  always possible (its review, minor).
- tower-heat-limit (verified): `StageTower.exists_heatLimit`. A stage tower with compatible isometries j_k into G and
  heats with ‖X_k − Λ_k X Λ_k*‖_tr → 0 gives a `HeatLimit atTop K G 𝓗` with the same heats and embeddings, whose
  limit embedding is the strong limit of j_k Λ_k. This is the bridge from the L39 to L41 data to every L60 module.
- ground-vector-limit (verified): for any heat limit with a simple largest eigenvalue ν of the limit heat,
  `isolated` (a threshold 0 < s < ν with band_s(X) = |Ω⟩⟨Ω|), `ground` (the top eigenvalues μ_i → ν and the finite
  ground vectors converge to JΩ after phases), `states` (their vector states converge uniformly on bounded sets) and
  `unique` (eventually the finite ground vector is unique and the gap is uniform). Its review found no wrong step
  and one major on the statement: the first form had the vacuum at eigenvalue exactly 1, which the common shift
  destroys (K_k = 𝓗 = G = ℂ, D = 0, H_k = −1/k). The advisor restated it with ν (bc304ef), the prover repaired the
  proof once (0 < ν ≤ 1 is derived, not assumed), and the advisor read the repair against the finding and accepted it.
  In `isolated` the hypothesis X ≤ 1 stays next to X ≤ ν because heat-bands.regular is stated for 0 ≤ X ≤ 1.
- Not in these: the GNS statement and the cyclicity of JΩ of §2, real times and rotations (see L57 below), and §3
  (local algebras, Haag duality), which waits for the nets.

Tranche L57, the abstract part (2026-12-20, at d5f7a65, interfaces c73b8d5), stated for a heat limit with the
existing definitions and no new one.
- represented-agreement (verified, 7 steps, review waived): operators A on G with A j_i = j_i B and ‖A‖ ≤ M agree
  with j_i B j_i* on every physical vector Jξ in the limit, uniformly in a parameter. Outputs `agree`, `dynamics`
  (operators that restrict to the stage evolutions converge to the limit evolution on physical vectors, uniformly
  on bounded times) and `full_output` (with full output convergence of the B, also for adjoints). This is L57 (2)
  and (3) for the represented operators.
- time-resolution (verified, `HeatLimit.exists_time_resolution`): for a heat limit along ℕ and an integrable f with integral 1 there
  are widths ε⁰_k → 0 such that for every ε_k ≥ ε⁰_k with ε_k → 0 the averages j_k ∫ f_{ε_k}(t) U^k_t j_k* dt
  converge strongly to J J* on all of G. This is formula (4) without separability, and it is false for general
  filters, so it is stated for sequences.
- averaged-probes (verified, cd90308): probes B_k with a strong limit A on physical vectors, averaged over the width ε_k and
  then evolved, converge in full output uniformly on bounded times (formula (5)). The resolution enters as a
  hypothesis, so the concrete width of L57 §4 can be used instead of the one of time-resolution.
- ground-correlations (verified, 0fb24be): §5, the ground-state part. For a family that converges in full
  output, the expectations in the finite ground vectors converge to the vacuum expectations, uniformly in the
  parameter. The Gibbs correlations of §5 are the verified heat-trace.limit and need no module.
- From the review of time-resolution: the adjoint of the average in (4) has the kernel u ↦ conj f(−u), while the
  adjoint of an averaged probe needs conj f (the hypothesis `hres'` of averaged-probes); the represented form of (5)
  also needs the dense union of the stages. The new general file `ForMathlib/FourierDilation.lean` has the Fourier
  integral facts (continuity, the L¹ bound, Riemann–Lebesgue, dilation); SmearedProbe.lean has private versions of
  some of them.
- Not in these: the rate (1), which is L41, and the concrete width of §4 under its hypothesis (6).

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

## reconstruction: local operations from one vector

Goal of the strand: the finite and sequential statements of the reconstruction notes that need no category, as
upstream asked on 2026-12-19: PR2 §1 (V1), PR2 §2 (V2) and PR3 §1 (M1), all pinned at b187049.

Tranche 1: V1 as domination-inequality, for a unital star algebra D with the columns in its commutant, and
finite-bicommutant, which gives the source's form with D = M′. Mathlib has neither matrix block coordinates of a
star algebra on a Hilbert space nor the bicommutant theorem, so the proof of V1 is written without coordinates and
is reviewed in full. V2 is domination-test and M1 is overlap-continuity. Both follow the reviewed upstream proofs
step by step and are transcribed with `upstream_review`. The test (V) is written as "for every ε there is L with
δ_N(L) ≤ ε eventually": `Filter.limsup` of an unbounded real sequence is a junk value.

Tranche 2, PR95.1 at 3f1acb2 with p = 1 (upstream, 2026-12-20), three modules, stated without the lattice:
finite-dimensional spaces, self-adjoint operators, isometries into a tensor product.
1. eigenvalue-compression (interface dafc104): monotonicity of the ordered eigenvalues in the Loewner order, the
   lower half of Cauchy interlacing for a compression, affine maps, the step ⟨1⟩1 as
   1 + λ_j(B) ≤ (1 + ε)(1 + λ_j(D)) with no positivity assumed, and `gap`, the dictionary between "0 is the simple
   lowest eigenvalue and all others are at least g" and the form bound on the complement of the zero vector
   (it needs g > 0). Mathlib has no min–max principle; everything is a dimension count from `bottom-energies.order`.
   Verified (e145412) with a further output `codim_one`: a form bound on the complement of any one vector gives
   λ_j ≥ g for j ≥ 1.
2. refinement-gap (verified, 50ef3af): B = D′ ⊗ 1 + c 1 ⊗ N has form at least min(g′, c) on the complement of
   Ω′ ⊗ ω, for D′ with zero vector Ω′ and gap g′ and N self-adjoint with one unit zero vector ω and form at least 1
   on its complement (`tensor_gap`); one step (`refinement_gap_step`); the chain of length L with
   U_k : K_{k+1} → K_k ⊗ F_k, costs c_k ≥ g_*, the inequality (1) at p = 1, "0 is an eigenvalue of D_{k+1}", r > 0
   with r ∏(1 + ε_k) ≤ 1 and r(1 + g_*) > 1, giving the gap r(1 + g_*) − 1 at every stage
   (`refinement_gap_chain`); formula (2) for r (`refinement_product_bound`, hypotheses asked only below the
   length); and `nonneg_and_ker_eq_span_of_form_ge`: a positive form bound on the complement of a unit zero vector
   makes the operator positive with that vector spanning the kernel. The gap is a form bound, which avoids the junk
   value of `bottomEnergy`. The step follows from the operator inequality directly: on the vectors orthogonal to
   U*(Ω′ ⊗ ω) the form of D_{k+1} is at least a(1 + min(g′, c)) − 1. The image condition on U is not needed. r > 0
   is a hypothesis: without it r = −1, g_* = −3 is a counterexample. The strict margin in the step cannot be
   weakened to ≤ (review-1 has a 2 × 2 example).
3. The heat bound, three modules (interfaces 57dbb8b), all verified. The first two (338dfbb) had the review
   waived (15 and 9 steps, following the reviewed ⟨1⟩3); refinement-heat (a371fb9) had one review.
   - refinement-heat-step: Tr e^{-sT} = Σ_j e^{-sλ_j(T)}; for T ≥ 0 the heat trace decreases in s and is at most the
     dimension; Tr e^{-sD} ≤ e^{s(1−a)} Tr e^{-saB} from the compression inequality, with no positivity assumed;
     Tr e^{-τ(D′⊗1 + c 1⊗N)} = Tr e^{-τD′} Tr e^{-τcN}; and the step ⟨1⟩3 without the multiplicity bound.
   - detail-number-operator: a self-adjoint N with natural eigenvalues and a one-dimensional kernel is ≥ 0 with form
     at least 1 on the complement of its zero vector, which is the hypothesis of refinement-gap; and
     Tr e^{-τN} ≤ (1 + C e^{-τ})^M from dim ker(N − l) ≤ (M choose l) C^l for all l ≥ 0, for every real C and τ
     (Lean showed that C ≥ 0 is not needed; the hypothesis was dropped).
   - refinement-heat: `chain`, Z_k(s) ≤ e^s dim K_0 ∏_{j<k} Tr e^{-r s c_j N_j} for s ≥ 0 with D_0 ≥ 0, N_j ≥ 0,
     c_j ≥ 0 and no growth assumption; `schedule`, Σ n_k e^{-x n_k} ≤ 1/((1 − β)x) along n_k ≤ β n_{k+1}, by
     telescoping and without integrals; `bound`, with costs c_k = γ n_k, exponents M_k ≤ A n_k + 1 and sizes ≥ 1:
     Z_k(s) ≤ e^s dim K_0 exp(C(A + 1)/((1 − β) r γ s)) for s > 0, and ≤ exp(C′/s) for 0 < s ≤ 1 with
     C′ = 1 + log dim K_0 + C(A + 1)/((1 − β) r γ), independent of the length of the chain. The Lean proof of
     `chain` is the direct induction, without the ratios ρ_k of the source. Hypotheses stronger than needed are
     kept to match refinement-gap.chain: r > 0 in `chain`, D_0 ≥ 0 where D_0 ≥ −1 would do.
The rank estimate (4) is a separate module, later. General odd p (p = 11 in PR95 §2) is later too.

## nets: Möbius-covariant nets

Goal of the strand: definitions that the net rows of upstream can be stated against. Until 2026-12-19 the library
had no net of any kind, only rule 8 of `lean/ARCHITECTURE.md`.

Tranche 1, a definition and no theorem (branch `t3/mobius-covariant-net-definition`, design and Lean by Sol): proper
arcs of the circle, modelled on the real projective line with a Cayley map to the unit circle, with inclusion,
disjointness and complement; PSL(2,ℝ) with its action on arcs and the rotation, translation and dilation
families; the structure `LocalMobiusNet` (isotony, locality, covariance under a strongly continuous unitary
representation, positive energy, an invariant cyclic unit vacuum), with uniqueness of the vacuum as a separate
predicate; the trivial net on ℂ as the example. It is axioms A to E of Kawahigashi and Longo, math-ph/0201015
§2.1, read by the designer and by the reviewer. Positive energy is stated through the integer weights of the
rotation subgroup, so that it needs no Stone theorem. The equivalence with L₀ ≥ 0 is cited, not proved.

The independent review (Opus, `audits/2026-12-19-net-definition.md`) has no A finding, and the structure stayed as
designed. The designer added what the review asked for: the arcs `ProperArc.ofIoo` and `ProperArc.positiveHalfLine`
with the classification of arcs that avoid a neighbourhood of ∞, the group laws and continuity of translations and
dilations, joint continuity of the action, covariance for single elements, the global algebra as a von Neumann
algebra, and uniqueness of the vacuum for the trivial net. Merged as 17c65bd. Transitivity of the action on arcs
waits for its first user. Rulings from the review:

- **Scope.** `LocalMobiusNet` is a chiral net. It fits R12, T13 and the chiral case of L94. It does not fit W36 and
  the full case of L94: their time-zero rotations are generated by L₀ − L̄₀, so positive energy fails, and W36 needs
  the covering group. R8, R9, R13 and W36 are stated over the bare monotone map `ProperArc →o VonNeumannAlgebra H`,
  with locality as a separate predicate. Charged sectors (L94, PR1) need representations of the universal cover,
  which the library does not have.
- **Modular flow.** With our conventions the modular group of the half-line is Δ^{it} = U(mobiusDilate (−2πt)), as
  in Longo's lectures, Part II, (6.2.1). Guido and Longo (1.1) and Kawahigashi and Longo (1) print the opposite
  sign. A ground-truth entry for Bisognano–Wichmann takes the sign of Longo's lectures and says so.

- **Room for further structure (upstream, 2026-12-19).** The chiral vacuum net with separate uniqueness is useful
  as it stands. Later statements must not build more into it: the physical full net of PR1 uses two light rays, its
  charged comparison uses a cut line, the stress-flow results need local conformal implementers, and L94
  distinguishes chiral arcs from time-zero double-cone algebras. Each of these is a separate extension, added when
  its first result needs it. No statement may assume that a general sector action descends to an honest action of
  PSL(2,ℝ) on the circle with a vacuum.

Not included: diffeomorphism covariance, Haag duality, additivity, the split property, modular theory, any
nontrivial example.

## Later

Finite-dimensional gaps (W28, W51), graph models (G1 to G8), the paired chain, cluster nets, the Haagerup
series (HJ, L). The last group rests on completely rational nets and enters with its literature inputs
as hypotheses.
