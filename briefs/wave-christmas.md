# The wave of 2026-12-22, evening

Eight Opus orchestrators, two worker slots each. Read `AGENTS.md`, `STRANDS.md` (the rules at the top and the entries of 2026-12-22 up
to "work stopped"), `briefs/orchestrator.md` and this file, then the files your tranche names. The aim of the wave is L94: build the
cyclic vector code for a given net (step 4), state the star, and make the hypotheses on the net fewer and better understood.

## Rules of this wave

- **Quota.** See the rule in `STRANDS.md`. The weekly pace is no limit now. Keep both slots busy; a worker that only waits is a wasted slot.
- **Do not wait for another tranche's Lean.** Interfaces are the contract. State your modules against the declared outputs of the others and
  let the Lamport proof and its review run at once. In Lean, build on the other tranche's branch or on a local statement file with
  `sorry` under `scratch/`, and merge once the inputs are verified on `main`.
- **Land definitions first.** Others rest on them. The definitions of `modules/cyclic-vector-code-exists/definitions.md` are ruled on, with proved
  Lean in `Definitions.lean`; whoever owns them moves them to `lean/CftAnyons/Defs/` in the first merge, before any module.
- **A new shared definition** gets one independent reader (Opus or Sol), then a message to the advisor with the statement, the verdict and your
  recommendation. Go on with it while the advisor reads. A definition used inside your own tranche only needs no ruling.
- **Merge often, clean up at once** (Tobias, 2026-12-22). Merge a branch as soon as one module on it passes the statement check; do not collect a tranche
  on one branch. A branch with verified work waits at most an hour. After a merge that ends the use of a worktree, remove the worktree and its branch in the same turn; if
  a worker goes on there, let it merge main first. Reuse a worktree for the next module of the same worker instead of asking for a new one. Reviewers and paper provers
  need no worktree. At most two worktrees per tranche. `python3 scripts/mergequeue.py` shows the queue, unpushed commits and idle worktrees; look at it after every merge.
- **Between tranches** talk to each other directly with `t3_thread_send` when an interface must change; the ids are in `STRANDS.md`. The advisor is needed
  for rulings, not for coordination.
- **Every statement is true for a reason you can name.** A hypothesis structure gets an example. A changed argument is called a changed argument.
- End your turn when only a wait for a child is left. Report to the advisor when the tranche is complete, or when it cannot go on.

## Tranches

| Tranche | Database file | Modules |
|---|---|---|
| **words** | `cut-codes.toml` | `run-operators`, `word-fibres`, `label-creation`, `spread-isometry` |
| **law** | `cut-law.toml` | `grid-cut-law`, the error estimate, the assembly `cyclic-vector-code-exists` |
| **vacuum** | `moving-vacuum.toml` | `pasted-locality`, `moving-vacuum`, the existence of its data for a net |
| **circuit** | `cut-circuit.toml` | `cut-circuit`, `cut-code-lifts` |
| **star** | `vacuum-scaling-limit.toml` | `lattice-time-width`, `uniform-inverse-of-code`, then the star |
| **hypotheses** | `modular.toml` | separability from the heat, the commutation theorem for tensor products, `hilbert-direct-limit` |
| **examples** | `examples.toml` | the plane-wave code, a check of all hypotheses on a known net on paper, a free-field net |
| **site** | `induced-site.toml` | `induced-site` (L48), open judgements of coverage, cleanup |

A truths file, if you need one, has the name of your tranche. Entries in other files belong to their tranche.

### words

Source: `modules/word-fibres/proposal.md` and `Draft.lean` on the branch `t3/lean-word-fibres` (without `sorry`, not reviewed; `run-operators.action` is not
yet proved in the form of the interface). First merge: the definitions of part (a) and those of the window operators, since *circuit* needs them.
Then the three modules, which can share one branch. `spread-isometry`: the parent isometry, a label at p goes to M^{-1/2} Σ_{c<M} |Mp+c⟩, and its product matrix;
agree on the form with *circuit*, which consumes it. When you are done, offer *circuit* your slots.

### law

`grid-cut-law` has its interface. Its definitions (b) and several lemmas are proved in `Definitions.lean`; the gap lemma is on paper only. In parallel write the interface
of `cyclic-vector-code-exists` early, with the inputs from the other three tranches as you need them, and tell them. Then the error estimate as its own module:
‖V_k T_k − T_{k+1}‖ is at most a supremum over the torus of a continuous function that vanishes on the diagonal, so it is at most 2^{-k} for a fine grid, and the
choice of the grids L_k that satisfies every divisibility and size condition at once (§§3.2, 3.3 and the repairs R1–R9 of the proposal). Watch the order of the choices: F_k and
J_k come before h_k.

### vacuum

Definitions (c) and (d). `moveGates` is also needed by *circuit*, so land it first. `pasted-locality`: two pasted representations agree on A(I) if the cuts near I agree.
`moving-vacuum`: J_k is strongly continuous, covariant, and intertwines the vacuum with the pasted representation where F_k ≠ 0. **The last clause is a paper proof only and the point
where this construction can still fail**: write it as a Lamport proof first, with xhigh effort, and have it reviewed by a second model. It consumes `grid-cut-law.gaps`. If it is
false or has a gap, tell the advisor at once. Then `moving-vacuum-data-exists`: a net with the hypotheses has the data, from `reference-vacuum-copy`, `two-copy-family` and R5. List
every hypothesis on the net that this uses.

### circuit

`cut-circuit`: creation, moves and insertion as a `BinCircuit` of depth 8 and width 4 for all k, and its action on ι_x. R1, R2 and R4 are part of the statement. The gates have never been written
down with the operators of `word-fibres`; do this first, as statements that elaborate, and test them on a small case. The amplitude must have total square one over the places in the run.
`cut-code-lifts`: §3.3 "Lifts" with R7, from `pasted-locality` and the window operators. Agree with *law* on what the assembly consumes.

### star

Continue the tranche clock. `lattice-time-width` by its reviewed design. An independent review of `modules/uniform-inverse/proposal.md` (use Sol or a fresh Opus), then the module
`uniform-inverse-of-code`, which the advisor has allowed under this name: it does not close L94 and says so. Then the structure of hypotheses `rational-vacuum-net` (shared definition), the
chiral and the full case with the code as a hypothesis, and the final interface that *law* and *vacuum* have to meet, so that the star follows by composition when the code exists.

### hypotheses

(1) Separability of H from an injective trace-class heat; short. (2) The hypothesis `circle-net-tomita-at-middle` is an instance of the commutation theorem (M ⊗̄ N)' = M' ⊗̄ N'. Prove it in
Lean and the hypothesis disappears from the star. The advisor allows this module without an upstream row. Rieffel and van Daele have a short proof with bounded operators and real
subspaces (Bull. London Math. Soc. 7, 1975); this pointer is from memory, so read the source and record it as a truth or as the origin of the argument. Decide which generality is enough:
one algebra with a cyclic vector may do, if the vacuum is cyclic for A(J') under the hypotheses the star already has. Say which. (3) `hilbert-direct-limit`: the Hilbert limit space of a
tower with its isometries, which every limit module takes as a hypothesis. (4) Then look at `split`, `spatial` and `rigid` and report which part could be proved rather than assumed.

### examples

The trivial net is the only net known in the library to satisfy the hypotheses, which is the weakest point of the star. (1) The plane-wave example of `audits/2026-12-22.md` B2 for `CyclicVectorCode` and
`FiniteSpinTower` in Lean. (2) On paper, with exact locators in the literature: does a known completely rational net satisfy **every** field of `IsRationalVacuumNet` in our exact form,
constants and quantifiers included? Go field by field, for a concrete family, and say "open" where no source says it. This goes to `audits/`, and an independent reader checks it. A field that no
non-trivial net satisfies is the most important thing this wave can find. (3) A design note for a free-field net in Lean: which fields can be proved, at what cost, in which
order. Build only after the advisor's ruling.

### site

(1) `induced-site`: Y = F I(X) for the adjoint I of the forgetful functor from the centre, L48, with the literature input it needs. (2) Decide what "not yet judged" in `roadmap.toml` stands for:
W10 items 3–5, A2, L14, L15 and the bridge `unit-code` against what L41 and L57 §4 use. Report what is covered, what is missing and whether anything on the path to L94 needs it, and prove what is
short. (3) The cleanup of `audits/2026-12-22.md` C1–C5 that is still open, and `exists_latticeVectorTower` with maxHeartbeats 400000, the unused hypotheses `_hk` (`collar-arithmetic.arc`) and
`_hn` (its tail), the redundant `hR` (`mark-wave.split`), the private duplicates of `trace_unitPairing`. Small steps, no statement made weaker.
