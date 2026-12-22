# Review of the design of refinement-step

**ACCEPT WITH CHANGES.** No blocker, no major, nine minors, five nits.

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/refinement-step/proposal.md`,
`scratch/bank/RefinementStep.lean`, `scratch/bank/RefinementExample.lean`. Source: cft-anyons `a19ec78`, L41 §§2-4 and its
review, W18.

I found no false statement among the fifteen, no contradictory hypothesis and no gap in L41 §3. Two of the fifteen are proved
in the review files (`groupWord_groupWord`, `groupCode_apply`). The other thirteen are **not proved**: I judged them on
paper, and by computation where marked (c). The changes concern the interface to the clock, the split and the database.

## Evidence

Both files of the author elaborate at the stated limits; the draft has exactly fifteen `sorry`, the example none. Mine
are in `scratch/bank/`, which git ignores:

| File | Content | `sorry` |
|---|---|---|
| `ReviewRefinementGroup.lean` | `groupWord_append`, and from it `groupWord_groupWord` | none |
| `ReviewRefinementClock.lean` | `groupCode_apply`; the clock's comparison is `groupCode … markWave` after regrouping | one, the draft's `groupCode_markWave_letters` |
| `ReviewRefinementCollar.lean` | an example with a non-empty collar clause | none |
| `ReviewRefinementInst.lean` | instances, norm and heartbeats of the stage algebra | none |
| `ReviewRefinementIndex.lean` | index conventions, by `decide` on small rings | none |
| `ReviewRefinementDraft.lean` | the draft with the changes n2 and n3 (`blockPowerIso`), still elaborating | the fifteen |

(c) is a Python model with Y = ℂ^k, k = 2, 3, random copies, vacancies, pair isometries and gates, with the index maps
copied from the Lean text. It is strict, so it says nothing about associators. Two seeds, errors below 10⁻¹³:

- marks: 62 checks, R ≤ 4, R' ≤ 6, n ≤ 2 (norm: n ≤ 3), with R not dividing R', R = 1, R' = 1, n = 1; no failure;
- gate lifts: 268 per seed, sizes 0 to m + 2, every start, m = 1 to 4, Λ empty, one element, with and without `none`,
  arbitrary χ, two choices of the lift off the code;
- full step (3): ten parameter sets, n = 1 to 3, t = 2s, R = 4 with R' = 2, d' = 1, gates of size 0, m + 1 and through the seam;
- `groupCode_markWave_letters`: 56 cases as multisets of words, n ≤ 3, R ≤ 4.

## 1. The fifteen open statements

| Statement | Verdict | Why |
|---|---|---|
| `markSplit_orthonormal` | accept | (c). Uses R ∣ 2R'; it fails for some pairs without it. |
| `markWave_split` | accept | (c). Children 2p, 2p + 1 through `p.val`; n = 1 gives 0 and 1. |
| `markWave_norm` | accept | (c). nR configurations of weight 1/(nR). |
| `markWave_shift` | accept, but unused (m8) | The number of marks is invariant; true also for R = 0. |
| `groupWord_groupWord` | accept | Proved, all n and a including 0. |
| `groupWord_detailInsertion` | accept | Naturality and coherence; no hypothesis on `i` is needed. n = 0 is an identity. |
| `exists_blockGate` | accept with change (m3) | `ring-of-blocks.gate` and `unit-code-ring.arc` at f = 𝟙. a = 0, a = m, j ≥ m are fine. |
| `exists_singleGate` | accept | ∃ W before ∀ h is right, and is why `plain` is needed: `unit-code-ring.arc` wants finitely many letters. |
| `groupCode_apply` | accept | Proved. Not definitional: it needs `unitWord id (b ∘ w) = unitWord b w`. |
| `groupCode_isometry` | accept | (c). The unit has trace 1 in the pairing of `Puncture.unit`. d = 0 is the zero space. |
| `groupCode_markWave_letters` | accept with change (m1) | (c). True, but proved a second time by the clock. |
| `exists_gateLift` | accept | (c). Oversized runs equal those of min(size, m) as sets, size 0 gives a phase. |
| `exists_layerLift` | accept | Order of the product as in `BinCircuit.op`; empty layers are fine. |
| `exists_pairUnitary` | accept | Both families have index Fin d × Λ. Λ, Λ' or d empty is consistent with `hμ`, `hP`. |
| `exists_pairLift` | accept | (c), with a different isometry at each parent. |

Index conventions, decided in Lean: `finRotate m ^ (-j)` reads position i at i - j, so the run occupies j, …, j + a - 1 and
is `cyclicArc m a j`; `ZMod.finEquiv` keeps values; position i of `Fin (n * 2)` is child `i.modNat` of parent `i.divNat`.

## 2. `refinementStep` and `stageStep`: accept

- They say L41 (3). The first identity holds for every element of the stage algebra as an equation of operators on the whole
  old neutral ring. The second is on the group code.
- Quantifiers: G and V are chosen before `∀ ι`, and α = Ad G ∘ ι has the same G. In `stageStep` V and α come from one existential.
- Usable for `StageTower` (V is a linear isometry; with Λ_k = C_k T_k the errors are those of the finite tower, because C_k is
  an isometry) and for `Observables` (field `π_α_comp_V` literally). The collar iterates: a run of 2k + 2δ children is a
  run of parents of the next stage, with the same shape of `hold`. Other arcs are first rounded outward by `stageArc_mono`.
- No hypothesis implies the conclusion. The bank equation is not one in `stageStep`; `existsUnique_bankEmbedding` supplies ι.
- **Collar clause.** It is consistent and not vacuous. `ReviewRefinementCollar.lean` satisfies every hypothesis with three
  parents, t = 1, s = 2, d = 1, d' = 2, depth 1, width 2, a gate exchanging the children 5 and 0, and k = 1: 2·(2 + 2) < 12.

## 3. Database entries

| Entry | Verdict |
|---|---|
| `neutral-ring` | accept. By `rfl` it is the clock's `RingSpace (𝟙_ (Center C)) (𝟙_ C)`; its pairing is `exactPairingUnit`. |
| `ring-postcomposition` | accept. Mathlib and the library have only the linear map `Linear.rightComp`. |
| `stage-algebra`, `stage-algebra-equivalence`, `stage-projection`, `stage-arc-subalgebra` | accept |
| `group-code-map` | accept with change (n2). More general than `idle-comparison`, not a duplicate; `group-copies` is one choice of `g`. |
| `group-mark-wave` | accept. It occurs in `stageStep`. |
| `mark-split` | reject as an entry (m2) |
| `arc-unitary-layers` | accept, narrowly |

`ArcUnitaryLayers`: the clauses are stated in `angular-collars` and again in the outputs `exists_layerLift` and
`refinementStep`, so the condition of the ruling is met. If `refinementStep` becomes private, only one new output states them,
and the entry should go. I recommend to keep `refinementStep` public: it is the form in which L41 states G and V.

**Stage algebra: sound.** There is one instance, `CStarAlgebra`; ring and star reached by inference agree with it by `rfl`.
Default limit 200000, measured here: norm rule 5136, `Observables` 2225, `Local` with arbitrary arcs 1620. The proposal's
figures are confirmed. It also compiles as a `module` with an exposed public section.

## 4. The interface to the clock

- The clock's definition now exists: `idle-comparison` in `db/definitions/unit-code.toml`. For it the equation
  C_k = groupCode g_k (markWave n_k R_k) is **true after regrouping**, with g_k the regrouped `group-copies`.
  `ReviewRefinementClock.lean` proves this from the draft's open letters statement. As written in §6 it does not typecheck:
  C_k lives on nR cells B = Y^{⊗b}, the group code on n(Rb) cells Y (m1).
- It is L41's C_k: spins at blocks 0, R, …, one uniform idle mark over all N positions, amplitude N^{-1/2}, the mark at a
  group's first block included.
- **The counterexample is right.** The word without a mark is an isometry, covariant and compatible with the lifted spin
  matrices, and the pair step sends it to the word without a mark, orthogonal to the range of C_{k+1}. The converse claim
  (C = groupCode g χ for a unit vector χ, n ≥ 2) is also right, given that the lifts vanish off the group code, as in L41 §2.

## 5. Sketches and split

No idea is missing.
- *Matching complements.* Done by `unit-isotypic-unitary.extend`, verified, with exactly the needed form.
- *Unitarity off the code.* Correct, and simpler than sketched (m5).
- *Seam.* Correct: `gate` and `arc` hold for every start, and the seam phase of the unit is 1.
- *Regrouping.* `flatten` is a detour. State `groupWord_append`; `groupWord_groupWord` is then one short induction.
- *Vacancies group by group.* Correct, with the same append lemma and its analogue for `insertAux`.

One sitting each, except `group-pair-step` (m6). Missing inputs: m4.

## 6. L41 §3

No gap and no false step. The passage "Extend their identification to a unitary morphism of the whole child pair by matching
complements" is complete once one notes that both copy spaces have dimension d(R + 1) in the finite-dimensional Hom(1, Y^{⊗2s}).
R ∣ 2R' in place of R ∣ R' is a correct weakening.

## Findings

- **m1, minor. The equation of §6 and `groupCode_markWave_letters`.** The clock's `neutral-ring-idle.groups` (open) already
states C_k in group words on the ring of blocks, so the sum over the marks would be proved twice.
*Repair:* replace the letters statement in `group-code` by the short form for arbitrary `g`,
`groupCode g (markWave n R) (spinWordBasis n d w) = (√(n*R))⁻¹ • ∑ a : Fin n, ∑ i : Fin R, groupWord fun l ↦ g (w (ZMod.finEquiv n l), if l = a then some i else none)`,
and state in §6: `idleComparison hR b` followed by `blockPowerIso Y b₀ (n * R)` and the cast to `n * (R * b₀)` is
`groupCode (fun p ↦ groupCopies b p ≫ (blockPowerIso Y b₀ R).hom) (markWave n R)`, for the pairing `exactPairingUnit`.
Name its owner (I suggest `lattice-vector-tower`), which uses `groups`, `flatten` and `groupWord_groupWord`.
- **m2, minor. `mark-split` is not needed.** `exists_pairLift` takes any μ. *Repair:* `mark-wave` returns
`∃ μ, orthonormal ∧ ∀ l', ∑ l, markWave n R l * ∏ p, μ … = markWave m R' l'`; the matrix stays private.
- **m3, minor. `exists_blockGate` asks for a unitary T.** `neutral-ring-spin-action` needs the same membership and action for
spin matrices that are not unitary. *Repair:* drop `hT`, `hT'`; conclude the arc membership and the action for every T, and add
the clause "if T ≫ T† = 𝟙 and T† ≫ T = 𝟙 then W is unitary".
- **m4, minor. Undeclared inputs.** `block-gate`: `spherical-trace.nested` (the block solution is standard) and the rule that the
diagonal blocks determine a natural family (`NaturalFamilyRules`). `group-code`: `neutral-ring-schedule.reassociate`.
`group-gate-lift`: `neutral-ring-schedule.words`, `unit-isotypic-unitary.extend`. `group-pair-step`: `neutral-ring-schedule.words`.
- **m5, minor. Lift of a gate.** The words (u, l) and the combinations ∑ f(u', u)(u', l) are two finite families of orthonormal
copies in X^r. *Repair:* take B from `unit-isotypic-unitary.extend`; Π is then not needed.
- **m6, minor. Split.** *Repair:* make `exists_pairUnitary` its own module, with inputs `insertion-isometry`,
`neutral-ring-schedule.words`, `group-words` and `extend`. It does not wait for `block-gate`. Put `groupWord_append` first in `group-words`.
- **m7, minor. Norm rule.** `Local.Represents` needs a bound in the norm of the stage algebra. *Repair:* add the output
`‖stageEquiv Y M a‖ = ‖a‖` to `stage-algebra`; the one-line proof is in `ReviewRefinementInst.lean`.
- **m8, minor. `markWave_shift` has no consumer.** Covariance is `neutral-ring-idle.rotation`. *Repair:* drop it.
- **m9, minor. Example.** Its collar clause is empty. *Repair:* use `ReviewRefinementCollar.lean` for the accepted example.
Keep the one-parent example only for the oversized gate.
- **n1.** `0 < d'` is not needed: for d' = 0 the word space is zero and W = 1 works. It is harmless (`d_pos` in the tower).
- **n2.** Remove `letI := Classical.decEq _` from `groupCode`. It blocks `rfl` between the sums; the draft elaborates without it, and with the landed `blockPowerIso`.
- **n3.** `blockPowerIso` has landed (`Defs/BlockPower.lean`), `neutral-ring-schedule` is verified and `ring-of-blocks` accepted. Update §§4, 6, 9.
- **n4.** Two theorems raise the limit to 400000. Name G and V by separate existentials instead of nested `let`.
- **n5.** `ring-of-blocks.gate` writes `a * m` and an integer start, the draft `s * a` and a natural one. Use the landed form.

## Required before a ruling

m1, m2, m3 and m4, since they change interfaces. The rest can go to the provers with this report.
