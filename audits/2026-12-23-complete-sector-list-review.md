# Review of the plan G20, complete sector lists

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. Read: `audits/2026-12-23-complete-sector-list-plan.md` and `briefs/g20-statements.lean` at `0a25dd24`, the definitions they use, the
interfaces of the inputs, and G17 stage 2 at `972f73de`. "Lean" below means a proof without `sorry`, with the axioms `propext, Classical.choice, Quot.sound` only. "Paper" means that I went through the argument by hand.

## Verdict

**I found no counterexample and no blocker.** Every statement is true as typed, on paper or in Lean, given its inputs; modules 6 and 8 rest on G17 stage 2, which is not proved. There is **one major finding**: the two
final statements (`exists_completeSectorList_majorana` and `exists_completeSectorList_centre`) drop the clauses that tie the heats to the rotations. They say less than their docstring and than section 6. The repair is to copy three clauses.
Seven minor findings concern the words of section 6, inputs that are not named, and one wrong reason.

**The author's first suspicion, 3.2 step 3, is settled: it is right.** I proved the theorem `card_add_one_mul_le_one` of module 2 in Lean, with the hypotheses of the brief, and the two counts of module 3 from local equivalence to the vacuum.
These are experiments of a reader, not modules. Nothing changes its status by them.

## 1. Statement by statement

| Statement | Verdict | Reason |
|---|---|---|
| the four definitions | true to the words | Values off the algebras do not enter. `complete` quantifies over K in the universe of H; that is enough for separable H (nit 3). |
| 1 `IsIrreducibleRep.separableSpace` | true, paper | The closed span is invariant under each A(I) and its adjoints, so its projection is a scalar. No split property is needed. |
| 1 `IsTypeIFactor.exists_equiv` | true, paper | For H = 0 the hypotheses contradict `Nontrivial K` (π(0) = 0 and π(1) = 1). Otherwise the multiplicity spaces are separable, and infinite-dimensional by `s` and `t`. |
| 1 `exists_equiv_vacuum` | true, paper | If the complement of J has length δ > 0 in turns, I₀ = J enlarged by δ/5 on both sides, L the next piece of length δ/5 and I = I₀ ∪ L with the point between them are proper arcs. So it holds for J close to the circle. |
| 2 `smul_sum_mul_star_le_one` | true, **Lean** | Also for c ≤ 0 and for empty ι. |
| 2 `card_add_one_mul_le_one` | true, **Lean** | With all hypotheses of the brief. ι may be infinite at the start. |
| 3 `card_sectors_mul_le_one`, `card_sectors_add_one_mul_le_one` | true, **Lean** from module 1 | Proved with local equivalence to the vacuum as a hypothesis, which is module 1. Empty ι is harmless. |
| 3 `exists_areEquivalent` | true, paper | Add σ to the list. c ≤ 1 always (take x = 1), so empty ι cannot meet `hcard`. For c = 1 it says that the vacuum is alone, as it must. See nit 2 on universes. |
| 4 `exists_missing_mode` | true, paper; signs in **Lean** | See minor 7 for the reason in the text. |
| 4 `hasDualityDefect_ramond` | true, paper | For every proper arc I. The unit vectors exist: V(I) ≠ 0 and the cut is an isometry. |
| 5 `exists_areEquivalent_majorana` | true, paper | N = 3 with a defect, (3 + 2)/4 > 1. The vacuum vector of `A` is arbitrary (nit 1). |
| 5 `exists_completeSectorList_majorana` | **true, but does not say what is claimed** | Major 1. |
| 6 `isCompleteSectorList_multiplet` | true, paper, given G17 stage 2 | n = 1 and n = 2 are fine. For odd n the index set has one periodic member. The hypotheses can be met by G17 `realised`. No weights and no existence (minor 1). |
| 7 `existsUnique_character_of_simple` | true, paper | `hz` is met by `cyclic-punctures.family`. It speaks of the unitary centre (minor 3). |
| 8 `exists_completeSectorList_centre` | **true, but does not say what is claimed** | Major 1. Given G17 stage 2. m ≥ 1 is needed, m = 1 is fine. |

## 2. Findings

### Major

**1. The final statements do not tie the heats to the rotations.** `ramond-sectors-realised.example` has the clauses
`Rot x = stripUnitary X₀ (2πx)`, `(S i).spin = ![1/2, 1/16] i` and `(S i).U x = stripUnitary (S i).X (2πx)`. The new statement of module 5 is called "`ramond-sectors-realised.example` with a complete list", but these three are gone,
and module 8 does not have them either. Nothing else replaces them:
- `IsCompleteSectorList` uses only `K` and `π`;
- `IsMobiusSector`, the heat condition and the weight speak of `V`, not of `(S i).X` or `X₀`;
- `SectorsRealised` accepts other heats. On paper, `uniform-inverse-sectors.main` applies to every trace-class heat that commutes with the rotations, for instance to the square of `(S i).X`.

So as typed the energies of the lattice limit could have nothing to do with L₀ or with the weights 0, 1/2, 1/16, m. The words "the whole list is the scaling limit" need them.
*Repair:* copy the three clauses into both statements. The proofs do not get harder: the example has them for n = 1, and `mobius-sectors-realised.main` gives them for module 8.

### Minor

1. **Section 6, all n.** The sentences for even and odd n ("has exactly four, with weights 0, 1/2, n/16, n/16") are the content of no single statement. `isCompleteSectorList_multiplet` starts from a supplied family `S` and has no weights.
   The two claims belong to G17 `realised`. *Repair:* a second output of module 6, for every n ≥ 1, in the form of the example of module 5.
2. **Section 6, n = 16m: "matched one to one, by their twists".** The twists are 1, −1, 1, 1, so they do not determine the match. Section 3.6 says so itself. *Repair:* "matched one to one, with equal twists, with all simple objects …; the twists alone do not fix the match."
3. **"The centre" is the unitary centre.** Modules 7 and 8 quantify over objects with a unitary half-braiding. `centre-semisimple` says explicitly that nothing is proved about the others. *Repair:* say "unitary centre".
   Or state module 7 for the whole centre: the argument of 3.5 does not use unitarity, since the T_h have finite order.
4. **The order of ℓ.** "The scaling limit of one sequence of lattice models for every ℓ < 1" reads as one sequence for all ℓ. In `SectorsRealised` the model depends on ℓ. *Repair:* the approved words of G12, "For every ℓ with 0 < ℓ < 1 …".
5. **3.3 uses inner continuity without saying it.** Strong additivity at ∞ cuts an arc through ∞ into two arcs that *end* at ∞. These are not bounded, and strong additivity does not reach them from bounded arcs.
   One needs `circle-net-consequences.inner`, which uses the rotations; `hR` is there, so the statement is right. `short-arc-extension.line_intertwiner` treats only intertwiners with the vacuum. *Repair:* add the input to module 3.
6. **Module 2: inputs.** Not named: `spatial-split`, `split-arc-algebras.isometries`, and `circle-net-consequences.inner` for duality on the line (what commutes with A(J) for all bounded J off I₂ lies in A(I₂)). The slices and the step from A(I₁) to all bounded arcs
   are private in `IntertwinerSlices.lean`, and `vanish` does not cover step 3. *Repair:* one more output there: an element of A(I₁) ∨ A(I₂) that commutes with ρ(A(I₁)), for ρ localised in I₁ and irreducible on the line, lies in A(I₂).
7. **3.4, a wrong reason.** "x commutes with all products of two fields of I′, because it anticommutes with each field" is false: x = c₂(d)c₂(y) *commutes* with each field of I′, because both of its factors anticommute with it. The conclusion stays.
   The next sentence, "so it commutes with π(A(I′))", needs that π is normal and Kaplansky density for a set of operators; `intertwiner-slices.extend` is stated for arcs only.

### Nits

1. In module 5 `main` and in module 6 the net is any `CircleNet` with these algebras, and its vacuum vector is any unit vector. Module 3 needs rotations that fix it. Replace the vacuum first; all notions used depend on the algebras only.
2. In `exists_areEquivalent` the spaces `K i` and `L` lie in different universes, so they do not form one family. Pass to the endomorphisms on H before adding σ.
3. The docstring of `IsCompleteSectorList` should say that K is in the universe of H and that this loses nothing for separable H.
4. Module 8 puts `Puncture.unit` in the place of z₍₁,₁₎. That they are isomorphic follows from module 7 and the clause on the unit in `cyclic-punctures.family`. The plan does not mention it.
5. "On the line alone there are more representations (solitons)" has no entry in `db/truths/`. Leave it out of a text for outside, or give a source.
6. `IsRamondFrame` must come from G17 and not be defined twice.

## 3. The sketches, line by line

- **3.1.** Right, both parts. Strong continuity on bounded sets suffices, since the unit ball of A(I_k) is separable and metrisable in the strong topology for separable H. The remark for G19 is right too (e ≠ 0 in A(J) is equivalent to 1 in A(I)); there the factor lies between A(I′) and the algebra of a slightly larger arc.
- **3.2.** The inequality and all four steps are right. **Which duality:** the defect of π at I₂ on the circle gives the defect of ρ on the line at once, since bounded arcs off I₂ lie in I₂′. The other direction, that σ(A(I₂)) ⊆ A(I₂) and A(I₂) is all that commutes with the bounded arcs off I₂,
  uses inner continuity, strong additivity at ∞ and Haag duality. v*bv = b′ ∈ A(I₂) gives b = σ(b′), because ρ′ fixes A(I₂). So σ is onto A(I₂), against the defect.
- **3.3.** Right with minor 5. Inequivalent on the circle gives disjoint on the line, both for irreducible members.
- **3.4.** The signs are right: xx′ = −c₂(y)c₂(y′) and x′x = +c₂(y)c₂(y′). An end point of I lies neither in I nor in I′, so one cut serves both arcs. d is real-orthogonal to all periodic vectors, whatever the arc, since y₀ is real.
  For even n the periodic vectors span everything (G17 `even_card_iff`), so no d exists.
- **3.5.** Right. The order in the hexagon does not matter because G is commutative. T₁ = 1 and T_h has finite order, so its eigenvalues lie on the circle. The convention agrees with that of `cyclic-punctures`.
- **3.6.** The four pairs of ℤ/2 have the twists 1, 1, 1, −1. `mobius-sectors-realised.main` asks for simple, pairwise disjoint punctures with e^{2πih} equal to the twist, so the weights m are allowed.
- **Counts.** Consistent with the literature as recorded in the repository: the index is Σd² (`klm-sectors-modular-category`, a candidate). 1 + 1 + 2 = 4 for odd n, four times 1 for even n, and three sectors for the Ising net (`ising-net-fusion-rules`).
  The Gauss sum of the four twists is e^{2πin/16}, which is 1 exactly for 16 | n (checked by number for n ≤ 48).
- **Section 2.** The table agrees with the definitions. "Every member of the final lists has Möbius covariance and positive energy" is in the statements of modules 5 (example) and 8, not in that of module 6.

## 4. Lean experiments

In `scratch/g20-reader/` of the worktree `complete-sectors`, ignored by git. `run.sh` compiles them in the order `G20Index G20Extra G20Step3 G20Main G20List`, as imports of each other.

| File | Content |
|---|---|
| `G20Index` | `index` of module 2, as in the brief |
| `G20Extra` | steps 1, 2 and 4 of 3.2 for an abstract expectation |
| `G20Step3` | step 3: the slices, and the output proposed in minor 6 |
| `G20Main` | duality on the line; `card_add_one_mul_le_one` |
| `G20List` | intertwiners from bounded arcs to all proper arcs; the two counts of module 3, with module 1 as a hypothesis |
| `Missing` | the signs of 3.4 on the whole Fock space |

The prover of module 2 may start from them.

## 5. Not checked

- No Lean proof of modules 1, 4 (beyond the signs), 5, 6, 7, 8, nor of `exists_areEquivalent`. These verdicts are on paper.
- The statements of G17 stage 2 were read as inputs and not reviewed.
- The proofs of the verified inputs. I read their statements, and the proofs only of the three modules under 3.2.
- That squared heats meet all hypotheses of `uniform-inverse-sectors.main` (major 1) is on paper.
- No source of the literature was opened. The comparison of the counts uses the entries of `db/truths/` and general knowledge.
- The remarks on two halves of the theory (nine sectors, Σd² = 16) only by arithmetic, and that nothing collides with G19 not at all.
