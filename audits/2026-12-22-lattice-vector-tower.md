# Review of the design of lattice-vector-tower

**ACCEPT, with the changes m1 to m4 made in the interfaces.** No blocker, no major, five minors, five nits.

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/lattice-vector-tower/proposal.md` and
`scratch/bank/VectorTower.lean`. Source: cft-anyons `a19ec78`, L41 §§3, 4, L42 §1 and their reviews, with L57 and L94 for the
consumers.

I found no false statement, no contradictory hypothesis and no gap in the source. The draft is now fully proved: with the
verified `stageStep` in place of the local copy it has no `sorry`. The findings concern what the final statement leaves out.

## 1. What was checked in Lean

Files in `scratch/bank/`, which git ignores. Both elaborate at the default heartbeat limit except `review_consumer` (1000000). Every
`#print axioms` in them gives exactly `propext`, `Classical.choice`, `Quot.sound`.

| Name | Content |
|---|---|
| `VectorTowerReview.lean` | The draft with `stageStep` from `Results/Fusion/RefinementStep.lean`; includes `exists_latticeStageTower`, `exists_latticeVectorTower` and both examples |
| `review_unshifted` | exp(-t π(h_k)) - Λ_k X^t Λ_k† → 0 in trace norm for every t > 0, no shift |
| `review_norm_exp_le` | ‖exp(-t(a + δ))‖ ≤ 1 gives ‖exp(-t a)‖ ≤ exp(tδ) in every C⋆-algebra |
| `review_period` | At every puncture the site Hamiltonian commutes with the ring rotation by R·m sites, if K commutes with the bin shift |
| `review_consumer` | From the outputs and the verified limit modules: the Hilbert limit, L42 (3), (4) for the unshifted h_k, L42 (5), and the bare rotations |
| `review_hypotheses` | For every net with `net-dynamics` and a finite spin tower, on any H and in every unitary fusion category, all other hypotheses can be met |
| `review_latticeArc_cellArc`, `_short` | The algebra of a run's own cell arc is that of the run, also at the seam; an arc without a run gives the scalars |
| `VectorTowerReviewInfinite.lean` | A finite spin tower over a net with `net-dynamics` on ℓ²(ℕ) |

`review_consumer` also assumes rotation covariance, Haag duality and inner continuity of the net, as the limit modules do.

## 2. The final statement against the source: accept, with m1 to m3

- **Quantifiers.** Right. S, α, L, h and δ are chosen once, before t, T₀ and ε. The Hamiltonian h_k is one element of the stage
  algebra. Its block at every puncture is the clock Hamiltonian, so nothing depends on the puncture.
- **Rings.** Right. The clock lives on the ring of n·R blocks B = Y^{⊗m}, the algebras on n·(R·m) sites, and `siteRegroup` passes between them.
- **C_k.** Right. `siteCode` is `groupCode g_k (markWave n_k R_k)`, with g_k the regrouped `groupCopies`: the spin sits at block 0 of its
  group and one idle mark is uniform over all n·R blocks. It equals the clock's own comparison map by `clock-group-code`.
- **L_k.** Right. It is the circuit of the spin tower and maps old spins to new spins: V_k C_k = C_{k+1} L_k, as in L41 (3).
- **Real times.** The sign is that of the source. The clause holds for the unshifted h_k.
- **Locality.** `L.Represents A` and the local tower are what L42 (2) and (5) need (`review_consumer`). The support in later stages holds eventually;
  the collar of a single step, stated in L41 §4, stays inside `lattice-stage-tower`. No consumer needs more.
- **Time width.** Nothing it needs is lost. It can be derived from `IsSiteHamiltonian`, Λ_k = C_k T_k, `neutral-ring-heat.band`,
  the field `exp_K_comp_T` and n_k² ≤ c_k from `spin-tower-repad.ready`. This is a paper argument, not checked in Lean.

Dropped although proved: the unshifted heat (m1), the period (m2), and three clauses that module 11 discards or leaves to module 10 (m3).

## 3. Hypotheses and definitions

**The hypotheses hold together**, also for a net that is not finite-dimensional. `review_hypotheses` reduces everything to the existence of
a finite spin tower, and the ℓ² file gives one. The local algebras of that example are scalars, so it does not test Haag duality; this is not a
hypothesis of the tower.

| Definition | Verdict |
|---|---|
| `latticeArc` | accept. Seam and arcs near the full circle are correct: the cells inside a proper arc form one run of at most M - 1 cells, and the algebra is that of this run. Too short arcs give scalars, which is harmless because `Represents` is eventual. |
| `siteRegroup`, `siteCode` | accept. Both occur in the final statement. |
| `IsSiteHamiltonian` | accept. At most one element satisfies it (`unique`), and one exists for self-adjoint K. It is the clock Hamiltonian of L41 (1), idle terms and program included. A predicate is the right form. |
| `stageObservables` | accept, as an abbreviation. |
| `LatticeSchedule` | accept. Satisfiable for every n ≥ 2, d and c. The one condition nR > c_k implies the source's nR > ‖K_k‖. |

## 4. The energy shift: accept, with the advisor's condition

The condition is right, and it is met. The unshifted clause is `tendsto_siteHeat` at δ = 0, three lines.

- The verified lower bounds give H_k ≥ -ε only from some stage on, so 0 ≤ X_k ≤ 1 really needs a shift. Constants δ_k → 0 are the
  mildest one: no factor remains in the limit, and h_k and h_k + δ_k have the same limit heat.
- `vector-heat-limit.heat` and `.represented` do not ask for contractions. L42 (3) and (4) therefore hold for h_k itself. This is in `review_consumer`.
- Only `tower-heat-limit` needs the shifted heats. It gets positivity, the bound 1, injectivity and the limit.
- A scalar shift changes neither the eigenvectors nor the represented dynamics. So the star can be stated for h_k alone, with δ_k internal to the proof.
- In `concrete-time-resolution` the Hamiltonian must match the heat. If the shifted heat is used there, use h_k + δ_k.

## 5. The split: acyclic, inputs almost complete

I compared the constants used by each output, transitively, with the table.

| Modules | Result |
|---|---|
| 1, 2, 3, 4, 5, 8, 9, 11 | inputs as declared |
| 6 `site-spin-lift`, 7 `site-clock-hamiltonian` | also use the rules of natural families (`NaturalFamilyRules`), directly or through helpers (m4) |
| 10 `lattice-ring-heat` | also uses `stage-algebra.projection` (m4) |

- `lattice-representatives` is strong enough: it concludes exactly `L.Represents A`, with ‖x_k‖ ≤ ‖a‖ over all punctures and both strong limits.
- No output is unused. `lattice-ring-heat.rotation` and `lattice-stage-tower`'s V_k C_k = C_{k+1} L_k do not reach the final statement (m3).
- `refinement-step` is verified, so 8 and 11 no longer wait for anything outside the tranche.

## Findings

- **m1, minor. Unshifted heats.** The final statement gives the heat limit only for h_k + δ_k.
  *Repair:* add the trace norm limit of exp(-t π(h_k)) for every t > 0, and ‖exp(-t h_k)‖ ≤ exp(tδ_k) for t ≥ 0. Proofs: `review_unshifted`, `review_norm_exp_le`.
- **m2, minor. The period is stated nowhere.** L41 §§1, 2 and L94 say that H_k has the translation period of one coarse cell. No output says so, and
  the field `shift_comp_K` is otherwise unused. *Repair:* add `review_period` as an output `period` of `site-clock-hamiltonian` and a clause of the final
  statement. New inputs of 7: `ring-clock-local.period`, `sparse-program.shift`, `ring-of-blocks.rotation`.
- **m3, minor. Clauses lost in the assembly.** All are proved, up to the self-adjoint terms in (a). *Repair:* add to the final statement
  (a) h_k is a sum of terms, one on each pair of neighbouring blocks, from `site-clock-hamiltonian.exists`. L94 says "local Hermitian Hamiltonians", so also state
  that each term is self-adjoint; the output does not say it, and replacing x_j by its real part (x_j + x_j†)/2 gives it, since h_k is self-adjoint and the arc algebras are star-closed;
  (b) the rotation by one group is unitary and intertwines Λ_k with the rotation of the net by 1/n_k, from `lattice-ring-heat.rotation`;
  (c) V_k C_k = C_{k+1} L_k, the second identity of L41 (3). This one cannot be recovered from the final existential.
- **m4, minor. Undeclared inputs.** *Repair:* declare the module that owns `NaturalFamilyRules` for 6 and 7, or move `norm_eq_iSup_block` to `stage-algebra`; declare
  `stage-algebra.projection` for 10. The compiled 6 also mentions `angular-collars` through a generated congruence lemma only; do not import it.
- **m5, minor. Examples.** Both examples of the draft use specially built towers. *Repair:* use `review_hypotheses` as the example of the interface. It covers every net that
  has a finite spin tower, and the private one-letter copies can go.
- **n1.** Give `LatticeSchedule` instances `NeZero (W.R k)` and `NeZero (W.m k)`. The `haveI` inside the statement then disappears.
- **n2.** `W.L` (a constant) and `L` (the local tower) clash. Rename the constant.
- **n3.** The docstring of `latticeArc` cites note 3 of L41; it is note 3 of `briefs/l94.md`.
- **n4.** Proposal, State, §3, §6 and §7.1: `stageStep` is on `main`, and the conclusion is no longer waiting.
- **n5.** The notes of `vector-heat-limit` foresee a common shift and say nothing supplies vanishing ground energies. `ring-clock-family` now supplies the lower bound; update the note.

## Not checked

- `lattice-time-width` in Lean, and whether it needs further conditions on the numbers.
- An infinite-dimensional example with Haag duality.
- The real-time limit on the Hilbert limit in Lean; only its finite-stage input is in the final statement.
- The statements of the verified input modules, beyond reading those used here. Proof style was not judged.
