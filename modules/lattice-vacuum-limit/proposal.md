# Design of lattice-vacuum-limit (the lattice half of L94: L41, L42 and L57 on the actual ring)

Status: proposal, reviewed (`audits/2026-12-22-lattice-vacuum-limit.md`: accept with changes, no blocker or major; the changes are made).
It waits for the ruling. No interface written.
Source: cft-anyons `a19ec78`, `research/uniform-inverse.md` (L94) §1, `research/net-vector-limit.md` (L42),
`research/physical-time.md` (L57) §§1 to 3, and their reviews.
Draft: `scratch/clock/lv/LimA.lean` (any tower) and `LV.lean` (the rings), over the final statement of
`lattice-vector-tower` (`scratch/bank/VectorTowerFinal.lean`, copied to `VTF.lean`). Run them with `scratch/clock/lv/run.sh NAME`.
A copy is on branch `t3/lattice-vacuum-limit-draft`.

**State.** All statements elaborate. Still `sorry`: `evolution`, `words`, `resolution`, `averaged`, `vacuum` of §2, each with a proof sketch
in §4 that the review checked on paper. Everything else is proved in the draft; `uniform` was printed with the three standard axioms. The
proofs of `agreement`, `heat_limit`, `unique` and `stage-rotation.exists` are the reviewer's.

**Findings.**
- No gap in L42 or L57 §§1 to 3, and no new hypothesis on the net.
- Everything is stated for the Hamiltonians `h_k` without shift. The shifts `δ_k` occur only in `heat_limit`, the
  bridge to the verified theorems on heat limits, where they are derived from the convergence itself.
- `uniform` holds for every unit site, and the site and its dual are chosen before the net. The output `data` of `lattice-vector-tower` has the other order. L94 says "one
  uniform prescription", so the order matters.

## 1. Definitions

| Entry (proposed) | Lean | Sentence |
|---|---|---|
| `vacuum-scaling-limit` | `structure IsVacuumScalingLimit L h A X j J σ : Prop` | `(G, j)` is the direct limit of the stage spaces, `σ` the representation of the observable limit, `J` the limit of the comparisons, both heats converge for every `t > 0`, and both compressions of `M(I)` are `A(I)`. |
| `lattice-vacuum-model` | `structure LatticeVacuumModel Y Y' T W` | The rings with isometries, embeddings, arc algebras and Hamiltonians, with the clauses of `lattice-vector-tower.tower` that describe the lattice. Left out because they follow or stand beside it: the rotation of the comparisons, surjectivity of `π_k`, the bound of the heats at all punctures. |
| `time-resolution-family` | `IsTimeResolution B j J f η` | The averages of `e^{itB_k}` with the weight `f`, and with its conjugate, at width `η_k` converge strongly to `J J*`. |
| `stage-rotation` | `IsStageRotation Y Y' M ρ` | A unitary of the stage algebra that is the ring rotation at every puncture. |
| `lattice-realisation` | `IsLatticeRealised Y Y' A Rot X` | The conclusion of `uniform` for one net and one site: tower, schedule, model that represents the net, surjective `π_k`, vacuum scaling limit, rotations. |

The first one is the display of L94 §1. With it the star is one line, and the other clauses are theorems about every
vacuum scaling limit, for the chiral and the full input alike.

## 2. Any local observable tower

`S` is a stage tower with finite-dimensional stages, `O` its observables, `L` a local structure, `h k ∈ 𝔄_k`.

| Module | Output | Statement |
|---|---|---|
| `vacuum-scaling-limit` | `exists` | Haag duality, inner continuity, `L.Represents A`, trace-norm convergence of `e^{-tπ(h_k)} - Λ X^t Λ*` and one bound for all `‖e^{-t h_k}‖` give `G, j, J, σ`. |
| | `unique` | They are unique up to one unitary. |
| | `agreement` | For `ζ ∈ G`, `M` and `ε > 0`, eventually `‖σ_k(y)ζ - j_k π_k(y) j_k* ζ‖ < ε` for all `y ∈ 𝔄_k` with `‖y‖ ≤ M`. It turns each limit for one version of the dynamics into the other. |
| | `heat_limit` | `δ_k → 0` and a `HeatLimit` with the heats `e^{-(π(h_k)+δ_k)}`, for self-adjoint `h_k`. |
| | `evolution` | `j_k e^{itπ(h_k)} j_k* Jξ` and `σ(e^{it h_k}) Jξ` tend to `J U(t) ξ`, uniformly for `|t| ≤ T`. |
| | `rotation` | Powers of unitaries `ρ_k` with `π(ρ_k) Λ_k = Λ_k Rot(s_k)` converge, on the ring and represented. |
| `scaling-limit-products` | `words` | Ordered products of time translates of bounded sequences that act on `JH` like `b_i`, with adjoints, uniformly for independent times in `[-T, T]^m`. |
| | `reducing` | A fixed observable that commutes with `P` satisfies the hypotheses of `words` with its compression. |
| | `representatives` | So do the local representatives of L42 (2), for every operator of the net. |
| | `resolution` | One `ε₀ → 0`; every slower `η → 0` is a time resolution. |
| | `represented` | For a time resolution, `σ_k` of the average of `e^{it h_k}` also tends strongly to `J J*`. |
| | `averaged` | For a time resolution, products of averages of arbitrary bounded sequences converge to the products of the translates of the compressions. |
| `scaling-limit-vacuum` | `vacuum` | For surjective `π_k`: `σ` irreducible, `JΩ` cyclic. For ground vectors `ω_k` with energies `E_k`: `E_k → 0`, the rays converge to `JΩ`, there is a uniform gap, and the states converge to `⟨JΩ, σ(x) JΩ⟩`. |

## 3. The rings

| Module | Output | Statement |
|---|---|---|
| `stage-rotation` | `exists` | There is exactly one stage rotation. |
| `lattice-vacuum-limit` | `sizes` | `M_k` strictly increasing, `2 m_k ≤ 2 L (1 + log M_k)`, `2 m_k / M_k → 0`. |
| | `limit` | For a site with dual and vacancy, a net with dynamics, rotations, Haag duality and inner continuity, a finite spin tower with `n_0 ≥ 2` and a schedule: a lattice vacuum model that represents the net, surjective `π_k`, a vacuum scaling limit, stage rotations `ρ_k`, and `(ρ_k^{R_k m_k})^{q_k} → Rot(u)` for `q_k / n_k → u`, on the ring and represented. |
| | `site` | Every unit site has a dual in the unitary centre with a central standard solution. |
| | `ready` | For a unit site and a net with a finite spin tower: a tower with `n_0 ≥ 2`, `n_k² ≤ c_k` and a schedule. |
| | `uniform` | Every unit site has a dual such that every net with these properties and a finite spin tower is lattice realised on it. The dual does not depend on the net. |

## 4. Proofs still to be written

- `evolution`: `heat-functions.unitary` and `represented-agreement.dynamics` for the heat limit; the phases `e^{itδ_k}` tend to 1
  uniformly on bounded times.
- `words`: the hypotheses give full output of `π(x_{i,k})`; `output-words.translate`, `product`, `reindex`, then
  `represented-agreement.full_output`. The shifts cancel in a time translate.
- `resolution`: `time-resolution.resolution` for `f` and its conjugate, maximum of the two widths; phases by dominated convergence.
- `averaged`: `averaged-probes.average`, then as in `words`. The integral in `𝔄_k` commutes with `σ` and `π`.
- `vacuum`: `observable-limit-irreducible`, `vacuum-gns`, `ground-vector-limit`. The gap passes from the heat to `h_k` by Jensen:
  `e^{-⟨ψ,Hψ⟩} ≤ ⟨ψ, e^{-H}ψ⟩` for unit vectors.
  The case of a zero stage space is empty and does not occur on the rings, since `Λ_k Ω` is a unit vector.

Private lemmas to make public instead of proving them again: `stripUnitary_exp_neg` (`ConcreteTimeResolution.lean`), `re_inner_exp_ge`
(`ExpPerturbation.lean`), the naturality of the ring rotation in the puncture (`bank-cut-independence`, `ring-of-blocks`).

**Examples.** The trivial net is lattice realised in every unitary fusion category (`nonvacuous` in `scratch/clock/review-lvl/Triv.lean`,
proved). This goes to the end of the file as an `example`. It needs the finite spin tower of the trivial net, now an anonymous
`example` in `Defs/FiniteSpinTower.lean`, as a theorem `Nonempty (FiniteSpinTower …)`.

## 5. Comparison with L94 §1

| Clause of L94 | Where | Difference |
|---|---|---|
| Fixed site `Y`, increasing `M_k`, `K_k = Hom(1, Y^{⊗M_k})` | `uniform`, `sizes`, `LatticeVacuumModel.tower` | none |
| Local Hermitian `H_k`, range `O(log M_k)`, vanishing angular range | fields `isSelfAdjoint`, `terms`; `sizes` | none; one element for all punctures |
| Period of one coarse cell | field `period` | none, at every puncture |
| Unital local embeddings, intertwining isometries | fields `α`, `injective_α`, `intertwine`, `loc`, `arc_eq` | local means: eventually `α` carries `I` into every `J` with `I ⋐ J` |
| `j_k`, `G`, `σ`, `M(I)`, `J` | `vacuum-scaling-limit` | none; unique by `unique` |
| Heat limit in trace norm, represented heats strongly, all `t > 0` | fields `tendsto_heat`, `tendsto_rep_heat` | `e^{-tD}` is `X^t` |
| `J* M(I) J = J* (M(I) ∩ {P}') J = B(I)` | fields `compress`, `compress_reducing` | the second is written with the commutant of `P`, as in the source |
| Both real-time evolutions, locally uniformly | `evolution` | none |
| Ordered products of reducing representatives, with adjoints | `words`, `reducing`, `representatives` | stated represented; on the rings by `agreement`; sequences allowed, so the local representatives are included |
| L57 §3, arbitrary bounded observables after an average | `resolution`, `represented`, `averaged` | `averaged` is stated represented, on the rings by `agreement`; convergence is asked on `JH` only, which is weaker than in the source; stated for stage sequences, which reach every element of the C*-limit |
| `G` is the vacuum GNS space (L42 §2) | `vacuum` | none |
| Rotations (L42 §3) | `limit`, `uniform` | also represented |
| Double cones of the full net | not here | belongs to the star (`cylinder-generation`) |
| L57 §5, Gibbs correlations | not here | not in L94; follows from `words` and `tendsto_heat` |

**Hypotheses on the net:** `NetDynamics`, `IsRotationCovariant`, `IsHaagDual`, `IsInnerContinuous` and a `FiniteSpinTower`.
Everything else in the inputs of L94 (type III, finite index, split, strong additivity, conformal covariance, the sector identification)
enters only through the finite spin tower, which is supplied by `finite-spin-tower-exists` and the vector code.

## 6. Questions for the ruling

1. Are the bundles `vacuum-scaling-limit` and `lattice-vacuum-model` accepted? The alternative repeats 15 clauses in every statement.
2. Is `uniform` the statement the star should cite, with the general theorems of §2 applied to its limit?

The review recommends yes to both.
3. `sizes`, `site` and `ready` use nothing of the limit, and `lattice-vector-tower.data` repeats `site` and `ready`. I propose to keep them here,
   since the modules they would move to are verified or accepted.
