# Review of the design of lattice-vacuum-limit

**ACCEPT WITH CHANGES.** No blocker, no major, four minors, seven nits.

Reviewer: Claude Opus 5.6, 2026-12-22, independent of the design. Object: `modules/lattice-vacuum-limit/proposal.md`,
`scratch/clock/lv/LimA.lean` and `LV.lean`. Source: cft-anyons `a19ec78`, L94 §1, L42, L57 §§1 to 3 and their reviews.

I found no false statement, no contradictory hypothesis and no gap in the source. Of the eight statements that are still `sorry`, three
now have a Lean proof (`heat_limit`, `unique`, `stage-rotation.exists`). The other five (`evolution`, `words`, `resolution`,
`averaged`, `vacuum`) I checked on paper only (§3). The minors concern what the final statement `uniform` and the table in §5 leave out.

## 1. Findings

1. **minor**, `uniform`: it says that some object `D` of the unitary centre works, and nothing about `D`. Ruling 2 of `briefs/l94.md`
   asks for every admissible site, and the registered L94 has the site of L48. That site cannot be put into `uniform`, so the star would
   have to go back to `site`, `ready` and `limit`. *Repair:* quantify over the site: for every `u : UnitSite C` there are a dual `D'` and
   a standard pairing such that for every net the conclusion holds. The present proof gives this unchanged (`uniform_forall_site`,
   proved). The existence of a unit site is `UnitSite.exists_power_eq_one`.
2. **minor**, `uniform`: rotation covariance is a hypothesis, but the conclusion does not mention rotations. The hypothesis is therefore
   unused (`uniform_no_rot`, proved), and the rotation limit of L42 §2, which `limit` has, is lost in the statement the star is to cite.
   *Repair:* add the clause on `(ρ_k^{R_k m_k})^{q_k}` to `uniform`. The represented half is in `uniform_forall_site`; the half on the
   ring comes from `limit` in the same way.
3. **minor**, `resolution`, `words`, `averaged`: L57 states (4), (5) and the products "for either version of the dynamics". The draft has
   (4) only on the rings and the two products only in the representation. The table in §5 says "none" for the products, and does not
   mention this for the averages. *Repair:* one more output `agreement` in `vacuum-scaling-limit`: for every `ζ ∈ G`, every `M` and every
   `ε > 0`, eventually `‖σ_k(y) ζ - j_k π_k(y) j_k* ζ‖ < ε` for all `y ∈ 𝔄_k` with `‖y‖ ≤ M`. Proved (`represented_sub_ring`). It is uniform
   in `y`, hence in the times, and gives each missing version from the one stated. Then correct the two rows of the table.
4. **minor**, examples: `briefs/l94.md` accepts no structure without an inhabitant, and the proposal names none for its four definitions.
   *Repair:* an example at the end of each file. For `IsVacuumScalingLimit` and `LatticeVacuumModel` the trivial net works through
   `uniform`, in every unitary fusion category (`nonvacuous`, proved). It needs a name for the finite spin tower of the trivial net, which
   is an anonymous `example` in `Defs/FiniteSpinTower.lean`. `IsStageRotation` and `IsTimeResolution` have theirs in `exists` and `resolution`.
5. **nit**, §4: a step that four of the sketches use is not named: `stripUnitary (e^{-B}) t = e^{itB}` for self-adjoint `B`. It is proved,
   but private (`stripUnitary_exp_neg` in `ConcreteTimeResolution.lean`). So are the Jensen inequality for `vacuum` (`re_inner_exp_ge`
   in `ExpPerturbation.lean`) and the naturality of the ring rotation. Make them public instead of proving them again.
6. **nit**, `limit`: the rotation clause speaks of every `ρ` with `IsStageRotation`, so alone it does not show that there is one. Let the
   module import `stage-rotation.exists` and say so in the statement, or put `ρ` under the existential quantifier.
7. **nit**, §1: `LatticeVacuumModel` does not have "all clauses of `lattice-vector-tower.tower` that describe the lattice". Missing are
   `U_k Λ_k = Λ_k Rot(1/n_k)`, the surjectivity of `π_k`, and the bound `‖e^{-t h_k}‖ ≤ e^{t δ_k}` over all punctures. The first two follow from
   the fields and the third from `lattice-ring-heat` with `n_0 ≥ 2`. Correct the sentence; no new field is needed.
8. **nit**, `vacuum`: the ground vectors are given for every stage. If one stage space is zero, the clause is empty. For the rings
   this cannot happen, because `Λ_k Ω` is a unit vector. Say so in the notes, or ask for `ω_k` only eventually.
9. **nit**, `LatticeVacuumModel.period`: with `stage-rotation` it can be read as "`h_k` commutes with `ρ_k^{R_k m_k}` in the stage algebra".
   The form at every puncture is equivalent and may stay.
10. **nit**, placement: `sizes` and `site` use nothing of the limit. They fit in `lattice-schedule` and `site-existence`, or in a small
    module of their own. `ready` and `site` repeat the proof of `lattice-vector-tower.data`; one of the two should cite the other.
11. **nit**, `IsTimeResolution`: the docstring should say that the conjugate weight serves the adjoints of the averaged observables. The
    adjoint of the average in (4) itself has the weight `conj f(-u)` and is not covered.

## 2. The statements against L94 §1

| Clause | Verdict |
|---|---|
| Fixed site, one prescription | Order right: the site precedes net, tower and schedule. But see 1. |
| `K_k = Hom(1, Y^{⊗M_k})`, `M_k` increasing | Right: `NeutralRing` at `W.size k`; `sizes` with `T.n_succ` |
| Local Hermitian `H_k`, range `O(log M_k)`, vanishing angular range | Right: `terms` gives self-adjoint terms on runs of `2 m_k` sites; `sizes` gives both bounds |
| Unital local embeddings, intertwining isometries | Right: unital ⋆-homomorphisms, injective; `intertwine`; locality through `loc` with `arc_eq` |
| Period of one coarse cell | Right, at every puncture |
| `j_k`, `G`, `σ`, `J` | Right. The fields determine them up to one unitary (`unique`, proved) |
| Both heat limits, all `t > 0` | Right. Unshifted `h_k`; trace norm on the rings, strong for `σ` of the full family; the target is `J X^t J*` |
| Both equalities for `M(I)`, every proper arc | Right. Equalities of sets, the second with the commutant of `P` |
| Both real times, locally uniformly | Right. The sign agrees: `stripUnitary X t` is `e^{itD}` for `X = e^{-D}` |
| Ordered products with adjoints | Right in the representation; see 3 |
| L57 §3 | Right in the representation; see 3. One width serves all observables: `resolution` comes before `x`, and `averaged` takes any time resolution |
| Double cones | Openly left to the star |

Nothing is hidden in the two structures. `IsVacuumScalingLimit` holds only the display of L94 and the relations that define its
symbols. In `LatticeVacuumModel` the arcs are `latticeArc`, and the Hamiltonian is fixed by `isSiteHamiltonian`, which has at most one
solution. `L.Represents A` and the surjectivity of `π_k` are outputs next to the structures, where `representatives` and `vacuum` need them.
In `resolution` the width `ε₀` depends on `f` and on the limit, not on observables, as in the source.

## 3. The statements that were still `sorry`

| Statement | Result |
|---|---|
| `heat_limit` | **Proved in Lean**, with the `δ_k` of the sketch. `K_k = 0` is allowed. |
| `unique` | **Proved in Lean**, from `hilbert-direct-limit.unique` as sketched. |
| `stage-rotation.exists` | **Proved in Lean** for every `M`, also `M = 0`, where the rotation is the identity. |
| `evolution` | True. `heat-functions.unitary` and `represented-agreement.dynamics` for the heat limit; the phase costs at most `T δ_k`. Empty for `T < 0`. |
| `words` | True. `σ_k(x) J ξ → J b ξ` gives the ring version by `agreement` and `‖b_i‖ ≤ M`. Then `translate`, `product`, `reindex`, `full_output`. The shifts cancel. For `m = 0` both sides are the identity. `M` bounds all stages, so early terms are harmless. |
| `resolution` | True for complex `f` with integral 1, since the conjugate has integral 1 too. The phases cost `∫ |f(u)| |e^{iuη_kδ_k} - 1| du → 0`. `ε₀` is the maximum of two widths. |
| `averaged` | True. The hypotheses are those of `averaged-probes.average`, with the conjugate kernel in the same form. The integrand is continuous and bounded times `f`, so the integral commutes with `σ_k` and `π_k`. `∫ f = 1` is not needed, since the time resolution is a hypothesis. |
| `vacuum` | True. `ground-vector-limit.ground` with `μ_k = e^{-(E_k+δ_k)}` gives `E_k → 0`. Its output `unique` gives `s' < 1` for the heats; by Jensen the gap holds with `s = -log(s')/2`, after `E_k, δ_k → 0`. |

The named modules have the types these arguments need. No step needs an idea that the sketches lack.

## 4. Hypotheses

- **Satisfiable together.** `nonvacuous` applies `uniform` to the trivial net in every unitary fusion category. This is one-dimensional: it
  does not test Haag duality or the heat limit on an infinite-dimensional net, and I know of no such example in the library.
- **Not missing.** `limit` and `uniform` elaborate without `sorry`, so no hypothesis is missing there.
- **Redundant.** Only rotation covariance in `uniform` (finding 2). In `limit` it is used for the last clause.
- `n_k² ≤ c_k` is not used in this module; `lattice-time-width` needs it, and `ready` supplies it.

## 5. Modules and definitions; the two questions of the proposal

The split is sensible, one prover sitting each. `scaling-limit-products` is the largest: `words` and `averaged` share their last step, so
keep them together, and move `resolution` out if the module grows. The order is `vacuum-scaling-limit`, then the other two general modules
and `stage-rotation` in parallel, then `lattice-vacuum-limit`. There is no cycle.

1. Bundles: yes to both. Every output is a consequence of the fields, and the chiral and the full input share them.
2. `uniform` as the statement for the star: yes, in the form of findings 1 and 2.

## 6. What was run

Files in `scratch/clock/review-lvl/`, ignored by git, over the compiled drafts, which were not changed: `T1.lean` (`uniform_forall_site`,
`uniform_no_rot`), `Hl.lean` (`heat_limit`), `Uq.lean` (`uq`), `Rot.lean` (`stageRotation`), `Ring.lean` (`represented_sub_ring`),
`Triv.lean` (`nonvacuous`). All elaborate, and `#print axioms` gives `propext`, `Classical.choice`, `Quot.sound` for each. The proofs can be
handed to the provers. The verified modules were read through their interfaces; the five paper checks of §3 are not Lean proofs.
