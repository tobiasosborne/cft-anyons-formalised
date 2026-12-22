# Review 1 of arc-projection-rules
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

No blocker and no major. The one minor is in the notes of the interface, not in a statement or the proof.

## Findings

1. **minor**, `module.toml`, notes: "`diff_singleton` does not assert that the two arcs are disjoint (they are, but nothing needs it)". The bracket is false for the output as stated, which does not assume `p ∈ I`. If `p ∉ I`, then `I₁ = I₂ = I` satisfies the hypothesis (checked in Lean). The output itself is true in that case too.
   For `p ∈ I` the two arcs are disjoint, because each is connected and they cover both components of `I ∖ {p}`.
   *Repair*: "`diff_singleton` assumes neither `p ∈ I` nor that the two arcs are disjoint. They are disjoint if `p ∈ I`; if not, `I₁ = I₂ = I` is allowed."
2. **nit**, step <2>5 of <1>10. The density of the continuous functions is a Mathlib theorem that is cited in the text and not through `db/truths/`. Its full name is `ContinuousMap.toLp_denseRange`, and its hypotheses hold here (the instance elaborates for `volume` on `AddCircle (1 : ℝ)`, `p = 2`). *Repair*: write the full name. No truth is needed if the Lean proof takes the route of finding 4.
3. **nit**, definition `arc-projection`: `\TurnPt{t}` is defined for real `t` and is used for `t ∈ ℝ/ℤ`. *Repair*: add "(well defined, since `\TurnPt{t+1} = \TurnPt{t}`)".
4. **nit**, for the Lean prover.
   - <1>5 needs neither the argument given nor `arc-lifts`. `ProperArc.turnArc_of_cut` and `closure_turnPoint_image_Ioo` in `Defs/CellArc.lean`, which `Defs/UltralocalNet.lean` imports already, give it in ten lines. I proved it that way.
   - <2>4 and <2>5 are `Continuous.compMeasurePreservingLp` in `Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean`. I proved the continuity of `x ↦ f(· - x)` with it in a few lines. The isometry of <2>1 is `Lp.compMeasurePreservingₗᵢ`, with `measurePreserving_sub_right`.
   - Points of `AddCircle (1 : ℝ)` are null and nonempty open sets are not, by `simp` and by the instance `IsOpenPosMeasure`.

## The definitions, text against Lean

- `turn-space`. `volume` on `AddCircle (1 : ℝ)` has total mass one, by `simp`. Text and Lean agree.
- `arc-projection`. `circleTurnPoint_periodic.lift` sends the class of `t` to `circleTurnPoint t`, by `rfl`. The set is the one of the text, and `Lp.indicatorCLM` multiplies by its indicator function almost everywhere (`coeFn_indicatorCLM`). No junk value occurs: the measurability is proved for every arc. Text and Lean agree.
- `turn-translation`. Text and Lean agree. The condition does not depend on the representative of `f`, because translations preserve null sets. It determines `u` (proved in Lean).
- *Sign.* `mobiusRot (2πx)` sends the point at `t - x` turns to the point at `t` turns (proved in Lean through the lift). A function supported in the turns of `I` is moved by `u x` to one supported in the turns of `mobiusRot (2πx) • I`. This is the sign of the output `translations` and of `CircleNet.IsRotationCovariant`.

`ultralocal-net` is read in `modules/ultralocal-net-exists/review-1.md`. The docstrings of these three definitions claim nothing beyond them.

## Checked

- *Statements.* All seven are true, also for arcs that contain ∞ or end there. `compl`: an arc and its complementary arc leave out two points. `ne_zero`: a nonempty open set has positive measure.
- *Types.* All seven elaborate against the compiled `Defs/UltralocalNet.lean`, and each says what its `statement` says. In `translations` the order of the conjugation is `u P u⋆`, as in the text, and `u` satisfies all clauses at once. The statements in `lamport.tex` are those of the interface.
- *Steps.* I re-derived every step. The ones that could fail:
  - <1>2(d): the classes in `(t-ε, t+ε)` are distinct because the length is below one.
  - <1>5: `G` lies in the open interval `(c, c+1)`, since `c` and `c+1` give a point outside `I`. The turn map is injective and open there, so `G` is connected. `a = c` or `b = c+1` may occur and does no harm. `t ∈ [a,b]` with `t ∉ G` leaves only the two ends.
  - <1>8: the direction `I.compl ⊆ C` and the finite difference are both used.
  - <1>9: neither `p ∈ I` nor disjointness is used.
  - <2>2 and <2>7: the change of representative under a translation is justified each time by the invariance of null sets.
- *Inputs.* The cited definitions and the declared inputs are the same list. The module has no module input and no literature truth.
