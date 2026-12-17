# Review 1 of bend-unitary

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface: the statements of `covariance`, `source` and `compose` do not say that `X` (and `Y`) have standard solutions, and `compose` does not mention the regrouping. The types and `lamport.tex` do. Add both.
2. **nit**, statement of `compose`: "Associators regroup the source for L_{X⊗Y}" means the target `X ⊗ (Y ⊗ V)` of `f`, regrouped to `(X ⊗ Y) ⊗ V`. Say "the target of f".
3. **nit**, step <1>6: the transpose is used without its definition. Add `\dref{transpose}`, which is declared and not cited.

No blocker, major or minor.

## Checked

- **Statement.** The four outputs agree with their types, including the three associators of `compose` in the Lean order. They are A1 items 1 to 3 for a given standard solution of `X`, with `a` arbitrary.
- **<1>1.** I recomputed the six composites. The inverse of alpha uses the triangles on `X` and `X'`. The inverse of gamma uses their adjoints. The inverse of beta is unitarity of `e_{X'}`.
- **<1>2, the step that differs from the source.** `partial_left` is applied to `X' ⊗ a`, with `X'` in the adjoint pairing, so its cup is `Q_X` and the dual object is `X`. The sandwiched morphism `(1_X ⊗ αg)(Q_X ⊗ 1_a)` is `α⁻¹αg = g`, so the partial trace is `f†g`. No pairing on `V`, no cyclicity and no standardness is used. The accepted type of `partial_left` has no standardness hypothesis.
- **<1>3.** Cyclicity needs both nested pairings standard. That follows from `swap` for `X'` and `nested` with `a` standard. The same solution of `a` is used on both sides.
- **<1>4.** `partial_right` with `W = a` needs `X` standard and allows any solution on `a`.
- **<1>6.** The first transpose identity moves `S` to `Sᵛ` on `X'`, naturality moves it past the crossing, and the second identity returns it to `X`. Only the second identity needs standardness.
- **<1>7, <1>8.** The centre condition has the orientation of Mathlib's `Center.Hom.comm`. The order of insertions and crossings gives `(1 ⊗ e_{X'})(e_{Y'} ⊗ 1) = e_{Y' ⊗ X'}`, and the cups and evaluations are those of `tensor_evaluation_eq`.
- **Inputs.** Every step uses declared inputs only.
- **Numerics.** The isometry, <1>2, <1>3, <1>4, covariance, source and compose hold to 1e-13. <1>2 was run with nonstandard pairings of `a` and `X`, and <1>4 with a nonstandard pairing of `a`. With a nonstandard pairing of `X`, covariance and the isometry both fail, so that hypothesis is needed.

The numerical test is `scratch/ring-rotation-power/vecs3.py` (not tracked by git). It works in finite-dimensional Hilbert spaces graded by S3, where the Kronecker product is strictly associative. The puncture `a` has dimension 7 and is a sum of three centre objects with twists -1, exp(2 pi i/3) and 1, in a random graded unitary basis. All pairings and morphisms are random. The test does not see associators or unitors, which I checked by hand, and every trace there is an ordinary matrix trace.
