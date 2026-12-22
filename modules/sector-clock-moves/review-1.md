# Review 1 of sector-clock-moves

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-23.
Verdict: ACCEPT

## Findings

1. **Minor**, interface statements for `rows_probe` and `rows_collect`. State the finite payload alphabet `V` explicitly in both output texts, as in the Lamport statement and Lean's `[Fintype V]`. Use “set of trials” for `Q` in the output texts and the Lamport statement, since both types allow an arbitrary `Q`.
2. **Nit**, Lean draft used in step <1>16. The scratch declaration puts `moveGate` in `CategoryTheory.Center`. Put the library declaration under the registered name `CategoryTheory.moveGate`.

## Checked

- Both output types give the stated sector restrictions and put the complex scalar on the source term. The row formulas implement L7 §2 and the backward sparse-prefix inclusion of L15 §1, used by L68 §1. The hypotheses on the pairings, orthonormal copies and the half-braiding supply the trace norms and rotation isometry used in the proof.
- For emit, carry and absorb, both sides have register lengths `(1,1)`, and equality of ordered data pairs gives the bijection. Collect goes from `(1,1)` to `(0,2)`. Every admissible target prefix splits into two unrestricted registers. Extend goes from `(i+1,1)` to `(0,i+2)`. The sparse word witnessing the longer prefix witnesses the shorter source head prefix, and the final register is unrestricted. The fixed split lengths give uniqueness on each side. I enumerated these matchings for `1 ≤ n,R ≤ 4`, `N ≥ 2` and alphabet sizes zero through two.
- The source row applies the source pair adjoint and then `k`. The target row applies the sum of matched target pair adjoints in each source-indexed coordinate. The gate applies the source pair adjoint, then `k`, then the target pair inclusion. The reading applies the inverse rotation and inverse regrouping before its local morphism. The arc follows that morphism with regrouping and forward rotation.
- The trace calculation gives the squared-norm sum on carried vectors. In the first core form, the partner bijection reindexes all target readings and `k†k = 1` gives the forward isometry. In the second, `k†k = 1` identifies the source reading of the difference and `kk† = 1` preserves its norm. Each target has exactly one source index, and an unmatched source index retains its contribution from the source term. I checked both identities at complex `t` in a twisted two-cell matrix model with a proper isometric probe image and, in the collecting case, an unmatched source coordinate.
- The window input applies with split `2 + (N - 2) = N` and the integer lift of the natural cell value `j < N`. Its pair is `(j,(j+1) mod N)` and the exterior follows in cyclic order. The right-unitor insertion converts the two-letter word to `letterPair`. At `j = N - 1` the second cell is zero. At `N = 2` the exterior word is empty and its object is the tensor unit. Both gate actions preserve the common exterior and replace the local pair in the required direction, which puts the image in the claimed sector. The span and pair replacement apply to illegal words as well. If a target payload family is empty, the target span is zero and the collecting norm identity reduces to the source norm identity.
