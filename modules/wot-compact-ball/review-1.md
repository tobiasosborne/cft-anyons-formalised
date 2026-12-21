# Review 1 of wot-compact-ball

Reviewer GPT-6.2 Sol. Prover unspecified. 2026-12-21.

Verdict **ACCEPT WITH MINORS**.

## Findings

1. **Minor**, ⟨1⟩1 and the final prose paragraph. The ultrafilter extension theorem is used without a declared truth. Cite the extension theorem for the proper filter built from the complements, then retain the open-cover argument.
2. **Minor**, ⟨1⟩5 and its prose counterpart. Cite the coefficient characterization of Mathlib's weak operator topology. Mathlib uses `⟪y, X x⟫_ℂ`, so taking complex conjugates gives the convergence criterion for the coefficients used here.
3. **Minor**, ⟨1⟩2 and ⟨1⟩4 and the corresponding prose. The named Hilbert space inequalities have no declared citations. Cite Cauchy–Schwarz and obtain the displayed parallelogram estimate by expanding the two squares, or cite the norm parallelogram law.

## Proposed database entries

- Every proper filter has a finer ultrafilter. Checked `Ultrafilter.exists_le` in `Mathlib/Order/Filter/Ultrafilter/Defs.lean:293`.
- On Hilbert spaces, WOT convergence is convergence of every matrix coefficient, and a map into WOT is continuous exactly when all its coefficients are continuous. Checked `ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto` and `ContinuousLinearMapWOT.continuous_iff` in `Mathlib/Analysis/InnerProductSpace/WeakOperatorTopology.lean:47,71`. The convergence characterization gives the finite-coefficient neighborhood basis by comparison with the topology induced by the coefficient map into the product.
- Checked `norm_inner_le_norm` and `parallelogram_law_with_norm` in `Mathlib/Analysis/InnerProductSpace/Basic.lean:454,499`.

## Checked

- The set in the Lean type is the operator-norm closed ball transported to the WOT type by the inverse equivalence. The negative-radius ball is empty. At radius zero or on the zero space the coefficient construction also works.
- Finite grid covers give ultrafilter cells of arbitrarily small diameter. Any two such cells meet, so the chosen points are Cauchy in the complex disc and their limit attracts the ultrafilter. The coefficient identities make the resulting form conjugate-linear in its first slot and linear in its second.
- The affine level set of each nonzero bounded functional is closed and nonempty. The midpoint estimate proves its minimizing sequence is Cauchy, and variations in real and imaginary kernel directions give the representing vector. Uniqueness gives linearity of the resulting operator, and testing at its output gives the norm bound. This establishes the ball compactness used for the cluster point in L42 §3.
