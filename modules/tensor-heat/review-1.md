# Review 1 of tensor-heat
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **nit**, remark "For Lean": it says that the output `eigenvectors` of `smeared-probe` "is not a declared input here". The
   interface declares it (`eigenvectors_dense`), and also `strip_eigenvector`. Delete the sentence, or say that both are declared
   and that the Lean proof may use them in place of <1>1 to <1>4 and of <1>10, as the notes of `module.toml` do.
2. **nit**, step <1>15: `majorana-heat.diagonal` is applied to a family of unitaries, so its hypothesis is the unitarity of `W(t)`
   for every `t` as well as the phases. Both are in <1>14. For Lean, `W` has to be packed as a map into
   `unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)` first, with `HilbertTensor.map_mem_unitary`. Nothing to change in the proof.

## Checked
**Statements.** No source row states this module, so I judged the three outputs on their own. All are true.
- `eigenbasis`: the unit norm of Ω is a field of `NetDynamics`, so H ≠ 0 and the index o exists. For H = ℂ, X = 1 the basis is
  {Ω} with E_o = 0. H is not assumed separable, and the statement does not need it.
- `main`: uniqueness of the fixed line survives because energies are nonnegative and add. The trace condition holds for each
  t > 0 separately, which <1>13 gives. T enters only through the last field of `NetDynamics`. The case K = ℂ, Y = 1 gives X back.
- `evolution`: sign checked against the definition, exp(−it log x) at x = exp(−E) is exp(itE), and the phases multiply.

**Lean types.** I elaborated the three types of `module.toml` against the current library, with `sorry` as proof. All elaborate, and
the coercions of `R x`, `S x` and `T x` resolve to the operators meant. They say what the statements say. The fields of
`NetDynamics` are those of the entry `net-dynamics`. In `eigenbasis` the index type lies in the universe of H, which is possible: it
is a sum over ℝ of subsets of H. `evolution` is about the chosen operator `stripUnitary`; the choice is unique here, because X, Y and
X ⊗ Y are injective positive contractions.

**Proof.** I re-derived every step.
- <1>1: Cauchy–Schwarz for the form ⟨u, Xv⟩ at u = Xv. The bound by λ is used at Xv, which is in V by invariance.
- <1>2, <1>3: the supremum of the diagonal sums is at most the extended trace norm of X = X^1, hence finite. The estimate
  ‖X(1−P)‖ ≤ √ε follows with <1>1 for λ = 1.
- <1>4: ‖Xv_n − λv_n‖² ≤ λ² − λ⟨v_n, Xv_n⟩ → 0, and the limit w of Xv_n has norm λ > 0 and lies in V. λ > 0 uses injectivity.
- <1>5, <1>6: orthogonality, the range (0, 1] of the eigenvalues, and the choice B_1 = {Ω}, which gives y_i = 1 only at o.
- <1>7: X^t on an eigenvector by uniform polynomial approximation of x^t on [0, 1], valid for t > 0, and the bound on finite sums.
- <1>9, <1>10, <1>15: every hypothesis of `majorana-heat.diagonal` is met (nonnegative energies, zero only at one index, summability
  for every t > 0, phases exp(itE)), and its operator is X, respectively X ⊗ Y, by agreement on a Hilbert basis. Its rotations
  x ↦ W(2πx) are discarded for `main`, correctly, since only the last field sees them.
- <1>11 to <1>14, <1>16: basis of products, additivity of the energies, product of the two sums, product rule and adjoint of a ⊗ b.

There is no circularity: <1>1 to <1>10 concern one heat, and <1>11 to <1>16 use them for X and for Y.
