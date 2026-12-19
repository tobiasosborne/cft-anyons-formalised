# Review 1 of strong-density

Reviewer: GPT-6.2 Sol (xhigh). Prover: GPT-6.2 Sol (xhigh). 2026-12-19.
Verdict: ACCEPT

## Findings

1. **Minor**, steps ⟨1⟩4 and ⟨1⟩9. The Hilbert projection theorem is cited directly from Mathlib and is absent from the truth inputs. Register and cite the complete-subspace form of `Submodule.HasOrthogonalProjection.exists_orthogonal`, using `Submodule.HasOrthogonalProjection.ofCompleteSpace` in `Mathlib.Analysis.InnerProductSpace.Projection.Basic`. This covers both scalar fields used here.
2. **Nit**, step ⟨1⟩3. The database reserves `\clo` for the closure of a closable operator. Define the local subspace `W` in words as the topological closure of the displayed orbit.

## Checked

- Read D1 (Theorem A), especially step 4, and its review at `213a115`. D1 invokes matrix Kaplansky density. These outputs supply the finite-vector strong-density step for the separate Kaplansky module.
- Compared both outputs to the interface and checked the relevant Mathlib definitions. `StarSubalgebra` extends a unital complex subalgebra and closes it under the adjoint, with no topological closure hypothesis. The two applications of `Set.centralizer` express the stated commutation condition. For `n = 0` the coordinate condition is vacuous and zero is a self-adjoint witness. For zero `H` or zero `T` all errors for that witness are zero. In dimension one `T` is a scalar multiple of the identity and can itself serve as the witness.
- In ⟨1⟩2–⟨1⟩8, the finite sum norm gives a complete tuple space for arbitrary Hilbert `H`, bounds each coordinate, and makes each diagonal action bounded with the claimed adjoint. The orbit is linear, and the unit puts the test tuple in it. The adjoint action preserves its closure, which proves invariance of the orthogonal complement under the original action. Both invariances give commutation with the unique orthogonal projection. The inclusion and extraction identities give commutation of each matrix entry with every member of `A`. Reassembling the entries shows that the diagonal action of `T` commutes with the projection, so it sends the test tuple into the closed orbit. A single open ball of radius `ε` yields one witness for all entries with strict error.
- In ⟨1⟩9–⟨1⟩12 the real inner product is the real part of the sum of the complex inner products, with the same norm. The adjoint fixes sums and real scalar multiples of its fixed points, and evaluation is real linear. For the real orthogonal residual `η`, its pairing with the target tuple is `‖η‖²` and its pairing with each self-adjoint orbit tuple is zero. Symmetrizing the one approximant `b` chosen on all `2n` vectors reduces the residual pairing to the two errors on `ξ_i` and `η_i`. Conjugation of the second term preserves its real part. Summing and applying Cauchy–Schwarz gives `2‖η‖² ≤ 2δC/(1+C) < 2δ` for every `δ > 0`, also when `C = 0`. Thus the target tuple lies in the real closure, which gives one self-adjoint witness for the original `ξ` and `ε`. The two output quantifier orders and strict bounds agree with the interface.
