# Review 1 of tensor-net

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, conventions. "The spaces may be zero in the steps that do not speak of a net" is right, but the reason is not given: a
   net has a vacuum of norm one, so H = 0 and K = 0 are excluded in the five outputs.
2. **nit**, ⟨1⟩1. The letters C and Z are operators here, and T(x) in ⟨1⟩9 is a family. No clash inside this module.

No blocker, major or minor.

## Checked

**Statements.** All five are true as stated.
- No covariance, separability or cyclicity is needed, and none is claimed. There is no upstream row to compare with (goal G9).
- `rotation` takes T as given with T(x) = R(x) ⊗ S(x). Such unitaries exist (`HilbertTensor.map_mem_unitary`), so the hypothesis is not void.
- The convention R(1) = 1, one turn, passes to the product. No sign condition on the generator is claimed.

**Lean types.** The five types in `module.toml` say what the statements say. They agree with the statements in
`TensorNetRules.lean` of the worktree `product-cylinder`, whose proofs are still `sorry`; I did not run a build. I read them against the Lean
definitions `CircleNet.tensor`, `vonNeumannTensor`, `twoArcAlgebra`, `twoArcDual`, `IsHaagDual`, `IsStronglyAdditive` and
`IsRotationCovariant`. `CircleNet.tensor` agrees with the database entry `tensor-net`: same arc in both factors, vacuum Ω_A ⊗ Ω_B.

**Steps, all re-derived.**
- ⟨1⟩1: the slices j_z* C j_y detect commutation with a ⊗ 1, also if C is not self-adjoint and if H or K is zero.
- ⟨1⟩2, ⟨1⟩3: both inclusions. The point that needs care is that the a with [C, a ⊗ 1] = 0 form a commutant and not only an algebra; ⟨1⟩1 gives it.
- ⟨1⟩4, ⟨1⟩5: the pair of arcs as a family of two; I₁ = I₂ is allowed.
- ⟨1⟩6: the index set of bounded arcs is the same for A, B and the product. The commutation theorem is used for M and N, which are von Neumann algebras.
- ⟨1⟩7: direct from the commutation theorem.
- ⟨1⟩8, ⟨1⟩9: conjugation, both inclusions of the covariance, and the five other clauses of `circle-net-rotations`. The estimate in ⟨2⟩5 is right.

**Degenerate cases.** If no bounded arc misses I₁ and I₂ (for example I₂ the complementary arc of I₁), then M and N are the scalars and both sides of
`two_arc_dual` are all operators. Scalar algebras and one-dimensional spaces give no exception.

**Numerics.** On C³ ⊗ C² I computed both sides of the equations used in ⟨1⟩6 (⟨1⟩2 with the commutation theorem) and of ⟨1⟩3, for four families of matrix algebras: one member, two members,
only scalars, and the empty family. The spaces agree in each case (dimensions of the commutant 10, 4, 36, 36).

**Input.** `tensor-commutation.main` is verified and has no hypothesis beyond two von Neumann algebras. The declared definitions are those that the proof cites.
