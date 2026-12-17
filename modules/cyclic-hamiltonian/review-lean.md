# Lean review of cyclic-hamiltonian

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch `t3/lean-product-heat-proofs`, reviewed at commit `d5032d3`.

Verdict: PASS

## Semantics

- `hamiltonian` agrees. The sum of self-adjoint terms is self-adjoint and commutes with the operator implementing the cyclic covariance. The Lean theorem drops unitarity, as documented. Translation by one is a permutation of `ZMod M`, including `M = 1`.
- `momenta` agrees. For labels `s₀ + m`, the projections are self-adjoint idempotents, hence orthogonal projections, are periodic with period `M`, and have the stated rotation eigenvalue. The integer divisibility condition gives pairwise orthogonality, and the sum over `Finset.range M` is the identity for every starting label. The commutation assertion ranges over all real labels. The period adds the natural cast of `M` to the real label. In the resolution of the identity, the offset is a natural `r` cast to the reals, while the divisibility test is in `ℤ`. At `M = 1` the defining average is the identity.
- `semigroup` agrees. For all real times and integer rotations the ordered product of heat and rotation has the stated identity, composition, adjoint, adjoint-product and positivity laws. The negative real time is embedded in `ℂ` as `(-t : ℂ)`. Integer powers are formed in the unitary group before coercion to operators, so negative exponents take the unitary inverse. The exponential is `NormedSpace.exp` and positivity is operator positivity.
- `norm` agrees. The operator norm is `Real.exp (-t * m)` for `t ≥ 0` and every integer rotation. `IsLeast (spectrum ℝ D) m` supplies both membership and the lower bound in the real spectrum. Functional calculus gives the upper bound and equality at `m`, and right multiplication by a unitary preserves norm. The spectrum on the zero space is empty, so this hypothesis cannot hold there. The other outputs allow the zero space, where the only operator is also the identity.
- `sectors` agrees. For arbitrary `D` the full turn multiplies the heat-rotation product by the stipulated phase, and the right momentum projection gives the phase `exp (2πi s l / M)`. Here `l + M` is integer addition after casting `M` to `ℤ`, while the sector phase uses a complex cast of `l`. Multiplication by the heat operator stays on the left throughout.

`momentumProj` matches the database's `lean_form` and statement. Its outer factor is
`(M : ℂ)⁻¹`, its phase is the complex exponential with a negative sign and division by `M`,
and its powers of `U` are the natural powers for `0 ≤ l < M`. The projection assertions assume
`0 < M`, so the divisor is nonzero.

Compiled all five exact TOML types in `scratch/InterfaceReview.lean` with
`lean/scripts/lake.sh env lean`. The proof terms were

- `fun _ ↦ CftAnyons.isSelfAdjoint_sum_and_commute U M b`
- `CftAnyons.momentumProj_spec U M s₀`
- `CftAnyons.heat_rotation_semigroup U D`
- `CftAnyons.norm_heat_rotation U D`
- `CftAnyons.heat_rotation_sectors U M s₀`

## Refactored

Added a line to each theorem's docstring recording that completeness suffices in place of
the interface's finite-dimensionality assumption.

## Left as is, with the reason

The rational normed-algebra instances are local to the two semigroup subproofs that use
commutation with exponentials and the exponential addition law. They introduce no competing
instance or extra statement parameter. The proofs use file-private helpers. The imports are
the declared momentum definition and targeted Mathlib modules for operators, roots of unity and
functional calculus.
