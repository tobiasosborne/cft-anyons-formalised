# Lean review of fock-functor

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-exterior-power-lemmas`. Reviewed commit: `f5a7cc5`.

Verdict: PASS

## Semantics

- `adjoint` — The exterior power commutes with the adjoint taken using the original inner products and the exterior inner products of `exterior-inner`. The adjoint identity uses the conjugate-linear first slot. Agrees.
- `inner_minor` — Pairing the target wedge in the first slot with the image of the source wedge in the second gives the ordered `T, J` minor of the matrix of `S`. Agrees.
- `isometry` — `mapIsometry` packages the norm-preserving map, and its linear map is definitionally `exteriorPower.map p S.toLinearMap`. Agrees.
- `unitary` — `mapIsometryEquiv` has the prescribed forward map and inverse. The inverse is the exterior power of `U.symm.toLinearMap`, which is `LinearMap.adjoint U.toLinearMap` by Mathlib's `LinearIsometryEquiv.adjoint_toLinearMap_eq_symm`. Agrees.
- `norm_le` — Both norms are the operator norms of the finite-dimensional continuous linear maps. In degree zero, `zeroEquiv_naturality` identifies the map with the identity on `ℂ`. Its norm is one because the degree-zero product is a unit vector and maps to the unit vector. Agrees.
- `contraction` — An operator norm at most one for `S.toContinuousLinearMap` implies the same bound for the continuous exterior power in every degree. Agrees.

## Refactored

None.

## Left as is, with the reason

- The unitary inverse is expressed with `U.symm`, so the bundled inverse reduces definitionally and the Mathlib adjoint lemma supplies the interface's equivalent formulation.
- The operator norm proof uses the orthonormal eigenbasis of `S† S`. Its sums are empty when the degree exceeds the source dimension. Its products are empty in degree zero.

## Checks

I checked in Lean the inverse formula stated directly with `LinearMap.adjoint` and the degree-zero operator norm equality, with independent universes for the source and target.
