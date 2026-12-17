# Lean review of exterior-inner

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-exterior-power-lemmas`. Reviewed commit: `f5a7cc5`.

Verdict: PASS

## Semantics

- `inner_wedge` — The instance takes the determinant with entry `⟪x i, y j⟫_ℂ` in row `i` and column `j`. The form is conjugate linear in the first slot and linear in the second. Its self-pairing is a sum of squared coefficient norms, so vanishing implies the vector is zero. `eq_innerₛₗ_of_ιMulti` gives uniqueness among all sesquilinear forms by extensionality on products in both slots. `inner_eq_zeroEquiv` identifies the degree-zero pairing with the standard one on `ℂ`. Above the dimension the basis is empty and the exterior power is zero, including all positive degrees when the input has dimension zero. Agrees.
- `onb` — `OrthonormalBasis.exteriorPowerComplex` bundles the basis of increasing products indexed by the subsets of size `n`. Its underlying basis is exactly `b.toBasis.exteriorPower n` by `toBasis_exteriorPowerComplex`. Agrees.

## Refactored

- Declared `instInnerProductSpaceComplex` as a named `instance`, which the database checker now recognizes.
- Added definitional-equality checks for the seminormed group used by `InnerProductSpace.ofCore` and the inferred norm, uniform space and topology. The existing additive group and module checks identify their structures with the exterior algebra submodule structures.

## Left as is, with the reason

- The complex instances apply to the exterior power over `ℂ`. Mathlib's instances apply to the exterior power over `ℝ`, a different submodule even when a complex space is also regarded as a real space.
- The seminormed shortcut uses the parent of the declared normed group. With the shortcut disabled, the synthesis trace tries and fails to find a seminorm on the ambient exterior algebra before reaching that parent. Completeness is a proposition about the same uniform space and follows from finite dimensionality over the complete field `ℂ`. Disabling the completeness instance leaves synthesis unsolved under this module's imports.

## Checks

I checked in Lean that the real and complex instances synthesize with both files imported, that the degree-one pairing of `Complex.I` with `1` is `-Complex.I`, and that the exterior power is a subsingleton above the finrank.
