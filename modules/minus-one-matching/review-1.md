# Review 1 of minus-one-matching

Reviewer: GPT-6.2 Sol (high). Prover: unspecified in the module interface. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, step ⟨1⟩3. The eigenvalue argument uses algebraic closure without a declared truth. Use the existing `unit-scalar` definition and `CategoryTheory.unitScalar_smul_id` for the scalar assertion, or declare and cite the blessed `mathlib-complex-algebraically-closed` truth and take a root of the characteristic polynomial of left multiplication on the nonzero endomorphism space.
2. **minor**, step ⟨1⟩7, substep ⟨2⟩1. The special value of the complex exponential enters without a truth citation. Declare and cite the proposed entry below.

## Proposed database entries

- `Complex.exp_pi_mul_I`, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean:1231`. The statement is `Complex.exp (↑Real.pi * Complex.I) = -1`, with no hypotheses.

## Checked

- The three interface outputs agree with the prose and the four fields of `IsTwistMatching`. The `option` family has a fresh index `none`. When the old index type is empty, both families of cross morphisms are vacuous and the unit alone matches spin zero. Every integer listed spin has the vacuum's phase, so the proof uses the vanishing hypothesis directly. A singleton containing the unit at spin zero matches before adjoining another unit, and its nonzero identity violates the required vanishing hypothesis. The proof applies to integer-spin members orthogonal to the unit.
- For a centre morphism $f:z\to z'$, take the bend of the whole target using the evaluation $\varepsilon'$ of $z'$ and its adjoint. The centre square at the target's chosen dual converts $(1\otimes f)e$ into $e'(f\otimes1)$. Tensor functoriality moves $f$ before insertion of $(\varepsilon')^\dagger$. The remaining composite is the inverse twist of $z'$ with its own pairing. The verified `bend-full-turn.full_turn`, applied with the independent standard pairings of $z$ and $z'$, identifies the same bend with the inverse twist of $z$ followed by $f$. Thus the scalar difference kills $f$ in the complex hom space and cancels whenever the scalars differ. This argument also allows zero objects in `disjoint`.
- `Puncture.unit` uses `exactPairingUnit`, whose evaluation is the right unitor at the unit. Mathlib gives the centre unit the half-braiding $\rho_U^{-1}\lambda_U$, which is the identity at the unit. Unitarity gives the adjoint of the evaluation as the inverse right unitor. Substitution in `inverseTwist_def` and the triangle reduce the composite to $\lambda_{\mathbf 1}\rho_{\mathbf 1}^{-1}=1$. The unit is simple with nonzero identity. A nonzero endomorphism of the simple unit is monic by the kernel argument and then invertible, so the scalar proof in ⟨1⟩3 is valid.
- Taking the adjoint of Mathlib's centre square and cancelling the inverses of both half-braidings gives the centre square for the reverse arrow. This proves reverse vanishing from the forward hypothesis in `option`. In `matching`, the phase $-1$ cancels the inverse twist $-1$, and the unit-to-listed vanishing follows from the scalar difference $1-(-1)$.
