# Review 1 of unit-isotypic-unitary

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, interface input `positive` and notes. The actual `spherical-trace.positive` assumes an `ExactPairing` and gives nonnegativity and the zero criterion for its trace form. Step ⟨2⟩2 establishes the needed positivity directly with the two `DaggerPositive` fields. Remove the unused input and align the notes with that argument.
2. **minor**, step ⟨1⟩2. The eigenvalue existence theorem is substantive and absent from the listed inputs. Use the existing `unit-scalar` definition and its defining scalar equation, with uniqueness from the nonzero unit identity.
3. **minor**, steps ⟨1⟩4 and ⟨1⟩7/⟨2⟩1. The basis extension theorem is an undeclared input. Extend the family by choosing an orthonormal basis of its orthogonal complement, obtained by induction on its dimension by splitting off a unit vector. For the expansion, cite the existing blessed `mathlib-parseval` entry or keep the local coefficient proof and treat the Lean name as an implementation hint.
4. **nit**, interface input `decomposition`. Include the off-diagonal equations from the referenced output in the input synopsis, since ⟨1⟩6 uses them.

## Checked

- The statement captures the pair-gate construction in L41 §3 and its independent review. The semisimple and finite-linear parents of `IsFusionCategory` give kernels and finite-dimensional hom spaces. The fusion category gives a simple unit. The unitary fusion category supplies additive and conjugate-linear dagger and both positivity fields. The kernel argument gives invertibility of any nonzero map between simples. With the scalar equation, the order `g ≫ f†` gives a form linear in `g`, and the positive factorization gives a nonnegative real diagonal, zero exactly at the zero vector.
- The Gram equations in `IsUnitCopies` give linear independence and thus `k ≤ d`, where `d = finrank ℂ (𝟙_ C ⟶ X)`. The extensions have the same indices and respect the first `k` slots. An empty input family imposes no prescribed slots. When `d = 0`, necessarily `k = 0`, and the resolution gives `Q = 𝟙 X`.
- The verified `orthogonal-decomposition.decomposition` supplies simple sources, diagonal and off-diagonal equations and the identity resolution with the indicated composition order. Hence the summand inclusions test equality and `Q` is a self-adjoint idempotent. All cross terms with unit maps vanish. Basis expansion shows that `P_p` fixes all maps from the unit. This transfers to each isomorphic summand by cancellation, while the other inclusions are killed by Schur's lemma. Therefore `P_p + Q = 𝟙 X`. The two products with the dagger reduce to `P_e + Q` and `P_h + Q`, respectively, and precomposing with `v b` selects `w b`.
- For arbitrary `g : s ⟶ X` as quantified, each `g ≫ (e i)†` vanishes because a nonzero map to the simple unit would be invertible. Therefore `g ≫ P_e = 0`, so `g ≫ Q = g` and `g ≫ U.hom = g`. In a two-even, two-odd graded Hilbert space, I checked both inverse equations for a unitary that swaps the even basis vectors with a phase on one image and fixes the odd vector with coordinates `(2−3i, 4+i)`.

## Proposed database entries

- If citing basis extension directly, the pinned Mathlib statement is `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` in `Mathlib/Analysis/InnerProductSpace/PiL2.lean:1029`. It extends a family whose restriction to a subset of a finite index type is orthonormal, provided the cardinality of the full index type equals the dimension. The complex specialization suffices.
