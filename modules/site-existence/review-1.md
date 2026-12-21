# Review 1 of site-existence

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, interface notes. The displayed `λ_W⁻¹ρ_W` has type `W ⊗ 𝟙 → 𝟙 ⊗ W`. In the sum for `e_W`, write `ρ_W⁻¹ ∘ λ_W`, as in the Lamport proof's `λ_W ≫ ρ_W⁻¹`.

## Checked

- The statement implements ruling 2 of `briefs/l94.md` and item 4 of the unit-site audit. L48 §1 uses the two-unit site in rank one. The orthogonal-sum construction here supplies the vacancy and two copies in any unitary fusion category, as required for the neutral carrier of L41 §1.
- <1>1–<1>3. The verified biproduct input supplies the diagonal, off-diagonal and resolution equations. Additive whiskering preserves all three. The two products with the dagger collapse using the `q` and `p` orthogonality equations, respectively, and sum to the identities on `B ⊗ U` and `U ⊗ B`, respectively. The left family resolves the identity, so precomposing with it tests equality.
- <1>4–<1>5. I checked the equations against the pinned `Center.lean`. Whisker exchange in the naturality square leaves the unit half-braiding square followed by the same inclusion. With the three associators in the `inv`, `hom`, `inv` order of `HalfBraiding.monoidal`, naturality moves the inclusion through the first, middle and last variables in turn. This leaves the unit half-braiding's monoidal composite followed by `(U ⊗ V) ◁ u_b`. The inclusion equation is exactly `Center.Hom.comm` since `Center.tensorUnit_β` has forward map `λ_U ≫ ρ_U⁻¹`. The diagonal equation gives `IsCentralVacancy` for `u₀`.
- <1>6 and QED. `tensorPow B 1` reduces to `B ⊗ 𝟙`. The dagger of `u_c ≫ ρ_B⁻¹` is `ρ_B ≫ u_c†`, so the unitors cancel in each Gram entry. The copies, vacancy and unitary centre object have the types required by `UnitSite` and `IsUnitCopies` in `unit-code.toml`.
- `UnitSite.power_pos`, <1>1–<1>3. The fusion category hypotheses provide a simple unit, kernels and finite-dimensional hom spaces. A nonzero kernel inclusion into the unit would be invertible, forcing the original endomorphism to vanish. A zero kernel inclusion gives monicity by factoring differences through it. The characteristic polynomial of right composition has positive degree because the unit identity is nonzero. The minimum-modulus argument gives a root, since the higher terms are of order strictly greater than `t` after the indicated choice of `w`. A nonzero kernel vector is an invertible endomorphism, so cancellation yields the scalar conclusion. The diagonal equations at power zero give nonzero scalars. Their product with conjugation is nonzero by the field and the nonzero identity, contradicting the off-diagonal equation. As a cross-check, invertibility of one copy alone already gives the contradiction by cancellation.
- In finite-dimensional Hilbert spaces, I checked both inverse equations, naturality, multiplicativity and the Gram matrix using an orthonormal pair in dimension two. The component checks included the zero-dimensional object, the tensor unit and dimensions two and three.
