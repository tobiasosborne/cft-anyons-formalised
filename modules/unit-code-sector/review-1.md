# Review 1 of unit-code-sector

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **nit**, both Lean output types. Parenthesise `𝟙 _ - ∑ b, (v b)† ≫ v b` before whiskering to make the one-cell endomorphism match the displayed formula directly. Under Lean's precedence the first identity is already on `X ⊗ 𝟙_ C`, so the two forms agree by preservation of identity and subtraction under whiskering.

## Checked

- <1>1–<1>3. In diagrammatic order each summand of `Π` is `(v b)† ≫ v b`. The Gram equations give idempotence and the fixing equations. The adjoint input applies at every integer start with the given standard pairings. Together with idempotence and the pointwise action of `ringOp` this gives `IsStarProjection`. `1 + n = M` supplies the positive length for disjointness and periodicity.
- <1>4–<1>7. The triangle gives placement at zero. In the induction the occupied slot precedes the final factor, so naturality of the regrouping moves the slot endomorphism into `A_(L-1)`, and the defining bend intertwines it with the tail endomorphism. The representatives of the `Q_j` then multiply to postcomposition with `Π` on every cell. Each joint-kernel vector is fixed by the product, and each product image is fixed by every `Q_j`, including negative starts by periodicity. The image is a finite sum of code vectors with source morphisms `x ≫ (unitWord v M w)† : a ⟶ 𝟙_ C`. Every code vector is fixed by the product and linearity gives the reverse span inclusion. The empty alphabet gives the zero joint kernel at positive length.
- <1>8–<1>10. Disjointness uses `ring-locality.commute`, including the empty gate. In the intersecting case conjugation by `U⁻ⁱ` moves the gate to zero, and reducing `j-i` modulo `M` gives `d < k` even across the seam. Regrouping at `k` places the singleton on the first tensor factor. The slot projector fixes each word ket by head-tail recursion and each bra by self-adjointness, so multiplication on either side fixes every matrix unit. It also commutes with the identity and hence the specified scalar complement. This is the commutation required by audit ruling A1. I checked the placement and commutation on finite word rings of lengths one through three, including zero and full gate widths, signed starts and an unused letter.
