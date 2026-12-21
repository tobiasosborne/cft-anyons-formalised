# Review 1 of unit-code-ring

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, interface notes. With ordinary function-order composition, the code vector is `v_w ∘ f`, written `f ≫ unitWord v M w` in Lean.

## Checked

- <1>1–<1>3. Tensor interchange and the unitary inverse unitor propagate the diagonal and off-diagonal equations to the word Gram matrix. Lean traces `g ≫ unitWord v M w' ≫ (unitWord v M w)† ≫ f†`, so the middle composite reduces to the identity or zero. The empty word gives the identity. For concatenation, `Fin.append` agrees with the right word at `k=0`. At a successor its head is the head of `u` and its tail is the append of the tail of `u` and `r`, after transport along `h`. Naturality of `λ` handles the base and the unitor triangle moves the two unit insertions through the associator in the induction step.
- <1>4–<1>6. Both mates of the unit leg use `spherical-trace.transpose`, with the unit standard by unitary unitors and `X` standard by hypothesis. In Lean order, `X' ◁ v ≫ ε_ X X' = (ρ_ X').hom ≫ p`, and `(ε_ X X')† ≫ p ▷ X ≫ (λ_ X).hom = v`. Half-braiding naturality moves `p` through the crossing in `bend_apply`, and its unit crossing is `ρ_a ≫ λ_a⁻¹`. The resulting cap-and-cup composite returns `v` for arbitrary `v`, so there is no scalar factor on the code vector. The last-factor `ρ_X⁻¹` makes `v` the singleton word morphism. The regrouping then appends it to the tail by <1>3. Thus `U⁻¹` gives `w ∘ finRotate M`, and `U` gives `w ∘ (finRotate M).symm`. This includes the empty and singleton rings.
- <1>7–<1>8. The plain-arc formula specialises to start zero with prefix length zero. The append factorisation reduces this action to `hT` on the first tensor factor. The rightmost `U⁻ʲ` in `arcOp` removes `σ⁻ʲ` before the cast and append are evaluated, and the final `Uʲ` restores it on each summand. I checked the index action on rings of length zero through three, including signed starts and both empty blocks. The inputs needed by the proof are available under the stated assumptions. The result gives the block-cell calculation used in L41 §§1–2 and the unit-letter setting of L14 §3.
