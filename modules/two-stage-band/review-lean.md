# Lean review of two-stage-band
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17. Branch `t3/carrier-lean-proofs`, commit b954a8d.
Verdict: PASS

## Semantics
The interface type was typed out in a scratch file with flat hypotheses, `ContinuousLinearMap.adjoint` in place of `†` and
`T = C + G + B`. One application of the theorem proves it.

- `band`, hypotheses: `LowBand U₁ C (G + B) β Γ` is `U₁† U₁ = 1`, `C (U₁ U₁†) = 0`, `Γ (1 - U₁ U₁†) ≤ C`, `G + B`
  self-adjoint, `‖G + B‖ ≤ β` and `4 β < Γ`. This is the first group of the interface. The only extra field, `G + B`
  self-adjoint, follows from `hG` and `hB`. The second group is complete: `U₂† U₂ = 1`, `G₁ U₂ U₂† = 0`,
  `γ (1 - U₂ U₂†) ≤ G₁`, `‖B‖ ≤ b`, `4 β' < γ`, with `G₁ = U₁† G U₁`. Nothing was added.
- `band`, conclusion: there is `W` with `W† W = 1`, `T` commuting with `W W†`, the two norm bounds, and the form bound
  `min (Γ - β) (γ - β') ‖x‖² ≤ re ⟪x, T x⟫` on the orthogonal complement of the range of `W`. All five clauses agree.
  `β' = b + 8 β² / Γ` is the same expression in `hγ` and in the conclusion, and the interface with one variable `β'`
  follows by substitution.
- Junk values: `LowBand` gives `β ≥ 0` and `Γ > 0`. `‖B‖ ≤ b` gives `β' ≥ 0`, so `γ > 0`. No division by zero.
- Dimension 0 is allowed for all three spaces. The theorem was applied with `K₂ = 0`, `K₁ = H = ℂ`, `G = 60`, where the
  complement is the whole space and the form bound is not trivial. So the hypotheses can be satisfied together.

## Refactored
- The conclusion says `T := C + G + B`, as the interface does. It said `C + (G + B)`.
- The norm bounds for an isometry and for a compression by an isometry are now public, for any `RCLike` field and complete
  spaces, in `ForMathlib/IsometryCompression.lean`.
- The form bound on the complement (steps 1.11.3 to QED) is a separate private lemma.

## Left as is, with the reason
- `h₁ : LowBand ..` stays bundled. It is the database entry `low-band-setting`, and the interface follows by the anonymous
  constructor.
- The `change` lines only rename operators introduced by `let`.
- `LowBandCompression.lean` and `EffectiveHeat.lean` have private copies of `norm_le_one_of_adjoint_comp_self`. They belong
  to verified modules outside this review and could use the public lemma.
