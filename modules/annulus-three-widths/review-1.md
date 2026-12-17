# Review 1 of annulus-three-widths

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface `sewing`: the type says less than the statement. It omits `L = (1 - Q)R`, gives the range of `Q` only implicitly (`Q` starts with `X`, and `QX = X`), and does not bind `R`. Add `let R := A ∘L X - X ∘L Λ` and the conjuncts `(1 - Q) ∘L A ∘L X = (1 - Q) ∘L R` and `LinearMap.range Q = LinearMap.range X`. Also place `hM` after the `let` for `M`.
2. **minor**, interface and steps ⟨1⟩6, ⟨1⟩8: the module uses self-adjoint operators, projections and `0 ≤ S` without declaring or citing a definition. Add the inputs `self-adjoint`, `projection` and `loewner-order`, cite `\dref{projection}` in ⟨1⟩6 and `\dref{loewner-order}` in ⟨1⟩8.

## Checked

- **Statement against A3, its items 1 and 2, at 213a115.** The hypotheses `G > 0`, `0 ≤ A, Λ ≤ 1` and finite dimension of `H` are dropped. None is used. `G = G*` is derived from convergence of the self-adjoint `M_{i,0}`.
- **⟨1⟩1 to ⟨1⟩3.** Re-derived the expansion, the C*-identity for maps between two spaces and the commutation. The filter must be nontrivial for uniqueness of limits, and it is assumed so.
- **⟨1⟩4.** The limit is `GΛ² - GΛ² - ΛGΛ + ΛGΛ = 0` without using commutation.
- **⟨1⟩5.** Boundedness of `X_i` comes from `M_{i,0}`. No bound on `A_i` is needed, which matters since the module allows unbounded families. Commutation is used only after `M_{i,1} → GΛ` is known, so there is no circle.
- **⟨1⟩6 to ⟨1⟩8.** Re-derived for infinite-dimensional `H`. The range of `X` is finite-dimensional, hence closed. `K = 0` is included.
- **Numerics.** The residual identity, `S ≥ 0` and `‖S‖ ≤ ‖R‖²` hold on 300 random complex instances with indefinite `A` and `Λ` (dimensions up to 8 and 4, sewing only when `M_0` was well conditioned).
- **Lean types.** `residual_gram`, `equivalence` and `sewing` as now written elaborate with `open scoped InnerProduct` and `hM` after `M`. `CompleteSpace K` is inferred from finite dimension. `commute` was not elaborated separately.
