# Lean review of ward-cubic
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). 2026-12-17. Branch `t3/formalize-newton-ward-cubic`, commit b960b1d.
Verdict: PASS

## Semantics
Each interface type, typed out verbatim, is proved by the corresponding theorem.

- `same`: the Möbius Ward identities and vanishing fourth differences along every fixed sum `k` give the
  bracket formula with `B = (⁅L 2, L (-2)⁆ - 4 L 0) / 6`, and `IsVirasoro K L (12 B)`. Agrees.
- `third_diff`: the third difference at `m = 0` is `6 B` for `k = 0` and zero otherwise. Agrees.
- `mixed`: if `⁅L 0, L m⁆ = -m L m`, `⁅L 0, L' n⁆ = 0` and the fourth differences of `⁅L m, L' (m - k)⁆` vanish,
  then every `⁅L m, L' n⁆` is zero. Agrees.

Definitions: `IsMobiusWard` quantifies over `i ∈ {-1, 0, 1}` and all integers `n`. `IsVirasoro` has the cocycle
`(m³ - m) / 12`, with the division in `K` of characteristic zero. Both match the database. As there, `IsVirasoro`
does not assert that `z` commutes with the family, and neither does the interface.

The hypotheses are not vacuous: a scratch file proves that every family with `IsVirasoro K L z` satisfies
those of `same`, and that then `12 B = z`.

## Refactored
- The private `zsmul_injective` and a hand-made `NoZeroSMulDivisors ℤ A` are replaced by Mathlib's
  `HasUniqueDiv.of_isTorsionFree`, `HasUniqueDiv.to_noZeroSMulDivisors_int` and `smul_right_injective`.
- Three uses of `change` are replaced by one evaluation lemma `hDa`, and a non-terminal `norm_num` followed by
  `rfl` by `simp only` and `module`.
- Docstrings for the private lemmas.

## Left as is, with the reason
- `mixed` is proved from the product rule for differences, as in `lamport.tex`, not by comparing coefficients.
- `B` is a `let` in the statements, as in the interface. It is too local for a database entry.
