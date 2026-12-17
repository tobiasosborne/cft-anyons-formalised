# Lean review of sparse-prefixes
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17. Branch `t3/carrier-lean-proofs`, commit b954a8d.
Verdict: PASS

## Semantics
Every claim was stated independently in a scratch file and derived from the theorem its `lean` field names.

- Definition `sparseWord`: `sparseWord s x t = some v ↔ ∃ j, t = s + j * R ∧ x j = v` was proved, which is the database
  entry and `E_s` of `research/sparse-sweep.md` §1. The index `j < n` is the letter and `s < R` the offset. For `n = 2`,
  `R = 3`, `s = 1` the word is `_ a _ _ b _`.
- `card_words`: `(s, x) ↦ e(s, x)` is injective and its range has `R * d ^ n` elements. Agrees. The range is finite, so
  `Nat.card` is the true count.
- `prefix_restrict`: all three claims are there. Restricting a prefix of length `k + 1 ≤ n R` gives one of length `k`. The
  prefixes of length `n R` are exactly the sparse words. For `R ≥ 2` and `d ≥ 1` every element of `Option V` is a prefix of
  length 1. Agrees.
- `card_prefix`: at most `R * d ^ n` prefixes for every `k ≤ n R`, and at most `(n R) ^ 2` if `d ^ n ≤ n R`. Agrees.
- `shift`: `w ∘ (finRotate N).symm` is `t ↦ w (t - 1)`, the right shift with `w_{-1} = w_{N-1}`. It sends `e(s, x)` to
  `e(s + 1, x)` for `s + 1 < R` and `e(R - 1, x)` to `e(0, S_n x)`, where `S_n x = x ∘ (finRotate n).symm`. It is a
  bijection of the set of sparse words onto itself. Agrees.

A prefix is written out as `∃ s x, p = sparseWord s x ∘ Fin.castLE hk`, which is the restriction of a sparse word to the
first `k` positions. For `k = 0` the empty word is a prefix when there is a sparse word. With no letters and `n ≥ 1` there
is no prefix of any length, as the remark in `lamport.tex` says.

## Refactored
- `sparseWord` is stated with `Fin.modNat` and `Fin.divNat`, the remainder and the quotient by `R`. This unfolds to the
  former definition. Its evaluation at `finProdFinEquiv (j, r)` is now public API in `Defs/SparseWord.lean`.
- The unused hypotheses `1 ≤ R` of `card_sparseWords` and `1 ≤ n` of `sparseWords_shift` are gone.
- In `sparsePrefix_restrict` the length `k` is bound in the first claim only, since the other two do not mention it.
- The remainder formula for `finRotate` is `val_finRotate` in `ForMathlib/FinRotate.lean`. Mathlib has only the version by
  cases for `Fin (n + 1)`.

## Left as is, with the reason
- `[Finite V]` in `sparseWords_shift` is in the interface and is used for the bijection.
- No statement uses a local notation.
