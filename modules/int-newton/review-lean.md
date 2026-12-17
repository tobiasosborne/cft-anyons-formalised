# Lean review of int-newton
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). 2026-12-17. Branch `t3/formalize-newton-ward-cubic`, commit b960b1d.
Verdict: PASS

## Semantics
Each interface type, typed out verbatim, is proved by the corresponding theorem.

- `newton`: for every additive commutative group and `f : ℤ → M` with zero `n`-th difference, the Newton sum
  over `j < n` about any `m₀` gives `f m` at every integer `m`. Agrees, including `n = 0`. `m - m₀` is integer
  subtraction. `Ring.choose` on `ℤ` is the stated binomial: `j! * Ring.choose x j = ∏ i < j, (x - i)` was
  proved in a scratch file for all integers `x`, so negative arguments are right.
- `iff_poly`: over a field of characteristic zero, zero `n`-th difference is equivalent to a power expansion
  with coefficients `a : Fin n → M`. Agrees. For `n = 0` both sides say `f = 0`.
- `cubic_roots`: (a) and (b) as stated, with (b) for any one further root `r`. Agrees.
  `NoZeroSMulDivisors ℤ M` is literally the torsion-freeness spelled out in `lamport.tex`.

`Δ_[1]` is Mathlib's `fwdDiff 1`, that is `f (m + 1) - f m`, as in `forward-difference`.

## Refactored
- The induction inside `iff_poly` is now the private lemma `fwdDiff_iter_smul_const`, proved with Mathlib's
  `fwdDiff_smul_const`.
- In `cubic_roots` a non-terminal `norm_num` and a closing `ring_nf` are replaced by the explicit identity
  `6 * Ring.choose (m + 1) 3 = m ^ 3 - m`.
- Docstrings for the private lemmas.

## Left as is, with the reason
- `NoZeroSMulDivisors` is deprecated in Mathlib in favour of `Module.IsTorsionFree`. The accepted interface
  names it, and the two agree over `ℤ`. Change it together with the interface if Mathlib removes the class.
- The theorems live in the namespace `CftAnyons`, not a Mathlib one, because the interface fixes the names.
