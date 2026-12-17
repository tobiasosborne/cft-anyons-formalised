# Lean review of local-commutator-bound
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). 2026-12-17. Branch `t3/formalize-newton-ward-cubic`, commit b960b1d.
Verdict: PASS

## Semantics
Each interface type, typed out verbatim, is proved by the corresponding theorem.

- `bound`: the norm of the phase-weighted double sum is at most `4 R M² N (2πR/N)^p`, for `N ≥ 1`, `p ≥ 1`,
  `s = ±1` and weights of norm at most one. Agrees. `N` and `R` are cast to `ℝ` before the division, and
  `N ≠ 0` by `NeZero N`. No relation between `N` and `R` is assumed, as the interface says. The theorem does not
  assume `0 ≤ M`, which follows from `ha`. For `R = 0` both sides are zero.
- `fdiff_geometric`: the `p`-th difference in `m` of `∑ x, z x ^ m • c x`, with integer powers of nonzero `z x`.
  Agrees.
- `mode_bracket`: the bracket of two lattice modes is the double Fourier sum of the density commutators, for
  any integers `s`, `s'`. Agrees.

Definitions: `ZMod.stdAddChar 1 = exp (2πi / N)` (checked), which is `\rou{N}`. `latticeMode` is the database
formula with the constant `a • 1` only at `m = 0`. `CommRange` uses `(j - l).valMinAbs.natAbs`, the cyclic
distance (checked on `ZMod 5`), with a strict inequality as in `commutator-range`.

## Refactored
- The file-wide `attribute [local instance] LieRing.ofAssociativeRing` is gone. It made the brackets in the
  statement of `mode_bracket` go through the Lie ring, while `CommRange` and the API of `latticeMode` use
  `Ring.instBracket`. All now use `Ring.instBracket`. The two are definitionally equal, so the meaning is the same.
- The bound on one commutator is the private lemma `norm_mul_sub_mul_le`.
- Docstrings for the private lemmas.

## Left as is, with the reason
- `bound` writes the commutator as `a j * b l - b l * a j`, as the interface does. `Ring.lie_def` converts it.
