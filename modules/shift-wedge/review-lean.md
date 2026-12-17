# Lean review of shift-wedge

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17.
Branch `t3/formalize-plane-waves-shift-wedge`, reviewed head `89fd851`.
Verdict: PASS

The Lamport review was waived. I also read the statement and the Lamport proof, and found no gap.

## Semantics

`Module.Basis.exteriorPower p J` for the site basis is the wedge of the site vectors of `J` in increasing order. Lean checked this.

`wedge_shift` — Let `n ≥ 1`, `γ` complex and `J` a set of `p` sites. If the last site `-1 : Fin n` is not in `J`, there is a set `J'` of `p` sites with elements `J + 1`, and the exterior power of the shift sends the wedge of `J` to the wedge of `J'`. If the last site is in `J`, the same holds with `J' = {0} ∪ ((J \ {-1}) + 1)` and the factor `(-1)^(p - 1) * γ`. `J'` is determined by its elements, so the existential only adds that it has `p` elements. Agrees.

- The addition in `Fin n` does not wrap, because the last site is absent or removed. Lean checked `((i + 1 : Fin n) : ℕ) = i + 1` for `i ≠ -1`.
- `p = 0`: `J` is empty, only the first clause applies, and the factor is `1`. The second clause forces `p ≥ 1`, so `p - 1` is the true difference.
- `n = 1`, `J = {0}`: `J' = {0}` and the factor is `γ`. `n = 4`, `J = {1, 3}`: `J' = {0, 2}` and the factor is `-γ`.
- `p > n`: there is no `J`, and the exterior power is zero.

The clause for `p = n` is the separate theorem `extMap_twistedShift_top`: the top exterior power of the shift is multiplication by `(-1)^(n - 1) * γ` on every element. Lean derived its value on the basis wedge from the registered theorem. Its axioms are the standard ones.

`wedge_eigen` — For real `j`, any `p` and labels `q i ∈ j + ℤ`, the wedge of the vectors `planeWaveVec n (q i)` is mapped to `exp (-2πi (∑ i, q i) / n)` times itself by the exterior power of `twistedShift n (exp (-2πi j))`. Nothing is assumed about distinct or incongruent labels (instantiated with two equal labels) or about `p ≤ n`. For `p = 0` the factor is `1`. Agrees.

## Refactored

By ruling of the advisor, no public statement uses a file-local notation. `phase` and `waveVec` are gone from the file. Phases are `Complex.exp (-2 * π * I * j)` and the vectors are `CftAnyons.planeWaveVec`.

`extMap_twistedShift_wedge` now has one clause per case and shows `J + 1` and `{0} ∪ ((J \ {n - 1}) + 1)` as finite sets. Before, it named the image of `J` under `finRotate` through a local notation, and a second theorem described that image. Both are now private lemmas, `extMap_twistedShift_rotateSet` and `coe_rotateSet`.

## Left as is, with the reason

The local notations `sites` and `rotateSet` remain in private lemmas and proofs.

The clause for `p = n` stays a separate theorem, because `p` is a free variable of the registered one.
