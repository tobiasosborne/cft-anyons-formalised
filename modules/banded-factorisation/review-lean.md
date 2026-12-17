# Lean review of banded-factorisation
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 17 December 2026. Branch `t3/lean-modes-factorisation`,
reviewed at commit 3b77283 and refactored on top of it.

Verdict: PASS

## Semantics
The Lamport review was waived, so the statements were compared with `module.toml`, `lamport.tex` and
Lemma W9.1 and Corollary W9.2 of `research/rectangular.md`.

- **two_layers**, `banded_unitary_eq_two_layers`: a unitary `U` with `BandwidthLE U R` and `1 ≤ R` is `Bᴴ * C`
  with `B`, `C` unitary, `C` block diagonal for `i / (2 * R)` and `B` for `(i + R) / (2 * R)`. Agrees. The
  interface type elaborates verbatim against the theorem.
- **bank**, `exists_bank_two_layers`: the completion of `anchored-completion.anchored` together with
  `two_layers` at `R = 2 * r`, with denominators `4 * r` and shift `2 * r`. Agrees. The detail columns are not
  mentioned, as in the interface.

Edge cases:
- Division is floor division in `ℕ` with a positive denominator, by `1 ≤ R` and `1 ≤ r`. Checked in Lean:
  `i / (2 * R) = m` iff `2Rm ≤ i ≤ 2Rm + 2R - 1`, and `(i + R) / (2 * R) = m` iff `2Rm - R ≤ i ≤ 2Rm + R - 1`,
  the second with the difference in `ℤ`, so that the window at `m = 0` is `[0, R - 1]`.
- `B` may act on that window, where the source has the identity. The interface notes record this weakening.
- `M = 0` is included (instantiated). For `M ≤ 2 * R` the condition on `C` is empty, as it should be.
  Truncated last blocks need no separate case, since the indices are in `Fin M`.
- `N = 0` and `N = M` in **bank** are inherited from `anchored`.

## Refactored
- The 180-line proof of `two_layers` is now about 25 lines over named private lemmas: `sites_le_cutImage`,
  `cutImage_le_sites`, `toEuclideanLin_basisFun_mem_cutImage_orthogonal`, `exists_window_frame`,
  `exists_frame`, and the arithmetic of `cell` and `window`.
- The local isometries are used through vectors of the whole space, which removes the dependent types
  `V (f i) (x i)` and the transport along `f i = f j`.
- `ForMathlib/OrthogonalSubmoduleCut` uses `OrthonormalBasis.equiv`.
- `ForMathlib/EuclideanCoordinates`: `inner_toEuclideanLin_toEuclideanLin` is new, and the orthogonality of
  coordinate spans uses `isOrtho_span`.

## Left as is, with the reason
- The names and statements of the two outputs, as instructed.
- `exists_isometry_align_cut` keeps its name and hypotheses. It is already stated for any `RCLike` field and any
  finite-dimensional space.
