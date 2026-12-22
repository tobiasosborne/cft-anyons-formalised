# Review 1 of cut-code
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings
1. **nit**, preamble: J is the index set of the basis and, with an index, the isometry J_x; S is the shift, S_x the absorbing family. Both are announced and nothing goes wrong. No change needed.

No blocker, no major, no minor.

## Checked
- **Definitions against Lean.** `moving-fibre` and `cut-code` say the same in the text, in `lean_form` and in `Contract.lean`: slot l is turned by r(−p_l) before the encoding, the factor is (ng)^(−N/2)·F_k, the sum
  runs over all maps from labels to places. The `lean_form`s and both output types occur literally in `Contract.lean`, which elaborates without errors (only `sorry` warnings). For g = 0 there are no places and N ≥ 1, so T = 0 in both.
- **isometry.** Re-derived. The ranges are orthogonal for x ≠ y, κ_x is isometric because the r(−p_l) are unitary, and Σc_x² = L^(−N)·L^N = 1 by `grid-cut-law.normalised`, whose hypotheses (q ≥ 1, g ≥ 1, 64q4^k ∣ ng) are met.
- **shift and the seam.** `IsBinShift` moves the letter of bin i to bin i+1, so x⁺ has the right sign. j ↦ [j/n] is a homomorphism on ℤ/n, so all points move by exactly [1/n], also from bin n−1 to bin 0 and for n = 1. F_k contains only
  differences, including the midpoint term. R(−p−1/n)R(1/n) = R(−p) holds on the circle because R(1) = 1. I also re-derived the consumed covariance of J_k through the recursion: every gate is a product of two covariant unitaries, the gate of label 0 in
  the slots N−1, 0 is no exception, and RΩ = Ω at the filling. It is true that no condition on the grid is needed.
- **Numerically** (`scratch/review-law/t.py`): H = ℂ², random covariant unitaries, 2 cuts at stage 0 and 4 at stage 1, n = 1, 2, 4, 8 bins, with wider hats than the real schedule. T*T − 1 and ST − TR(1/n) are below 2·10⁻¹⁵ at both stages.
  There is no net in this model, so it tests the algebra of the statement, not `moving-vacuum`.
- `moving-vacuum.covariant` is consumed as stated; its module is still open.
