# Review 1 of cut-code-error
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings
1. **nit**, database entry `cut-refinement-action`: the text takes n, n' ≥ 1 with 2g' = Mg, but cites `child-place`, whose text requires the new number of bins to be 2n. The Lean form has no such condition and is total. Add "n' = 2n" to the text or say that the
   formula is only used then. The statement of this module has n' = 2n, so nothing here depends on it.

No blocker, no major, no minor.

## Checked
- **Definitions against Lean.** `cut-step`: moves from W at x to W' at the even entries of z, filling of the odd slots, insertion from S to W' at the odd entries, in this order; the text, the Lean form and the recursion of `movingVacuum` agree, and even
  gates act first in `moveGates`. `cut-refinement-action`: factor (Mn'g')^(−N/2), hats centred with the new places x', frames r(−z_l) at the new places, step from the old x to z. Text and Lean agree, also in i+1 modulo N.
- **Powers.** L' = n'g' = n·2g' = n·Mg = ML. T has L^(−N/2), V has (ML')^(−N/2), T' has L'^(−2N/2), and L·ML' = L'². The squared norm has L'^(−2N), the sum over y gives L'^N, the number of x' is L'^N. Nothing is left over.
- **F_k(x) = 0.** V is not constrained on that fibre, but the coefficient of T is 0 there. If a child has F_k(x') ≠ 0, the term of T' survives and Δ(x',x) is its negative; the bound of `vacuum-move-defect.defect` is stated for all pairs
  x, x', so it covers this. The proof treats the case correctly in ⟨1⟩7 and ⟨1⟩8.
- **Quantifiers.** h depends on the data, k and δ, L₀ on h. Both come before n, g, M, g', the bases and V. The distance of a child to its parent is c/L' < 1/L ≤ 1/L₀ whatever M is. In Lean J, 𝒟, 𝒟' stand in `Type` inside the ∃, which is enough for the consumer.
- **Inputs.** `one_label` is used at n', g', j = k+1 with a shift t_i that depends on x' only. M ≥ 1 for `children` follows from g' ≥ 1. I checked the bijection and the point formula of the child places by exact arithmetic for n ≤ 5, g ≤ 6, M ≤ 8.
  `vacuum-move-defect.defect` looks true as stated: where both amplitudes are nonzero the two terms intertwine the same representation, where one vanishes the norm is a difference of amplitudes. Its module and `spread-isometry` are still open.
- **Numerically** (`scratch/review-law/t.py`): H = ℂ², two old and two new cuts, random covariant unitaries, wider hats than the real schedule, V defined only through the refinement formula. For (n,g,g') = (1,8,4), (2,4,4), (2,4,8), (4,4,4), that is
  M = 1, 2, 4, 2, the literal (VT−T')*(VT−T') equals L'^(−N)ΣΔ*Δ up to 3·10⁻¹⁴, and the norm is at most sup‖Δ‖. For M = 1 the error is 0, as it should be. In the other three cases there are children with F(x) = 0 ≠ F(x') (16, 96 and 32 of them).
  There is no net in this model, so smallness of Δ is not tested.
