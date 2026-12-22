# Review 1 of sector-cut-code
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, Lean statement of **error**. The binder `{J 𝒟 𝒟' : Type}` restricts the basis index and both code spaces to universe zero. The prose quantifies over all such bases. Make the three binders universe-polymorphic in the draft and the interface type. The proof chooses its threshold before using any of them.

## Checked

- The M5 statements of **isometry** and **shift** match the prose. The M5 **error** statement has the same numerical hypotheses and quantifier order, up to the universe restriction above. The Lean hypotheses imply positive coarse multiplicity because `2 * g' = M * g` and `0 < g'`. Step ⟨1⟩7 chooses the threshold from the defect for the fixed sector data, stage and tolerance before any grid, basis or refining operator is chosen.
- Re-derived isometry by orthogonality and exact grid normalization. Checked the direction of the bin shift, including wraparound and the one-bin case, and the empty sum when the multiplicity is zero. The rotation on the source comes from the sector data.
- Checked the exact child-place bijection and displacement formula. The fine and refined coarse weights both have the factor $L'^{-N}$. The formula for the refinement holds on the entire tensor-power fibre. The zero coarse-amplitude case therefore needs no refinement hypothesis, including when a child's amplitude is nonzero.
- Interleaving identifies distinct pairs with distinct fine fibres. The one-label hat identity gives $L'^N$ after summing squared weights over the inserted labels, leaving the normalized average of squared sector defects. The L68 circuit acts on these fibres independently of the source. Neither vacuum-specific output listed for the Lean implementation enters the Lamport argument.
