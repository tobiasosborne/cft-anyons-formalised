# Review 1 of hardcore-hopping

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

No findings.

## Checked

- **Statement against L10 §2 (1), (2) at d907147.** In the source the component at a set `A` of marked sites lies in a morphism space tensored with spins. For a move the sum over `q` of `p_q D_{q,j}` has pairwise orthogonal initial and final sectors and phases of modulus 1, so it is a partial isometry, at the seam a unitary conjugate of one. Hence it is a contraction and the module applies, with no relation assumed between different moves. `2M` gives `2k`, and `-n^{-2}(M-1)` gives the chemical term with its sign. `mark_count` is then `G_n ≥ 0` everywhere and `G_n ≥ n^{-2}` outside `M = 1`. At `k = 0` it is the equality `G_n = n^{-2}`.
- **⟨1⟩1 to ⟨1⟩3.** Re-derived the Cauchy–Schwarz step from the square, the direction of the comparison after multiplying by `-2`, and the use of the scalar bound at `ψ_A = ‖v_A‖`.
- **⟨1⟩4, ⟨1⟩5.** `4k(k²-1)/3 ≥ 4k ≥ k` for `k ≥ 2`, so at least `S/n²` remains after subtracting `(k-1)S/n²`. `k > n` and zero spaces `F_A` are covered.
- **Input.** `hardcore-ring-bound.bound` is used with its hypotheses `n ≥ 2` and any `k`. This acceptance rests on that module.
- **Numerics.** Both outputs hold for 60 random families of partial isometries between spaces of dimensions 0 to 3, `n ≤ 5`, all `k ≤ n`.
- **Lean types.** Both outputs elaborate, with `re` read as `RCLike.re` and "the same" written out. The coefficient `1 / n ^ 2` is real division and `(k:ℝ) - 1` is a real subtraction. They say the statement.
