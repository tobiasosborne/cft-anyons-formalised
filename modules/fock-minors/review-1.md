# Review 1 of fock-minors

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Verdict: ACCEPT

## Findings

1. **Minor**, statement and step ⟨1⟩4. The proof uses the commutative-ring versions of the exterior power, its map and the wedge basis. The database words the first two over ℂ, and the exterior-power, map, minor and Kronecker notation entries have complex types. The interface already identifies this generalization and Mathlib's declarations have the requisite ring generality. Align the existing entries with their ring-parametric form through the advisor.
2. **Minor**, step ⟨2⟩3 under ⟨1⟩8. The block determinant product is invoked without a truth entry. Derive it directly from the Leibniz sum in ⟨1⟩7. Only permutations that preserve the two consecutive blocks can contribute. Each has the product of the two block signs, and summing the products gives the two determinants.
3. **Minor**, prose, “Ordered blocks.” The submatrices picked out inside the two blocks can be rectangular. Call them restricted submatrices before the case split and take their determinants only in the equal-count case.
4. **Nit**, QED under ⟨1⟩8 and the interface's `minor_block` display. For degree zero, the selected row and column subsets are empty. The ambient index sets can have any size. Use `\minor{(S_1)}{T_1}{J_1}` and the corresponding parenthesized argument for the second block, as in the Lamport statement, to avoid a double subscript.

## Checked

W10(1–2) takes minors as its starting point. Here the map on decomposable wedges gives composition and identity by spanning, and the coordinate functionals identify its matrix entries. For the \((T,J)\) entry the determinant rows pick the codomain coordinates \(t_r\) and its columns pick the domain basis vectors \(b_{j_s}\). The Mathlib dual pairing writes the transpose, which has the same determinant. Applying composition and taking a coordinate gives Cauchy–Binet with the codomain-to-intermediate and intermediate-to-domain minors. The empty intermediate sum in positive degree is justified by the empty wedge basis. At degree zero there is one summand, equal to one, even for an empty intermediate index set. For the block formula I re-derived both mismatch directions by counting rows with allowed columns, and the sign by factoring block-preserving permutations. Exact integer computations checked all degrees through four for dimension triples through three in Cauchy–Binet and block dimensions through two, including zero-sized blocks, both mismatch directions, and the signed top-degree minor of a swap.
