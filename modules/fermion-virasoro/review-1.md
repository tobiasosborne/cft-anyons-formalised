# Review 1 of fermion-virasoro

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

## Findings

1. **nit**, remark after the proof. It points to `scratch/arcs/g13/reader-lean/`, which git ignores. The Lean prover needs `reader_vacuum`
   (`Reader.lean`) and `reader_adjoint` (`Reader2.lean`), so the brief should name them, and the text should not rest on the path.

## Checked

Every step was re-derived by hand.

- ⟨1⟩1, ⟨1⟩2. The set G covers the terms for v and for Tv, so T needs no relation to the modes. The constant c_n cancels.
- ⟨1⟩3. Signs and both Kronecker conditions, j = m + k and j = −ε − k. The case where they coincide is y = 0, where both weights vanish.
- ⟨1⟩4 to ⟨1⟩6. The coefficient (n² − m²)/2 + (n − m)r, and n c_n = 0. The argument covers m = 0 and n = 0 and needs only m + n ≠ 0.
- ⟨1⟩7. The indices a + m = k° and a = (k + m)°, the weight w_{−m}, and the shift k → k − m, which gives p_k − m. The two sums are finite
  separately, so the split is allowed. The step holds for every sign of m.
- ⟨1⟩8. All four ranges of p, with the boundary cases p = ±m and p = 0. The reflection keeps F and also covers its fixed point p_k = 0.
- ⟨1⟩9, ⟨1⟩10. The shift by one index, the one new index for each parity, the exception m = 0 with ε even, both polynomial identities, and
  S/8 − 2mc_0 = (m³ − m)/24 for both parities.
- ⟨1⟩11. The sign for m < 0, and the factor 1/12 · 1/2.
- ⟨1⟩12. The condition 2k + ε > n for n ≥ 0, and for n = −1 with ε odd.
- ⟨1⟩13. ⟨1⟩2 is used for each family with its own ε_i. Empty ι gives 0 = 0.
- ⟨1⟩14. Both adjoint indices, the shift k = j + n, the equality of the weights, and c_n = c_{−n} real.
- V = 0: no step divides by a vector or uses 1 ≠ 0 in End(V).

Exact computation on an untruncated Fock space, in rational arithmetic, on sample vectors. No failure.

- ε = −3, −2, 0, 1, 2, 5: the anticommutation relations and `mode`, the formula of ⟨1⟩7 for |m| ≤ 8, the identity of ⟨1⟩8 with the number of
  ⟨1⟩10 for 0 ≤ m ≤ 8, the relations for |m|, |n| ≤ 8, and `vacuum` for −1 ≤ n ≤ 8. For even ε, L_{−1}Ω ≠ 0, so the restriction to odd ε is needed.
- The closed forms of ⟨1⟩9 for −5 ≤ ε ≤ 5 and 0 ≤ m < 60.
- `sum` for two families with (ε_1, ε_2) = (1, 1), (1, 0), (−2, 3), (5, −1) and |m|, |n| ≤ 5, and `adjoint` for the same families and |n| ≤ 6.

Interface. The five Lean types in `module.toml` say what the statements say. Up to white space and the `variable` line, they are the
declarations on `t3/fermion-virasoro` (2191fbd2). `virasoro` and `IsVirasoro` have the ranges, weights and constants that the proof uses.
The proof uses the three declared inputs and nothing else.

Not checked: no Lean was compiled.
