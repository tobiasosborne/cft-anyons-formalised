# Review 1 of tensor-split

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-23.

Verdict: ACCEPT

## Findings

1. **minor**, `module.toml`. The input `unitary-isomorphism` is never cited in the proof, and it is the wrong entry: it speaks of isomorphisms in a dagger
   category. The proof uses unitaries between Hilbert spaces. Repair: replace the input by `unitary` and cite `\dref{unitary}` at the sentence "A unitary
   between two Hilbert spaces is a linear isometry onto" in the conventions.
2. **nit**, ⟨1⟩2. The dense range of α needs the density of the span of (x ⊗ y) ⊗ z, not only of the elementary tensors ξ ⊗ z. The argument is that of
   ⟨1⟩3/⟨2⟩1, which comes later. In Lean α is `HilbertTensor.assoc`, so nothing is to be done there.
3. **nit**, letters. E is a Hilbert space in ⟨1⟩1 and the exchange unitary from ⟨1⟩2 on. Z is an operator in ⟨1⟩1 and a space in ⟨1⟩2. V is a closed subspace in
   ⟨1⟩3 and a unitary in ⟨1⟩5.
4. **nit**, statement. In Lean H and K lie in one universe. The notes say so and why. The mathematical content is not affected.

No blocker or major.

## Checked

**Statements.** Both are true. `factor` is the spatial form: M(K₁) ⊗ 1 and M(L₁) ⊗ 1 give M(K₁ ⊗ L₁) ⊗ 1. `main` follows for the same pair J ⋐ I in both nets.
There is no upstream row to compare with (goal G9).

**Lean types.** Both types in `module.toml` say what the statements say, and they agree with the statements in `TensorSplit.lean` of the worktree
`product-cylinder`, whose proofs are still `sorry`; I did not run a build. I read them against `IsTypeIFactor`, `HasSplitProperty`, `CompactlyInside`, `vonNeumannTensor` and `CircleNet.tensor`. The
spaces K₁ ⊗ L₁ and K₂ ⊗ L₂ stay in the universe u, as `IsTypeIFactor` demands. The lemmas named in the remark for ⟨1⟩1 and ⟨1⟩6 exist with the claimed content.

**Steps, all re-derived.**
- ⟨1⟩1: the contraction formula, with the inner product conjugate linear in the first slot, and the flip for the second claim.
- ⟨1⟩2, ⟨1⟩3: the five maps have matching domains and codomains, and the values on the vectors are right.
- ⟨1⟩4: only the direction "c ⊗ 1 pulls back into F" of the hypothesis is used.
- ⟨1⟩5: the images of the four kinds of generators under U. ⟨2⟩3 uses the bicommutant only. ⟨2⟩5 applies the commutation theorem to F′ and G′, and F″ = F, G″ = G.
- ⟨1⟩6, ⟨1⟩7: monotonicity and the sandwich.

**Degenerate cases.** The definition `type-i-factor` allows zero spaces. If H = 0 or K = 0, then U is the unitary between zero spaces and the condition holds
trivially; ⟨1⟩1 treats E = 0 apart, and L = 0 needs nothing. One-dimensional K₁ or K₂ (scalars, all operators) are covered without change. In `main` the spaces are not zero, because of the vacuum.

**Numerics.** For F ≅ M₂ with multiplicity 2 on C⁴ and G = M₂ on C², in random bases, F ⊗ G has dimension 16, its commutant dimension 4 and its centre
dimension 1, as `factor` predicts (M₄ with multiplicity 2).
