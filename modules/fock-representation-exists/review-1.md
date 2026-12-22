# Review 1 of fock-representation-exists

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **minor**, step ⟨1⟩1. The outer quantifier requires a distinct `j` even for the three identities involving only `i`. Steps ⟨1⟩3, ⟨1⟩4, ⟨1⟩11 and ⟨1⟩13 use those identities on a singleton index set. State the squares and the identities for toggling `i` for every `i` and `S`. Restrict only the identities for toggling `j` to `j ≠ i`.
2. **minor**, choice of order before ⟨1⟩1. The proof invokes the well-ordering theorem without a truth entry. The proposed entry below supplies the order for arbitrary `ι`, including the empty type.
3. **minor**, step ⟨1⟩14. The remark cites a Mathlib density result without a truth entry. A local proof is that the finite partial sums of the squared coordinates approach the full sum, and the difference is the squared norm of the error after truncation.

## Checked

- The typed and textual statements agree with the five fields of `IsFockRep`. The Hilbert-basis input applies to complete `h`, and its index subtype, its finite subsets, and the complex `ℓ²` on those subsets all lie in the universe of `h`. The `ℓ²` space is complete and has a unit vector at the empty subset even when the index set is empty. In that case `c = 0`, and scalar multiples of the vacuum exhaust `F`. Uncountable index sets work with sums over finite subsets and reindexing along bijections. The map extension uses completeness of the operator space as its target.
- Toggling `j` changes the exponent of `s_i` by one in parity exactly when `j < i`. Toggling `i` preserves `s_i` and reverses `ε_i`. In a product of distinct-index operators the larger-index multiplier changes sign when the smaller index is toggled, and the smaller-index multiplier is unaffected by toggling the larger one. This gives ⟨1⟩5 in the stated product order.
- For `1 < 2`, direct application of the coordinate formulas gives `p₁Ω = v₁`, `p₂Ω = v₂`, `p₁v₂ = v₁₂`, and `p₂v₁ = −v₁₂`. Also `qₖΩ = i vₖ`, `q₁v₂ = i v₁₂`, and `q₂v₁ = −i v₁₂`. Thus `p₁p₂Ω = v₁₂`, `p₂p₁Ω = −v₁₂`, `q₁q₂Ω = −v₁₂`, and `q₂q₁Ω = v₁₂`. The factor in `i qₖΩ` is `−1`, giving the required cancellation. For `f = (1+i)e₁ + 2e₂` the fields give `c(f)Ω = (1+i)v₁ + 2v₂` and `i c(i f)Ω = −(1+i)v₁ − 2v₂`.
- Real bilinearity gives the real part of the one-particle inner product in ⟨1⟩7. The square identity and self-adjointness give the operator bound before taking the extension, so there is no continuity assumption on an unbounded algebraic field. The cyclicity argument uses only finite products in the unital algebra, as required by the Lean definition.

## Proposed database entries

- Every type `α` admits a linear order with well-founded strict order. Mathlib v4.36.0, `Mathlib/SetTheory/Cardinal/Order.lean:530–534`, `exists_wellFoundedLT`. The statement has no nonemptiness or countability hypothesis. Shared with `fock-representation-rules`.
