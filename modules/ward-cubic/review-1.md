# Review 1 of ward-cubic

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, statement and step ⟨1⟩8. The wording “central element” in `same` can suggest centrality in the ambient Lie algebra. State that \(12B\) is the parameter in `IsVirasoro`, whose output is the displayed bracket identity. Centrality relative to the generated mode algebra follows by Jacobi if it is mentioned.
2. **Minor**, notation throughout. The database specifies `\comm` as the associative commutator and `\kron` as complex-valued. This module uses an abstract Lie bracket and scalars in \(K\). Register a generic Lie bracket notation and use a conditional for the scalar correction, or have the advisor generalise the existing notation entries.
3. **Nit**, interface `third_diff`. Give `B` the inline `let` from `same` in the full type. Parenthesise iterates as `(Δ_[1]) ^[3]` to avoid the `]^` token under the umbrella Mathlib import.

## Checked

- Compared the statements with R1 §3, Steps 3, 4 and 6, and the linked source review at `213a115`. Checked `IsMobiusWard` and `IsVirasoro` against their Lean definitions. Casting the integer coefficients into \(K\) preserves subtraction and powers. All three propositions elaborate with parenthesised iterates and the explicit binder for \(B\) in `third_diff`.
- Subtracting \((2m-k)L_k\) preserves the vanishing fourth difference. Applying Ward identities against all modes gives the two root sets with the stated signs. For \(k=1,-1\) the extra roots are \(2,-2\), respectively. For any other nonzero \(k\), the same choice \(k+1\) or \(k-1\) works. A nonzero integer acts invertibly on the underlying vector space, supplying the torsion-free hypothesis of `int-newton.cubic_roots`. At \(k=0\), evaluating part (a) at \(m=2\) identifies the cubic coefficient with the stated \(B\), including \(B=0\).
- Recomputed the third difference with weights \((-1,3,-3,1)\). The linear term cancels, and the cubic contributes \(24-3\cdot6=6\) at \(k=0\). For the mixed output, Jacobi gives \(-[L_0,G(m)]=mG(m)\). The difference product rule follows by applying the first difference to each term, giving the factor \((i+1)\) and the shift to \(m+1\). Additivity of the adjoint action makes the left side vanish at the same order as \(G\). Cancelling \(4,3,2,1\) in succession gives \(G=0\) for every \(k\), including \(k=0\). No polynomial coefficient comparison is needed.
