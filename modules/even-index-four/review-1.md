# Review 1 of even-index-four
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, title: "The constant 1/4 is optimal" says more than the output, which is only the upper bound t ≤ 1/4. That 1/4 is attained is
   `even-expectations.finite_index`, under stronger hypotheses, and for the net it is `majorana-index-four.best`. Better: "No constant larger
   than 1/4 for two pairs of subspaces".
2. **nit**, statement and ⟨1⟩10: separability of H and an infinite family s_n are not needed, and neither is the uniqueness of E. Put
   E''(x) = ½(E(x) + E(wxw*)). By ⟨1⟩9 it is a normal conditional expectation of M onto N. From t·wxw* ≤ E(wxw*), conjugated by w* with
   w ∈ N′, we get t·x ≤ E(wxw*) for x ≥ 0 in M. So E'' has the bound t as well. For x ∈ M with wx = −xw, E''(x) = ½(E(x) + E(−x)) = 0, and
   E''(q) = E(q) = 0. Then `index-lower-bound.main` applies to E'' with four isometries. This drops both inputs from `expectation-basis`
   and the case t > 0. The hypothesis on N′ ∩ M is still needed in ⟨1⟩8. The present proof is correct, and the net has all the hypotheses, so
   this is an offer to the orchestrator and not a condition.
3. **nit**, order of acceptance: `half-parity` and `index-lower-bound` are still drafts. This verdict assumes their outputs as stated.

No blocker, no major, no minor.
## Checked
**Can the hypotheses hold together?** Yes, for the net of `majorana-two-interval`. I followed how `majorana-index-four` (a draft, not reviewed
here) supplies each one: `majorana-duality.two_arcs` gives M as the commutant for the two gaps, `split-rotation.exists` gives R for (I₁,I₂) and
R' for (I₃,I₄) with the summands in the right order, the scalar relative commutant is `two-interval-growth.irreducible`, the s_n are
`split-arc-algebras.isometries`, and E exists with t = 1/4 by `majorana-two-interval.bound`. So the statement is not vacuous and its
constant is attained there.

**Small cases.** There is no finite-dimensional instance: R forces h = 0 or dim h = ∞, and the s_n force dim H = ∞. I tested what happens
without these. With one field in each V_i, H has dimension 2, N = ℂ and M = B(H). The normalised trace has x ≤ 2E(x), so t = 1/2 is possible
and the bound 1/4 fails. This violates the hypotheses R, R', N′ ∩ M = ℂ and s_n, and it shows that the hypotheses are not decoration.
Computed: dim(N′ ∩ M) = 4 with one field in each V_i and 8 with two.

**E(q) = 0 for an arbitrary E, ⟨1⟩8.** Rederived. qN′q* ⊆ N′ gives q*Nq ⊆ N, in this direction. Only the bimodule rule is used for
bE(q) = E(bq) = E(qb') = E(q)b', so E(q)q* ∈ N′ ∩ M = ℂ. Then E(q) = λq ∈ N commutes with v ∈ N′, while vq = −qv, so λ = 0. Neither t > 0
nor uniqueness enters.

**E∘Ad w, ⟨1⟩9.** I went through all fields of `IsNormalExpectation`: N ≤ M (from E), values in N (from wMw* ⊆ M), additive, homogeneous, star,
positive, identity on N (w ∈ N′), bimodule rule (w and w* both commute with N), normal (Ad w maps each ball of M into itself and is
continuous for pointwise convergence). All hold. Values off M play no role.

**Uniqueness, ⟨1⟩10.** The hypotheses of `expectation-basis.exists` and `expectation-basis.unique` match, both with N′ ∩ M = ℂ and the same
N, M. t > 0 is used exactly here. The conclusion is equality on M, which is where it is applied.

**Memberships.** q ∈ M and w ∈ N′ by `even-algebra-rules.commute`; v ∈ N′ and z ∈ M by ⟨1⟩3 and the two commuting clauses of
`half-parity.parity`. V₁ ⊥ V₂ and V₃ ⊥ V₄ (real parts) are derived from R and R', not assumed. Conjugation by q preserves N′ and conjugation by
w preserves M, as intersections of two commutants.

**Products, ⟨1⟩11.** The six products with i < k are q, z, zq, q*z, q*zq, q. The four with a factor z anticommute with w, and q commutes with w.
Checked by hand and with 8 Majorana fields in a random choice of f₁, …, f₄.

**`index-lower-bound.main`.** I read its proof: XX* = n, E(X*X) = Σ s_i s_i* ≤ 1, so 4t ≤ 1. The hypotheses match, with H ≠ 0 from ⟨1⟩1.
