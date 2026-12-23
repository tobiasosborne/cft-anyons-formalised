# Review 1 of tensor-expectation
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). 2026-12-23.
Verdict: ACCEPT

The three statements are true, the proof is complete, and the Lean types say what the statements say. No blocker, major or minor.

## Findings
1. **nit**, notes of the interface: "In the application both are ℕ, or one space is one-dimensional and its index set is a point with s = 1" reads as if `both` covered the second
   case. It does not. If K is a line, then N₂ ⊆ B(K) is ℂ, and isometries t_i ∈ N₂ with orthogonal ranges and sum 1 are exactly one phase, so H must be a line too. With one line
   the output to use is `right` or `left`, as the notes of tensor-two-interval say. Add "then right or left is used, not both".
2. **nit**, same notes: "it forces N to be infinite as soon as K is not one-dimensional" leaves out the case H = 0.
3. **nit**, the formula for W^*η in ⟨1⟩5 is not used later, as the remark says. The Lean prover can leave it out.

## Checked
**Statements.** No upstream row, so I read them against the audit of 2026-12-23, §4, and against the use in tensor-two-interval. The hypotheses match the output
split-arc-algebras.isometries (s_n in the algebra, relations, HasSum of s_n s_n^* ξ), with the case m = n and m ≠ n separated. In `both` the indices are the right way round: s ∈ N₁ is indexed
by the basis of K, t ∈ N₂ by the basis of H. G is chosen before the constants, in the text and in Lean. c and c₁ may be negative; c₂ ≥ 0 is what even-expectations.compose needs.

**Degenerate cases.** K = 0: κ is empty, the sum condition gives H = 0. H = 0: all operators are 0. K a line: s is one unitary of N. Finite κ with at least two members: N contains a Cuntz
family. dim K ≥ 2 and H ≠ 0 finite-dimensional: the hypotheses cannot be met. Uncountable κ: nothing in the proof is countable.

**Lean types.** I elaborated the three types of module.toml, copied by script, against the built library (with `sorry` as proof): no error. In the same file `right` applies to K = ℂ with the
isometry 1, for any N ⊆ M, E and P, so its hypotheses are not contradictory. I compared them with IsNormalExpectation (N first, then M), vonNeumannTensor, HilbertTensor.map and IsNormalOn as
defined. `star (s k) * s l = 0` for k ≠ l, `star (s k) * s k = 1` and the pointwise HasSum are the three conditions of the text. The order is the Loewner order. The two inputs are used with
their exact Lean statements, commutant_vonNeumannTensor and IsNormalExpectation.comp.

**Steps, all re-derived.**
- ⟨1⟩1, ⟨1⟩2: the bicommutant criterion, then tensor-commutation for A' and B' and (A')' = A.
- ⟨1⟩3: every field of IsNormalExpectation is there (le, mem, map_add, map_smul, map_star, nonneg, of_mem, bimodule, normal). E is evaluated only on R₁. For r < 0 the ball is empty.
- ⟨1⟩4, ⟨1⟩5: j_k^*(ξ⊗η) = ⟨e_k,η⟩ξ with the inner product linear in the second slot. W₀ is well defined because ξ_k = j_k^*v. The range is closed and contains the partial sums.
- ⟨1⟩6: W^*CW = C ⊗ 1 needs only s_k ∈ R and C ∈ R'.
- ⟨1⟩7: the central step. W(R ⊗ B)W^* ⊆ R for every B, because C ⊗ 1 commutes with all generators and R'' = R. No normality and no matrix sums are needed.
- ⟨1⟩8: 1 ⊗ d ∈ N ⊗ P', so u = W(1 ⊗ d)W^* ∈ N by ⟨1⟩7; u commutes with z because 1 ⊗ d commutes with M ⊗ P; the bimodule property passes this to E(z). Both conditions of ⟨1⟩2 hold.
- ⟨1⟩9: matrix entries s_k^*E(z)s_l = E(s_k^*zs_l) = ⟨e_k,be_l⟩E(a). z ∈ M and ⟨e_k,be_l⟩a ∈ M, so E is used only on M.
- ⟨1⟩10: (i), (ii) and (iii) of ⟨1⟩3 are ⟨1⟩7 for M, ⟨1⟩7 for N, and ⟨1⟩8.
- ⟨1⟩11 to ⟨1⟩13: flip, transport of the generators in both directions, factors in the right order.
- ⟨1⟩14: `right` with P = M₂ and then `left` with P = N₁, through N₁ ⊗ M₂. The order of the composition and the place of the constants fit even-expectations.compose.

No numerical test: outside the case of a line, the hypotheses hold only on infinite-dimensional spaces.
