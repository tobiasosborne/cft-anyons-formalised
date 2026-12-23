# Review 1 of two-branch-space
Reviewer: Claude Opus 5.6 (high, fresh context). Prover: Claude Opus 5.6 (high). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, <1>1, for the Lean prover. The conjugation is `star` on `lp (fun _ : ℕ ↦ ℂ) 2`, as in the `lean_form` of \dref{two-branch-space}. The rule for `ii` is `star (I • x) = -(I • star x)`. It is the only place where the complex structure of branch 0 enters, and it enters only in <1>9 and <1>10.
2. **nit**, <1>9. "Conversely 0 lies in both sets" is all that the other inclusion needs. In Lean the condition is stated for `toClosedSubmodule` and its multiple by `I`, so take the pair from the second set apart as in the text.

## Checked

**Statement.** There is no upstream row, and the notes say so. The three claims are true.
- *mono* holds for arbitrary sets. The input asks only that S \ T is finite, and here it is empty.
- *arc_compl* uses the orthogonal complement for the real part, not the symplectic complement. This is the right one for the fields c(f), which anticommute when the real part vanishes. The two notions differ by a factor `ii`, and the conjugation would change the sign of that factor in branch 0. That does not matter for a real subspace, and the proof does not use it.
- *standard* is stated for proper arcs only. Both conditions of the input, interior points of the arc and of its complement, follow from \dref{proper-circle-arc}.

**The conjugation of the first component.**
- *Complement, <1>2 and <1>5 to <1>7.* With the inner product conjugate linear in the first slot, ⟨x̄, y⟩ = Σ x_n y_n and ⟨x, ȳ⟩ = Σ x̄_n ȳ_n, which are conjugate to each other. So the condition on (u, v) splits into one on ū and one on v. The converse direction needs both a = 0 and b = 0, and both are allowed. The result asks for ū in the space of the complementary arc, which is the definition for branch 0.
- *Trivial intersection, <1>9.* From x = i x' follows x̄ = -i x̄' = i(-x̄'), and -x̄' lies in V because V is a real subspace. Correct.
- *Density, <1>10.* The conjugate of x̄ - (a + i a') is x - ā + i ā', and the first component of p + i q is ā - i ā'. So the sign in q = (conj(-a'), b') is right. With +a' the step would fail. The bound √2 ε is the norm of the orthogonal sum.

**Numbers.**
- Two smooth real antiperiodic functions on disjoint arcs, in the convention x_n = √2 conj(f̂(n)): the real part of the inner product is zero to 1e-16. It stays zero for the pairs with both first components conjugated. It is 5e-3, not zero, if only one of the two is conjugated. So the conjugation has to be the same for I and for its complement, as it is in the definition.
- A finite model, a random standard subspace K of ℂ² and V = {(ā, b)} in ℂ⁴: the real orthogonal complement of V is {(ū, v) : u, v in the complement of K}, by ranks 4, 4 and 4 for the two spaces and their sum.

`db.py check` reports nothing on this module. All cited inputs are declared and verified.
