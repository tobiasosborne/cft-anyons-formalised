# Review 1 of mobius-sector-unique
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

The three statements are true and every step holds. No blocker, major or minor.

## Findings
1. **nit**, ⟨1⟩6 for Lean: `Group.IsPerfect` needs χ as a homomorphism into a commutative *group*. Take the codomain ℂˣ; the unit is given by
   χ(g)χ(g⁻¹) = 1, as the step says.

## Checked
**Statements.** The types of `class`, `unique` and `phase` were compared by script with `map_apply`, `unique` and `exists_eq_exp_smul` in
`scratch/law/G11/Statements.lean`: the same tokens, up to the place of the binders of H and K. The statement texts in the interface and in `lamport.tex` are
identical, and they say what the Lean types say. `class` asks W to intertwine only on a ∈ A(I), which is all that is known.

**Arcs, ⟨1⟩1 and ⟨1⟩4.** Re-derived. For a ∈ A(I) the covariance gives V(g)π_I(a) = π_J(b)V(g) with J = p(g)I and b = U(p(g))aU(p(g))* ∈ A(J). The
hypothesis on W is used at (I, a) in the form W*π'_I(a) = π_I(a)W*, and at (J, b), where b ∈ A(J) is needed and shown. The covariance of V' is used
backwards at (I, a) with the same J and b. So V'(g)*WV(g)W* commutes with all π'_I(a), and the irreducibility of π' (not of π) gives the scalar.

**The character, ⟨1⟩5 and ⟨1⟩6.** WV(g)V(h) = χ(g)V'(g)WV(h) = χ(g)χ(h)V'(g)V'(h)W, so the factors come out in the order of gh. ⟨1⟩4 is used for g, h and gh.
The kernel contains all commutators, and `mobius-cover.perfect` is the purely algebraic statement. No continuity of χ is used or needed.

**Weights, ⟨1⟩8.** W maps the weight space for a onto the one for a, so the two sets of weights are equal, and with them the property of being the least
element. The equivalence does not need that a least element exists.

**phase.** The projection of r_x is Rot(2πx), so the hypothesis on S_x and the covariance of V have the same J and b. With the inner product linear in the
second slot, ⟨V(r_x)ξ₀, S_xξ₀⟩ = ω(x). It is continuous because both orbits are norm continuous; for V this uses that x ↦ r_x is continuous for the induced
topology. ω is a continuous homomorphism ℝ → S¹. The averaging argument gives ω = e^{zx}, |ω(1)| = 1 gives Re z = 0, and 2πic = ω'(0) gives uniqueness
among all real c, not only modulo one, because x runs through all of ℝ. The interface note is also right: S_1 = e^{2πi(c+h)}, so s − h − c is an integer.
