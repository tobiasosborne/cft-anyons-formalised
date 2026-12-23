# Review 1 of charged-isometries

Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

I read this expecting an error and found none. The isometries do follow from the split property, cyclicity of the vacuum for the arcs, and covariance.

## Findings

1. **minor**, citations. Some steps rest on definitions that the interface declares and the proof never cites. Add `\dref{type-i-factor}` and `\dref{hilbert-tensor}` in the first paragraph of the proof, where the form of a type I factor is recalled, `\dref{net-mobius-action}` in ⟨1⟩3 for x ↦ (b − a)x + a, `\dref{compactly-inside}` in ⟨1⟩5⟨2⟩2 and ⟨1⟩9⟨2⟩4, and `\dref{projection}` in ⟨1⟩3. The operator c⊗1 is `operator-tensor`, which is neither cited nor declared.
2. **nit**, ⟨1⟩9. The letter m is the midpoint of (a, b) in ⟨2⟩1 and an index in `s_m^* s_n` in ⟨2⟩3, in the same line as A((m, b)). Rename the index.
3. **nit**, ⟨1⟩9⟨2⟩2, ⟨1⟩11 and the notes. `\abs{G}` for the order of G: the database has `\card`. Same remark as for `orthogonal-translates`.

No blocker or major.

## Answers to the questions

**Is c uniform over all intervals?** Yes, for each fixed u ≠ 1. The maps x ↦ (b − a)x + a carry (0, 1) onto every bounded interval (a, b), and U(g) commutes with u, so hθ_u(h) is a unitary conjugate of h₀θ_u(h₀) and has the same norm. c depends on u. That does no harm, since ⟨1⟩6 treats one u at a time.

**Are the products nonzero?** Yes. For a < m < m′ < b′ < b, h ∈ A((m′, b′)) and the split property for (m′, b′) ⋐ (m, b) gives a type I factor F with h ∈ F ⊆ A((m, b)). By locality f ∈ A((a, m)) commutes with A((m, b)), hence with F. So h ∈ F and f ∈ F′, and ⟨1⟩4 applies to x = h, y = f. The gap between m and m′ is needed for the split property, and the proof has it. No gap is needed on the side of f. I re-derived ⟨1⟩4: with P_e the projection onto a unit vector e, xy = 0 gives (P_e ⊗ 1)y′ = 0 for all e, so y′ = 0.

**Does the induction keep the earlier bounds?** Yes. ⟨1⟩5 gives ‖hfθ_u(hf)‖ ≤ ‖hθ_u(h)‖‖fθ_u(f)‖ for every u ∈ G at once, and each factor is at most 1. So a further factor can only lower the earlier numbers. Both inductions run over a statement "for all a < b", so the hypothesis is available on the smaller interval (a, m).

**Infinite rank of f in F.** Right. f and the s_n lie in the same type I factor F, between A((a, b)) and A(I), and commute because (a, m) and (m, b) are disjoint. With f = p⊗1 and s_n = σ_n⊗1, the vectors σ_nx for a unit vector x ∈ pK₁ are orthonormal and lie in pK₁. K₁ embeds isometrically in the separable H, so pK₁ and K₁ are both of countably infinite dimension. The infinite rank comes from the isometries, not from f itself.

**Is a hypothesis used that the statement does not have?** No.
- Haag duality: not used. Only locality for disjoint arcs is.
- Additivity: not used. It could hide only in `reeh-schlieder.cyclic_separating`, so I re-derived that input. If ψ ⊥ A(I)Ω, positivity of the generators of the parabolic subgroups, applied one factor at a time, gives ψ ⊥ A(gI₀)Ω for all g and I₀ ⋐ I. So the closure of A(I)Ω is the same for all arcs. It is invariant under every A(J), hence under the global algebra, hence it is H.
- Uniqueness of the vacuum: not used, neither here nor in that input.
- Dimension of H: none is assumed. H ≠ 0 follows from ‖Ω‖ = 1. If H = ℂ, then G = {1}. If G ≠ {1}, then no arc algebra is scalar and `split-arc-algebras.isometries` makes H infinite-dimensional.
- Type III: not used.

Separability is used and stated.

## Attempts to refute `exists`

- **Some u ≠ 1 acts trivially on the arc algebras.** Example: A₁(I) ⊗ 1 on H₁ ⊗ ℂ² with u = 1 ⊗ v. Excluded by cyclicity of the vacuum in \dref{local-mobius-net}, with uΩ = Ω. The case that u is trivial on one arc algebra only needs cyclicity for each arc, that is Reeh–Schlieder, which uses covariance and positive energy.
- **Commutative arc algebras.** Excluded by the split property. A type I factor F ⊆ A(I) is then ℂ, so A(J) = ℂ for every J ⋐ I, H = ℂΩ and G = {1}. Without the split property this is a real counterexample: H = ℂ², A(I) = the diagonal matrices for every I, U = 1, Ω = (1, 1)/√2, u = the swap. All other hypotheses hold, positive energy and cyclicity included. An isometry in A(I) is unitary there, so ψ*·uψu* is unitary and not 0. So the split property cannot be dropped.
- The same net on ℂ³ with G = S₃ refutes the other two outputs without the split property. The six permutation matrices have rank 5 (the sum over the even ones is the sum over the odd ones), so `independent` fails. K is a line, so there is no isometry H → K and `absorb` fails. Both outputs have content.
- **Degenerate vacuum, direct sums.** For A₁(I) ⊕ A₂(I) on H₁ ⊕ H₂ the projection z onto H₁ lies in every arc algebra. If A(J) ⊆ F ⊆ A(I), then z ∈ F commutes with F, so z is a scalar. Excluded by the split property. The smaller algebras {a ⊕ a} on H₁ ⊕ H₁ are excluded by cyclicity of the vacuum. This is the first candidate again.
- **Elements of G that differ by a scalar.** If u = λv, then Ω = uΩ = λvΩ = λΩ and λ = 1. Excluded by uΩ = Ω. It is needed: for G = {1, −1} the element ψ*·(−1)ψ(−1)* = 1 is not 0.
- **Finite-dimensional or finite arc algebras**, where ψ*ψ = 1 forces ψ to be unitary. Excluded by `split-arc-algebras.isometries` as soon as G ≠ {1}.
- **u antiunitary, or A(I) moved to another arc.** Not a symmetry group by \dref{net-symmetry-group}.

## absorb and independent

**absorb.** The statement is right for every bounded b in A(I)′ that commutes with G, local or not. The proof uses only bψ = ψb, from ψ ∈ A(I), and bu = ub. The adjoint of b is not needed. The range: vR = |G|^{−1/2}Σ_u(vu)ψ = R, so Rξ is invariant and lies in the range of j, which is all the invariant vectors. R*R = |G|⁻¹Σ_{u,v}ψ*(u*v)ψ, where the |G| terms with u = v give 1 each. S is chosen before b, in the words and in the Lean type.

**independent.** Right for non-abelian G. From Σc_u u = 0, multiplication by ψ*v* on the left and ψ on the right leaves c_v, because ψ*(v*u)ψ = δ_{uv}. No order of factors is exchanged.

## Checked

Statements. True as written, and the three Lean types say the same as the words. The title is right: ψ and its translates uψu* have orthogonal ranges, in every arc algebra. The definitions of the net, the symmetry group and the type I factor in Lean agree with the database on the points used here.

Every step was re-derived. Beyond the above:

- ⟨1⟩3: the matrix has determinant 1 and carries 0 to a and 1 to b (also computed).
- ⟨1⟩5⟨2⟩3: θ_u(h) ∈ A((m′, b′)) ⊆ A((m, b)) commutes with f.
- ⟨1⟩6: c = 0 is harmless, since c⁰ = 1.
- ⟨1⟩9: an open nonempty subset of the projective line contains some [a, b]. With ε = 1/|G| the strict bound of ⟨1⟩7 is exactly the hypothesis of `orthogonal-translates.correct`. ft = t gives ψ*ψ = t*ft = 1.
- The hypotheses of all four module inputs are met. `correct` gets uA((a, m))u* ⊆ A((a, m)) from ⟨1⟩1, and `isometries` gets that no arc algebra is scalar from ⟨1⟩2 and G ≠ {1}.

Notes. Xu, arXiv:math/0004150v1, pp. 7 to 9: Lemma 2.3 (outerness) and the end of §2.3 (an isometry v ∈ A(I) with α_g(v)*α_h(v) = δ_{g,h}) are as the notes say. That paper assumes an irreducible net.

Numerics (`scratch/review-g10-d/charged.py`, not for the repository): ⟨1⟩4 for random rank-one elements of B(ℂ⁴)⊗1 and 1⊗B(ℂ⁵). ⟨1⟩5 for S₃ in its two-dimensional representation on five tensor legs. The identities of ⟨1⟩10 and ⟨1⟩11 for S₃ on ℓ²(S₃)⊗ℂ², with ψ an isometry ℂ² → ℓ²(S₃)⊗ℂ². All hold up to rounding. They test the algebra only. A finite matrix model of the whole statement does not exist for G ≠ {1}.

Not checked: the proof of `split-arc-algebras.isometries`, which is verified, and the paper of `reeh-schlieder`, which is accepted. I read only the definitions in Lean, not the Lean files of this module, and built nothing.
