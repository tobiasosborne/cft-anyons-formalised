# Review 1 of fixed-point-additive
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, step <1>2, <2>2: continuity of s ↦ d_s x is cited to \dref{net-mobius-action}, which defines the action and does not state continuity. It is only needed for x ∈ I₁ or I₂. There g x is a real number and
   s ↦ e^{-s} g x is continuous, and g⁻¹ is a homeomorphism.
2. **nit**, step <1>5, QED: the limit is written as Σ c ⟨ξ, u a₁ u*v a₂ v* η⟩, and the claim has α_u(a₁)α_v(a₂). Add "= u a₁ u* · v a₂ v*".
3. **nit**, notes: Theorem 24 of Longo (p. 20) says that a finite-index subnet B ⊆ A is completely rational if and only if A is. It contains strong additivity but does not state it separately. Xu, Proposition 2.5, p. 9, states it
   directly for a finite group. Both locators are right. The last words of the notes, "or by fixed-point-commutant", name a route that the proof does not take and a module that is not an input.
## Checked
**Statement.** Both outputs are true as written, and the hypotheses are the ones in the words: Haag dual, strongly additive, split, separable, and for main a finite symmetry group. The Lean types say the same.

**limit.**
- Order of choices. The m_n come from I, I₁, I₂ and p alone (<1>2). The element z appears first in <1>3. One sequence serves all z, ξ, η, as in the Lean type, and <1>5 needs this, because it applies limit to all z_w at once.
- Dilations. A point r outside the closure of I exists because the complement of I has interior. x ↦ −1/(x−r) has determinant 1. The set hI is connected, open and does not have ∞ in its closure, so it is a bounded interval.
  The m_n preserve each I_i by connectedness of the orbit. This uses that I₁ and I₂ are disjoint, which <1>1 proves and the statement does not assume.
- All positions of J are covered. Closure of J without p: <2>2. J may then contain the repelling point r, or meet I, since only m_nI ∩ J = ∅ for large n is used, and m_nI shrinks to p. p an end point of J, on either
  side: <2>3, since every J′ compactly inside J has a closure without p, and inner continuity gives A(J). p ∈ J: <2>4, by a cut at p into two arcs with end point p. No case is left.
- Irreducibility is legitimate. Uniqueness of the vacuum is not among the hypotheses and is not used. Irreducibility comes from split, strong additivity, Haag duality and separability through the two cited verified modules,
  whose hypotheses are all present (rotation covariance is part of a local Möbius net). I checked it in a second way: an operator that commutes with all arc algebras lies in A(I′)′ = A(I) for every I, hence in A(J) ⊆ F and in the
  commutant of A(I) ⊇ F, so in the centre of the factor F. The obvious candidate for a counterexample, the direct sum of two copies of a net with vacuum (Ω, Ω)/√2, is Haag dual and strongly additive with cyclic vacuum, but not split.
- The scalar is ⟨Ω, zΩ⟩ because U(m_n)*Ω = Ω. The limit is the same along every ultrafilter, so the sequence converges.

**main.**
- Sum over G × G, non-abelian G. ψ₁,ₙ* · u*v · ψ₂,ₙ = U(m_n) ψ₁* α_w(ψ₂) U(m_n)* w with w = u*v uses only that G commutes with U(m_n). The factors stay in the order u a₁ … w a₂ v*, and u a₁ w a₂ v* = α_u(a₁)α_v(a₂).
  Nothing is commuted inside G. The coefficient depends on u*v only, so f = δ₁ picks u = v and gives Σ_u α_u(a₁)α_u(a₂) = S(a₁a₂). I checked both identities numerically for S₃ on a space of dimension 6 with random a₁, a₂ (error below 10⁻¹⁴).
- Delta function. A linear form (d_w) that kills all functions gives ⟨ψ₁Ω, Dψ₂Ω⟩ = 0 with D = Σ d_w w. The vacuum is cyclic for A(I₁) and for A(I₂), so D = 0, against independence. The a₁, a₂ stay fixed while the ψ vary, so <1>7 is linear in f.
- Density. Q is a unital *-algebra because A(I₁) and A(I₂) commute, x lies in its bicommutant, and the finitely many vectors u*ξ and u*Zξ suffice. The bound |G|(‖Z‖+1)ε is right.
- From H back to K. For Y in the commutant of B(I₁) ∪ B(I₂), Z = jYj* commutes with every b ∈ A(I_i) that commutes with G. Here T_b′ = j*b*j = T_b* is needed and holds, because b* also preserves the range of j. With <1>9 for x and j*j = 1,
  jYT = Zxj = xZj = jTY. No statement on normality of the restriction is needed. The converse inclusion is isotony.
- Trivial cases: G = {1} gives S = id and main becomes the hypothesis on A. dim H = 1 forces G = {1}.

**Open input.** `charged-isometries.independent` is taken as given. It looks true: for the isometry ψ of `charged-isometries.exists`, ψ*wψ = ψ*α_w(ψ)w is 1 for w = 1 and 0 otherwise, so Σ d_w w = 0 gives d_1 = 0, and every
other d_v in the same way after multiplication by v*.
