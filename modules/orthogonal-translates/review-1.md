# Review 1 of orthogonal-translates

Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **nit**, statement of `correct` and the paragraph before ⟨1⟩8. The order of G is written `\abs{G}`, but the database defines `\abs` as the absolute value and has `\card` for the cardinality of a finite set. Write `\card{G}`. The text of the output in `module.toml` has the same symbol, and so has `charged-isometries`.
2. **nit**, notes of `module.toml`. They use ε in "‖p_up_v‖ ≤ ε for u ≠ v with |G|ε < 1" without saying that ε is the maximum of the norms, and 0 if G = {1}. The proof says so.

No blocker, major or minor.

## Answers to the questions

**projection: is only uMu* ⊆ M used?** Yes. The inclusion enters once: x = b − θ(b) ∈ M in ⟨1⟩3, so that the first cut lies in M. Nothing needs θ(M) = M or θ⁻¹. The projection θ(g) and the operator θ(b) are used only as operators on H. ⟨1⟩5 and ⟨1⟩6 use that θ is implemented by a unitary, not that it maps onto M. An example with strict inclusion, by hand: u the bilateral shift on ℓ²(ℤ), M the diagonal operators whose entries are constant for n ≤ 0. Then uMu* ⊊ M. The projection f onto n ≤ 0 satisfies f ≤ θ(f) and is useless. The proof, started with a = f, takes b = 1 − f, gets b − θ(b) = the projection onto e₁, and ends with g = that projection, gθ(g) = 0.

**projection: the angle estimate, with t = ‖fbf‖.** Right. On gH, b lies between t − δ/2 and t, and θ(b) ≤ b − δ ≤ t − δ, since gH ⊆ fH. On θ(g)H, θ(b) ≥ t − δ/2. With ξ ∈ gH, η = θ(g)ξ, ρ = ξ − η, I get (δ/2)‖ξ‖² ≤ (t − δ/2)‖ρ‖² + 2‖b‖‖ξ‖‖ρ‖, hence ‖ρ‖ ≥ δ‖ξ‖/(2t + 4‖b‖), the κ of the paper. The use of ‖ρ‖ ≤ ‖ξ‖ needs t − δ/2 ≥ 0, which follows from t ≥ δ, proved in ⟨1⟩4. That t is the norm of fbf, not of b, matters and is used correctly: the upper bound b ≤ t holds on fH only.

**M commutative.** Allowed. There gθ(g) is a projection, so the bound < 1 forces gθ(g) = 0. The numerical test shows exactly 0.

**correct: the gap of the spectrum.** Right with the exact hypothesis. ε is a maximum of finitely many numbers with |G|ε < 1, so c = 1 − |G|ε > 0. The off-diagonal sum is at most ε(Σ‖ζ_u‖)² ≤ ε|G|Σ‖ζ_u‖². This gives q² ≥ cq, so the spectrum lies in {0} ∪ [c, ∞). (|G| − 1 in place of |G| would do. Nothing is lost.)

**correct: f = 0.** Then q = 0, T = φ(0) = 0, ψ = 0, and both claims read 0 = 0. ⟨1⟩9 to ⟨1⟩12 hold.

**correct: independence of the ranges.** ⟨1⟩9 with c > 0 says that vectors ζ_u ∈ p_uH with sum 0 vanish. ⟨1⟩12 applies it to ζ_v = p_vT²p_uξ − δ_{uv}p_uξ. These lie in p_vH, also for v = u, and their sum is 0 by ⟨1⟩11. Right.

## Checked

Statement. True as written. The hypotheses are those of the Lean types, and the Lean types say the same as the words. Degenerate cases: H = 0 (projection is vacuous, correct is trivial), G = {1} (ε = 0, q = f, ψ = f), f = 0. Here ψ depends on the whole group, as the title says. The hypothesis of `correct` for all u ∈ G gives uMu* = M, since G is a group.

Steps, each re-derived before I read the justification:

- ⟨1⟩1: T = (x − δ)₊ ≥ x − δ gives T ≠ 0. The range projection of an element of M is in M″ = M. (s − δ)₊ = s·χ(s) with χ continuous for δ > 0, so ex = 0 gives eT = 0 and ef = 0. Both uses have a positive cut level: δ > 0 and t − δ/2 > 0.
- ⟨1⟩2: a moved element has a moved self-adjoint part. θ(1) = 1, so b − θ(b) = ±(a − θ(a)) for b = ‖a‖ ± a ≥ 0.
- ⟨1⟩3 to ⟨1⟩7: as above. ‖gθ(g)‖ ≤ √(1 − κ²) < 1, and κ ≤ 1 is shown.
- ⟨1⟩8: p_up_v = u(f·wfw*)u* with w = u*v ≠ 1, for non-abelian G too.
- ⟨1⟩10: uqu* = Σ_v p_{uv} = q.
- ⟨1⟩11: φ(s) = s·max(s, c)^{−3/2} is s^{−1/2} for s ≥ c and 0 at 0. From qT²q = q and e = 1 − qT² = e*, 0 = eqe = Σ(p_ue)*(p_ue), so p_u = qT²p_u.
- QED: uψu* = Tp_u, because T commutes with u, and ψ*·uψu* = p₁T²p_u.

Numerics (`scratch/review-g10-d/ortho.py`, not for the repository), following the construction of the proof:

- projection: 300 random cases each for M = M₄, M₃⊗1₂, M₂⊗1₂ ⊕ M₂⊗1₂ ⊕ ℂ⊗1₃ with the first two blocks swapped, M₂ ⊕ M₂ without a swap, and the commutative algebras ℂ⁵ and ℂ⁴ with multiplicity 1, 2 or 3 and permuted points. u is a block permutation times random unitaries of M and M′. In all cases g ≠ 0, g ∈ M, fg = g, t ≥ δ and ‖gθ(g)‖ ≤ √(1 − κ²). The largest norm was 0.961 in the non-commutative cases and 0 in the commutative ones.
- correct: G = ℤ₂, ℤ₄, S₃, D₄ and {1} on ℓ²(G) ⊗ ℂᵏ, M = B(H), about 17000 projections f of rank 0 to 2 with |G|ε < 1 and often close to 1 (above 0.997 for each nontrivial G). The smallest nonzero spectral value of q was never below c, up to rounding, and the errors of ψ*ψ = f and ψ*·uψu* = 0 were at most 5·10⁻¹⁵.

I did not read the Lean file or build anything.
