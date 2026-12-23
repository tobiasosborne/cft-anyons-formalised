# Review 1 of dual-expectation
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (xhigh). 2026-12-23.

Verdict: ACCEPT

## Findings
1. **minor**, `trans`, steps <1>7 and <1>8: this is proved again although the library has it. `even-expectations.compose`
   (verified, `CftAnyons.IsNormalExpectation.comp`) says that normal expectations compose and that their constants multiply,
   for arbitrary N ⊆ P ⊆ M. The notes of the interface name it, but it is not an input. Repair: add the input
   `even-expectations.compose` and replace both steps by "compose with a = a₁, b = a₂", or say in the notes why a general
   lemma should not import a fermion module. The proof given here is correct, so nothing depends on this.
2. **nit**, title: "Finite index of the commutants" describes `main` only. `trans` is about composition.
3. **nit**, prose, second paragraph: a and b are the constants there, while b is the element of N in the first paragraph.
   The Lamport proof has a₁, a₂.

No blocker, no major.

## Questions of the orchestrator
- **The constant, with b not normal and m not in N.** It holds. The positive operator that occurs is bb*, not b*b:
  T = mbTb*m* = m(bb*T)m*, where only Tb* = b*T is used, and b* ∈ N because N is closed under adjoints. Then
  bb* ≤ ‖b‖² for every b, and the product (‖b‖² + 1 − bb*)T is positive because T commutes with b and with b*. No relation
  between b and b* is used, and m ∈ N is not used. m ∈ M is used once, in <1>1, for the commutation with M′.
- **"Normal".** It is the notion of the entry `normal-expectation`: continuity on norm balls of N′ for pointwise convergence.
  F is even continuous on all of B(H) for this topology, because F(T)ξ is a fixed bounded operator applied to T(m*ξ).
- **Direction.** Right. F maps N′ onto M′, the smaller algebra is M′, and `finite-index` for M′ ⊆ N′ asks for exactly this.
  The Lean type `HasFiniteIndex M.commutant N.commutant` has the smaller algebra first, as in the definition.
- **`trans`, norm balls.** The bound is proved. <1>7 is the Schwarz inequality for E₁ from positivity of
  E₁((x−e)*(x−e)), and it uses only clauses of the database entry (linear, preserves adjoints, positive, bimodule rule with
  one factor 1 ∈ P, fixes P). So E₁ maps the ball of radius s of M into the ball of radius s of P, and the composition is
  continuous there. The values of E₂ off P are never used, since E₁(x) ∈ P for x ∈ M.

## Checked
- Statement of `main` on its own. Every hypothesis of the Lean type is in the words, and none is hidden. h : N ≤ M is needed
  for M′ ⊆ N′. It is not vacuous and not only the case N = M, m = 1. Example computed by hand: H = ℓ² ⊗ ℂ²,
  M = B(H), N = B(ℓ²) ⊗ 1, s_ij isometries of ℓ² with orthogonal ranges and m* = √2 Σ s_ij ⊗ e_ij. With E = id ⊗ (normalised
  trace), mE(m*x) = x for all x ∈ M, mm* = 4, y = E(m*xm), and b = E(m*) = (s₁₁ + s₂₂)/√2 ⊗ 1 is not normal, m ∉ N. The map
  F on N′ = 1 ⊗ M₂ comes out as the normalised trace onto M′ = ℂ, and the constant of the proof is 1/8, below the best one 1/2.
- In finite dimension the hypotheses force M = mN, hence N = M. So a purely finite-dimensional test says nothing.
- H = 0: b = 0, and the summand 1 in ‖b‖² + 1 keeps the constant finite. Correct.
- All steps re-derived: the adjoint of x*m = my* is m*x = ym*, which is what <1>2 uses; <1>3 with mm* = r and M′
  commuting with m and m*; <1>5; <1>6 with the constant (r(‖b‖² + 1))⁻¹; the four terms of <1>7, <2>1; <1>8.
- `trans` in Lean does not assume N ≤ P and P ≤ M. This is no difference: `IsNormalExpectation` contains the inclusion.
- The notes: with an expectation E of M onto N and mE(m*x) = x, the element y = E(m*xm) satisfies both equations of the hypothesis.
