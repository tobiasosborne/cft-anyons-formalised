# Review 1 of fixed-point-commutant
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings
1. **nit**, `notes` of the interface: the suggested proof uses that the restriction of E(x*x) commutes with T and T*.
   The Lamport proof needs only T, through the square root in <1>6. Nothing has to change in the proof.

No blocker, no major, no minor.

## Questions of the orchestrator
- **The bound that defines the extension of T.** It is right, and it does not need a separating vector. For x in M put
  p = j*x*xj on K. Since x*x is in M, <1>5 gives pT = Tp, so r = p^(1/2) commutes with T, and
  ‖xjTω‖ = ‖rTω‖ = ‖Trω‖ ≤ ‖T‖‖rω‖ = ‖T‖‖xjω‖ = ‖T‖‖xΩ‖. If xΩ = x'Ω, the bound for x − x' gives xjTω = x'jTω. So
  b is well defined on MΩ, and this is exactly the place where one might have wanted a separating vector.
  Density of MΩ gives the extension to H and its uniqueness.
- **The operators on the left of the equivalence.** Treated correctly. In (ii) ⇒ (i) an arbitrary witness a is taken for a
  given S, and the argument uses only a ∈ M and jS = aj. In (i) ⇒ (ii) the pair S = j*xj, a = e is
  exhibited, so (i) is applied to an S for which a witness exists. No choice of a as a function of S is made. The Lean type has "∀ S, ∀ a ∈ M, …
  → Commute S T", which is the same as "for every S for which there is a".

## Checked
- The statement alone. Every hypothesis of the Lean type is in the words: cyclicity of Ω for M, finiteness of G, uMu* ⊆ M,
  uΩ = Ω, the range of j. No factor, no separating vector and no property of T is assumed, and none is needed.
  Degenerate cases: H = 0; G trivial (j is then onto and the lemma is M'' = M transported by j); K one-dimensional.
- <1>3: e = mean of vxv* is in M^G, ej has range in that of j, and the matrix elements give ej = jj*xj. Here vj = v*j = j
  is used, which <1>1 supplies.
- <1>7 to <1>10, re-derived. b(yx)Ω = y(bxΩ). buxΩ = b(uxu*)Ω = uxu*jTω = uxjTω, which uses u*jTω = jTω. In <1>10 the
  value b(eΩ) = ejTω is <1>7 for x = e, then ejTω = jj*xjTω = jTj*xjω by <1>3 and <1>5.
- The remark: neither M'' = M nor 1 ∈ M is used, only that M is a self-adjoint algebra that G normalises, with MΩ dense.
- A numerical test in finite dimensions with random M, G = Z/2 and random invariant Ω: the spaces of the T in (i) and in (ii)
  were computed separately and agree in all seven cases. Five have Ω cyclic and not separating, among
  them M = M_3 ⊕ M_3 on C^3 ⊗ C^2 twice with the summands exchanged by G, so M is not a factor. In a sixth Ω is
  cyclic and separating. In the seventh Ω is not cyclic, so it is outside the lemma and says nothing about it.
- No Lean build was run and the verdict does not rest on the Lean file.
