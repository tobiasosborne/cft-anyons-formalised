# Review 1 of fixed-point-net-exists
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings
1. **nit**, statements of unique, vacuum and heat: "in $A$" is used without saying what A is. Say "Let $A$ be a local
   Möbius-covariant net on $H$" as in exists and haag. In vacuum and heat also "a group $G$ of unitaries of $H$", as in unique.
2. **nit**, final remark: "finiteness and the hypothesis that G is a symmetry group are used from <1>7 on" is coarser than the
   proof. Finiteness is used only in <1>10 and <1>18 (through fixed-point-commutant.main) and in <1>16 (the mean).
   <1>7 to <1>9 and <1>11 to <1>15 hold for every symmetry group.

No blocker, no major, no minor.

## Questions of the orchestrator
- **All clauses of `local-mobius-net` for the new net.** Yes, compared one by one with the database entry:

  | Clause | Step |
  |---|---|
  | each B(I) is a von Neumann algebra | <1>10 |
  | isotony, locality | <1>12 |
  | unitary representation, continuous orbits | <1>11 |
  | covariance, with equality | <1>13 |
  | positive rotation energy | <1>14 |
  | vacuum of norm one, invariant | <1>15 |
  | vacuum cyclic for the global algebra | <1>16, <1>17 |

  The four clauses of `fixed-point-net` are the hypothesis on j, <1>10 (B(I) is this set by definition), <1>11 and <1>7.
- **Only with the hypotheses of the statement.** Yes. Haag duality of A occurs only in <1>18, uniqueness of the vacuum
  only in <1>5. The place where duality could slip in is <1>10: the commutant lemma is applied to M = A(I)', and Ω must be
  cyclic for it. <1>8 gets this from locality, A(I^c) ⊆ A(I)', and Reeh–Schlieder for I^c. The cited output
  of reeh-schlieder states that it assumes neither additivity nor a unique vacuum. M' = A(I) is the bicommutant property of A(I).
- **Infinite groups.** unique, vacuum and heat hold for every group G of unitaries, not only symmetry groups, and are stated so.
  exists and haag are stated for finite symmetry groups, and the proof needs that. The statements are correct as written.
  Finiteness is a limit of this proof and not of the result, in case an infinite G is ever wanted (it is not a finding): Ω is separating
  for A(I) and, by <1>8, for A(I)'. So the mean can be replaced as follows. For x in either algebra M, the closed convex
  hull of {uxΩ : u ∈ G} contains the projection PxΩ of xΩ to the invariant vectors. A weak-* cluster point e ∈ M of the corresponding bounded
  convex combinations of the uxu* has eΩ = PxΩ, and it commutes with G because Ω is separating. Also eP = PxP.
  With (M^G)' = (M' ∪ G)'' and the reduction by P the rest follows. I only sketched this, and nothing here rests on it.

## Checked
- <1>2 and <1>3: existence and uniqueness of the restriction, products, and adjoints (a commutes with u* = u^{-1} ∈ G, so a*
  commutes with u). All later steps rest on these two.
- <1>4: a net is its algebras, representation and vacuum, which are the data fields of the definition; the rest are properties.
- <1>6: the definition uses the weights n ≥ 0 only, and the comparison of dimensions needs the finiteness for A, which is part
  of the hypothesis.
- <1>9: the inclusion for A(I)' uses u^{-1} ∈ G. <1>10: B(I) = R' where R is closed under adjoints, so B(I) is a unital
  self-adjoint algebra equal to its bicommutant. The set R is the set "S for which there is a" of the lemma, for M = A(I)'.
- <1>13: the reverse inclusion follows from the first one for m^{-1} and mI.
- <1>16: j*xj is the restriction of the mean, since v*j = j and j*v = j*. The image of a dense set under the continuous
  surjection j* is dense.
- <1>18: B(I)' = restrictions of (A(I)')^G = restrictions of A(I^c)^G = B(I^c), for every proper arc I, which is the definition of
  Haag duality. It uses that G normalises A(I), so the hypothesis "symmetry group" is needed in this proof of haag.
- Sanity cases: G trivial gives B ≅ A along the unitary j. K contains ω, so K ≠ 0.
- The words and the Lean types of the five outputs agree. No Lean build was run and the verdict does not rest on the Lean file.
