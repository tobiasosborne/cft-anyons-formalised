# Plan: the even part of the real free fermion is diffeomorphism covariant

Status on 2026-12-23: **done**, by the orchestrator of *fock*. This file is history. What was built differs from the plan in three points.

- The definition is `diffeomorphism-covariant-net` (Weiner, arXiv:math-ph/0507066v1, Definition 2.1), read by an independent reader against three sources.
- `mobius-diffeo`, `majorana-space-rigidity`, `fixed-arc-implementers` and `smooth-projective-continuity` are modules of their own. The third proves that
  condition (iii) of the definition follows from local implementers and Möbius covariance, the fourth compares our condition of continuity with that of the source.
- In step 1 the map T is any bounded complex linear map, and the conclusion is that it is a real multiple of 1.

The words of the example: findings 1, 2 and 5 of the audit and the notes in `db/definitions` of finding 9 are done. Of finding 9 the docstrings of
`UniformInverse.lean`, `LatticeRealisationClauses.lean` and `LatticeVacuumLimit.lean` are left for the next change of these files.

## Goal

For the net A of `majorana-even-net` there is a family U on `circleDiffeoGroup` with all properties of `majorana-implementers.exists`, and every
Möbius map m is an element g of `circleDiffeoGroup` with U(g) = z A.U(m), |z| = 1. Then the net is diffeomorphism covariant in the sense of
axiom G of Kawahigashi and Longo, and we may call it a conformal net. Still no central charge and no comparison with the Virasoro net.
It repairs finding 1 of `audits/2026-12-22-fermion-example.md`.

## A route that does not work

"A.U(m) and U(g) move all A(I) alike and fix the vacuum, so they agree up to a phase." They differ by a unitary V with V A(I) V* = A(I) for every
I *as a set* and VΩ = Ω. An internal symmetry has these properties and is not a scalar. So the interface of the net must say what A.U does on
the Fock space for every Möbius map. At present it says so for the rotations only.

## Five steps (approved by the advisor)

V_S is `majoranaSpace S`, u the representation of `spinor-mobius.exists`, R_g the isometries of `spinor-diffeos.exists`.

1. **Lemma.** A complex linear isometry T of ℓ²(ℕ) with T V_S ⊆ V_S for every set S of the circle is 1 or −1.
   Proof. T commutes with the real projections onto the V_S, so in the function picture it is multiplication by a real function ε with
   |ε| = 1. It is complex linear, so it commutes with the projection onto the frequencies n ≥ 0. Hence ε has no negative frequencies, and it
   is real, so it is constant.
2. **`majorana-even-net.net`, new last clause.** For g in SL(2,ℝ), a bounded complex linear r on ℓ²(ℕ) with r x ∈ V_{gS} ⇔ x ∈ V_S for all S
   and x, and a bounded W on F with WΩ = Ω and W c(f) = c(rf) W for all f: j A.U([g]) = W j. The isometry of r is not asked: it follows from
   W c(f) = c(rf) W and c(f)² = ‖f‖². By the lemma r = ± u(g). The sign disappears on the even part. The clause for the rotations stays.
3. **`spinor-diffeos.exists`, new last clause.** If g is a Möbius map, R_g is complex linear. R_g is the pullback of weight 1/2, which is
   ± u(m). The explicit forms are private in `Results/Nets/SpinorDiffeos/HalfDensity.lean` and
   `Results/Nets/SpinorMobius/TurnRepresentation.lean`; both are pullbacks in the function picture `IsMajoranaVector`.
4. **`majorana-implementers.exists`, new last clause.** If g is a Möbius map, U(g) comes from a W as in 2, up to a phase. The precise form is for
   the paper proof.
5. **`majorana-diffeo-covariance`.** A new definition, named for what it says, for example `LocalMobiusNet.IsDiffeomorphismCovariant`: there is
   U on `circleDiffeoGroup` with `LocalImplementers` and `IsProjectivelyContinuous`, and every Möbius map m is the map of some g in
   `circleDiffeoGroup` with U(g) = z A.U(m), |z| = 1. The output says it for the net of 2. That Möbius maps lie in `circleDiffeoGroup` is
   part of the proof.

Estimate: 300 lines of Lean in all.

## Conditions of the advisor

1. The three interfaces only get stronger, each clause at the end. They are accepted again without a new review. The paper proof of the new
   clauses has one short review together with this module.
2. All three changes go to `main` in one merge, not while the odd-sector branch of *fock*, which uses `majorana-even-net` and
   `majorana-implementers`, is in the gate. Agree on the order with *fock*; *fock* goes first if it is close.
3. Each clause gets one sentence in the docstring: such r and W exist and are unique up to the sign, so the clause is not empty.
4. The definition gets a database entry with the locator of axiom G and one sentence on every difference from it: projective continuity as we
   define it, the group we use, and that locality for diffeomorphisms supported in an arc is (D2) of `circle-net-local-implementers`. Send the
   definition to the advisor before the Lean of the module lands. The source is Kawahigashi and Longo, arXiv:math-ph/0201015v3, section 2.1, axiom G,
   p. 6, in `refs/virasoro/kawahigashi-longo-0201015.pdf`. Quote from there.
5. L2 has priority. One worker. Above about 450 lines in all, stop and tell the advisor.

## The words of the example

Done on 2026-12-23 (299dc10d), in the Lean docstrings, statements unchanged: findings 1, 2, 3, 6, 7 and 8 of the audit, and of finding 9 the two
structures `IsCompletelyRationalVacuumNet` and `IsRationalVacuumNet`.

Open, for the same branch as the five steps or for a small one of its own:

- Finding 1 in the notes of `majorana-completely-rational`: the implementers are not asked to agree with the Möbius representation on Möbius maps.
- Finding 2 in the notes of `uniform-inverse-completely-rational` (the trivial net is no longer the only example).
- Finding 5: add the rotation clause to `majorana-completely-rational.realised` and accept again. Approved by the advisor.
- Finding 9 for the other files and the notes in `db/definitions/` that the audit lists.
