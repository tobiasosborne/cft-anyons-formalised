# Review of majorana-completely-rational
Module: majorana-completely-rational. Commit of the reviewed text: d742ce1c (text of 05191186, worktree diffeo).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Review of the additions of 2026-12-23 only: the clauses on the unique vacuum and diffeomorphism covariance in all three outputs, and the clause on W in `realised`.
Verdict: ACCEPT

## Findings
1. **minor**, `module.toml`, input `majorana-implementers.exists`: its type has a conjunct that the output does not have, "(∀ g I, (∀ p ∈ I, g.val p = p) → U g ∈ (A.algebras I).commutant) ∧". Repair: copy the type of the output again. The proof is not affected, since 1.7 uses only the local implementers and their continuity, and the fixed-arc clause comes through `majorana-diffeo-covariance`.
2. **nit**, step 1.9: it proves only the lattice clauses. Add "The other claims on A and X are in 1.7", which covers the clause on W, the unique vacuum and diffeomorphism covariance.
3. **nit**, outside this module: the input type of `majorana-completely-rational.net` in `majorana-sectors-realised` is still the old one, without the two new conjuncts. `db.py check` also reports `majorana-odd-sector` as verified with a changed interface.

## Checked
- Old parts. All old clauses of the three outputs are still there. Steps 1.5 and 1.6 are new, the old 1.5 to 1.7 became 1.7 to 1.9, and the references follow.
- Unique vacuum. 1.5 takes an arbitrary vector ξ fixed by all U(p). It uses only the rotations, and all θ. The inner product is conjugate linear in the first variable, so the factor is exp(-iθE_S), and θ = π/E_S with E_S > 0 for nonempty S gives 0. The conclusion ξ = <ω,ξ>ω is exactly `net-vacuum-uniqueness` (Lean: ∃ z, ξ = z • vacuum), also for ξ = 0.
- Diffeomorphism covariance. The hypotheses of `majorana-diffeo-covariance.covariant` are the equation for A(I) and the last sentence of 1.1, for the same A.
- `realised`. A and X are those of 1.7 and are chosen before the category, so the clause on W and the two new clauses hold for them. The Lean type puts them before the quantifier over C, as the words mean.
- Notes. I read Kawahigashi and Longo, arXiv:math-ph/0201015v3, pp. 5 to 7. Axioms A to C are on p. 5, D to G on p. 6. The equivalence of irreducibility with a unique U-invariant vector is stated on p. 6. So "conformal net in their sense" is justified.
