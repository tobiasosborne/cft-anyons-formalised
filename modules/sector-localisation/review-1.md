# Review 1 of sector-localisation
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

No blocker, no major. The statement is right and the argument is complete.

## Findings
1. **minor**, preamble of the proof and `module.toml`: the proof uses the complementary arc J' throughout (⟨1⟩2, ⟨2⟩1, ⟨2⟩3, ⟨2⟩4), that it is a proper
   arc and that (J')' = J. This is the database entry `complementary-circle-arc`, which is neither cited nor a declared input. Repair: add the input to
   `module.toml` and write `\dref{complementary-circle-arc}` in the preamble. In Lean these facts are `ProperArc.compl` and `ProperArc.compl_compl`.
2. **nit**, `module.toml`: the input `isometry` is cited in neither text and is not needed. Remove it.
3. **nit**, QED of ⟨1⟩2: `localised-endomorphism` also asks that the arc is bounded (field `bounded` of `IsLocalisedIn`). It holds by the choice of L.
   Name it.

## Checked
**Statement.**
- The Lean type in `module.toml` is literally the one of `modules/moving-sector/Statements.lean` (M1). That file elaborates with only `sorry` warnings.
  The type says the same as the prose: same hypotheses, V : K → H with V π_J(a) = a V, ρ on all of B(H) with meaning only on bounded arcs, conclusion
  on bounded arcs. No hypothesis is missing on either side.
- It agrees with the source: L62 §1 and §2 use a transportable localised representative of a sector on the line. The criterion is assumed here on every
  proper arc, as the notes say, so no type III argument is needed.
- K = 0: H contains the unit vacuum vector and proper arcs exist, so the criterion excludes K = 0. No hypothesis `Nontrivial K` is needed.
- The hypotheses are consistent: the trivial net with the identity family satisfies them.

**Steps, re-derived.**
- ⟨1⟩1: `line` asks for a family on the bounded arcs only, which follows by restriction. It gives one map λ for all L.
- ⟨1⟩2 ⟨2⟩1: V_L belongs to L'. For M ⊆ L' isotony and compatibility reduce π_M(b) to π_{L'}(b). M may contain ∞, and this is needed in ⟨2⟩4. The proof
  uses the maps π_M there and not λ, which is right because λ has a meaning on bounded arcs only.
- ⟨2⟩2: conjugation by V_L keeps unit, sums, scalars, products and adjoints. Normality is strong continuity on norm balls, and it survives, by testing
  on V_L* ξ.
- ⟨2⟩3: an open J disjoint from L lies in the interior of the complement of L.
- ⟨2⟩4, the point with ∞: J is bounded, so J' contains ∞ and is not an arc of the line. `commute` holds for all disjoint proper arcs of a family on all
  proper arcs, by strong additivity alone, so it applies to J and J'. `circle-net-haag-dual` is stated for every proper arc, without exception for arcs
  with ∞. For the arc J' it reads A(J'') = A(J')′, and J'' = J. So ρ_L(a) ∈ A(J). Duality on the line is not used in place of duality on the circle.
- ⟨1⟩3: u = V_L V_I* gives u ρ_I(a) = ρ_L(a) u for every operator a, in the direction of `transportable-endomorphism`. All ρ_L come from the same λ. This
  is what makes the identity hold on all bounded arcs with one u.
- QED: V π_J(a) = V λ(a) = ρ(a) V.
