# Review 1 of reference-sector-copy
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

No blocker, no major, no minor. Both statements are right and the argument is complete.

## Findings
1. **nit**, `module.toml`, statement of `exists`: "Let K a Hilbert space" lacks "be", and J names both an arc and the isometry. `lamport.tex` has it right,
   with J_0. Copy its wording.
2. **nit**, ⟨1⟩6: "for every half-integer t" should read "exactly for the t in 1/2 + ℤ". ⟨1⟩5 and ⟨1⟩6 need that no other t gives ∞. This is clear from
   the values tan(πt) for |t| < 1/2 and the period 1 in `circle-turn-point`.
3. **nit**, ⟨3⟩2 and ⟨3⟩3: name the other hypotheses of the inputs, all of which are given: circle cuts and two-copy transitions for `commute_middle`,
   strong additivity and circle cuts for `commute_place`.
4. **nit**, for the Lean prover: most of the auxiliary steps exist in Lean. ⟨1⟩1 generalises `intertwiner_of_generating`, and ⟨1⟩2 to ⟨1⟩4 follow
   `intertwiner_of_line`, both in `ShortArcExtension/Line.lean`. ⟨1⟩3 is `ProperArc.exists_cut`. ⟨1⟩5 is the private `exists_cell_off_infty` in
   `ReferenceVacuumCopy.lean`, which should be made public rather than copied. ⟨1⟩6 is `exists_int_of_infty_notMem`, `tan_turn_lt` and
   `image_circleTurnPoint_Ioo` in `Defs/CellArc.lean`.

## Checked
**Statements.**
- Both Lean types in `module.toml` are literally those of `modules/moving-sector/Statements.lean` (M2). That file elaborates with only `sorry` warnings,
  and its `IsNetIntertwiner` is the one of `net-intertwiner`. Prose and types agree in the hypotheses, in the order (source family, target family, map)
  and in the direction π⁰_J(a) J_0 = J_0 π_J(a).
- `exists` is (2) of L62 §2 with one vacuum copy as input. Irreducibility and finite statistics of π are not needed.
- K = 0 or K' = 0 in `line`: true and trivial, and no input asks for a nonzero space. In `exists` the criterion excludes K = 0, because H contains the
  unit vacuum vector.

**line.**
- ⟨1⟩1: with a* in G the adjoint relation S* π_I(a) = ρ_I(a) S* holds, so σ(a) commutes with the self-adjoint X. `agree` applies to σ and V_s σ V_s*: both
  are normal, unital *-homomorphisms on A(I), G ⊆ A(I) and G″ = A(I). The derivative at s = 0 and the vectors (y,0) give the claim. The order of the
  factors is right.
- Arcs with ∞ in the closure but not in the arc: they are not bounded, so the hypothesis says nothing about them. ⟨1⟩2 covers them by inner continuity,
  since every J ⋐ I misses ∞ with its closure. This is the only use of inner continuity in `line`.
- Arcs with ∞ inside: the two parts I_1, I_2 have ∞ in their closure and not inside, so ⟨1⟩2 applies to them and not the hypothesis. The proof does it in
  this order. Strong additivity is defined for the point ∞ too.

**The cell.**
- ⟨1⟩5 re-derived, with the seam x_0 + 1 for the cell n − 1 and n = 3, where n − 1 = 2. A random test (133 622 cuts, n = 3 to 6, radii below 1/8) gave no
  counterexample.
- ⟨1⟩6: the closed interval misses 1/2 + ℤ, so it lies in one (k − 1/2, k + 1/2). All four p_j are finite and (p_1, p_4) is bounded. At the seam i = n − 1 the
  middle of cut i + 1 = 0 is taken one turn later, which is the same set.

**exists.**
- ⟨2⟩1: the hypotheses of `vacuum_three` (strong additivity, inner continuity, rigidity, split, implementers, n ≥ 3, cuts, transitions, pasted) and of
  `sector-localisation.exists` (Haag duality, strong additivity, the criterion, C bounded) are all given.
- ⟨2⟩2: the target arc (p_4 + 1, p_4 + 2) is bounded and disjoint from (p_1, p_4). Transport gives u ρ(a) = a u on A((p_1, p_4)).
- ⟨2⟩3, all hypotheses of `single-cell-transport.transport`: strong additivity; ι = Place_i is a unital *-homomorphism; λ is locally normal on the bounded
  arcs; λ = ι on A(C), as C is the core; the two middles, where slot i is j for j = i and j − 1 for j = i + 1, also modulo n; the outside condition for
  every bounded (c,d) disjoint from (p_1, p_4) and every v in B(H); ρ localised in C = (p_2, p_3) itself, not in a smaller arc; u unitary with
  u ρ(a) u* = a on A((p_1, p_4)). The conclusion ι(u*) λ(a) ι(u) = λ(ρ(a)) holds on every bounded arc and gives ⟨2⟩3.
- Domains of ρ and λ: for a in A(J) the operator ρ(a) need not lie in A(J) if J does not contain C. ⟨2⟩4 enlarges J to a bounded L that contains C. Then
  ρ(a) ∈ A(L), and λ(ρ(a)) = π⁰_L(ρ(a)) and the vacuum relation on L apply. So ρ and λ are used only on algebras of bounded arcs.
- ⟨2⟩4: π⁰_J(a) ι(u) S V = ι(u) λ(ρ(a)) S V = ι(u) S ρ(a) V = ι(u) S V π_J(a), and J_0 is an isometry. `line` carries it to all proper arcs, with the source
  family π and the target family π⁰.
