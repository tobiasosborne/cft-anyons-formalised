# Review 1 of fixed-point-net
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, notes, "The one hypothesis more than there is visible": this is not accurate. The theorem of Xu, as `orbifold-net-completely-rational` records it, assumes a completely rational irreducible conformal net and a finite group. Here
   trace-class heat, Haag duality on the circle and diffeomorphism covariance of A are explicit hypotheses too, besides the phases. Repair: "Hypotheses that are not in that theorem and are visible here: trace-class heat, Haag duality,
   and diffeomorphism covariance with implementers that commute with G up to phases. The first two and diffeomorphism covariance are also conclusions for B." The value μ_B = |G|²μ_A of that theorem is not proved, as the notes say.
2. **nit**, title: "completely rational" is one of the five properties that go over to B. The notes list all five. Fine as a title, but a summary for outside should name the hypotheses.
3. **nit**, interface: `circle-net-strongly-additive` is declared as an input and never cited. Cite it in step 2.10 or drop it.
4. **nit**, conventions of the proof: they fix A, H, G, K and j "in steps 1.2 and 1.3". Step 1.4 uses the same letters and says so itself. Write "1.2 to 1.4".
## Checked
**noncommutative.** Right for every local Möbius net with the split property. No uniqueness of the vacuum, duality, additivity, separability or finiteness is needed, and none is assumed.
- J compactly inside I exists. F with A(J) ⊆ F ⊆ A(I) is split. A(J) has a non-scalar by `reeh-schlieder.nonscalar`, whose only hypothesis is dim H ≠ 1.
- F = B(K₁) ⊗ 1 with a non-scalar has dim K₁ ≥ 2 and K₂ ≠ 0, so it contains two matrix units that do not commute. The computation in step 2.5 is right: xy fixes e, and yx kills it.
- "Dimension not 1" is the right condition. dim H = 0 cannot occur, since the vacuum is a unit vector. In Lean `finrank ≠ 1` holds for infinite-dimensional H, where finrank is 0, as it should. For dim H = 1 the claim fails, since A(I) = ℂ.
- Without split it is false: A(I) = the diagonal matrices on ℂ² for every I, U trivial, Ω = (1, 1)/√2 is a local Möbius net of dimension 2 with commutative arc algebras. So the hypothesis is needed.

**exists: does each input get exactly what it asks for?**
- 2.6 separability: `conformal-net-hypotheses.fields` for A needs unique vacuum, diffeomorphism covariance, completely rational, trace-class heat and Haag dual. All are hypotheses, with (i) to (iv) of the equivariant notion for the second.
  Then `heat-separability` applies to the heat of clause (i) of the vacuum net. So separability of H is a consequence and rightly not in the statement.
- 2.7 `exists`: G finite, symmetry group, range of j. Yes. 2.8 `vacuum`, `heat`: only the fixed point relation and the property of A. Yes. `haag`: also G finite and a symmetry group. Yes.
- 2.9 `covariant`: symmetry group, relation, equivariant covariance. Yes. The interface has since dropped finiteness of G there, which changes nothing here.
- 2.10 `additive`, `split`: separable H, G finite, duality, strong additivity and split of A. Yes, from "completely rational" and 2.6.
- 2.11 `index`: as 2.10, and strong additivity of B from 2.10, disjoint closures and finite index for A. The pair is bounded, as `circle-net-one-pair-finite-index` asks, and the same pair serves B. No circle: additivity of B does not use the index.
- 2.13 `absorb`: separable H, split, finite G, range of j. The isometry H → K gives dim H ≤ dim K, so K is not a line if H is not. 2.14 applies noncommutative to B, which has the split property by 2.10.

**fields, uniform.** B satisfies the five hypotheses of the two outputs of `conformal-net-hypotheses`. These two outputs use no literature truth (its other two outputs do). In uniform the object D′ and the solution are chosen before A, G, K, j,
in the statement, in the Lean type and in step 1.4. "Completely rational" asks for one pair of arcs and clause (vi) of the vacuum net for all pairs; `fields` bridges this for B, and the module does not claim it itself.

**Claims.** Statement and notes claim no value of the index, nothing on sectors and no model, and uniform says "for the vacuum only". Apart from finding 1 I found no claim beyond what is proved. The hypothesis on the implementers is in the statement
and is used once, in step 2.9. I followed the declared inputs
of all four modules down the DAG. No modular theory and no type III theory enters. The literature truths on nets in that tree sit in two verified modules, `spatial-split-from-split-property` (output chiral) and `conformal-net-hypotheses`
(outputs finite_index and uniform_finite_index), as visible hypotheses of outputs that are not used here.

**Open inputs, read against counterexamples.** None looks false.
- `charged-isometries.exists`, `absorb`, `independent`: from split and the separating vacuum, as sketched. If G ≠ {1}, then dim H > 1 and no arc algebra is scalar. Separability of H is used for t ∈ F with tt* ≤ f.
- `fixed-point-net-exists`: M^G on the invariant vectors is a von Neumann algebra because Ω is cyclic for A(I)′ ⊇ A(I^c). No duality is needed for existence.
- `fixed-point-diffeos`: U(g_s)Ω is an eigenvector of u whose eigenvalue is locally constant along the path of lifts, and it is 1 at the identity, where U is a scalar by (D3). Clauses (D1), (D2), (iii) and (iv) restrict to K once U(g) commutes with G.
- `fixed-point-index`: I re-derived the third inclusion of its sketch. With m = Σ_u α_u(ψ₄)*α_u(ψ₃)*, mm* = |G| and mθ_v(m*) = |G|δ_{v,1}, so x = mE₀(m*x) on M ∩ G′. The hypotheses of `dual-expectation.main` follow. The statement claims a finite
  constant only. This is the longest proof that is still open, and the verdict here rests on it.
