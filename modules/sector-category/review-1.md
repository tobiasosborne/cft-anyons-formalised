# Review 1 of sector-category
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read in the working tree on top of 08313b8c.

Verdict: ACCEPT

## Findings

1. **minor**, outputs `tensor_hom` and `monoidal`, and the entry `line-sector-tensor`. The types fix the operator of f ⊗ₘ g and nothing else of the monoidal structure. Multiply all left and right unitors by one phase
   c ≠ 1: naturality, pentagon, triangle, unitarity and bilinearity still hold, and all output types are still true. So the types do not say what the database says, that the associators and unitors are the
   projections of the objects and that the unit is (id, 1). The Lean declaration of the entry, `LineSector.tensor`, covers the objects only.
   Repair: public `rfl` lemmas in the module, `𝟙_ (LineSector A) = vacuum A`, `X ⊗ Y = tensor X Y`, and the values of `(α_ X Y Z).hom`, `(λ_ X).hom`, `(ρ_ X).hom`, `X ◁ f`, `f ▷ Y`. Also `val (f†) = star (val f)`
   and the values of sums and multiples, since the type of `dagger` does not say that the adjoint is that of operators. The steps ⟨1⟩14, ⟨1⟩21 and ⟨1⟩22 already give the content. The statement check should
   read the instances themselves and not only the four types.
2. **minor**, output `equivalence`. It speaks about unitary isomorphisms only, so it is weaker than the name suggests: it does not say that X ≅ Y in the category gives a unitary. This is true, for all p and q, and short.
   Let T: X → Y be an isomorphism with inverse S. By ⟨1⟩5 there is a self-adjoint g: X → X with g² = T*T, and g·gSS* = T*(TS)S* = (ST)* = p, so g is invertible in End(X). Then u = Tg⁻¹ is an isomorphism with u*u = p, so
   u* = u⁻¹. Repair: either add `Nonempty (X ≅ Y) ↔ ∃ i : X ≅ Y, i.IsUnitary` as a lemma or an output, or say in the notes that only unitary isomorphisms are treated.
3. **minor**, for the Lean prover, place of the definitions. The proof fields of `tensor` need `line-intertwiners.local` and `line-intertwiners.transport_comp`, which are in `Results/`. AGENTS.md puts the declaration of an entry in
   `Defs/`, and imports go downward only. I found no definition of the database in `Results/`. Both facts need only `HasLineDuality` and `IsLocalisedIn.comp`, so they can be proved privately in the file in `Defs/`.
   Otherwise the orchestrator has to allow the exception. Also, `homSubmodule` and `homEquiv` in `Cat.lean` are public definitions that the database does not name. Make them private or inline them.
4. **nit**, notes of `module.toml`: "The category contains reducible sectors and sectors with infinite-dimensional endomorphisms" is not proved here and is false for the trivial net, where every object has endomorphisms ℂ or 0.
   Write "may contain".
5. **nit**, notes of `line-sector`. They give kernels and finite biproducts as the reason for the pairs. The pairs supply zero objects and subobjects, but not direct sums. For the trivial net id ⊕ id does not exist, so the category
   is not that of finite-dimensional Hilbert spaces. One sentence should say so.
6. **nit**, `line-sector-tensor`: `uses` lacks `line-sector-vacuum`, which the statement names as the unit.

No blocker, no major.

## Checked

I did not compile anything. `Cat.lean` was read as text, together with the log of its last run, which shows only `sorry` and unused-variable warnings. The input `line-intertwiners` is taken as accepted.

1. **Definitions against `Cat.lean`.** The five entries and the prototype agree in every field and quantifier, including `Commute b c` in `HasLineDuality` and the order of products in `val_comp`. `IsLocalisedIn` contains the boundedness
   of the arc, so `exists_arc` needs no extra clause.
2. **What an isomorphism class is.** A morphism (ρ,p) → (σ,q) is an intertwiner between the restrictions of ρ and σ to pH and qH, extended by zero. A unitary isomorphism is a partial isometry with u*u = p and uu* = q. So the
   classes are the unitary equivalence classes of these representations of the bounded arc algebras (with finding 2 for general isomorphisms). For p = q = 1 and line duality the unitary lies in a bounded arc algebra, so this is
   the usual inner equivalence. That (ρ,p) with p ≠ 0 is equivalent to some (ρ′,1) is not claimed. It needs `sector-subobject`.
3. **Values off the bounded arc algebras.** If ρ and ρ̃ agree on all A(J), J bounded, then p is a unitary isomorphism (ρ,p) → (ρ̃,p). The tensor product respects this: σ maps the union of the bounded arc algebras into itself, and
   q lies in it. So junk values change objects but not classes. `IsLocalisedIn` and `IsTransportable` read ρ on this union and at 1 only.
4. **pρ(q).** It is the projection of the restriction of ρ∘σ that belongs to the tensor product: ρ(q) commutes with ρ(σ(a)), and p with ρ(A(J)). It is a projection because q ∈ A(J) for an arc J of ρ and σ.
5. **Arcs.** I went through every use of ρ(ab), ρ(a+b), ρ(za), ρ(0) and ρ(a*). In ⟨1⟩10 to ⟨1⟩13, ⟨1⟩15, ⟨1⟩17, ⟨1⟩21, ⟨1⟩23, ⟨1⟩26, ⟨1⟩29 and ⟨1⟩30 the arguments are in one A(J), with J bounded and containing the arc of the
   tested element a where there is one. ⟨1⟩4 uses only ρ(a*) = ρ(a)* for a ∈ A(J). ⟨1⟩22, ⟨1⟩24, ⟨1⟩25 and ⟨1⟩27 use ρ(1) = 1, which has no arc condition. ⟨1⟩1 to ⟨1⟩8 use no duality, as claimed.
6. **Positivity.** In ⟨1⟩5 the root g commutes with ρ(a) because T*T does, and gp = g follows from T*Tp = T*T. The Lean order f ≫ f† is T*T, an endomorphism of the source. The coefficients in ⟨1⟩1 are right
   (1/2, 1/8, ...), and the root of ‖a‖²1 − a*a in ⟨1⟩10 is in A(L) by the bicommutant.
7. **Coherence.** The orders of composition in naturality, pentagon and triangle are those of Mathlib. The ten fields of `MonoidalCategory` in `Cat.lean` are all covered by ⟨1⟩15 to ⟨1⟩19 and ⟨1⟩23 to ⟨1⟩27.
8. **p = 0.** (ρ,0) is a sector, its identity is 0, all its morphisms are 0, and it is a zero object. Tensor products with it have the projection 0, using ρ(0) = 0 with 0 ∈ A(J). Positivity and unitarity hold trivially.
9. **Trivial net on ℂ.** Line duality holds, every admissible ρ is the identity, and the objects are (id,0) and (id,1). All four outputs are true. A net can have line duality, not be scalar, and still have no direct sums: put a copy of
   M₂ at every integer, let A(I) be generated by the copies in I in the product state representation, with the copies at the integers only and none at infinity. An endomorphism transported into an arc without integers is the
   identity, so every object is (id,0) or (id,1) up to isomorphism. So line duality alone gives no semisimple category with sums, and the module does not claim it.
10. **No line duality.** Take A(I) = ℂ1 on ℂ². Duality fails, since every operator commutes with all A(M). Every projection of M₂ gives an object, and Hom((ρ,p),(σ,q)) = qM₂p. `dagger` and `equivalence` hold there with content. The
    tensor product would be meaningless, because ρ(q) is arbitrary, and the hypothesis is present in the two outputs that need it.
11. **Not claimed.** Braiding, duals, semisimplicity, direct sums, finiteness and a simple unit appear in no output. The remark says so for all but the simple unit, which needs `line-intertwiners.scalar` and irreducibility.
