# Review of the statement of G1: three definitions and the theorem conformal-net-hypotheses

Reviewer: Claude Opus 5.6, a fresh reader. Date: 2026-12-23.
Read: `rotation-weight-space`, `trace-class-rotation-heat`, `completely-rational-mobius-net`; `scratch/law/G1/Statements.lean`; the interface
`conformal-net-hypotheses` and those of the four lemmas; the Lean definitions they unfold to; the sources named in the task as PDF.
`diffeomorphism-covariant-net` was taken as accepted.

**Verdict: ACCEPT WITH CHANGES.** The Lean definitions and all Lean statements are right and need no change. No blocker, no major. The changes are
to texts: three sentences in the notes of `conformal-net-hypotheses` are not true as written, and the notes of `completely-rational-mobius-net` leave
out two facts that a reader needs.

## Findings

1. **minor**, notes of `conformal-net-hypotheses`: "Haag duality on the circle is the only hypothesis that is a theorem of the literature for all such nets".
   False, and the same notes contradict it three sentences later. For a local conformal net with a unique vacuum the literature also has
   - split: Morinelli, Tanimoto and Weiner, Theorem 5.4 (`conformal-net-automatic-split`, blessed);
   - strong additivity, given split and finite index: Longo and Xu, Theorem 5.3 (`split-net-finite-uncountable-dichotomy`, blessed);
   - **trace-class heat**: Henriques and Tener, arXiv:2608.24437v1, Theorem 4.1, p. 22: "Let A be a conformal net (not assumed to satisfy the condition that its
     L0-eigenspaces are finite-dimensional) … Then the operator r^{L0} … is trace class whenever 0 ≤ r < 1." Their Definition 2.3, pp. 7–8, is our local
     conformal net: strongly continuous projective representation of Diff(S¹) extending that of the Möbius group, locality, positive energy, unique vacuum.
     Not in the database. The PDF is in `refs/known-nets/`.

   *Repair.* "Haag duality, split, trace-class heat and, given split and finite index, strong additivity are theorems of the literature for local conformal nets with a unique
   vacuum. So on paper finite index is the only condition beyond that. All of them stay visible as hypotheses, and none of the theorems is used here."
   Until the Henriques–Tener theorem is an entry, leave "trace-class heat" out of this sentence or mark it as a candidate. It is worth an entry, because it removes the words
   "with trace-class heat" from the headline on paper. I read the definition, the theorem and its proof (pp. 22–23). I did not check the two earlier papers it rests on. It is a preprint of August 2026.

2. **minor**, same notes: "nothing about implementers, all pairs of arcs, the heat or its fixed vectors is assumed any more". Wrong for the implementers. `IsDiffeomorphismCovariant`
   contains `LocalImplementers` and `IsProjectivelyContinuous` as its clauses (i) and (ii), and the proof of `fields` copies them (`obtain ⟨U, hU, hUc, -⟩ := hdiff`). Clauses (iii) and (iv) are not used.
   *Repair.* "The implementers are now those of diffeomorphism covariance; the field `implementers` is clauses (i) and (ii) of that definition. Nothing is assumed any more about all pairs of arcs, the heat or its fixed vectors."

3. **minor**, same notes: "satisfies every hypothesis of L94 §1 in the chiral case". L94 §1 also asks for a nontrivial net and a unitary braided identification of its sectors with Z(𝒞). Neither is assumed or proved here.
   *Repair.* "satisfies all hypotheses of `completely-rational-vacuum-net`, the interval, covariance and heat hypotheses of L94 §1". Add to the statement of `uniform`, which now only
   refers to another module for this: "The sectors of $A$ are not compared with $Z(\cat)$, and full nets are not covered."

4. **minor**, notes of `completely-rational-mobius-net`: irreducibility is not mentioned. KLM Definition 8 begins "A local irreducible net A". Our predicate does not list it, and in the theorem it is the separate hypothesis `HasUniqueVacuum`.
   *Repair.* Add: "KLM ask that the net is irreducible. For a local Möbius-covariant net this is uniqueness of the vacuum (net-vacuum-uniqueness), which is not part of this entry. On paper it follows from split: an operator in all A(I) lies in a
   type I factor F between A(J) and A(I) and, being also in A(I'), commutes with F, so it is a scalar; then Longo, Lecture notes II, Proposition 6.2.9 (v) ⇒ (i), p. 91."

5. **minor**, same notes: nothing is said on the two conventions for the index. Our dual algebra uses bounded arcs, as KLM §3 on the line. KLM §2, Longo and Xu, and the papers on WZW and lattice nets use the circle, where one gap contains ∞.
   For our nets the two algebras are equal. This is now proved in Lean, see the appendix.
   *Repair.* Add: "The dual algebra is the one of the line. For a strongly additive local Möbius-covariant net it is the one of the circle, $(A(I_3)\vee A(I_4))'$ with the two components of the complement: the arc through ∞ is cut
   at ∞ by strong additivity, and the two half-lines are generated by bounded arcs by inner continuity. One pair is also the definition of Dong and Xu, arXiv:math/0411499v2, Definition 2.3, p. 5: 'the index [Â(E) : A(E)] is finite for some E ∈ I₂'."
   I would also keep the lemma, as an output of `index-from-one-pair` or next to `two-arc-dual`.
   *Without strong additivity* one has only A(E) ⊆ Â_circle(E) ⊆ Â_line(E). Finite index in our sense then gives finite index on the circle, by restricting the expectation. So the remark in `conformal-net-hypotheses`, that strong additivity
   follows from split and finite index, is right with our index too.

6. **minor**, notes of `conformal-net-hypotheses`: no example is named. *Repair.* "The trivial net satisfies all five hypotheses. The even part of the real free fermion will, once the planned module majorana-diffeo-covariance is verified and its heat is read as trace-class-rotation-heat."
   The first sentence is proved in Lean (Checked). The second needs a short argument from `extendedTraceNorm (X ^ t) ≠ ⊤` to the sum over the weight spaces, which no module has.

7. **nit**, notes of `completely-rational-mobius-net`, "the restriction of a local conformal net on the circle, as they remark". KLM explain the word there: "namely a local net which is Möbius covariant with positive energy and cyclic vacuum vector".
   Here "conformal" means diffeomorphism covariant. Write "local Möbius-covariant net (their word is conformal)".

8. **nit**, statements of `fields` and `uniform`, "there is X". X is unique, because the weight spaces are total (`rotation-weights.dense`). `fields` says "that is X = e^{-L₀}", `uniform` does not. Add the same words there, or a reader may think that some other X was chosen.

9. **nit**, "a local conformal net in the usual sense". Axiom G of Kawahigashi and Longo has no continuity. Refer to the notes of `diffeomorphism-covariant-net` for it (finding 5 of `scratch/diffeo/definition-review.md`).

10. **nit**, notes of `rotation-invariant-vector`, "Known in the literature for the conformal Hamiltonian". No locator. Give one or drop the sentence.

11. **nit**, notes of `trace-class-rotation-heat`. The trace class condition is defined on p. 18 of Buchholz, D'Antoni and Longo; Corollary 6.4, on p. 20, uses it. "The rank zero" is `finrank`.

12. **nit**, order of landing. `diffeomorphism-covariant-net` is not yet in `db/definitions/`, so this interface cannot land before it.

## Answers

### 1. The definitions

- **rotation-weight-space.** Right. `mobiusRot θ` multiplies the Cayley coordinate by e^{iθ} (`netCayley_rot_smul`), the coordinate (1+ix)/(1−ix) runs counterclockwise with x, and `HasPositiveRotationEnergy` kills n < 0. So U(R(θ)) = e^{iθL₀}, L₀ ≥ 0, and the space is
  ker(L₀ − n). The casts ℕ → ℤ → ℂ are the intended ones.
- **trace-class-rotation-heat.** Right. A weight space of dimension 0 contributes 0. An infinite-dimensional one has `finrank` 0 and is excluded by the first field, so nothing is hidden. The definition alone says nothing on negative weights or on a U without continuity. For a `LocalMobiusNet` both are
  excluded, the weight spaces are orthogonal and total, and the sum is Tr e^{−tL₀}.
- **completely-rational-mobius-net.** Right, see answer 2. The existential index clause is not vacuous: arcs, boundedness, disjoint closures and the bound are all inside it.

### 2. Do the hypotheses say "local conformal net + completely rational (KLM) + trace class + Haag duality"?

**Yes. No hypothesis is stronger than the literature, and no known net is lost.**

| Hypothesis | Literature | Comparison |
|---|---|---|
| `LocalMobiusNet`, `HasUniqueVacuum` | Kawahigashi–Longo A to F | the same; F is uniqueness of the vacuum, p. 6 |
| `IsDiffeomorphismCovariant` | axiom G with the strong continuity of Weiner | accepted elsewhere. (D2) follows from Haag duality |
| strong additivity on all arcs, also p = ∞ | KLM: bounded intervals of ℝ | the same. I∖{p} has two components, so {I₁, I₂} are these. PSL(2,ℝ) moves any (I, p) to a bounded arc with an inner point |
| split on all J ⋐ I | KLM: bounded intervals | the same, by a Möbius map that makes I bounded. J ⋐ I is "closure in the interior", and the spatial type I factor is the usual one |
| index, dual algebra | KLM §3 on the line, §2 on the circle | the same algebra given strong additivity, **proved in Lean** without Haag duality |
| index, one pair | KLM: all pairs | formally weaker, equivalent by Proposition 5 (a) for irreducible Haag dual nets |
| index, normal expectation | KLM do not say "normal" | the same: normality is automatic (Popa, cited at `normal-expectation`) |
| Haag duality on the line, KLM (a) | not listed by us | follows from Haag duality on the circle and strong additivity (`commutant_ofIoo_eq_line`) |
| Haag duality on the circle | theorem | excludes nothing |
| trace-class heat at every t > 0 | not part of complete rationality | an extra hypothesis, as in L94. It holds for Virasoro, WZW and even-lattice nets by their characters, and by finding 1 for every local conformal net |

So a Virasoro net with c < 1, a WZW net or the net of an even lattice satisfies our hypotheses whenever the literature proves it completely rational. Nets of odd lattices and other fermionic nets are not local and are outside, as in the literature.

### 3. The lemmas

All eight statements are true as written.

- `rotation-weights.negative`: the vector ∫e^{−inθ}U(R(θ))ξ dθ has weight n, so it is zero. The period 2π is right because R(2π) = 1 in PSL. H = 0: fine.
- `rotation-weights.dense`: Fourier decomposition of a continuous unitary representation of the circle. H = 0: ⊥ = ⊤.
- `rotation-weights.heat`: ‖Ω‖ = 1 excludes H = 0. X has the eigenvalue e^{−n} on weight n, so 0 ≤ X ≤ 1, X is injective, its fixed space is weight 0, and Tr X^t = Σ dim·e^{−tn}. `stripUnitary X t` multiplies by e^{−it log e^{−n}} = e^{int}, which is
  U(R(t)). For dim H = 1 it gives X = 1.
- `rotation-invariant-vector.main`: I re-derived the argument in the notes. With m = pu, p > 0 and u a rotation, mᵀ = u⁻¹mu⁻¹, and m + (mᵀ)⁻¹ = tr(p)·u. So f(θ) = φ(gR(θ)gᵀ) is even. It has no negative frequency, so it is constant. gJgᵀ = J gives f(π) = ‖ξ‖², and f(0) = φ(ggᵀ).
  Then ‖U(m)ξ − ξ‖² = 0. No separability, irreducibility or net is needed.
- `four-point-diffeo.interpolate`: n = 0 is satisfied by the identity, and n = 1 is fine. The induction with `circle-dilations.dilation` works in both directions: the dilation contracts towards a centre, and the centre can be put on either side of the target.
- `four-point-diffeo.arcs`: true. The exchange is needed exactly when the two pairs are listed in opposite order on the line. ∞ is the turn 1/2 (`circleTurnPoint_half`).
- `index-from-one-pair.conj`: E'(x) = uE(u*xu)u* has the same constant. `of_conj` also covers N = M.
- `index-from-one-pair.main`: g fixes ∞, so K ↦ gK is a bijection of the bounded arcs that miss the first pair onto those that miss the second. Both algebras are symmetric in the two arcs, so the exchange does no harm. Only (D1) is used, as the notes say.

`fields` and `uniform` follow from these. In `uniform` the object D' and the solution are chosen before the net, as the statement says.

### 4. The texts

What has to change is in findings 1 to 12. The locators of KLM (Definition 8, p. 10; Proposition 5 (a), p. 8), of Kawahigashi–Longo (p. 6) and of Longo–Xu (Theorem 5.3, p. 24), and the quoted conditions, are right. The three truths named in the task agree with their sources.

## Checked

- `Statements.lean` elaborates, with eight `sorry` for the eight lemma statements and none in the last two theorems themselves. The `type` of every output of the five interfaces agrees with it up to white space and the binders of H. The types of the four module inputs of `conformal-net-hypotheses` agree with the outputs they name.
- Lean, single files, axioms `propext`, `Classical.choice`, `Quot.sound` only: the lemma of the appendix, and that the trivial net satisfies `HasUniqueVacuum`, `IsDiffeomorphismCovariant`, `IsCompletelyRational`, `HasTraceClassRotationHeat` and `IsHaagDual` together
  (with `exists_circleDiffeo_eq_mobius` and `LocalImplementers.mem_commutant` from the library).
- On paper only: everything under answers 2 and 3 not marked as Lean. Proofs of the literature were not checked.
- Not reviewed: the definition of diffeomorphism covariance, the Lamport proofs of the four lemmas, the lattice clauses.

## Appendix: the dual algebra of the line is the dual algebra of the circle

Imports `CftAnyons.Results.Nets.CircleNetConsequences` and `CftAnyons.Defs.CompletelyRationalNet`; opens `Set` and `OnePoint`.

```lean
/-- The dual algebra of the line (bounded arcs only) is the dual algebra of the circle (all arcs),
for every strongly additive local Möbius net. No Haag duality. -/
theorem mem_twoArcDual_iff_circle {A : LocalMobiusNet H} (hA : A.toCircleNet.IsStronglyAdditive)
    {I₁ I₂ : ProperArc} {x : H →L[ℂ] H} :
    x ∈ A.toCircleNet.twoArcDual I₁ I₂ ↔ ∀ J : ProperArc,
      Disjoint (J : Set (OnePoint ℝ)) I₁ → Disjoint (J : Set (OnePoint ℝ)) I₂ →
        ∀ a ∈ A.algebras J, Commute a x := by
  refine ⟨fun hx ↦ ?_, fun h ↦ CircleNet.mem_twoArcDual_iff.2 fun J _ ↦ h J⟩
  have hin := hA.isInnerContinuous A.toCircleNet_isRotationCovariant
  -- arcs that do not contain the point at infinity
  have key (J : ProperArc) (hJ : ∞ ∉ (J : Set (OnePoint ℝ)))
      (h₁ : Disjoint (J : Set (OnePoint ℝ)) I₁) (h₂ : Disjoint (J : Set (OnePoint ℝ)) I₂) :
      ∀ a ∈ A.algebras J, Commute a x := by
    intro a ha
    have ha' : a ∈ (A.toCircleNet.algebras J : Set (H →L[ℂ] H)) := ha
    rw [hin J] at ha'
    refine (mem_centralizer_iff.1 ha' x (mem_centralizer_iff.2 fun b hb ↦ ?_)).symm
    simp only [mem_iUnion] at hb
    obtain ⟨K, hK, hb⟩ := hb
    have hKJ : (K : Set (OnePoint ℝ)) ⊆ J := subset_closure.trans hK
    exact CircleNet.mem_twoArcDual_iff.1 hx K (fun h ↦ hJ (hK h)) (h₁.mono_left hKJ)
      (h₂.mono_left hKJ) b hb
  intro J h₁ h₂ a ha
  by_cases hJ : ∞ ∈ (J : Set (OnePoint ℝ))
  · have hc : ∞ ∈ interior ((J.compl : Set (OnePoint ℝ))ᶜ) := by
      rwa [← ProperArc.coe_compl, ProperArc.compl_compl]
    obtain ⟨c, d, hcd, he⟩ := J.compl.eq_ofIoo_of_infty_mem_interior_compl hc
    have hcut := coe_compl_ofIoo_diff_infty c d hcd
    rw [← he, ProperArc.compl_compl, ← coe_compl_mobiusTranslate_smul_positiveHalfLine,
      ← coe_mobiusTranslate_smul_positiveHalfLine] at hcut
    have ha' : a ∈ (A.toCircleNet.algebras J : Set (H →L[ℂ] H)) := ha
    rw [hA J _ _ ∞ hJ hcut] at ha'
    have hsub := hcut ▸ (sdiff_subset : (J : Set (OnePoint ℝ)) \ {∞} ⊆ J)
    refine (mem_centralizer_iff.1 ha' x (mem_centralizer_iff.2 ?_)).symm
    rintro b (hb | hb)
    · refine key _ ?_ (h₁.mono_left (subset_union_left.trans hsub))
        (h₂.mono_left (subset_union_left.trans hsub)) b hb
      rw [coe_compl_mobiusTranslate_smul_positiveHalfLine]; simp
    · refine key _ ?_ (h₁.mono_left (subset_union_right.trans hsub))
        (h₂.mono_left (subset_union_right.trans hsub)) b hb
      rw [coe_mobiusTranslate_smul_positiveHalfLine]; simp
  · exact key J hJ h₁ h₂ a ha
```
