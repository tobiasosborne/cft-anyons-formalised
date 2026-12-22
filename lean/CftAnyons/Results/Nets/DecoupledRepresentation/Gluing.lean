/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocallyNormalFamily
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Defs.TypeIFactor
import CftAnyons.ForMathlib.UnitaryConjugation
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.LineIntervalDuality
import CftAnyons.Results.Nets.ShortArcExtension

/-!
# Gluing of representations inside and outside a bounded arc, and split unitaries

The parts of the module decoupled-representation that do not mention an expectation. In a strongly
additive net a locally normal representation of the algebra of an arc is determined by its values on
the smaller arcs inside a bounded arc `I` and on those that miss `I`, and representations with
given values there glue. A unitary that splits two arcs conjugates the algebra of the two arcs in a
way that does not change when the arcs grow.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

/-! ### Bounded arcs -/

namespace ProperArc

/-- Inclusion of bounded arcs in terms of their end points. `db: net-affine-interval` -/
theorem ofIoo_le_ofIoo_iff {a b c d : ℝ} {hab : a < b} {hcd : c < d} :
    ofIoo a b hab ≤ ofIoo c d hcd ↔ c ≤ a ∧ b ≤ d := by
  rw [← Ioo_subset_Ioo_iff hab, ← image_subset_image_iff OnePoint.coe_injective,
    ← coe_ofIoo a b hab, ← coe_ofIoo c d hcd]
  rfl

/-- The closure of a bounded arc is the image of the closed interval. `db: bounded-arc` -/
theorem closure_ofIoo {a b : ℝ} (hab : a < b) :
    closure (ofIoo a b hab : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Icc a b := by
  rw [coe_ofIoo]
  refine subset_antisymm ?_ ?_
  · exact (isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.2
      (image_mono Ioo_subset_Icc_self)
  · rw [← closure_Ioo hab.ne]
    exact image_closure_subset_closure_image OnePoint.continuous_coe

/-- Two bounded arcs with a gap between them have disjoint closures. `db: bounded-arc` -/
theorem disjoint_closure_ofIoo {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Disjoint (closure (ofIoo a b hab : Set (OnePoint ℝ)))
      (closure (ofIoo c d hcd : Set (OnePoint ℝ))) := by
  rw [closure_ofIoo, closure_ofIoo]
  exact disjoint_image_of_injective OnePoint.coe_injective (disjoint_left.2 fun _ hx hy ↦
    (hx.2.trans_lt hbc).not_ge hy.1)

/-- An arc that contains no end point of a bounded arc lies inside or outside.
`module: decoupled-representation.representation` -/
theorem le_or_disjoint_of_notMem {a b : ℝ} (hab : a < b) {K : ProperArc}
    (hK : Disjoint (K : Set (OnePoint ℝ)) {(a : OnePoint ℝ), (b : OnePoint ℝ)}) :
    K ≤ .ofIoo a b hab ∨ Disjoint (K : Set (OnePoint ℝ)) (ofIoo a b hab) := by
  refine (K.isConnected.isPreconnected.subset_or_subset (ofIoo a b hab).isOpen
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_).imp id
    fun h ↦ (disjoint_compl_left.mono_right subset_closure).mono_left h
  intro z hz
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  obtain ⟨x, hx, rfl⟩ := (closure_ofIoo hab).subset hn.2
  refine disjoint_left.1 hK hz ?_
  have h : x ∉ Ioo a b := fun h ↦ hn.1 (by rw [coe_ofIoo]; exact mem_image_of_mem _ h)
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | h'
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h' h

end ProperArc

namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- Two locally normal representations of `A(J)` agree if they agree on the arcs in `J` that lie
inside a bounded arc `P` and on those that miss `P`.
`module: decoupled-representation.representation` -/
theorem IsStronglyAdditive.eqOn_of_inside_outside (hadd : A.IsStronglyAdditive)
    {J P : ProperArc} (hP : P.IsBounded) {σ τ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hσ : A.IsLocallyNormalRep {J} σ) (hτ : A.IsLocallyNormalRep {J} τ)
    (hi : ∀ K' ≤ J, K' ≤ P → EqOn σ τ (A.algebras K'))
    (ho : ∀ K' ≤ J, Disjoint (K' : Set (OnePoint ℝ)) P → EqOn σ τ (A.algebras K')) :
    EqOn σ τ (A.algebras J) := by
  obtain ⟨a, b, hab, rfl⟩ := hP.eq_ofIoo
  exact hadd.eqOn_of_finite J (toFinite {(a : OnePoint ℝ), (b : OnePoint ℝ)}) hσ hτ fun K' hK hF ↦
    (ProperArc.le_or_disjoint_of_notMem hab hF).elim (hi K' hK) (ho K' hK)

/-- A unitary onto another space conjugates a locally normal representation into another one.
`module: decoupled-representation.representation` -/
theorem IsLocallyNormalRep.conj_equiv {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K'] {S : Set ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalRep S π) (V : K ≃ₗᵢ[ℂ] K') :
    A.IsLocallyNormalRep S fun a ↦ V.conjStarAlgEquiv (π a) :=
  h.starAlgHom_comp V.conjStarAlgEquiv.toStarAlgHom
    ((IsNormalOn.id univ).comp_clm (V.toContinuousLinearEquiv : K →L[ℂ] K')
      (V.symm.toContinuousLinearEquiv : K' →L[ℂ] K))

/-! ### Gluing -/

/-- Gluing. Suppose that for every bounded arc `J ⊇ I` some locally normal representation of `A(J)`
is `φ` on `A(I)` and `ψ` on the arcs in `J` that miss `I`. Then one locally normal representation
on the bounded arcs has these values.
`module: decoupled-representation.representation` -/
theorem IsStronglyAdditive.exists_glued (hadd : A.IsStronglyAdditive) {I : ProperArc}
    (hI : I.IsBounded) {φ ψ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : ∀ J : ProperArc, J.IsBounded → I ≤ J → ∃ σ : (H →L[ℂ] H) → (K →L[ℂ] K),
      A.IsLocallyNormalRep {J} σ ∧ EqOn σ φ (A.algebras I) ∧
        ∀ K' ≤ J, Disjoint (K' : Set (OnePoint ℝ)) I → EqOn σ ψ (A.algebras K')) :
    ∃ π : (H →L[ℂ] H) → (K →L[ℂ] K), A.IsLocallyNormalRep {J | J.IsBounded} π ∧
      EqOn π φ (A.algebras I) ∧ ∀ K' : ProperArc, K'.IsBounded →
        Disjoint (K' : Set (OnePoint ℝ)) I → EqOn π ψ (A.algebras K') := by
  choose! σ hσ hφ hψ using h
  -- the representations for two nested arcs agree on the smaller one
  have hnest {J J₁ : ProperArc} (hJ : J.IsBounded) (hJ₁ : J₁.IsBounded) (hIJ : I ≤ J)
      (hJJ : J ≤ J₁) : EqOn (σ J) (σ J₁) (A.algebras J) := by
    have hIJ₁ := hIJ.trans hJJ
    refine hadd.eqOn_of_inside_outside hI (hσ J hJ hIJ) ((hσ J₁ hJ₁ hIJ₁).of_le hJJ)
      (fun K' _ hK' a ha ↦ ?_) fun K' hK' hd a ha ↦ ?_
    · have ha' := A.algebras.monotone hK' ha
      rw [hφ J hJ hIJ ha', hφ J₁ hJ₁ hIJ₁ ha']
    · rw [hψ J hJ hIJ K' hK' hd ha, hψ J₁ hJ₁ hIJ₁ K' (hK'.trans hJJ) hd ha]
  have hhull (J : ProperArc) (hJ : J.IsBounded) : ∃ L : ProperArc, L.IsBounded ∧ I ≤ L ∧ J ≤ L :=
    ProperArc.exists_bounded_superarc hI hJ
  choose! L hL hIL hJL using hhull
  have hfam : A.IsLocallyNormalFamily {J | J.IsBounded} fun J ↦ σ (L J) := by
    refine ⟨fun J hJ ↦ (hσ _ (hL J hJ) (hIL J hJ)).of_le (hJL J hJ),
      fun J hJ J₁ hJ₁ hJJ a ha ↦ ?_⟩
    obtain ⟨M, hM, h₁, h₂⟩ := ProperArc.exists_bounded_superarc (hL J hJ) (hL J₁ hJ₁)
    rw [hnest (hL J hJ) hM (hIL J hJ) h₁ (A.algebras.monotone (hJL J hJ) ha),
      hnest (hL J₁ hJ₁) hM (hIL J₁ hJ₁) h₂ (A.algebras.monotone (hJJ.trans (hJL J₁ hJ₁)) ha)]
  obtain ⟨π, hπ, hπσ⟩ := hfam.exists_line
  exact ⟨π, hπ, (hπσ I hI).trans (hφ _ (hL I hI) (hIL I hI)), fun K' hK' hd ↦
    (hπσ K' hK').trans (hψ _ (hL K' hK') (hIL K' hK') K' (hJL K' hK') hd)⟩

/-! ### Split unitaries -/

section Split

variable {P Q : ProperArc} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-- A split unitary takes the first arc to the first factor.
`module: decoupled-representation.representation` -/
theorem splitConj_left (hW : ∀ x ∈ A.algebras P, ∀ y ∈ A.algebras Q,
    W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y) {x : H →L[ℂ] H} (hx : x ∈ A.algebras P) :
    W.conjStarAlgEquiv x = HilbertTensor.map x 1 := by
  simpa using hW x hx 1 (one_mem _)

/-- A split unitary takes the second arc to the second factor.
`module: decoupled-representation.representation` -/
theorem splitConj_right (hW : ∀ x ∈ A.algebras P, ∀ y ∈ A.algebras Q,
    W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y) {y : H →L[ℂ] H} (hy : y ∈ A.algebras Q) :
    W.conjStarAlgEquiv y = HilbertTensor.map 1 y := by
  simpa using hW 1 (one_mem _) y hy

/-- For an arc that misses `P`, the amplification of its algebra commutes with the image of the
algebra of the two arcs.
`module: decoupled-representation.representation` -/
theorem commute_splitConj_symm (hW : ∀ x ∈ A.algebras P, ∀ y ∈ A.algebras Q,
    W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y) {K' : ProperArc}
    (hK : Disjoint (K' : Set (OnePoint ℝ)) P) {y : H →L[ℂ] H} (hy : y ∈ A.algebras K')
    {b : H →L[ℂ] H} (hb : b ∈ A.twoArcAlgebra P Q) :
    Commute b (W.conjStarAlgEquiv.symm (HilbertTensor.map y 1)) := by
  rw [← SetLike.mem_coe, coe_twoArcAlgebra] at hb
  refine (hb _ (mem_centralizer_iff.2 fun x hx ↦
    EquivLike.injective W.conjStarAlgEquiv ?_)).symm
  rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply]
  rcases hx with hx | hx
  · rw [splitConj_left hW hx, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map,
      (A.locality hK y hy x hx).eq]
  · rw [splitConj_right hW hx, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map]
    simp

/-- Split unitaries of two nested pairs of arcs conjugate the smaller algebra in the same way.
`module: decoupled-representation.representation` -/
theorem eqOn_splitConj_of_le {P₁ Q₁ : ProperArc} {W₁ : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hP : P ≤ P₁)
    (hQ : Q ≤ Q₁)
    (hW : ∀ x ∈ A.algebras P, ∀ y ∈ A.algebras Q,
      W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y)
    (hW₁ : ∀ x ∈ A.algebras P₁, ∀ y ∈ A.algebras Q₁,
      W₁.conjStarAlgEquiv (x * y) = HilbertTensor.map x y) :
    EqOn W.conjStarAlgEquiv W₁.conjStarAlgEquiv (A.twoArcAlgebra P Q) := by
  rw [coe_twoArcAlgebra]
  refine LinearIsometryEquiv.eqOn_conjStarAlgEquiv_centralizer_centralizer ?_
  rintro x (hx | hx)
  · rw [splitConj_left hW hx, splitConj_left hW₁ (A.algebras.monotone hP hx)]
  · rw [splitConj_right hW hx, splitConj_right hW₁ (A.algebras.monotone hQ hx)]

end Split

/-- The algebra of the first arc lies in the dual algebra of two arcs. `db: two-arc-dual` -/
theorem algebras_le_twoArcDual (A : CircleNet H) (P Q : ProperArc) :
    A.algebras P ≤ A.twoArcDual P Q :=
  (A.left_le_twoArcAlgebra P Q).trans (A.twoArcAlgebra_le_twoArcDual P Q)

/-! ### Algebras off a bounded arc -/

/-- An operator that commutes with the algebras of the bounded arcs off a bounded arc `J` lies in
`A(J)`.
`module: decoupled-representation.localised` -/
theorem mem_algebras_of_commute (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) {J : ProperArc} (hJ : J.IsBounded) {T : H →L[ℂ] H}
    (h : ∀ K' : ProperArc, K'.IsBounded → Disjoint (K' : Set (OnePoint ℝ)) J →
      ∀ y ∈ A.algebras K', y * T = T * y) : T ∈ A.algebras J := by
  obtain ⟨a, b, hab, rfl⟩ := hJ.eq_ofIoo
  rw [← SetLike.mem_coe, ← VonNeumannAlgebra.centralizer_centralizer,
    commutant_ofIoo_eq_line A hH hadd hin a b hab, centralizer_centralizer_centralizer]
  refine mem_centralizer_iff.2 fun y hy ↦ ?_
  simp only [mem_iUnion] at hy
  obtain ⟨c, d, hcd, hd, hy⟩ := hy
  refine h _ (ProperArc.isBounded_ofIoo c d hcd) ?_ y hy
  rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
  exact disjoint_image_of_injective OnePoint.coe_injective hd

/-- A unitary takes every algebra off a bounded arc `L` to its amplification.
`module: decoupled-representation.localised` -/
theorem HasSpatialSplit.exists_amplification (hs : A.HasSpatialSplit) {L : ProperArc}
    (hL : L.IsBounded) : ∃ Z : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ K' : ProperArc,
      Disjoint (K' : Set (OnePoint ℝ)) L → ∀ y ∈ A.algebras K',
        Z.conjStarAlgEquiv y = HilbertTensor.map y 1 := by
  obtain ⟨a, b, hab, rfl⟩ := hL.eq_ofIoo
  have h₁ : (2 * a + b) / 3 < (a + 2 * b) / 3 := by linarith
  have h₂ : closure ((ProperArc.ofIoo a b hab).compl : Set (OnePoint ℝ)) ⊆
      (((↑) : ℝ → OnePoint ℝ) '' Ioo a b)ᶜ := by
    rw [ProperArc.coe_compl, ProperArc.coe_ofIoo]
    exact (OnePoint.isOpenMap_coe _ isOpen_Ioo).isClosed_compl.closure_subset_iff.2 interior_subset
  obtain ⟨Z, hZ⟩ := hs (ProperArc.ofIoo a b hab).compl (.ofIoo _ _ h₁)
    ((disjoint_compl_left.mono_right (image_mono (Icc_subset_Ioo (by linarith) (by linarith)))).mono
      h₂ (ProperArc.closure_ofIoo h₁).subset)
  refine ⟨Z, fun K' hK y hy ↦ splitConj_left hZ (A.algebras.monotone ?_ hy)⟩
  change (K' : Set (OnePoint ℝ)) ⊆ (ProperArc.ofIoo a b hab).compl
  rw [ProperArc.coe_compl]
  exact interior_maximal hK.subset_compl_right K'.isOpen

end CircleNet

end CftAnyons
