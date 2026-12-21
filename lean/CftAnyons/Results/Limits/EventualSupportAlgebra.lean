/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalTower
public import CftAnyons.ForMathlib.CompressionClosed
public import CftAnyons.ForMathlib.WotCompactBall

/-! # Locality and compression of eventual support algebras -/

@[expose] public section

open ContinuousLinearMap Filter Topology
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

private theorem exists_wot_limit {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (M : VonNeumannAlgebra G) (X : ℕ → G →L[ℂ] G) (C : ℝ)
    (hC : ∀ k, ‖X k‖ ≤ C) (hM : ∀ᶠ k in atTop, X k ∈ M) :
    ∃ (F : Ultrafilter ℕ) (Y : G →L[ℂ] G), (F : Filter ℕ) ≤ atTop ∧ Y ∈ M ∧
      Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (X k)) F
        (𝓝 (ContinuousLinearMapWOT.ofCLM Y)) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let W := fun k ↦ ContinuousLinearMapWOT.ofCLM (X k)
  let S := ContinuousLinearMapWOT.ofCLM '' (M.commutant : Set (G →L[ℂ] G))
  let B := ContinuousLinearMapWOT.equiv.symm '' Metric.closedBall (0 : G →L[ℂ] G) C
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hcompact : IsCompact (B ∩ S.centralizer) :=
    (ContinuousLinearMapWOT.isCompact_equiv_symm_closedBall C).inter_right
      (Set.isClosed_centralizer S)
  have hmem (Y : G →L[ℂ] G) :
      ContinuousLinearMapWOT.ofCLM Y ∈ S.centralizer ↔ Y ∈ M := by
    rw [← SetLike.mem_coe, ← M.centralizer_centralizer, ← VonNeumannAlgebra.coe_commutant]
    constructor
    · intro h Z hZ
      exact ContinuousLinearMapWOT.equiv.symm.injective (h _ ⟨Z, hZ, rfl⟩)
    · rintro h _ ⟨Z, hZ, rfl⟩
      exact congrArg ContinuousLinearMapWOT.ofCLM (h Z hZ)
  obtain ⟨Y, hY, hlim⟩ := hcompact.ultrafilter_le_nhds' (F.map W) <| hF <| hM.mono
    fun k hk ↦ ⟨⟨X k, mem_closedBall_zero_iff.mpr (hC k), rfl⟩, (hmem _).mpr hk⟩
  refine ⟨F, ContinuousLinearMapWOT.toCLM Y, hF, (hmem _).mp hY.2, ?_⟩
  exact hlim

private theorem apply_eq_of_wot_limit {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] {F : Filter ℕ} [NeBot F] {X : ℕ → G →WOT[ℂ] G} {Y : G →WOT[ℂ] G}
    (hY : Tendsto X F (𝓝 Y)) {v w : G} (hw : Tendsto (fun k ↦ X k v) F (𝓝 w)) :
    Y v = w := by
  refine ext_inner_left ℂ fun u ↦ tendsto_nhds_unique
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hY v u) ?_
  exact (continuous_const.inner continuous_id).continuousAt.tendsto.comp hw

namespace StageTower.Observables.Local

/-- The eventual support algebras of disjoint arcs commute.
`module: eventual-support-algebra.locality` -/
theorem commute_eventualSupport
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} {O : T.Observables} (L : O.Local)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x)
    {I₁ I₂ : ProperArc} (h : Disjoint (I₁ : Set (OnePoint ℝ)) (I₂ : Set (OnePoint ℝ))) :
    ∀ X ∈ L.eventualSupport σ I₁, ∀ Y ∈ L.eventualSupport σ I₂, Commute X Y := by
  let S (I : ProperArc) : Set (G →L[ℂ] G) := {X |
    ∃ (k : ℕ) (x : O.𝔄 k) (U : ProperArc), U.CompactlyInside I ∧
      (∀ᶠ l in atTop, ∀ h : k ≤ l, O.carry h x ∈ L.arc l U) ∧ σ k x = X}
  have hsub : S I₁ ⊆ (S I₂).centralizer := by
    rintro _ ⟨k, x, U, hU, hx, rfl⟩ _ ⟨m, y, W, hW, hy, rfl⟩
    obtain ⟨l, hkl, hml, hlx, hly⟩ :=
      ((eventually_ge_atTop k).and ((eventually_ge_atTop m).and (hx.and hy))).exists
    have hdisj : Disjoint (U : Set (OnePoint ℝ)) (W : Set (OnePoint ℝ)) :=
      h.mono (subset_closure.trans hU) (subset_closure.trans hW)
    rw [← hσcarry hkl x, ← hσcarry hml y]
    exact ((L.commute l hdisj _ (hlx hkl) _ (hly hml)).map (σ l)).eq.symm
  intro X hX Y hY
  have hX' : X ∈ (S I₁).centralizer.centralizer := (L.coe_eventualSupport σ I₁) ▸ hX
  have hY' : Y ∈ (S I₂).centralizer.centralizer := (L.coe_eventualSupport σ I₂) ▸ hY
  exact (hX' Y (Set.centralizer_subset hsub hY')).symm

section

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {T : StageTower K 𝓗} {O : T.Observables} (L : O.Local) (A : CircleNet 𝓗)
  (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G)
  (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (J ξ)))
  (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
  (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))

include hJ hσ

private theorem tendsto_replica_apply (x : ∀ k, O.𝔄 k) (a : 𝓗 →L[ℂ] 𝓗) (C : ℝ)
    (hC : ∀ k, ‖σ k (x k)‖ ≤ C)
    (hx : ∀ ξ, Tendsto (fun k ↦ ‖O.π k (x k) (T.Λ k ξ) - T.Λ k (a ξ)‖) atTop (𝓝 0))
    (ξ : 𝓗) : Tendsto (fun k ↦ σ k (x k) (J ξ)) atTop (𝓝 (J (a ξ))) := by
  have h₁ : Tendsto (fun k ↦ σ k (x k) (J ξ - j k (T.Λ k ξ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ((σ k (x k)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) ?_
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_const_nhds (x := J ξ)).sub (hJ ξ)).norm
  have h₂ : Tendsto (fun k ↦ j k (O.π k (x k) (T.Λ k ξ) - T.Λ k (a ξ))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ ((j k).norm_map _).le) (hx ξ)
  simpa only [map_sub, hσ, sub_add_sub_cancel, sub_add_cancel, zero_add] using
    (h₁.add h₂).add (hJ (a ξ))

local notation "V" => J.toContinuousLinearMap
local notation "P" => (V ∘L V†)
local notation "C" => (fun X ↦ V† ∘L X ∘L V)

private theorem inner_mem_compression (hrep : L.Represents A)
    {I₀ I : ProperArc} (hI : I₀.CompactlyInside I) {a : 𝓗 →L[ℂ] 𝓗}
    (ha : a ∈ A.algebras I₀) :
    a ∈ C '' ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩ Set.centralizer {P}) := by
  obtain ⟨U, hI₀U, hUI⟩ := ProperArc.exists_compactlyInside_between hI
  obtain ⟨Iplus, hI₀plus, hplusU⟩ := ProperArc.exists_compactlyInside_between hI₀U
  obtain ⟨x, r, hx, hr, hlim, hlimStar⟩ := hrep hI₀plus a ha
  have hnorm (k : ℕ) : ‖σ k (x k)‖ ≤ r :=
    (NonUnitalStarAlgHom.norm_apply_le (σ k) (x k)).trans (hr k)
  have hmem : ∀ᶠ k in atTop, σ k (x k) ∈ L.eventualSupport σ I := by
    filter_upwards [hx, L.eventually_carry_mem hplusU] with k hk hcarry
    rw [← SetLike.mem_coe, L.coe_eventualSupport]
    exact Set.subset_centralizer_centralizer
      ⟨k, x k, U, hUI, (eventually_ge_atTop k).mono fun l hkl h ↦ hcarry l h (x k) hk, rfl⟩
  obtain ⟨F, Y, hF, hY, hYlim⟩ := exists_wot_limit _ _ r hnorm hmem
  have hYJ : Y ∘L V = V ∘L a := by
    ext ξ
    exact apply_eq_of_wot_limit hYlim
      ((tendsto_replica_apply j J hJ σ hσ x a r hnorm hlim ξ).mono_left hF)
  have hYJStar : Y† ∘L V = V ∘L a† := by
    have hnormStar (k : ℕ) : ‖σ k (star (x k))‖ ≤ r := by
      simpa only [map_star, norm_star] using hnorm k
    have hstarLim := tendsto_replica_apply j J hJ σ hσ
      (fun k ↦ star (x k)) (a†) r hnormStar hlimStar
    ext ξ
    refine apply_eq_of_wot_limit hYlim.star ?_
    change Tendsto (fun k ↦ star (σ k (x k)) (J ξ)) F (𝓝 (J ((a†) ξ)))
    simpa only [map_star] using (hstarLim ξ).mono_left hF
  have hJY : V† ∘L Y = a ∘L V† := by
    simpa only [adjoint_comp, adjoint_adjoint] using congrArg adjoint hYJStar
  refine ⟨Y, ⟨hY, ?_⟩, ?_⟩
  · intro Z hZ
    rw [Set.mem_singleton_iff.mp hZ]
    change (V ∘L V†) ∘L Y = Y ∘L (V ∘L V†)
    rw [comp_assoc, hJY, ← comp_assoc, ← comp_assoc, hYJ]
  · change V† ∘L (Y ∘L V) = a
    rw [hYJ, ← comp_assoc, J.adjoint_comp_self, one_def, id_comp]

private theorem subset_compression_reducing (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (I : ProperArc) :
    (A.algebras I : Set (𝓗 →L[ℂ] 𝓗)) ⊆
      C '' ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩ Set.centralizer {P}) := by
  let M := L.eventualSupport σ I
  let S := (M.commutant : Set (G →L[ℂ] G)) ∪ {P}
  have hS : ∀ X ∈ S, star X ∈ S := by
    intro X hX
    rcases hX with hX | hX
    · exact Or.inl (star_mem hX)
    · obtain rfl := Set.mem_singleton_iff.mp hX
      exact Or.inr (by simp [ContinuousLinearMap.star_eq_adjoint, adjoint_comp])
  have hcomm : S.centralizer = (M : Set (G →L[ℂ] G)) ∩ Set.centralizer {P} := by
    dsimp only [S]
    rw [Set.centralizer_union, VonNeumannAlgebra.coe_commutant, M.centralizer_centralizer]
  have hclosed := centralizer_centralizer_image_compression S hS J
    (show P ∈ S from Or.inr rfl)
  rw [hcomm] at hclosed
  rw [hinner I, ← hclosed]
  apply Set.centralizer_subset
  apply Set.centralizer_subset
  refine Set.iUnion₂_subset fun I₀ hI₀ a ha ↦ ?_
  exact L.inner_mem_compression A j J hJ σ hσ hrep hI₀ ha

private theorem compression_subset (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (hrep : L.Represents A)
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x)
    (I : ProperArc) :
    C '' (L.eventualSupport σ I : Set (G →L[ℂ] G)) ⊆
      (A.algebras I : Set (𝓗 →L[ℂ] 𝓗)) := by
  rintro _ ⟨X, hX, rfl⟩
  have hdual := hHaag I.compl
  rw [ProperArc.compl_compl] at hdual
  rw [hdual, VonNeumannAlgebra.coe_commutant]
  intro b hb
  obtain ⟨Y, ⟨hY, hP⟩, rfl⟩ :=
    L.subset_compression_reducing A j J hJ σ hσ hinner hrep I.compl hb
  have hV : V† ∘L V = 1 := J.adjoint_comp_self
  have hPY : (V ∘L V†) ∘L Y = Y ∘L (V ∘L V†) := hP _ rfl
  have hright : V ∘L (C Y) = Y ∘L V := by
    calc
      V ∘L (C Y) = ((V ∘L V†) ∘L Y) ∘L V := by simp only [comp_assoc]
      _ = (Y ∘L P) ∘L V := by rw [hPY]
      _ = Y ∘L V ∘L (V† ∘L V) := by simp only [comp_assoc]
      _ = Y ∘L V := by rw [hV, one_def, comp_id]
  have hleft : (C Y) ∘L V† = V† ∘L Y := by
    calc
      (C Y) ∘L V† = V† ∘L (Y ∘L P) := by simp only [comp_assoc]
      _ = V† ∘L (P ∘L Y) := by rw [hPY]
      _ = (V† ∘L V) ∘L V† ∘L Y := by simp only [comp_assoc]
      _ = V† ∘L Y := by rw [hV, one_def, id_comp]
  have hXY : X ∘L Y = Y ∘L X := L.commute_eventualSupport σ hσcarry I.disjoint_compl X hX Y hY
  change (C Y) ∘L (C X) = (C X) ∘L (C Y)
  calc
    (C Y) ∘L (C X) = (C Y ∘L V†) ∘L X ∘L V := by simp only [comp_assoc]
    _ = V† ∘L (Y ∘L X) ∘L V := by rw [hleft]; simp only [comp_assoc]
    _ = V† ∘L (X ∘L Y) ∘L V := by rw [hXY]
    _ = V† ∘L X ∘L (V ∘L C Y) := by rw [hright]; simp only [comp_assoc]
    _ = (C X) ∘L (C Y) := by simp only [comp_assoc]

end

/-- Compressing the eventual support algebra gives the net algebra.
`module: eventual-support-algebra.compress` -/
theorem compress_eventualSupport
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} {O : T.Observables} (L : O.Local) (A : CircleNet 𝓗) (hHaag : A.IsHaagDual)
    (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G)
    (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (J ξ)))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x)
    (I : ProperArc) :
    (fun X ↦ J.toContinuousLinearMap† ∘L X ∘L J.toContinuousLinearMap) ''
      (L.eventualSupport σ I : Set (G →L[ℂ] G)) = A.algebras I := by
  exact (L.compression_subset A j J hJ σ hσ hHaag hinner hrep hσcarry I).antisymm
    ((L.subset_compression_reducing A j J hJ σ hσ hinner hrep I).trans
      (Set.image_mono Set.inter_subset_left))

/-- The same compression is obtained from the operators commuting with the range projection.
`module: eventual-support-algebra.reducing` -/
theorem compress_eventualSupport_inter_centralizer
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {T : StageTower K 𝓗} {O : T.Observables} (L : O.Local) (A : CircleNet 𝓗) (hHaag : A.IsHaagDual)
    (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G)
    (hJ : ∀ ξ, Tendsto (fun k ↦ j k (T.Λ k ξ)) atTop (𝓝 (J ξ)))
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G))
    (hσ : ∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ))
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x)
    (I : ProperArc) :
    (fun X ↦ J.toContinuousLinearMap† ∘L X ∘L J.toContinuousLinearMap) ''
      ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩
        Set.centralizer {J.toContinuousLinearMap ∘L J.toContinuousLinearMap†}) = A.algebras I := by
  exact ((Set.image_mono Set.inter_subset_left).trans
    (L.compression_subset A j J hJ σ hσ hHaag hinner hrep hσcarry I)).antisymm
      (L.subset_compression_reducing A j J hJ σ hσ hinner hrep I)

end StageTower.Observables.Local

end CftAnyons
