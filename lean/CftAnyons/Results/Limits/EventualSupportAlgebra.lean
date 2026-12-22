/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalTower
import CftAnyons.ForMathlib.CompressionReducing
import CftAnyons.ForMathlib.WeakCoefficientLimit

/-! # Locality and compression of eventual support algebras -/

@[expose] public section

open ContinuousLinearMap Filter Topology
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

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
private theorem exists_lift_of_compactlyInside (hrep : L.Represents A)
    {I₀ I : ProperArc} (hI : I₀.CompactlyInside I) {a : 𝓗 →L[ℂ] 𝓗}
    (ha : a ∈ A.algebras I₀) :
    ∃ Z ∈ L.eventualSupport σ I, Z ∘L V = V ∘L a ∧ Z† ∘L V = V ∘L a† := by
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
  have hF : ((Ultrafilter.of atTop : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Y, hY, hYlim⟩ := (L.eventualSupport σ I).exists_tendsto_inner_of_norm_le
    (.of atTop) hnorm (hF hmem)
  refine ⟨Y, hY, ?_, ?_⟩
  · ext ξ
    exact apply_eq_of_tendsto_inner hYlim
      ((tendsto_replica_apply j J hJ σ hσ x a r hnorm hlim ξ).mono_left hF)
  · have hnormStar (k : ℕ) : ‖σ k (star (x k))‖ ≤ r := by
      simpa only [map_star, norm_star] using hnorm k
    have hstarLim := tendsto_replica_apply j J hJ σ hσ
      (fun k ↦ star (x k)) (a†) r hnormStar hlimStar
    ext ξ
    have h := (hstarLim ξ).mono_left hF
    simp only [map_star] at h
    exact apply_eq_of_tendsto_inner (tendsto_inner_star hYlim) h

private theorem exists_lift (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (I : ProperArc) {a : 𝓗 →L[ℂ] 𝓗} (ha : a ∈ A.algebras I) :
    ∃ Z ∈ L.eventualSupport σ I, Z ∘L V = V ∘L a ∧ Z† ∘L V = V ∘L a† := by
  obtain ⟨N, hN⟩ := (L.eventualSupport σ I).exists_mem_iff_exists_lift J
  rw [← SetLike.mem_coe, hinner I] at ha
  rw [← hN, ← SetLike.mem_coe, ← N.centralizer_centralizer]
  refine Set.centralizer_subset (Set.centralizer_subset ?_) ha
  exact Set.iUnion₂_subset fun I₀ hI₀ b hb ↦
    (hN b).2 (L.exists_lift_of_compactlyInside A j J hJ σ hσ hrep hI₀ hb)

private theorem compression_subset (hHaag : A.IsHaagDual) (hinner : A.IsInnerContinuous)
    (hrep : L.Represents A)
    (hσcarry : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (x : O.𝔄 k), σ l (O.carry h x) = σ k x)
    (I : ProperArc) :
    (fun X ↦ V† ∘L X ∘L V) '' (L.eventualSupport σ I : Set (G →L[ℂ] G)) ⊆
      (A.algebras I : Set (𝓗 →L[ℂ] 𝓗)) := by
  rintro _ ⟨X, hX, rfl⟩
  have hdual := hHaag I.compl
  rw [ProperArc.compl_compl] at hdual
  rw [hdual, VonNeumannAlgebra.coe_commutant]
  intro b hb
  obtain ⟨Y, hY, hYV, hYV'⟩ := L.exists_lift A j J hJ σ hσ hinner hrep I.compl hb
  have hleft : b ∘L V† = V† ∘L Y := by
    simpa only [adjoint_comp, adjoint_adjoint] using (congrArg adjoint hYV').symm
  have hXY : X ∘L Y = Y ∘L X := L.commute_eventualSupport σ hσcarry I.disjoint_compl X hX Y hY
  change b ∘L V† ∘L X ∘L V = (V† ∘L X ∘L V) ∘L b
  calc
    b ∘L V† ∘L X ∘L V = V† ∘L (Y ∘L X) ∘L V := by
      rw [← comp_assoc, hleft]; simp only [comp_assoc]
    _ = V† ∘L X ∘L Y ∘L V := by rw [← hXY, comp_assoc]
    _ = (V† ∘L X ∘L V) ∘L b := by rw [hYV]; simp only [comp_assoc]

private theorem subset_compression_reducing (hinner : A.IsInnerContinuous) (hrep : L.Represents A)
    (I : ProperArc) :
    (A.algebras I : Set (𝓗 →L[ℂ] 𝓗)) ⊆ (fun X ↦ V† ∘L X ∘L V) ''
      ((L.eventualSupport σ I : Set (G →L[ℂ] G)) ∩ Set.centralizer {V ∘L V†}) := fun a ha ↦ by
  obtain ⟨Z, hZ, h⟩ := L.exists_lift A j J hJ σ hσ hinner hrep I ha
  obtain ⟨hc, hZa⟩ := J.commute_range_and_compression_eq_iff.2 h
  exact ⟨Z, ⟨hZ, by rintro _ rfl; exact hc⟩, hZa⟩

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
