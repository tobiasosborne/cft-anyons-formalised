/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism
public import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Results.Nets.ShortArcExtension

/-! # A representation that is locally the vacuum is a localised endomorphism

Module `sector-localisation`. Let a locally normal family on all proper arcs be unitarily equivalent
to the vacuum representation on every proper arc. The unitary for the complement of a bounded arc
`L` turns its restriction to the line into an endomorphism localised in `L`: Haag duality on the
circle and locality across infinity keep the algebras of the arcs that contain `L`. The unitaries
for two bounded arcs differ by a transporter, because both act on one map of the line. -/

@[expose] public section

open Set

namespace CftAnyons
namespace CircleNet

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}

/-- A unitary that trivialises the family on the complement of a bounded arc `L` conjugates its map
on the line into an endomorphism localised in `L`. -/
private theorem isLocalisedIn_conj (hHD : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π)
    {lam : (H →L[ℂ] H) → (K →L[ℂ] K)} (hlam : A.IsLocallyNormalRep {J | J.IsBounded} lam)
    (hlamπ : ∀ J : ProperArc, J.IsBounded → EqOn lam (π J) (A.algebras J))
    {L : ProperArc} (hL : L.IsBounded) (V : K ≃ₗᵢ[ℂ] H)
    (hV : ∀ a ∈ A.algebras L.compl, ∀ ξ, V (π L.compl a ξ) = a (V ξ)) :
    A.IsLocalisedIn (fun a ↦ V.conjStarAlgEquiv (lam a)) L := by
  -- On every arc in the complement of `L`, also one through infinity, the conjugate is trivial.
  have triv {M : ProperArc} (hM : M ≤ L.compl) {b : H →L[ℂ] H} (hb : b ∈ A.algebras M) :
      V.conjStarAlgEquiv (π M b) = b := by
    ext ξ
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      hπ.compatible M (mem_univ _) _ (mem_univ _) hM b hb, hV b (A.algebras.monotone hM hb),
      V.apply_symm_apply]
  refine ⟨hL, hlam.starAlgHom_comp V.conjStarAlgEquiv.toStarAlgHom
    ((IsNormalOn.id _).comp_clm (V : K →L[ℂ] H) (V.symm : H →L[ℂ] K)), fun J hJ hd a ha ↦ ?_,
    fun J hJ hLJ a ha ↦ ?_⟩
  · rw [hlamπ J hJ ha]
    exact triv (ProperArc.le_compl_of_disjoint hd) ha
  · -- Haag duality for the complement of `J`, which contains infinity.
    have hle : J.compl ≤ L.compl :=
      ProperArc.le_compl_of_disjoint ((ProperArc.disjoint_compl J).symm.mono_right hLJ)
    rw [← ProperArc.compl_compl J, hHD, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    have hc := hπ.commute hadd (ProperArc.disjoint_compl J).symm b hb a ha
    have := congrArg V.conjStarAlgEquiv hc.eq
    rwa [map_mul, map_mul, triv hle hb, ← hlamπ J hJ ha] at this

/-- The sharper form of `exists_localised`: the unitary also trivialises the family on every proper
arc disjoint from the localisation arc, on arcs through infinity as well.
Auxiliary to `module: sector-localisation.exists` and `module: reference-sector-copy.exists`. -/
theorem IsLocallyNormalFamily.exists_localised_trivial_off (hHD : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ))
    (I : ProperArc) (hI : I.IsBounded) :
    ∃ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H), A.IsLocalisedIn ρ I ∧
      A.IsTransportable ρ ∧ (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ∀ ξ,
        V (π J a ξ) = ρ a (V ξ)) ∧
      ∀ J : ProperArc, Disjoint (J : Set (OnePoint ℝ)) I → ∀ a ∈ A.algebras J, ∀ ξ,
        V (π J a ξ) = a (V ξ) := by
  obtain ⟨lam, hlam, hlamπ⟩ := (hπ.mono (subset_univ {J | J.IsBounded})).exists_line
  choose V hV using fun L : ProperArc ↦ hloc L.compl
  have key (L : ProperArc) (hL : L.IsBounded) :=
    isLocalisedIn_conj hHD hadd hπ hlam hlamπ hL (V L) (hV L)
  refine ⟨_, V I, key I hI, fun L hL ↦ ⟨_, _, key L hL,
    (Unitary.linearIsometryEquiv.symm ((V I).symm.trans (V L))).2, fun J _ a _ ↦ ?_⟩,
    fun J hJ a ha ξ ↦ ?_, fun J hd a ha ξ ↦ ?_⟩
  · ext ξ
    simp
  · simp [hlamπ J hJ ha]
  · have hJ := ProperArc.le_compl_of_disjoint hd
    rw [hπ.compatible J (mem_univ _) _ (mem_univ _) hJ a ha]
    exact hV I a (A.algebras.monotone hJ ha) ξ

/-- **Localisation of a sector.** Let the net be Haag dual and strongly additive. A locally normal
family on all proper arcs that is unitarily equivalent to the vacuum representation on every proper
arc is, on the line, unitarily equivalent to a transportable endomorphism localised in any given
bounded arc. `module: sector-localisation.exists` -/
theorem IsLocallyNormalFamily.exists_localised (hHD : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ))
    (I : ProperArc) (hI : I.IsBounded) :
    ∃ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H), A.IsLocalisedIn ρ I ∧
      A.IsTransportable ρ ∧ ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ∀ ξ,
        V (π J a ξ) = ρ a (V ξ) := by
  obtain ⟨ρ, V, h₁, h₂, h₃, -⟩ := hπ.exists_localised_trivial_off hHD hadd hloc I hI
  exact ⟨ρ, V, h₁, h₂, h₃⟩

/-- The trivial net and its vacuum representation satisfy all hypotheses together. -/
example (I : ProperArc) (hI : I.IsBounded) :
    ∃ (ρ : (ℂ →L[ℂ] ℂ) → (ℂ →L[ℂ] ℂ)) (V : ℂ ≃ₗᵢ[ℂ] ℂ), trivialCircleNet.IsLocalisedIn ρ I ∧
      trivialCircleNet.IsTransportable ρ ∧ ∀ J : ProperArc, J.IsBounded →
        ∀ a ∈ trivialCircleNet.algebras J, ∀ ξ, V (a ξ) = ρ a (V ξ) :=
  (isLocallyNormalFamily_id trivialCircleNet univ).exists_localised trivialCircleNet_isHaagDual
    trivialCircleNet_isStronglyAdditive (fun _ ↦ ⟨.refl ℂ ℂ, fun _ _ _ ↦ rfl⟩) I hI

end CircleNet
end CftAnyons
