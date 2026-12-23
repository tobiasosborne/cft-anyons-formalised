/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# The second quantisation of a unitary representation on the odd part

A unitary representation of a group on the one-particle space in which a central element acts by
`-1` has a second quantisation that commutes with the parity. So it restricts to the odd part. There
it is strongly continuous, and it is diagonal in the occupation basis where the representation on
the one-particle space is diagonal.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

variable {h F H K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

omit [CompleteSpace h] [CompleteSpace F] [CompleteSpace H] in
/-- The vectors of the occupation basis with an odd number of elements are a Hilbert basis of the
odd part. -/
private theorem exists_odd_basis {ι : Type*} (b : HilbertBasis (Finset ι) ℂ F)
    (hb : ∀ S : Finset ι, (Even S.card → b S ∈ Set.range j) ∧
      (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ))
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ b' : HilbertBasis {S : Finset ι // ¬ Even S.card} ℂ K, ∀ S, j₁ (b' S) = b S := by
  have hv (S : {S : Finset ι // ¬ Even S.card}) : ∃ v, j₁ v = b S := by
    have h := (hb S).2 S.2
    rwa [← hj₁] at h
  choose v hv using hv
  have ho : Orthonormal ℂ v := by
    rw [← j₁.orthonormal_comp_iff]
    exact (funext hv : j₁ ∘ v = _) ▸ b.orthonormal.comp _ Subtype.val_injective
  obtain ⟨b', hb'⟩ := ho.exists_hilbertBasis fun x hx ↦ by
    refine j₁.injective ((b.eq_zero_of_inner_eq_zero fun S ↦ ?_).trans (map_zero j₁).symm)
    by_cases hS : Even S.card
    · have hx' : j₁ x ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨x, rfl⟩
      exact inner_right_of_mem_orthogonal ((hb S).1 hS) hx'
    · rw [← hv ⟨S, hS⟩, j₁.inner_map_map, hx]
  exact ⟨b', fun S ↦ hb' ▸ hv S⟩

/-- A strongly continuous unitary representation `u` of a group on the one-particle space in which a
central element acts by `-1` has a second quantisation `W`, and `W` restricts to a strongly
continuous unitary representation `T` on the odd part. `T g` is diagonal in the occupation basis if
`u g` is diagonal. This is the operator part of `module: localised-odd-sector.sector`. -/
theorem IsEvenPart.exists_odd_secondQuantisation (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {G : Type} {ι : Type*} [Group G] [TopologicalSpace G] (e : HilbertBasis ι ℂ h)
    (u : G →* unitary (h →L[ℂ] h)) (hu : ∀ f, Continuous fun g ↦ (u g : h →L[ℂ] h) f)
    {z : G} (hz : (u z : h →L[ℂ] h) = -1) (hzG : ∀ g, Commute z g) :
    ∃ (W : G →* unitary (F →L[ℂ] F)) (T : G →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset ι // ¬ Even S.card} ℂ K),
      (∀ g, (W g : F →L[ℂ] F) Ω = Ω) ∧
      (∀ g f, (W g : F →L[ℂ] F) * c f = c ((u g : h →L[ℂ] h) f) * (W g : F →L[ℂ] F)) ∧
      (∀ g ξ, j₁ ((T g : K →L[ℂ] K) ξ) = (W g : F →L[ℂ] F) (j₁ ξ)) ∧
      (∀ ξ, Continuous fun g ↦ (T g : K →L[ℂ] K) ξ) ∧
      ∀ (g : G) (w : ι → ℂ), (∀ i, (u g : h →L[ℂ] h) (e i) = w i • e i) →
        ∀ S, (T g : K →L[ℂ] K) (b S) = (∏ i ∈ S.1, w i) • b S := by
  obtain ⟨Γ, hΓ, hΓc⟩ := IsFockRep.exists_unitary.{_, _, 0} hc
  obtain ⟨B, -, hBj, hBu⟩ := hc.exists_occupation_basis e
  obtain ⟨b, hb⟩ := exists_odd_basis B (hBj j hj) hj₁
  have huz (f : h) : (u z : h →L[ℂ] h) f = -f := by
    rw [hz]
    rfl
  -- The second quantisation of `u z` is the parity, so the odd part is its eigenspace of `-1`.
  have hodd (y : F) : y ∈ Set.range j₁ ↔ (Γ (u z) : F →L[ℂ] F) y = -y := by
    rw [← (hc.mem_range_iff hj (hΓ (u z)).1 (fun f ↦ by
      rw [(hΓ (u z)).2, huz, map_neg, neg_mul]) y).2, ← hj₁]
    rfl
  obtain ⟨R, hR⟩ := j₁.exists_monoidHom_apply_eq
    (Unitary.linearIsometryEquiv.toMonoidHom.comp (Γ.comp u)) fun g x ↦ (hodd _).mpr <| by
      have h : Γ (u z) * Γ (u g) = Γ (u g) * Γ (u z) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (hzG g).eq]
      refine (DFunLike.congr_fun (congrArg Subtype.val h) (j₁ x)).trans ?_
      change (Γ (u g) : F →L[ℂ] F) ((Γ (u z) : F →L[ℂ] F) (j₁ x)) = -(Γ (u g) : F →L[ℂ] F) (j₁ x)
      rw [(hodd _).mp ⟨x, rfl⟩, map_neg]
  let T : G →* unitary (K →L[ℂ] K) := Unitary.linearIsometryEquiv.symm.toMonoidHom.comp R
  have hT (g : G) (x : K) : j₁ ((T g : K →L[ℂ] K) x) = (Γ (u g) : F →L[ℂ] F) (j₁ x) := hR g x
  refine ⟨Γ.comp u, T, b, fun g ↦ (hΓ _).1, fun g ↦ (hΓ _).2, hT, fun ξ ↦ ?_,
    fun g w hw S ↦ j₁.injective ?_⟩
  · rw [j₁.isometry.isEmbedding.continuous_iff]
    exact (hΓc (fun g ↦ u g) hu (j₁ ξ)).congr fun g ↦ (hT g ξ).symm
  · rw [hT, hb, map_smul, hb]
    exact hBu (u g : h →L[ℂ] h).toLinearMap w _ hw (hΓ (u g)).1 (hΓ (u g)).2 S

end CftAnyons
