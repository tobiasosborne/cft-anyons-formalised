/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# Second quantisation on the even part

Let `u` be a strongly continuous unitary representation of a group `G` on the one-particle space,
and let a central element `z` act by `-1`. The second quantisation of `u z` is the parity, so the
second quantisation of `u` restricts to a representation on the even part in which `z` acts
trivially.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

omit [CompleteSpace F] in
/-- The vectors of the occupation basis with an even number of elements are a Hilbert basis of the
even part. -/
private theorem exists_even_basis {ι : Type*} (b : HilbertBasis (Finset ι) ℂ F)
    (hb : ∀ S : Finset ι, (Even S.card → b S ∈ Set.range j) ∧
      (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ)) :
    ∃ b' : HilbertBasis {S : Finset ι // Even S.card} ℂ H, ∀ S, j (b' S) = b S := by
  choose v hv using fun S : {S : Finset ι // Even S.card} ↦ (hb S).1 S.2
  have ho : Orthonormal ℂ v := by
    rw [← j.orthonormal_comp_iff]
    exact (funext hv : j ∘ v = _) ▸ b.orthonormal.comp _ Subtype.val_injective
  obtain ⟨b', hb'⟩ := ho.exists_hilbertBasis fun x hx ↦ by
    refine j.injective ((b.eq_zero_of_inner_eq_zero fun S ↦ ?_).trans (map_zero j).symm)
    by_cases hS : Even S.card
    · rw [← hv ⟨S, hS⟩, j.inner_map_map, hx]
    · exact inner_left_of_mem_orthogonal (LinearMap.mem_range_self j.toLinearMap x) ((hb S).2 hS)
  exact ⟨b', fun S ↦ hb' ▸ hv S⟩

/-- A strongly continuous unitary representation `u` of a group on the one-particle space in which a
central element `z` acts by `-1` gives a strongly continuous unitary representation `W` on the even
part. It is trivial on `z`, fixes the vacuum, maps the even algebra of a set `V` onto the even
algebra of `u g '' V`, and is diagonal in the occupation basis if `u` is diagonal. `W g` is the
restriction of every operator `T` on `F` that fixes the vacuum and intertwines the field with `u g`.
The second quantisation of `u g` is such an operator, and the only one. This is the operator part of
`module: localised-even-net.net`. -/
theorem IsEvenPart.exists_even_secondQuantisation (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {G ι : Type*} [Group G] [TopologicalSpace G] (e : HilbertBasis ι ℂ h)
    (u : G →* unitary (h →L[ℂ] h)) (hu : ∀ f, Continuous fun g ↦ (u g : h →L[ℂ] h) f)
    {z : G} (hz : (u z : h →L[ℂ] h) = -1) (hzG : ∀ g, Commute z g) :
    ∃ (W : G →* unitary (H →L[ℂ] H)) (b : HilbertBasis {S : Finset ι // Even S.card} ℂ H),
      W z = 1 ∧ (∀ ξ, Continuous fun g ↦ (W g : H →L[ℂ] H) ξ) ∧
      j (b ⟨∅, by simp⟩) = Ω ∧ (∀ g, (W g : H →L[ℂ] H) (b ⟨∅, by simp⟩) = b ⟨∅, by simp⟩) ∧
      (∀ (g : G) (V : Set h),
        (fun T : H →L[ℂ] H ↦ (W g : H →L[ℂ] H) * T * (W g⁻¹ : H →L[ℂ] H)) ''
          (evenAlgebra c j V : Set (H →L[ℂ] H)) = evenAlgebra c j ((u g : h →L[ℂ] h) '' V)) ∧
      (∀ (g : G) (w : ι → ℂ), (∀ i, (u g : h →L[ℂ] h) (e i) = w i • e i) →
        ∀ S, (W g : H →L[ℂ] H) (b S) = (∏ i ∈ S.1, w i) • b S) ∧
      ∀ (g : G) (T : F →L[ℂ] F), T Ω = Ω → (∀ f, T * c f = c ((u g : h →L[ℂ] h) f) * T) →
        ∀ x, j ((W g : H →L[ℂ] H) x) = T (j x) := by
  obtain ⟨Γ, hΓ, hΓc⟩ := hc.exists_unitary
  obtain ⟨B, hB, hBj, hBu⟩ := hc.exists_occupation_basis e
  obtain ⟨b, hb⟩ := exists_even_basis B (hBj j hj)
  have huz (f : h) : (u z : h →L[ℂ] h) f = -f := by
    rw [hz]
    rfl
  -- The second quantisation of `u z` is the parity, so its fixed vectors are the even part.
  have hP (x : F) : x ∈ Set.range j ↔ (Γ (u z) : F →L[ℂ] F) x = x :=
    (hc.mem_range_iff hj (hΓ (u z)).1 (fun f ↦ by
      rw [(hΓ (u z)).2, huz, map_neg, neg_mul]) x).1
  have hinv (g : G) (x : H) : ∃ y, j y = (Γ (u g) : F →L[ℂ] F) (j x) := by
    refine (hP _).mpr ?_
    have h : Γ (u z) * Γ (u g) = Γ (u g) * Γ (u z) := by
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, (hzG g).eq]
    exact (DFunLike.congr_fun (congrArg Subtype.val h) (j x)).trans
      (congrArg (Γ (u g) : F →L[ℂ] F) ((hP (j x)).mp ⟨x, rfl⟩))
  obtain ⟨R, hR⟩ := j.exists_monoidHom_apply_eq
    (Unitary.linearIsometryEquiv.toMonoidHom.comp (Γ.comp u)) hinv
  let W : G →* unitary (H →L[ℂ] H) := Unitary.linearIsometryEquiv.symm.toMonoidHom.comp R
  have hW (g : G) (x : H) : j ((W g : H →L[ℂ] H) x) = (Γ (u g) : F →L[ℂ] F) (j x) := hR g x
  have hbΩ : j (b ⟨∅, by simp⟩) = Ω := (hb _).trans hB
  refine ⟨W, b, ?_, fun ξ ↦ ?_, hbΩ, fun g ↦ j.injective ?_, fun g V ↦ ?_,
    fun g w hw S ↦ j.injective ?_, fun g T hT hTc x ↦ ?_⟩
  · refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ j.injective ?_)
    exact (hW z x).trans ((hP (j x)).mp ⟨x, rfl⟩)
  · rw [j.isometry.isEmbedding.continuous_iff]
    exact (hΓc (fun g ↦ u g) hu (j ξ)).congr fun g ↦ (hW g ξ).symm
  · rw [hW, hbΩ, (hΓ (u g)).1]
  · refine Eq.trans ?_ (image_evenAlgebra (R := (u g : h →L[ℂ] h))
      (Unitary.linearIsometryEquiv (Γ (u g))) (fun f ↦ DFunLike.congr_fun ((hΓ (u g)).2 f))
      (R g) (hR g) V)
    refine Set.image_congr fun T _ ↦ ContinuousLinearMap.ext fun x ↦ ?_
    change R g (T (R g⁻¹ x)) = R g (T ((R g).symm x))
    rw [map_inv]
    rfl
  · rw [hW, hb, map_smul, hb]
    exact hBu (u g : h →L[ℂ] h).toLinearMap w _ hw (hΓ (u g)).1 (hΓ (u g)).2 S
  · rw [hW, hc.ext_of_intertwine ((hΓ (u g)).1.trans hT.symm) (fun f ↦ c ((u g : h →L[ℂ] h) f))
      (fun f ↦ DFunLike.congr_fun ((hΓ (u g)).2 f)) fun f ↦ DFunLike.congr_fun (hTc f)]

end CftAnyons
