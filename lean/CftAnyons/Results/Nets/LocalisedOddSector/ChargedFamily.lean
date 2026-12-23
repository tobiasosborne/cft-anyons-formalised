/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.OddPartRules

/-!
# The odd part as a representation of a net of even algebras

Let the algebras of a net on the circle be the even algebras of sets `V I` of one-particle vectors.
If for every arc `I` there is a unit vector that is real orthogonal to `V I`, then conjugation with
its field carries the algebra of `I` to the odd part. The result does not depend on the unit vector.
So these representations are compatible, and they are covariant.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

section conj

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {j : H →ₗᵢ[ℂ] F}

/-- The unitary of a second quantisation maps the even algebra of `V` into that of `u '' V`. -/
private theorem conj_mem_evenAlgebra {u : h → h} {W : unitary (F →L[ℂ] F)}
    (hW : ∀ f, (W : F →L[ℂ] F) * c f = c (u f) * (W : F →L[ℂ] F)) {R : unitary (H →L[ℂ] H)}
    (hR : ∀ ξ, j ((R : H →L[ℂ] H) ξ) = (W : F →L[ℂ] F) (j ξ)) {V : Set h} {a : H →L[ℂ] H}
    (ha : a ∈ evenAlgebra c j V) :
    (R : H →L[ℂ] H) * a * star (R : H →L[ℂ] H) ∈ evenAlgebra c j (u '' V) := by
  have h := image_evenAlgebra (R := u) (Unitary.linearIsometryEquiv W)
    (fun f ↦ DFunLike.congr_fun (hW f)) (Unitary.linearIsometryEquiv R) hR V
  exact h.subset ⟨a, ha, rfl⟩

end conj

/-- The odd part carries a locally normal family of representations of a net of even algebras. On
every arc it is the vacuum representation up to a unitary, on the generators it is the restriction
of the products of two fields, and it is covariant under every second quantisation that permutes the
sets of one-particle vectors. `module: localised-odd-sector.family` -/
theorem IsEvenPart.exists_charged_family {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) {A : CircleNet H}
    {V : ProperArc → Set h} (hV : Monotone V) (hA : ∀ I, A.algebras I = evenAlgebra c j (V I))
    (hg : ∀ I, ∃ g : h, ‖g‖ = 1 ∧ ∀ f ∈ V I, (inner ℂ f g).re = 0) :
    ∃ π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K), A.IsLocallyNormalFamily univ π ∧
      (∀ J : ProperArc, ∃ v : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, v (π J a ξ) = a (v ξ)) ∧
      (∀ I, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
        j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
          c f (c g (j₁ x))) ∧
      ∀ (u : unitary (h →L[ℂ] h)) (W : unitary (F →L[ℂ] F)) (R : unitary (H →L[ℂ] H))
        (U : unitary (K →L[ℂ] K)),
        (∀ f, (W : F →L[ℂ] F) * c f = c ((u : h →L[ℂ] h) f) * (W : F →L[ℂ] F)) →
        (∀ ξ, j ((R : H →L[ℂ] H) ξ) = (W : F →L[ℂ] F) (j ξ)) →
        (∀ ξ, j₁ ((U : K →L[ℂ] K) ξ) = (W : F →L[ℂ] F) (j₁ ξ)) →
        ∀ I J, (u : h →L[ℂ] h) '' V I = V J → ∀ a ∈ A.algebras I,
          (U : K →L[ℂ] K) * π I a * star (U : K →L[ℂ] K) =
            π J ((R : H →L[ℂ] H) * a * star (R : H →L[ℂ] H)) := by
  choose g hg1 hg using hg
  choose v hv using fun I ↦ hj.exists_oddEquiv hc hj₁ (hg1 I)
  refine ⟨fun I a ↦ (v I).symm.conjStarAlgEquiv a, ⟨fun I _ ↦ ?_, fun I _ J _ hIJ a ha ↦ ?_⟩,
    fun J ↦ ⟨v J, fun a _ ξ ↦ (v J).apply_symm_apply _⟩, fun I ↦ ?_,
    fun u W R U hW hR hU I J hIJ a ha ↦ ?_⟩
  · exact (CircleNet.isLocallyNormalRep_id A {I}).starAlgHom_comp
      (v I).symm.conjStarAlgEquiv.toStarAlgHom
      ((IsNormalOn.id _).comp_clm ((v I).symm : H →L[ℂ] K) (v I : K →L[ℂ] H))
  · rw [hA] at ha
    exact ContinuousLinearMap.ext <| (hj.oddEquiv_symm_apply hc (hg I) (hv I)).2 (g J)
      (fun f hf ↦ hg J f (hV hIJ hf)) (v J) (hv J) a ha
  · exact (hj.oddEquiv_symm_apply hc (hg I) (hv I)).1
  · rw [hA] at ha
    -- `R v U⁻¹` is the unitary that the vector `u (g I)` gives
    let R' := Unitary.linearIsometryEquiv R
    let U' := Unitary.linearIsometryEquiv U
    let Q : K ≃ₗᵢ[ℂ] H := (U'.symm.trans (v I)).trans R'
    have hQ (ξ : K) : j (Q ξ) = c ((u : h →L[ℂ] h) (g I)) (j₁ ξ) := by
      obtain ⟨ξ, rfl⟩ := U'.surjective ξ
      have h₁ : Q (U' ξ) = (R : H →L[ℂ] H) (v I ξ) :=
        congrArg (fun ξ ↦ (R : H →L[ℂ] H) (v I ξ)) (U'.symm_apply_apply ξ)
      rw [h₁, hR, hv]
      exact (DFunLike.congr_fun (hW (g I)) (j₁ ξ)).trans (congrArg _ (hU ξ).symm)
    have horth : ∀ f ∈ V J, (inner ℂ f ((u : h →L[ℂ] h) (g I))).re = 0 := by
      rw [← hIJ]
      rintro _ ⟨f, hf, rfl⟩
      rw [inner_map_map_of_mem_unitary u.2]
      exact hg I f hf
    have hb := hIJ ▸ conj_mem_evenAlgebra hW hR ha
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    refine Eq.trans ?_ ((hj.oddEquiv_symm_apply hc horth hQ).2 (g J) (hg J) (v J) (hv J) _ hb ξ)
    have hcancel (η : H) : star (R : H →L[ℂ] H) ((R : H →L[ℂ] H) η) = η :=
      DFunLike.congr_fun (Unitary.coe_star_mul_self R) η
    change U' ((v I).symm (a (v I (U'.symm ξ)))) = U' ((v I).symm (R'.symm (R' (a
      (star (R : H →L[ℂ] H) ((R : H →L[ℂ] H) (v I (U'.symm ξ))))))))
    rw [hcancel, R'.symm_apply_apply]

end CftAnyons
