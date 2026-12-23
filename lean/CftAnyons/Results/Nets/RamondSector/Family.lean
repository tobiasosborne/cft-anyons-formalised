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

/-!
# Conjugation of even algebras by unitaries

A unitary `W : K → H` turns every operator on `H` into one on `K`. This is a normal star
homomorphism. For two unitaries `W` and `W'`, a unitary `U` of `H` and an operator `v` of `K`, the
equation `v (W* a W) = (W'* (U a U*) W') v` says that `U* W' v W*` commutes with `a`. So it holds on
the even algebra of a set of one-particle vectors if it holds for the products of two fields.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

variable {h F H K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The conjugation by a unitary is a locally normal representation on every arc.
Auxiliary to `module: ramond-sector.sector`. -/
theorem CircleNet.isLocallyNormalRep_conjStarAlgEquiv (A : CircleNet H) (S : Set ProperArc)
    (W : K ≃ₗᵢ[ℂ] H) : A.IsLocallyNormalRep S W.symm.conjStarAlgEquiv where
  map_one := map_one _
  map_add _ _ a _ b _ := map_add _ a b
  map_smul _ _ z a _ := map_smul _ z a
  map_mul _ _ a _ b _ := map_mul _ a b
  map_star _ _ a _ := map_star _ a
  normal I _ := (IsNormalOn.id (A.algebras I : Set (H →L[ℂ] H))).comp_clm
    (W.symm : H →L[ℂ] K) (W : K →L[ℂ] H)

/-- An intertwining relation of two conjugations holds on the even algebra of `S` if it holds for
the products of two fields of `S`. Auxiliary to `module: ramond-sector.sector`. -/
theorem IsEvenPart.intertwines_conjStarAlgEquiv {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {S : Set h} (W W' : K ≃ₗᵢ[ℂ] H)
    (U : unitary (H →L[ℂ] H)) (v : K →L[ℂ] K)
    (hgen : ∀ f ∈ S, ∀ g ∈ S, ∀ a : H →L[ℂ] H,
      a = adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap →
        v * W.symm.conjStarAlgEquiv a =
          W'.symm.conjStarAlgEquiv ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) * v) :
    ∀ a ∈ evenAlgebra c j S, v * W.symm.conjStarAlgEquiv a =
      W'.symm.conjStarAlgEquiv ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) * v := by
  let Z : H →L[ℂ] H := star (U : H →L[ℂ] H) ∘L (W' : K →L[ℂ] H) ∘L v ∘L (W.symm : H →L[ℂ] K)
  have hU (x : H) : (U : H →L[ℂ] H) (star (U : H →L[ℂ] H) x) = x :=
    DFunLike.congr_fun (Unitary.coe_mul_star_self U) x
  have hU' (x : H) : star (U : H →L[ℂ] H) ((U : H →L[ℂ] H) x) = x :=
    DFunLike.congr_fun (Unitary.coe_star_mul_self U) x
  have hiff (a : H →L[ℂ] H) : v * W.symm.conjStarAlgEquiv a =
      W'.symm.conjStarAlgEquiv ((U : H →L[ℂ] H) * a * star (U : H →L[ℂ] H)) * v ↔
        ∀ x, Z (a x) = a (Z x) := by
    rw [ContinuousLinearMap.ext_iff, W.symm.surjective.forall]
    refine forall_congr' fun x ↦ ?_
    change v (W.symm (a (W (W.symm x)))) =
      W'.symm ((U : H →L[ℂ] H) (a (star (U : H →L[ℂ] H) (W' (v (W.symm x)))))) ↔
        star (U : H →L[ℂ] H) (W' (v (W.symm (a x)))) =
          a (star (U : H →L[ℂ] H) (W' (v (W.symm x))))
    rw [W.apply_symm_apply, LinearIsometryEquiv.eq_symm_apply]
    exact ⟨fun h ↦ by rw [h, hU'], fun h ↦ by rw [← h, hU]⟩
  have hrange := hj.apply_mem_range hc
  have hmem : Z ∈ (evenAlgebra c j S).commutant := by
    refine (mem_evenAlgebra_commutant_iff hc hrange S Z).mpr fun f hf g hg x ↦ ?_
    rw [← apply_adjoint_generator hrange]
    exact congrArg j ((hiff _).mp (hgen f hf g hg _ rfl) x).symm
  intro a ha
  exact (hiff a).mpr fun x ↦
    (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hmem a ha) x).symm

end CftAnyons
