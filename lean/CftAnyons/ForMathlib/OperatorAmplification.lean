/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Diagonal actions and intertwiners on finite Hilbert sums -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The orthogonal projection onto a subspace invariant under an operator and its adjoint
commutes with the operator. -/
theorem starProjection_commutes_of_invariant (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (B : E →L[ℂ] E) (hB : ∀ x ∈ W, B x ∈ W) (hB' : ∀ x ∈ W, B.adjoint x ∈ W)
    (x : E) : W.starProjection (B x) = B (W.starProjection x) := by
  apply W.eq_starProjection_of_mem_of_inner_eq_zero (hB _ (W.starProjection_apply_mem x))
  intro w hw
  rw [← map_sub, ← adjoint_inner_right]
  exact W.starProjection_inner_eq_zero x _ (hB' w hw)

end Submodule

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Apply the same operator to every summand of a finite Hilbert sum. -/
noncomputable def piLpDiagonal (ι : Type*) [Fintype ι] :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : ι ↦ K)) where
  toFun B := LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
      (LinearMap.pi fun j ↦ B.toLinearMap.comp (PiLp.projₗ 2 _ j))
  map_zero' := by ext x j; rfl
  map_add' _ _ := by ext x j; rfl
  map_one' := by ext x j; rfl
  map_mul' _ _ := by ext x j; rfl
  commutes' _ := by ext x j; rfl
  map_star' B := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ adjoint_inner_right B _ _

/-- On each coordinate the diagonal action is the original operator. -/
@[simp] theorem piLpDiagonal_apply (B : K →L[ℂ] K) (x : PiLp 2 (fun _ : ι ↦ K)) (j : ι) :
    piLpDiagonal (K := K) ι B x j = B (x j) := rfl

/-- The linear map on the orbit of a vector that sends it to a second vector
extends to an intertwining contraction whenever the orbit norms are ordered. -/
theorem exists_intertwiner_of_orbit_norm_le (D : StarSubalgebra ℂ (K →L[ℂ] K))
    (u : PiLp 2 (fun _ : ι ↦ K)) (v : PiLp 2 (fun _ : κ ↦ K))
    (h : ∀ B : D, ‖piLpDiagonal (K := K) κ (B : K →L[ℂ] K) v‖ ≤
      ‖piLpDiagonal (K := K) ι (B : K →L[ℂ] K) u‖) :
    ∃ T : PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : κ ↦ K),
      (∀ x, ‖T x‖ ≤ ‖x‖) ∧ T u = v ∧
      ∀ (B : D) x, T (piLpDiagonal (K := K) ι (B : K →L[ℂ] K) x) =
        piLpDiagonal (K := K) κ (B : K →L[ℂ] K) (T x) := by
  let f : D →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ K) := (apply ℂ _ u).toLinearMap.comp
    ((piLpDiagonal (K := K) ι).toLinearMap.comp D.subtype.toLinearMap)
  let g : D →ₗ[ℂ] PiLp 2 (fun _ : κ ↦ K) := (apply ℂ _ v).toLinearMap.comp
    ((piLpDiagonal (K := K) κ).toLinearMap.comp D.subtype.toLinearMap)
  let W := LinearMap.range f
  have hf (B : D) : f B = piLpDiagonal (K := K) ι (B : K →L[ℂ] K) u := rfl
  have hg (B : D) : g B = piLpDiagonal (K := K) κ (B : K →L[ℂ] K) v := rfl
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    intro B hB
    rw [LinearMap.mem_ker] at hB ⊢
    exact norm_eq_zero.mp (le_antisymm ((h B).trans_eq (by rw [← hf, hB, norm_zero]))
      (norm_nonneg _))
  let C : W →L[ℂ] PiLp 2 (fun _ : κ ↦ K) := LinearMap.toContinuousLinearMap
    ((LinearMap.ker f).liftQ g hk ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  let T := C.comp W.orthogonalProjectionOnto
  have hC (B : D) (hB : f B ∈ W) : C ⟨f B, hB⟩ = g B := by
    change (LinearMap.ker f).liftQ g hk (f.quotKerEquivRange.symm ⟨f B, hB⟩) = g B
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hT (B : D) : T (f B) = g B := by
    change C (W.orthogonalProjectionOnto (f B)) = _
    have hfB : f B ∈ W := LinearMap.mem_range_self f B
    rw [show W.orthogonalProjectionOnto (f B) = ⟨f B, hfB⟩ from
      Subtype.ext (W.starProjection_eq_self_iff.mpr hfB)]
    exact hC B hfB
  have hf_mul (B F : D) : piLpDiagonal (K := K) ι (B : K →L[ℂ] K) (f F) = f (B * F) := by
    rw [hf, hf]
    change _ = piLpDiagonal (K := K) ι ((B : K →L[ℂ] K) * (F : K →L[ℂ] K)) u
    rw [map_mul, mul_apply_eq_comp]
  have hg_mul (B F : D) : piLpDiagonal (K := K) κ (B : K →L[ℂ] K) (g F) = g (B * F) := by
    rw [hg, hg]
    change _ = piLpDiagonal (K := K) κ ((B : K →L[ℂ] K) * (F : K →L[ℂ] K)) v
    rw [map_mul, mul_apply_eq_comp]
  have hinv (B : D) (x : PiLp 2 (fun _ : ι ↦ K)) (hx : x ∈ W) :
      piLpDiagonal (K := K) ι (B : K →L[ℂ] K) x ∈ W := by
    obtain ⟨F, rfl⟩ := hx
    rw [hf_mul]
    exact LinearMap.mem_range_self f _
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x
    have hc (z : W) : ‖C z‖ ≤ ‖z‖ := by
      obtain ⟨B, hB⟩ := z.property
      have hh : z = ⟨f B, LinearMap.mem_range_self f B⟩ := Subtype.ext hB.symm
      rw [hh, hC]
      exact h B
    exact (hc (W.orthogonalProjectionOnto x)).trans (W.norm_orthogonalProjectionOnto_apply_le x)
  · have hh := hT (1 : D)
    change T (piLpDiagonal (K := K) ι 1 u) = piLpDiagonal (K := K) κ 1 v at hh
    simpa only [map_one, one_apply_eq_self] using hh
  · intro B x
    let B' := piLpDiagonal (K := K) ι (B : K →L[ℂ] K)
    have hproj := W.starProjection_commutes_of_invariant B' (hinv B) (by
      change ∀ y ∈ W, star B' y ∈ W
      rw [← map_star]
      exact hinv (star B)) x
    obtain ⟨F, hF⟩ := (W.orthogonalProjectionOnto x).property
    change f F = W.starProjection x at hF
    have h₁ : W.orthogonalProjectionOnto x = ⟨f F, LinearMap.mem_range_self f F⟩ :=
      Subtype.ext hF.symm
    have h₂ : W.orthogonalProjectionOnto (B' x) =
        ⟨f (B * F), LinearMap.mem_range_self f (B * F)⟩ :=
      Subtype.ext (hproj.trans ((congrArg B' hF.symm).trans (hf_mul B F)))
    change C (W.orthogonalProjectionOnto (B' x)) =
      piLpDiagonal (K := K) κ (B : K →L[ℂ] K) (C (W.orthogonalProjectionOnto x))
    rw [h₂, h₁, hC, hC, hg_mul]

end ContinuousLinearMap
