/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Injection of coordinates in a Hilbert sequence space -/

@[expose] public section

open scoped InnerProductSpace lp

namespace lp

variable {ι κ : Type*} [DecidableEq κ]

private noncomputable def coordinate (j : κ) : ℂ →ₗᵢ[ℂ] ℓ²(κ, ℂ) where
  toLinearMap := lp.lsingle (E := fun _ : κ ↦ ℂ) 2 j
  norm_map' c := by
    change ‖lp.lsingle (E := fun _ : κ ↦ ℂ) 2 j c‖ = ‖c‖
    change ‖lp.single (E := fun _ : κ ↦ ℂ) 2 j c‖ = ‖c‖
    exact lp.norm_single (E := fun _ : κ ↦ ℂ) (p := 2) (by norm_num) j c

private theorem orthogonal_coordinates (f : ι → κ) (hf : Function.Injective f) :
    OrthogonalFamily ℂ (fun _ : ι ↦ ℂ) (fun i ↦ coordinate (f i)) := by
  intro i j hij x y
  change ⟪lp.single (E := fun _ : κ ↦ ℂ) 2 (f i) x, lp.single 2 (f j) y⟫_ℂ = 0
  rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (fun h ↦ hij (hf h)),
    inner_zero_right]

/-- Extend a sequence by zero along an injection of its indices. -/
@[no_expose] noncomputable def reindexIsometry (f : ι → κ) (hf : Function.Injective f) :
    ℓ²(ι, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) :=
  (orthogonal_coordinates f hf).linearIsometry

/-- Extending by zero sends each single-coordinate vector to the corresponding coordinate. -/
@[simp] theorem reindexIsometry_single [DecidableEq ι] (f : ι → κ) (hf : Function.Injective f)
    (i : ι) (c : ℂ) :
    reindexIsometry f hf (lp.single 2 i c) = lp.single 2 (f i) c :=
  (orthogonal_coordinates f hf).linearIsometry_apply_single (i := i) c

/-- Bounded maps on a Hilbert sequence space are determined by the unit coordinate vectors. -/
theorem ext_unit_coordinate [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : ℓ²(ι, ℂ) →L[ℂ] E} (h : ∀ i, A (lp.single 2 i 1) = B (lp.single 2 i 1)) :
    A = B := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  ext
  exact h i

/-- Reindexing by a bijection is surjective. -/
theorem reindexIsometry_surjective (e : ι ≃ κ) :
    Function.Surjective (reindexIsometry e e.injective) := by
  classical
  let A := (reindexIsometry e e.injective).toContinuousLinearMap
  let B := (reindexIsometry e.symm e.symm.injective).toContinuousLinearMap
  have h : A.comp B = ContinuousLinearMap.id ℂ _ := by
    apply ext_unit_coordinate
    intro i
    change reindexIsometry e e.injective (reindexIsometry e.symm e.symm.injective
      (lp.single 2 i 1)) = lp.single 2 i 1
    simp
  exact fun v ↦ ⟨B v, DFunLike.congr_fun h v⟩

/-- Matrix entries in the unit coordinate vectors determine a bounded operator. -/
theorem ext_matrix_entries {A B : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)}
    (h : ∀ y z, ⟪lp.single 2 y 1, A (lp.single 2 z 1)⟫_ℂ =
      ⟪lp.single 2 y 1, B (lp.single 2 z 1)⟫_ℂ) : A = B := by
  apply lp.ext_unit_coordinate
  intro z
  apply lp.ext
  funext y
  simpa only [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul] using h y z

end lp
