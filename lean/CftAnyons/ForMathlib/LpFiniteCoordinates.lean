/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Coordinate Hilbert bases of vector-valued L² -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace lp

namespace MeasureTheory.Lp

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] (μ : Measure α)

private noncomputable def ins (i : ι) : ℂ →L[ℂ] EuclideanSpace ℂ ι :=
  ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i 1)

private theorem ins_apply (i : ι) (c : ℂ) : ins i c = EuclideanSpace.single i c := by
  ext j
  by_cases h : j = i <;> simp [ins, h]

private noncomputable def vec (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) (p : ι × ℤ) :
    Lp (EuclideanSpace ℂ ι) 2 μ :=
  (ins p.1).compLp (b p.2)

private theorem inner_vec (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) (p : ι × ℤ)
    (F : Lp (EuclideanSpace ℂ ι) 2 μ) :
    ⟪vec μ b p, F⟫_ℂ = ⟪b p.2, (PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : ι ↦ ℂ) p.1).compLp F⟫_ℂ := by
  simp only [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ins p.1).coeFn_compLp (b p.2),
    (PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : ι ↦ ℂ) p.1).coeFn_compLp F] with x hx hy
  change ⟪vec μ b p x, F x⟫_ℂ = _
  rw [vec, hx, hy, ins_apply, EuclideanSpace.inner_single_left, RCLike.inner_apply']
  rfl

private theorem eval_vec (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) (q : ι × ℤ) (i : ι) :
    (PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : ι ↦ ℂ) i).compLp (vec μ b q) =
      if i = q.1 then b q.2 else 0 := by
  apply Lp.ext
  filter_upwards [(PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : ι ↦ ℂ) i).coeFn_compLp (vec μ b q),
    (ins q.1).coeFn_compLp (b q.2), Lp.coeFn_zero ℂ 2 μ] with x hx hy hz
  change _ = _ at hx hy
  rw [hx]
  change vec μ b q x i = _
  rw [vec, hy, ins_apply, PiLp.single_apply]
  by_cases h : i = q.1
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact hz.symm

private theorem ortho_vec (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) :
    Orthonormal ℂ (vec (ι := ι) μ b) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [inner_vec, eval_vec]
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, orthonormal_iff_ite.mp b.orthonormal]
    simp [Prod.ext_iff, h]
  · have hpq : p ≠ q := fun H ↦ h (congrArg Prod.fst H)
    simp [h, hpq]

private theorem total_vec (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) :
    (Submodule.span ℂ (Set.range (vec (ι := ι) μ b)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro F hF
  rw [Submodule.mem_bot]
  let P (i : ι) := PiLp.proj 2 (𝕜 := ℂ) (β := fun _ : ι ↦ ℂ) i
  have hzero (i : ι) : (P i).compLp F = 0 := by
    apply b.repr.injective
    apply lp.ext
    funext n
    rw [HilbertBasis.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply,
      ← inner_vec μ b (i, n)]
    exact (Submodule.mem_orthogonal _ F).1 hF _ (Submodule.subset_span ⟨(i, n), rfl⟩)
  apply Lp.ext
  have hcoord : ∀ᵐ x ∂μ, ∀ i, F x i = 0 := by
    rw [ae_all_iff]
    intro i
    have h := (P i).coeFn_compLp F
    rw [hzero i] at h
    filter_upwards [h, Lp.coeFn_zero ℂ 2 μ] with x hx hz
    exact hx.symm.trans hz
  filter_upwards [hcoord, Lp.coeFn_zero (EuclideanSpace ℂ ι) 2 μ] with x hx hz
  rw [hz]
  exact PiLp.ext hx

/-- A scalar Hilbert basis gives a Hilbert basis of Euclidean-valued `L²`
by putting each basis vector in a single coordinate. -/
@[no_expose] noncomputable def vectorBasis (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) :
    HilbertBasis (ι × ℤ) ℂ (Lp (EuclideanSpace ℂ ι) 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (ortho_vec μ b) (total_vec μ b)

/-- The basis vectors of the coordinate Hilbert basis as almost-everywhere functions. -/
theorem coeFn_vectorBasis (b : HilbertBasis ℤ ℂ (Lp ℂ 2 μ)) (p : ι × ℤ) :
    vectorBasis μ b p =ᵐ[μ] fun x ↦ EuclideanSpace.single p.1 (b p.2 x) := by
  unfold vectorBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact ((ins p.1).coeFn_compLp (b p.2)).mono fun x hx ↦ hx.trans (ins_apply _ _)

end MeasureTheory.Lp
