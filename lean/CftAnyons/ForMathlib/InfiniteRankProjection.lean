/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import CftAnyons.ForMathlib.CountableIsometries

/-!
# Projections of infinite rank

A nonzero projection on a separable Hilbert space that commutes with infinitely many isometries with
orthogonal ranges has infinite rank, so its range is the range of an isometry of the whole space.
-/

@[expose] public section

open ContinuousLinearMap TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A nonzero projection `p` on a separable Hilbert space that commutes with infinitely many
isometries with orthogonal ranges fixes the range of some isometry of the whole space. -/
theorem IsStarProjection.exists_isometry_mul_eq [SeparableSpace E] {p : E →L[ℂ] E}
    (hp : IsStarProjection p) (hp₀ : p ≠ 0) {s : ℕ → E →L[ℂ] E}
    (hs : ∀ m n, star (s m) * s n = if m = n then 1 else 0) (hps : ∀ n, Commute p (s n)) :
    ∃ t : E →ₗᵢ[ℂ] E, p * t.toContinuousLinearMap = t.toContinuousLinearMap := by
  let V : Submodule ℂ E := (1 - p).ker
  have hV {x : E} : x ∈ V ↔ p x = x := by
    change (1 - p) x = 0 ↔ _
    rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]
  have : CompleteSpace V := (1 - p).isClosed_ker.completeSpace_coe
  -- `V` has infinite dimension
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hp₀
  have hpx : p (p x) = p x := congr($hp.isIdempotentElem.eq x)
  have hsV (n : ℕ) : s n (p x) ∈ V := hV.2 (by
    rw [← mul_apply_eq_comp, (hps n).eq, mul_apply_eq_comp, hpx])
  have hsi (m n : ℕ) : inner ℂ (s m (p x)) (s n (p x)) =
      if m = n then inner ℂ (p x) (p x) else 0 := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, hs]
    split_ifs <;> simp
  have hVinf : ¬FiniteDimensional ℂ V := fun _ ↦ by
    have hli : LinearIndependent ℂ fun n ↦ (⟨s n (p x), hsV n⟩ : V) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ)
        (fun n h ↦ hx ((inner_self_eq_zero (𝕜 := ℂ)).1 (by
          have := hsi n n
          rw [show s n (p x) = 0 from congrArg Subtype.val h, inner_zero_left, ite_eq_left rfl]
            at this
          exact this.symm)))
        fun m n hmn ↦ (hsi m n).trans (ite_eq_right hmn)
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  -- so it is the range of an isometry
  have := UniformSpace.secondCountable_of_separable E
  obtain ⟨e⟩ := exists_hilbertBasis_nat ℂ V hVinf
  obtain ⟨e₁⟩ := exists_hilbertBasis_nat ℂ E fun _ ↦ hVinf inferInstance
  exact ⟨V.subtypeₗᵢ.comp (e₁.repr.trans e.repr.symm).toLinearIsometry,
    ContinuousLinearMap.ext fun x ↦ hV.1 (Subtype.prop _)⟩
