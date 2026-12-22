/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
import CftAnyons.ForMathlib.CentralizerImage

/-!
# Commutants of the factors of a Hilbert tensor product

On `E ⊗̂ F` the commutant of the operators `a ⊗ 1` consists of the operators `1 ⊗ b`, and
conversely. It is enough to commute with `|x⟩⟨ω| ⊗ 1` for one unit vector `ω` and for `x` in a set
of dense span.
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The operators `a ⊗ 1` and `1 ⊗ b` commute. Part of `module: exponential-algebra-rules.factor` -/
theorem map_one_right_mul_map_one_left (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    HilbertTensor.map a 1 * HilbertTensor.map 1 b =
      HilbertTensor.map 1 b * HilbertTensor.map a 1 :=
  HilbertTensor.ext_tmul fun x y ↦ by simp

/-- A set of operators `a ⊗ 1` that contains `|x⟩⟨ω| ⊗ 1` for a unit vector `ω` and for `x` in a set
of dense span has the commutant `1 ⊗ B(F)`. Part of
`module: exponential-algebra-rules.factor` -/
theorem centralizer_eq_range_right [CompleteSpace F] {X : Set E}
    (hX : Dense (Submodule.span ℂ X : Set E)) {ω : E} (hω : ‖ω‖ = 1)
    {s : Set (E ⊗̂ F →L[ℂ] E ⊗̂ F)} (hs : s ⊆ range fun a ↦ HilbertTensor.map a 1)
    (hs' : ∀ x ∈ X, HilbertTensor.map (rankOne ℂ x ω) 1 ∈ s) :
    s.centralizer = range fun b ↦ HilbertTensor.map 1 b := by
  refine Subset.antisymm (fun A hA ↦ ?_) ?_
  · let j : F →L[ℂ] E ⊗̂ F := tmul ω
    have hadj (z : E) (w : F) : j.adjoint (tmul z w) = ⟪ω, z⟫_ℂ • w := ext_inner_left ℂ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, HilbertTensor.inner_tmul, inner_smul_right]
    have hj (x : E) (ζ : E ⊗̂ F) :
        HilbertTensor.map (rankOne ℂ x ω) 1 ζ = tmul x (j.adjoint ζ) := by
      refine DFunLike.congr_fun (f := HilbertTensor.map (rankOne ℂ x ω) (1 : F →L[ℂ] F))
        (g := (tmul x).comp j.adjoint) (HilbertTensor.ext_tmul fun z w ↦ ?_) ζ
      simp [hadj]
    refine ⟨j.adjoint ∘L A ∘L j, HilbertTensor.ext_tmul fun x y ↦ ?_⟩
    change HilbertTensor.map 1 (j.adjoint ∘L A ∘L j) (tmul x y) = A (tmul x y)
    rw [HilbertTensor.map_tmul, one_apply_eq_self]
    refine DFunLike.congr_fun (ContinuousLinearMap.ext_on hX
      (f := (tmul.flip ((j.adjoint ∘L A ∘L j) y))) (g := A ∘L tmul.flip y) fun x hx ↦ ?_) x
    have h := congr($(hA _ (hs' x hx)) (tmul ω y))
    simp only [mul_apply_eq_comp, hj, hadj] at h
    simpa [j, inner_self_eq_norm_sq_to_K, hω] using h
  · rintro _ ⟨b, rfl⟩ A hA
    obtain ⟨a, rfl⟩ := hs hA
    exact map_one_right_mul_map_one_left a b

/-- A set of operators `1 ⊗ b` that contains `1 ⊗ |y⟩⟨ω|` for a unit vector `ω` and for `y` in a set
of dense span has the commutant `B(E) ⊗ 1`. Part of
`module: exponential-algebra-rules.factor` -/
theorem centralizer_eq_range_left [CompleteSpace E] {Y : Set F}
    (hY : Dense (Submodule.span ℂ Y : Set F)) {ω : F} (hω : ‖ω‖ = 1)
    {s : Set (E ⊗̂ F →L[ℂ] E ⊗̂ F)} (hs : s ⊆ range fun b ↦ HilbertTensor.map 1 b)
    (hs' : ∀ y ∈ Y, HilbertTensor.map 1 (rankOne ℂ y ω) ∈ s) :
    s.centralizer = range fun a ↦ HilbertTensor.map a 1 := by
  let c : (E ⊗̂ F →L[ℂ] E ⊗̂ F) ≃* (F ⊗̂ E →L[ℂ] F ⊗̂ E) :=
    MulEquivClass.toMulEquiv (HilbertTensor.comm (E := E) (F := F)).conjStarAlgEquiv
  have hc (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
      c (HilbertTensor.map a b) = HilbertTensor.map b a := by
    refine HilbertTensor.ext_tmul fun y x ↦ ?_
    change HilbertTensor.comm (HilbertTensor.map a b (HilbertTensor.comm.symm (tmul y x))) = _
    rw [← HilbertTensor.comm_tmul x y, LinearIsometryEquiv.symm_apply_apply]
    simp
  refine c.injective.image_injective ?_
  rw [image_centralizer, ← range_comp, centralizer_eq_range_right hY hω]
  · exact congrArg range (funext fun a ↦ (hc a 1).symm)
  · rintro _ ⟨_, hT, rfl⟩
    obtain ⟨b, rfl⟩ := hs hT
    exact ⟨b, (hc 1 b).symm⟩
  · exact fun y hy ↦ ⟨_, hs' y hy, hc 1 _⟩

end CftAnyons
