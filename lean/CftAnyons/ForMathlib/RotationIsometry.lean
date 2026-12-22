/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-! # Rotations of the sum of two copies of an inner product space -/

@[expose] public section

/-- Two commuting symmetric operators `C` and `S` with `C² + S² = 1` are the cosine and the sine of
a rotation `(u, v) ↦ (C u - S v, S u + C v)` of the Hilbert sum of two copies of the space. -/
theorem LinearMap.IsSymmetric.exists_rotation {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {C S : E →ₗ[𝕜] E} (hC : C.IsSymmetric) (hS : S.IsSymmetric)
    (hCS : ∀ x, C (S x) = S (C x)) (h1 : ∀ x, C (C x) + S (S x) = x) :
    ∃ Q : WithLp 2 (E × E) ≃ₗᵢ[𝕜] WithLp 2 (E × E),
      ∀ u v, Q (.toLp 2 (u, v)) = .toLp 2 (C u - S v, S u + C v) := by
  let rot (T : E →ₗ[𝕜] E) : WithLp 2 (E × E) →ₗ[𝕜] WithLp 2 (E × E) :=
    (WithLp.linearEquiv 2 𝕜 (E × E)).symm.toLinearMap ∘ₗ
      ((C ∘ₗ .fst 𝕜 E E - T ∘ₗ .snd 𝕜 E E).prod (T ∘ₗ .fst 𝕜 E E + C ∘ₗ .snd 𝕜 E E)) ∘ₗ
      (WithLp.linearEquiv 2 𝕜 (E × E)).toLinearMap
  have hrot (T : E →ₗ[𝕜] E) (u v : E) :
      rot T (.toLp 2 (u, v)) = .toLp 2 (C u - T v, T u + C v) := rfl
  -- The rotation through the opposite angle is the inverse and the adjoint.
  have hinv (x) : rot S (rot (-S) x) = x := by
    obtain ⟨u, v⟩ := x
    simp only [hrot, LinearMap.neg_apply, map_add, map_sub, map_neg, hCS]
    refine congrArg _ (Prod.ext ?_ ?_)
    · linear_combination (norm := module) h1 u
    · linear_combination (norm := module) h1 v
  have hinv' (x) : rot (-S) (rot S x) = x := by
    obtain ⟨u, v⟩ := x
    simp only [hrot, LinearMap.neg_apply, map_add, map_sub, hCS]
    refine congrArg _ (Prod.ext ?_ ?_)
    · linear_combination (norm := module) h1 u
    · linear_combination (norm := module) h1 v
  have hadj (x y : WithLp 2 (E × E)) : inner 𝕜 (rot S x) y = inner 𝕜 x (rot (-S) y) := by
    obtain ⟨u, v⟩ := x
    obtain ⟨u', v'⟩ := y
    simp only [hrot, WithLp.prod_inner_apply, LinearMap.neg_apply, inner_sub_left, inner_add_left,
      inner_sub_right, inner_add_right, inner_neg_right, hC _ _, hS _ _]
    ring
  refine ⟨(LinearEquiv.ofLinearMap (rot S) (rot (-S)) (LinearMap.ext hinv)
    (LinearMap.ext hinv')).isometryOfInner fun x y ↦ ?_, fun u v ↦ rfl⟩
  change inner 𝕜 (rot S x) (rot S y) = _
  rw [hadj, hinv']
