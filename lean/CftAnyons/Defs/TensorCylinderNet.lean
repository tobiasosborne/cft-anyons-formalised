/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CylinderNet
public import CftAnyons.Defs.TensorNet

/-! # The net on the cylinder of two nets on the circle

The first net sits on the left arcs of the double cones, the second on the right arcs. So the first
factor depends on `a_L = t + x` alone and the second on `a_R = t - x` alone. The time-zero net is
the tensor product of the first net with the reflected second net.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### The right arc of a double cone -/

namespace DoubleCone

private theorem swap_image_cylinderLift (P : Set (ℝ × ℝ)) :
    Prod.swap '' cylinderLift P = cylinderLift (Prod.swap '' P) := by
  have h (k : ℤ) (x : ℝ × ℝ) : (cylinderDeck k x).swap = cylinderDeck (-k) x.swap := by
    simp [cylinderDeck, sub_eq_add_neg]
  simp only [cylinderLift, image_iUnion, image_image, h]
  exact (Equiv.neg ℤ).surjective.iUnion_comp (fun k ↦ (fun x ↦ cylinderDeck k x.swap) '' P)

/-- The double cone with the two light-ray coordinates exchanged. -/
private def swap (O : DoubleCone) : DoubleCone :=
  ⟨Prod.swap '' (O : Set (ℝ × ℝ)), by
    obtain ⟨pR, qR, pL, qL, hR, hR', hL, hL', hO⟩ := O.exists_eq_cylinderLift
    exact ⟨pL, qL, pR, qR, hL, hL', hR, hR', by
      rw [hO, swap_image_cylinderLift, image_swap_prod]⟩⟩

private theorem image_fst_eq (O : DoubleCone) :
    (fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.1)) '' (O : Set (ℝ × ℝ)) = O.swap.leftArc := by
  rw [coe_leftArc]
  change _ = _ '' (Prod.swap '' (O : Set (ℝ × ℝ)))
  rw [image_image]
  rfl

/-- The right arc of a double cone: the image in the circle of its first coordinates `a_R`.
`db: double-cone-right-arc` -/
noncomputable def rightArc (O : DoubleCone) : ProperArc :=
  ⟨(fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.1)) '' (O : Set (ℝ × ℝ)), by
    rw [image_fst_eq]
    exact O.swap.leftArc.property⟩

/-- The underlying set of the right arc. `db: double-cone-right-arc` -/
theorem coe_rightArc (O : DoubleCone) : (O.rightArc : Set (OnePoint ℝ)) =
    (fun x : ℝ × ℝ ↦ netCayley.symm (Circle.exp x.1)) '' (O : Set (ℝ × ℝ)) := rfl

/-- Right arcs are monotone in the double cone. `db: double-cone-right-arc` -/
theorem rightArc_mono : Monotone rightArc := fun _ _ h ↦ image_mono h

/-- The right arc of a time-zero cone is the reflected arc. `db: double-cone-right-arc` -/
@[simp] theorem rightArc_timeZeroCone (I : ProperArc) :
    I.timeZeroCone.rightArc = I.map circleReflection := by
  refine ProperArc.ext (Subset.antisymm ?_ fun p hp ↦ ?_)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, hx _ left_mem_uIcc, ?_⟩
    rw [circleReflection_symm_exp, neg_neg]
  · obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (netCayley q)
    have hθq : netCayley.symm (Circle.exp θ) = q := by rw [hθ, netCayley.symm_apply_apply]
    refine ⟨(-θ, θ), fun η hη ↦ ?_, ?_⟩
    · obtain rfl : η = θ := by simpa using hη
      exact hθq ▸ hq
    · rw [← hθq, circleReflection_symm_exp]

/-- Spacelike double cones have disjoint right arcs. `db: double-cone-right-arc` -/
theorem rightArc_disjoint {O₁ O₂ : DoubleCone}
    (h : (O₁ : Set (ℝ × ℝ)) ⊆ cylinderCausalCompl (O₂ : Set (ℝ × ℝ))) :
    Disjoint (O₁.rightArc : Set (OnePoint ℝ)) (O₂.rightArc : Set (OnePoint ℝ)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (netCayley.symm.injective he)
  -- A deck translate of `y` has the same first coordinate as `x`.
  have hlt := interior_subset (h hx) _ (O₂.cylinderDeck_mem m hy)
  have hzero : x.1 - (cylinderDeck m y).1 = 0 := by
    simp only [cylinderDeck]
    linarith
  rw [hzero, zero_mul] at hlt
  exact hlt.false

/-- If the first factor of a pair of maps lifts a Möbius transformation `g`, the pair moves the
right arc by `g`. `db: double-cone-right-arc` -/
theorem rightArc_image {O O' : DoubleCone} {φR φL : ℝ → ℝ}
    {g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ}
    (hg : ∀ θ, Circle.exp (φR θ) = netCayley (g • netCayley.symm (Circle.exp θ)))
    (h : (O' : Set (ℝ × ℝ)) = Prod.map φR φL '' (O : Set (ℝ × ℝ))) :
    O'.rightArc = g • O.rightArc := by
  apply ProperArc.ext
  simp only [coe_mobius_smul_arc, coe_rightArc, h, image_image, Prod.map_fst, hg,
    Homeomorph.symm_apply_apply]

end DoubleCone

/-! ### The net on the cylinder -/

/-- The net on the cylinder of two nets on the circle: the algebra of a double cone is the von
Neumann tensor product of the algebra of its left arc in the first net and the algebra of its right
arc in the second net. `db: tensor-cylinder-net` -/
noncomputable def CircleNet.tensorCylinderNet (A : CircleNet H) (B : CircleNet K) :
    CylinderNet (H ⊗̂ K) where
  algebras := ⟨fun O ↦ vonNeumannTensor (A.algebras O.leftArc) (B.algebras O.rightArc), fun _ _ h ↦
    vonNeumannTensor_mono (A.algebras.monotone (DoubleCone.leftArc_mono h))
      (B.algebras.monotone (DoubleCone.rightArc_mono h))⟩
  locality h _ hS _ hT := commute_of_mem_vonNeumannTensor
    (A.locality (DoubleCone.leftArc_disjoint h)) (B.locality (DoubleCone.rightArc_disjoint h)) hS hT
  vacuum := HilbertTensor.tmul A.vacuum B.vacuum
  vacuum_norm := by rw [HilbertTensor.norm_tmul, A.vacuum_norm, B.vacuum_norm, one_mul]

/-- The algebras of the net on the cylinder of two nets on the circle.
`db: tensor-cylinder-net` -/
@[simp] theorem CircleNet.tensorCylinderNet_algebras (A : CircleNet H) (B : CircleNet K)
    (O : DoubleCone) : (A.tensorCylinderNet B).algebras O =
      vonNeumannTensor (A.algebras O.leftArc) (B.algebras O.rightArc) := rfl

/-- The time-zero net is the tensor product of the first net with the reflected second net.
`db: tensor-cylinder-net` -/
theorem CircleNet.timeZeroNet_tensorCylinderNet (A : CircleNet H) (B : CircleNet K) :
    (A.tensorCylinderNet B).timeZeroNet = A.tensor B.reflect := by
  have h : (A.tensorCylinderNet B).timeZeroNet.algebras = (A.tensor B.reflect).algebras := by
    ext1
    funext I
    change vonNeumannTensor (A.algebras I.timeZeroCone.leftArc)
      (B.algebras I.timeZeroCone.rightArc) = _
    rw [DoubleCone.leftArc_timeZeroCone, DoubleCone.rightArc_timeZeroCone]
    rfl
  simpa only [CylinderNet.timeZeroNet, CircleNet.tensorCylinderNet, CircleNet.tensor,
    CircleNet.reflect, CircleNet.mk.injEq, and_true] using h

end CftAnyons
