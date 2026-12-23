/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BoundedArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.VonNeumannTensor

/-! # The reflected net and the tensor product of two nets on the circle

The reflection of the circle fixes the points `1` and `-1` of the circle coordinate, that is `0` and
`∞` of the real chart, and reverses the orientation. The reflected net assigns to an arc the algebra
of the reflected arc. The tensor product of two nets assigns to an arc the von Neumann tensor
product of the two algebras of that arc.
-/

@[expose] public section

open Set OnePoint

namespace CftAnyons

/-! ### The reflection of the circle -/

/-- The reflection `x ↦ -x`, `∞ ↦ ∞` of the circle in the real chart. In the circle coordinate it is
complex conjugation, `θ ↦ -θ`. `db: circle-reflection` -/
def circleReflection : OnePoint ℝ ≃ₜ OnePoint ℝ := (Homeomorph.neg ℝ).onePointCongr

/-- The reflection on the real chart. `db: circle-reflection` -/
@[simp] theorem circleReflection_coe (x : ℝ) : circleReflection x = ((-x : ℝ) : OnePoint ℝ) := rfl

/-- The reflection fixes the point at infinity. `db: circle-reflection` -/
@[simp] theorem circleReflection_infty : circleReflection ∞ = ∞ := rfl

/-- The reflection is an involution. `db: circle-reflection` -/
@[simp] theorem circleReflection_circleReflection (p : OnePoint ℝ) :
    circleReflection (circleReflection p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe x => simp

/-- In the circle coordinate the reflection is the inverse, that is complex conjugation.
`db: circle-reflection` -/
theorem netCayley_circleReflection (p : OnePoint ℝ) :
    netCayley (circleReflection p) = (netCayley p)⁻¹ := by
  apply Subtype.ext
  induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    rw [circleReflection_coe, Circle.coe_inv, netCayley_coe, netCayley_coe, inv_div]
    push_cast
    ring_nf

/-- The reflection sends the point at the angle `θ` to the point at the angle `-θ`.
`db: circle-reflection` -/
theorem circleReflection_symm_exp (θ : ℝ) :
    circleReflection (netCayley.symm (Circle.exp θ)) = netCayley.symm (Circle.exp (-θ)) := by
  apply netCayley.injective
  rw [netCayley_circleReflection, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply,
    Circle.exp_neg]

/-- Reflecting an arc twice gives the arc. `db: circle-reflection` -/
@[simp] theorem ProperArc.map_circleReflection_map_circleReflection (I : ProperArc) :
    (I.map circleReflection).map circleReflection = I := by
  apply ProperArc.ext
  rw [ProperArc.coe_map, ProperArc.coe_map, image_image]
  simp

/-! ### The reflected net -/

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The reflected net: the algebra of an arc is the algebra of the reflected arc in the given net.
`db: reflected-net` -/
def CircleNet.reflect (A : CircleNet H) : CircleNet H where
  algebras := ⟨fun I ↦ A.algebras (I.map circleReflection), fun _ _ h ↦
    A.algebras.monotone (image_mono h)⟩
  locality h := A.locality ((disjoint_image_iff circleReflection.injective).mpr h)
  vacuum := A.vacuum
  vacuum_norm := A.vacuum_norm

/-- The algebras of the reflected net. `db: reflected-net` -/
@[simp] theorem CircleNet.reflect_algebras (A : CircleNet H) (I : ProperArc) :
    A.reflect.algebras I = A.algebras (I.map circleReflection) := rfl

/-- The reflected net has the same vacuum. `db: reflected-net` -/
@[simp] theorem CircleNet.reflect_vacuum (A : CircleNet H) : A.reflect.vacuum = A.vacuum := rfl

/-- Reflecting a net twice gives the net. `db: reflected-net` -/
@[simp] theorem CircleNet.reflect_reflect (A : CircleNet H) : A.reflect.reflect = A := by
  have h : A.reflect.reflect.algebras = A.algebras := by
    ext1
    funext I
    exact congrArg A.algebras I.map_circleReflection_map_circleReflection
  cases A
  simpa only [CircleNet.reflect, CircleNet.mk.injEq, and_true] using h

/-! ### The tensor product of two nets -/

/-- The von Neumann tensor product is monotone in both factors.
`db: von-neumann-tensor-product` -/
theorem vonNeumannTensor_mono {M M' : VonNeumannAlgebra H} {N N' : VonNeumannAlgebra K}
    (hM : M ≤ M') (hN : N ≤ N') : vonNeumannTensor M N ≤ vonNeumannTensor M' N' :=
  fun _ hT ↦ mem_vonNeumannTensor_iff.mpr fun C hC hC' ↦
    mem_vonNeumannTensor_iff.mp hT C (fun a ha ↦ hC a (hM ha)) fun b hb ↦ hC' b (hN hb)

/-- If the factors commute, then the von Neumann tensor products commute.
`db: von-neumann-tensor-product` -/
theorem commute_of_mem_vonNeumannTensor {M M' : VonNeumannAlgebra H} {N N' : VonNeumannAlgebra K}
    (hM : ∀ a ∈ M, ∀ c ∈ M', Commute a c) (hN : ∀ b ∈ N, ∀ d ∈ N', Commute b d)
    {S T : H ⊗̂ K →L[ℂ] H ⊗̂ K} (hS : S ∈ vonNeumannTensor M N)
    (hT : T ∈ vonNeumannTensor M' N') : Commute S T := by
  have hmap {a c : H →L[ℂ] H} {b d : K →L[ℂ] K} (h : Commute a c) (h' : Commute b d) :
      Commute (HilbertTensor.map a b) (HilbertTensor.map c d) := by
    change HilbertTensor.map a b ∘L HilbertTensor.map c d =
      HilbertTensor.map c d ∘L HilbertTensor.map a b
    rw [← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
    exact congrArg₂ _ h.eq h'.eq
  refine mem_vonNeumannTensor_iff.mp hT S (fun c hc ↦ ?_) fun d hd ↦ ?_
  · exact mem_vonNeumannTensor_iff.mp hS _ (fun a ha ↦ hmap (hM a ha c hc) (.refl _))
      fun b _ ↦ hmap (.one_left _) (.one_right _)
  · exact mem_vonNeumannTensor_iff.mp hS _ (fun a _ ↦ hmap (.one_right _) (.one_left _))
      fun b hb ↦ hmap (.refl _) (hN b hb d hd)

/-- The tensor product of two nets on the circle: the algebra of an arc is the von Neumann tensor
product of the two algebras of the arc, and the vacuum is the tensor product of the vacua.
`db: tensor-net` -/
noncomputable def CircleNet.tensor (A : CircleNet H) (B : CircleNet K) : CircleNet (H ⊗̂ K) where
  algebras := ⟨fun I ↦ vonNeumannTensor (A.algebras I) (B.algebras I), fun _ _ h ↦
    vonNeumannTensor_mono (A.algebras.monotone h) (B.algebras.monotone h)⟩
  locality h _ hS _ hT := commute_of_mem_vonNeumannTensor (A.locality h) (B.locality h) hS hT
  vacuum := HilbertTensor.tmul A.vacuum B.vacuum
  vacuum_norm := by rw [HilbertTensor.norm_tmul, A.vacuum_norm, B.vacuum_norm, one_mul]

/-- The algebras of the tensor product of two nets. `db: tensor-net` -/
@[simp] theorem CircleNet.tensor_algebras (A : CircleNet H) (B : CircleNet K) (I : ProperArc) :
    (A.tensor B).algebras I = vonNeumannTensor (A.algebras I) (B.algebras I) := rfl

/-- The vacuum of the tensor product of two nets. `db: tensor-net` -/
@[simp] theorem CircleNet.tensor_vacuum (A : CircleNet H) (B : CircleNet K) :
    (A.tensor B).vacuum = HilbertTensor.tmul A.vacuum B.vacuum := rfl

end CftAnyons
