/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorNet
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.Results.Nets.TensorCommutation

/-! # Rules for the tensor product of two nets on the circle

Haag duality, strong additivity and rotation covariance pass to the tensor product of two nets. The
algebra of two arcs and its dual are the tensor products of those of the factors.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped CftAnyons

namespace CftAnyons

open HilbertTensor (tmul)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Families of tensor products -/

/-- An operator commutes with `a ⊗ 1` if and only if its slices in the first factor commute with
`a`. -/
private theorem commute_map_one_right_iff {C : H ⊗̂ K →L[ℂ] H ⊗̂ K} {a : H →L[ℂ] H} :
    Commute (HilbertTensor.map a 1) C ↔
      ∀ y z : K, Commute a (adjoint (tmul.flip z) ∘L C ∘L tmul.flip y) := by
  have hl (y z : K) (x x' : H) : inner ℂ x' ((a * (adjoint (tmul.flip z) ∘L C ∘L tmul.flip y)) x) =
      inner ℂ (tmul x' z) (HilbertTensor.map a 1 (C (tmul x y))) := by
    rw [mul_apply_eq_comp, ← adjoint_inner_left, comp_apply, adjoint_inner_right,
      ← adjoint_inner_left (HilbertTensor.map a 1), HilbertTensor.adjoint_map,
      HilbertTensor.map_tmul, ← star_eq_adjoint (1 : _ →L[ℂ] _), star_one]
    simp
  have hr (y z : K) (x x' : H) : inner ℂ x' (((adjoint (tmul.flip z) ∘L C ∘L tmul.flip y) * a) x) =
      inner ℂ (tmul x' z) (C (HilbertTensor.map a 1 (tmul x y))) := by
    rw [mul_apply_eq_comp, comp_apply, adjoint_inner_right, HilbertTensor.map_tmul]
    simp
  refine ⟨fun h y z ↦ ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun x' ↦ ?_, fun h ↦
    HilbertTensor.ext_tmul fun x y ↦ HilbertTensor.ext_inner_left fun x' z ↦ ?_⟩
  · rw [hl, hr]
    exact congrArg _ (DFunLike.congr_fun h.eq (tmul x y))
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hl, ← hr, (h y z).eq]

/-- An operator commutes with `1 ⊗ b` if and only if its slices in the second factor commute with
`b`. -/
private theorem commute_map_one_left_iff {C : H ⊗̂ K →L[ℂ] H ⊗̂ K} {b : K →L[ℂ] K} :
    Commute (HilbertTensor.map 1 b) C ↔
      ∀ x z : H, Commute b (adjoint (tmul z) ∘L C ∘L tmul x) := by
  have hl (x z : H) (y y' : K) : inner ℂ y' ((b * (adjoint (tmul z) ∘L C ∘L tmul x)) y) =
      inner ℂ (tmul z y') (HilbertTensor.map 1 b (C (tmul x y))) := by
    rw [mul_apply_eq_comp, ← adjoint_inner_left, comp_apply, adjoint_inner_right,
      ← adjoint_inner_left (HilbertTensor.map 1 b), HilbertTensor.adjoint_map,
      HilbertTensor.map_tmul, ← star_eq_adjoint (1 : _ →L[ℂ] _), star_one]
    simp
  have hr (x z : H) (y y' : K) : inner ℂ y' (((adjoint (tmul z) ∘L C ∘L tmul x) * b) y) =
      inner ℂ (tmul z y') (C (HilbertTensor.map 1 b (tmul x y))) := by
    rw [mul_apply_eq_comp, comp_apply, adjoint_inner_right, HilbertTensor.map_tmul]
    simp
  refine ⟨fun h x z ↦ ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun y' ↦ ?_, fun h ↦
    HilbertTensor.ext_tmul fun x y ↦ HilbertTensor.ext_inner_left fun z y' ↦ ?_⟩
  · rw [hl, hr]
    exact congrArg _ (DFunLike.congr_fun h.eq (tmul x y))
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hl, ← hr, (h x z).eq]

/-- If `s` generates `M` and `t` generates `N`, then an operator that commutes with `a ⊗ 1` for
`a ∈ s` and with `1 ⊗ b` for `b ∈ t` commutes with the tensor product of `M` and `N`. -/
private theorem commute_of_forall_generators {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {s : Set (H →L[ℂ] H)} {t : Set (K →L[ℂ] K)}
    (hM : (M : Set (H →L[ℂ] H)) ⊆ s.centralizer.centralizer)
    (hN : (N : Set (K →L[ℂ] K)) ⊆ t.centralizer.centralizer) {C T : H ⊗̂ K →L[ℂ] H ⊗̂ K}
    (hs : ∀ a ∈ s, Commute (HilbertTensor.map a 1) C)
    (ht : ∀ b ∈ t, Commute (HilbertTensor.map 1 b) C) (hT : T ∈ vonNeumannTensor M N) :
    Commute C T :=
  mem_vonNeumannTensor_iff.mp hT C
    (fun _ ha ↦ commute_map_one_right_iff.mpr fun y z ↦ .symm <| hM ha _ fun c hc ↦
      (commute_map_one_right_iff.mp (hs c hc) y z).eq)
    fun _ hb ↦ commute_map_one_left_iff.mpr fun x z ↦ .symm <| hN hb _ fun c hc ↦
      (commute_map_one_left_iff.mp (ht c hc) x z).eq

/-! ### The algebra of two arcs and its dual -/

/-- The algebra of two arcs in the tensor product of two nets is the tensor product of the algebras
of the two arcs. `module: tensor-net.two_arc_algebra` -/
theorem CircleNet.twoArcAlgebra_tensor (A : CircleNet H) (B : CircleNet K) (I₁ I₂ : ProperArc) :
    (A.tensor B).twoArcAlgebra I₁ I₂ =
      vonNeumannTensor (A.twoArcAlgebra I₁ I₂) (B.twoArcAlgebra I₁ I₂) := by
  refine le_antisymm (fun T hT ↦ ?_) fun T hT ↦ ?_
  · rw [← VonNeumannAlgebra.commutant_commutant (vonNeumannTensor _ _),
      VonNeumannAlgebra.mem_commutant_iff]
    rw [← SetLike.mem_coe, coe_twoArcAlgebra] at hT
    refine fun C hC ↦ hT C fun S hS ↦ VonNeumannAlgebra.mem_commutant_iff.mp hC S ?_
    exact hS.elim
      (vonNeumannTensor_mono (A.left_le_twoArcAlgebra I₁ I₂) (B.left_le_twoArcAlgebra I₁ I₂) ·)
      (vonNeumannTensor_mono (A.right_le_twoArcAlgebra I₁ I₂) (B.right_le_twoArcAlgebra I₁ I₂) ·)
  · rw [← SetLike.mem_coe, coe_twoArcAlgebra]
    refine fun C hC ↦ commute_of_forall_generators (A.coe_twoArcAlgebra I₁ I₂).subset
      (B.coe_twoArcAlgebra I₁ I₂).subset ?_ ?_ hT
    · rintro a (ha | ha)
      · exact hC _ (.inl (map_one_right_mem_vonNeumannTensor _ ha))
      · exact hC _ (.inr (map_one_right_mem_vonNeumannTensor _ ha))
    · rintro b (hb | hb)
      · exact hC _ (.inl (map_one_left_mem_vonNeumannTensor _ hb))
      · exact hC _ (.inr (map_one_left_mem_vonNeumannTensor _ hb))

/-- The algebra of a bounded arc that misses two arcs lies in the commutant of their dual. -/
private theorem algebras_le_commutant_twoArcDual (A : CircleNet H) {I₁ I₂ J : ProperArc}
    (hJ : J.IsBounded) (h₁ : Disjoint (J : Set (OnePoint ℝ)) I₁)
    (h₂ : Disjoint (J : Set (OnePoint ℝ)) I₂) :
    A.algebras J ≤ (A.twoArcDual I₁ I₂).commutant := fun a ha ↦
  VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hx ↦
    (CircleNet.mem_twoArcDual_iff.mp hx J hJ h₁ h₂ a ha).symm.eq

/-- The algebras of the bounded arcs that miss two arcs generate the commutant of their dual. -/
private theorem commutant_twoArcDual_subset (A : CircleNet H) (I₁ I₂ : ProperArc) :
    ((A.twoArcDual I₁ I₂).commutant : Set (H →L[ℂ] H)) ⊆
      Set.centralizer (Set.centralizer {a | ∃ J : ProperArc, J.IsBounded ∧
        Disjoint (J : Set (OnePoint ℝ)) I₁ ∧ Disjoint (J : Set (OnePoint ℝ)) I₂ ∧
          a ∈ A.algebras J}) := by
  rw [VonNeumannAlgebra.coe_commutant]
  exact Set.centralizer_subset fun x hx ↦ CircleNet.mem_twoArcDual_iff.mpr
    fun J hJ h₁ h₂ a ha ↦ hx a ⟨J, hJ, h₁, h₂, ha⟩

/-- The dual algebra of two arcs in the tensor product of two nets is the tensor product of the
dual algebras of the two arcs. `module: tensor-net.two_arc_dual` -/
theorem CircleNet.twoArcDual_tensor (A : CircleNet H) (B : CircleNet K) (I₁ I₂ : ProperArc) :
    (A.tensor B).twoArcDual I₁ I₂ =
      vonNeumannTensor (A.twoArcDual I₁ I₂) (B.twoArcDual I₁ I₂) := by
  rw [← (A.twoArcDual I₁ I₂).commutant_commutant, ← (B.twoArcDual I₁ I₂).commutant_commutant,
    ← commutant_vonNeumannTensor]
  refine SetLike.ext fun T ↦ mem_twoArcDual_iff.trans
    ⟨fun h ↦ VonNeumannAlgebra.mem_commutant_iff.mpr fun S hS ↦ ?_, fun h J hJ h₁ h₂ S hS ↦ ?_⟩
  · refine (commute_of_forall_generators (commutant_twoArcDual_subset A I₁ I₂)
      (commutant_twoArcDual_subset B I₁ I₂) ?_ ?_ hS).symm.eq
    · rintro a ⟨J, hJ, h₁, h₂, ha⟩
      exact h J hJ h₁ h₂ _ (map_one_right_mem_vonNeumannTensor _ ha)
    · rintro b ⟨J, hJ, h₁, h₂, hb⟩
      exact h J hJ h₁ h₂ _ (map_one_left_mem_vonNeumannTensor _ hb)
  · exact VonNeumannAlgebra.mem_commutant_iff.mp h S (vonNeumannTensor_mono
      (algebras_le_commutant_twoArcDual A hJ h₁ h₂)
      (algebras_le_commutant_twoArcDual B hJ h₁ h₂) hS)

/-! ### Haag duality, strong additivity and rotations -/

/-- The tensor product of two Haag dual nets is Haag dual. `module: tensor-net.haag` -/
theorem CircleNet.IsHaagDual.tensor {A : CircleNet H} {B : CircleNet K} (hA : A.IsHaagDual)
    (hB : B.IsHaagDual) : (A.tensor B).IsHaagDual := fun I ↦ by
  rw [tensor_algebras, tensor_algebras, commutant_vonNeumannTensor, hA I, hB I]

/-- The tensor product of two strongly additive nets is strongly additive.
`module: tensor-net.additive` -/
theorem CircleNet.IsStronglyAdditive.tensor {A : CircleNet H} {B : CircleNet K}
    (hA : A.IsStronglyAdditive) (hB : B.IsStronglyAdditive) : (A.tensor B).IsStronglyAdditive := by
  intro I I₁ I₂ p hp hI
  have h₁ : A.algebras I = A.twoArcAlgebra I₁ I₂ :=
    SetLike.coe_injective ((hA I I₁ I₂ p hp hI).trans (A.coe_twoArcAlgebra I₁ I₂).symm)
  have h₂ : B.algebras I = B.twoArcAlgebra I₁ I₂ :=
    SetLike.coe_injective ((hB I I₁ I₂ p hp hI).trans (B.coe_twoArcAlgebra I₁ I₂).symm)
  rw [tensor_algebras, h₁, h₂, ← twoArcAlgebra_tensor, coe_twoArcAlgebra]

/-- If conjugation by `u` maps `M` onto `M'`, then conjugation by `u*` maps `M'` into `M`. -/
private theorem star_conj_mem {M M' : VonNeumannAlgebra H} {u : unitary (H →L[ℂ] H)}
    (h : (fun T : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H)) ''
      (M : Set (H →L[ℂ] H)) = M') :
    ∀ a ∈ M', ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * a *
      star ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ∈ M := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := h.superset ha
  have hu := Unitary.coe_star_mul_self u
  rw [Unitary.coe_star, star_star]
  simp only [mul_assoc, hu, mul_one]
  rwa [← mul_assoc, hu, one_mul]

/-- A family of operators that is continuous on each vector of a set is so on its span. -/
private theorem continuous_apply_of_mem_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : ℝ → E →L[ℂ] E} {s : Set E}
    (h : ∀ ζ ∈ s, Continuous fun x ↦ T x ζ) {ζ : E} (hζ : ζ ∈ Submodule.span ℂ s) :
    Continuous fun x ↦ T x ζ := by
  induction hζ using Submodule.span_induction with
  | mem ζ hζ => exact h ζ hζ
  | zero => simpa only [map_zero] using continuous_const
  | add ζ ζ' _ _ h h' => exact (h.add h').congr fun x ↦ ((T x).map_add ζ ζ').symm
  | smul z ζ _ h => exact (h.const_smul z).congr fun x ↦ ((T x).map_smul z ζ).symm

omit [CompleteSpace H] [CompleteSpace K] in
/-- A tensor product of continuous families of vectors is continuous. -/
private theorem continuous_tmul {f : ℝ → H} {g : ℝ → K} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ tmul (f x) (g x) :=
  ((tmul (E := H) (F := K)).continuous.comp hf).clm_apply hg

/-- Tensor products of strongly continuous families of unitaries are strongly continuous. -/
private theorem continuous_tensor_apply {R : ℝ → unitary (H →L[ℂ] H)}
    {S : ℝ → unitary (K →L[ℂ] K)} {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)}
    (hR : ∀ ξ, Continuous fun x ↦ (R x : H →L[ℂ] H) ξ)
    (hS : ∀ η, Continuous fun x ↦ (S x : K →L[ℂ] K) η)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x))
    (ζ : H ⊗̂ K) : Continuous fun x ↦ (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) ζ := by
  refine LinearIsometryEquiv.continuous_apply_of_dense
    (U := fun x ↦ Unitary.linearIsometryEquiv (T x)) HilbertTensor.dense_span_tmul
    (fun ζ hζ ↦ continuous_apply_of_mem_span (T := fun x ↦ (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K)) ?_ hζ) ζ
  rintro _ ⟨ξ, η, rfl⟩
  refine (continuous_tmul (hR ξ) (hS η)).congr fun x ↦ ?_
  rw [hT, HilbertTensor.map_tmul]

/-- The tensor products of the rotations of two nets are rotations of the tensor product of the
nets. `module: tensor-net.rotation` -/
theorem CircleNet.IsRotationCovariant.tensor {A : CircleNet H} {B : CircleNet K}
    {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)}
    {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} (hR : A.IsRotationCovariant R)
    (hS : B.IsRotationCovariant S)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    (A.tensor B).IsRotationCovariant T where
  map_zero := Subtype.ext (by simp [hT, hR.map_zero, hS.map_zero])
  map_add x y := Subtype.ext (by
    rw [Submonoid.coe_mul, hT, hT, hT, hR.map_add, hS.map_add]
    exact HilbertTensor.map_comp _ _ _ _)
  map_one := Subtype.ext (by simp [hT, hR.map_one, hS.map_one])
  continuous := continuous_tensor_apply hR.continuous hS.continuous hT
  vacuum x := by rw [hT, tensor_vacuum, HilbertTensor.map_tmul, hR.vacuum, hS.vacuum]
  covariant x I := by
    refine Subset.antisymm (image_subset_iff.mpr fun X hX ↦ ?_) fun X hX ↦ ?_
    · rw [mem_preimage, hT]
      exact conj_mem_vonNeumannTensor (R x) (S x)
        (fun a ha ↦ (hR.covariant x I).subset (mem_image_of_mem _ ha))
        (fun b hb ↦ (hS.covariant x I).subset (mem_image_of_mem _ hb)) hX
    · refine ⟨star (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) * X * T x, ?_, ?_⟩
      · have h := conj_mem_vonNeumannTensor (star (R x)) (star (S x))
          (star_conj_mem (hR.covariant x I)) (star_conj_mem (hS.covariant x I)) hX
        rwa [Unitary.coe_star, Unitary.coe_star, ← HilbertTensor.star_map, ← hT, star_star] at h
      · have h := Unitary.mul_star_self_of_mem (T x).2
        simp only [mul_assoc, h, mul_one]
        rw [← mul_assoc, h, one_mul]

end CftAnyons
