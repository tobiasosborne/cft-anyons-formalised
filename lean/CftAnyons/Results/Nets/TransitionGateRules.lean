/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.TransitionGate
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.TensorSlotExtension
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Gates between two-copy transitions

Gates at one cut compose, take one chart to the other, and are covariant and strongly continuous for
covariant families of unitaries to two copies. The spatial split gives a covariant family that puts
the algebra of a short arc in the first of two copies. Products of gates placed in pairs of slots
inherit all this. Nothing is said about gates that share a slot. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### Two copies -/

omit [CompleteSpace H] in
/-- Gates at one cut compose: from `W` to `W'` and on to `W''` is from `W` to `W''`.
`module: transition-gate-rules.compose` -/
theorem transitionGate_mul (W W' W'' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    transitionGate W' W'' * transitionGate W W' = transitionGate W W'' := by
  apply Subtype.ext
  ext z
  simp [transitionGate_apply]

/-- The gate conjugates one transition into the other, on all operators.
`module: transition-gate-rules.chart` -/
theorem transitionGate_mul_conj (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (a : H →L[ℂ] H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * W.conjStarAlgEquiv a =
      W'.conjStarAlgEquiv a * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  simp [transitionGate_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- The gates of a covariant family of transitions are covariant, with no choice of phases.
`module: transition-gate-rules.covariant` -/
theorem transitionGate_covariant (u : unitary (H →L[ℂ] H)) {W W' Wu Wu' : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ ξ, Wu ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W ξ))
    (h' : ∀ ξ, Wu' ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W' ξ)) :
    (transitionGate Wu Wu' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * HilbertTensor.map (u : H →L[ℂ] H) u =
      HilbertTensor.map (u : H →L[ℂ] H) u * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  obtain ⟨ξ, rfl⟩ := W.surjective z
  change Wu' (Wu.symm (HilbertTensor.map _ _ (W ξ))) = HilbertTensor.map _ _ (W' (W.symm (W ξ)))
  rw [← h, Wu.symm_apply_apply, h', W.symm_apply_apply]

/-- Absorption of a fresh copy: the spatial split gives it, no type III algebra is needed. -/
private theorem exists_absorb {A : CircleNet H} (hS : A.HasSpatialSplit)
    (I₁ I₂ : ProperArc)
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ S : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ A.algebras I₁, S.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  obtain ⟨S, h⟩ := hS I₁ I₂ hd
  exact ⟨S, fun a ha ↦ by simpa using h a ha 1 (one_mem _)⟩

/-- The absorption can be chosen covariant under the rotations, with one choice at `0`.
`module: transition-gate-rules.absorb_family` -/
theorem CircleNet.HasSpatialSplit.exists_absorb_family {A : CircleNet H} (hS : A.HasSpatialSplit)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    ∃ S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H),
      (∀ x, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith)),
        (S x).conjStarAlgEquiv a = HilbertTensor.map a 1) ∧
      ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
        HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ) := by
  obtain ⟨S₀, h₀⟩ := exists_absorb hS
    (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    (.ofTurnIoo (1 / 4) (1 / 2) (by norm_num) (by norm_num)) (by
      rw [ProperArc.closure_ofTurnIoo, ProperArc.closure_ofTurnIoo]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      have := circleTurnPoint_injOn_Ico (0 - 1 / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨hs.1, by linarith [hs.2]⟩ he
      linarith [hs.2, ht.1])
  let RR (x : ℝ) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H),
      HilbertTensor.map_mem_unitary (R x).2 (R x).2⟩
  let S (x : ℝ) : H ≃ₗᵢ[ℂ] H ⊗̂ H :=
    ((Unitary.linearIsometryEquiv (R x)).symm.trans S₀).trans (Unitary.linearIsometryEquiv (RR x))
  have hSR (x : ℝ) (ξ : H) : S x ((R x : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S₀ ξ) := by
    change (RR x).val (S₀ ((Unitary.linearIsometryEquiv (R x)).symm
      (Unitary.linearIsometryEquiv (R x) ξ))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hsurj (x : ℝ) (ξ : H) : ∃ η, (R x : H →L[ℂ] H) η = ξ :=
    (Unitary.linearIsometryEquiv (R x)).surjective ξ
  refine ⟨S, fun x a ha ↦ ?_, fun u x ξ ↦ ?_⟩
  · have hc := hR.covariant x (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    have hI : mobiusRot (2 * Real.pi * x) •
        ProperArc.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num) =
        .ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith) := by
      rw [ProperArc.mobiusRot_smul_ofTurnIoo]
      apply ProperArc.ext
      simp only [ProperArc.coe_ofTurnIoo]
      congr 2 <;> ring
    rw [hI] at hc
    obtain ⟨b, hb, rfl⟩ := hc.symm.subset ha
    ext z
    obtain ⟨ξ, rfl⟩ := (S x).surjective z
    obtain ⟨η, rfl⟩ := hsurj x ξ
    have h₁ := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (h₀ b hb)
    have h₂ : star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = η :=
      congrArg (fun T : H →L[ℂ] H ↦ T η) (Unitary.star_mul_self_of_mem (R x).2)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at h₁ ⊢
    change S x ((R x : H →L[ℂ] H) (b (star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η)))) = _
    rw [h₂, hSR, hSR, h₁]
    have hRs : (R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H) * (R x : H →L[ℂ] H) =
        (R x : H →L[ℂ] H) * b := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem (R x).2, mul_one]
    have := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η))
      (show HilbertTensor.map ((R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H)) 1 *
          HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) =
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) * HilbertTensor.map b 1 from
        HilbertTensor.ext_tmul fun y y' ↦ by
          have := congrArg (fun T : H →L[ℂ] H ↦ T y) hRs
          simp only [mul_apply_eq_comp] at this
          simp [mul_apply_eq_comp, this])
    exact this.symm
  · obtain ⟨η, rfl⟩ := hsurj x ξ
    have hadd : (R u : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = (R (x + u) : H →L[ℂ] H) η := by
      rw [add_comm, hR.map_add]; rfl
    rw [hadd, hSR, hSR]
    refine congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (HilbertTensor.ext_tmul
      (f := HilbertTensor.map (R (x + u) : H →L[ℂ] H) (R (x + u) : H →L[ℂ] H))
      (g := HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) ∘L
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)) fun y y' ↦ ?_)
    rw [add_comm, hR.map_add]
    simp [mul_apply_eq_comp]

/-! ### Strong continuity in the cut -/

private theorem continuous_apply_of_norm_le_one {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {T : X → E →L[ℂ] F}
    (hT : ∀ x, ‖T x‖ ≤ 1) (hc : ∀ z, Continuous fun x ↦ T x z) {v : X → E} (hv : Continuous v) :
    Continuous fun x ↦ T x (v x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ : Filter.Tendsto (fun x ↦ ‖v x - v x₀‖ + ‖T x (v x₀) - T x₀ (v x₀)‖) (nhds x₀)
      (nhds 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((hc (v x₀)).tendsto x₀)
    simpa using a.add b
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h₁
  calc ‖T x (v x) - T x₀ (v x₀)‖ = ‖T x (v x - v x₀) + (T x (v x₀) - T x₀ (v x₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T x (v x - v x₀)‖ + ‖T x (v x₀) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      exact ((T x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT x))

section covariant
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
  {S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
  (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
include hR

omit hR in
private theorem norm_R_le (x : ℝ) : ‖(R x : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv (R x)).norm_map ξ).le

omit hR in
private theorem norm_RR_le (x : ℝ) : ‖HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)‖ ≤ 1 :=
  (HilbertTensor.norm_map_le _ _).trans (by
    simpa using mul_le_mul (norm_R_le x) (norm_R_le x) (norm_nonneg _) zero_le_one)

private theorem R_mul (x : ℝ) (ξ : H) : (R x : H →L[ℂ] H) ((R (-x) : H →L[ℂ] H) ξ) = ξ := by
  have h : R x * R (-x) = 1 := by rw [← hR.map_add, add_neg_cancel, hR.map_zero]
  exact congrArg (fun T : unitary (H →L[ℂ] H) ↦ (T : H →L[ℂ] H) ξ) h

private theorem continuous_RR (z : H ⊗̂ H) :
    Continuous fun x ↦ HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) z := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span HilbertTensor.dense_span_tmul
      zero_le_two (Filter.Eventually.of_forall fun x ↦ ?_) ?_ z
  · linarith [norm_sub_le (HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H))
      (HilbertTensor.map (R x₀ : H →L[ℂ] H) (R x₀ : H →L[ℂ] H)),
      norm_RR_le (R := R) x, norm_RR_le (R := R) x₀]
  · rintro _ ⟨a, b, rfl⟩
    simp only [HilbertTensor.map_tmul]
    exact (((HilbertTensor.tmul (E := H) (F := H)).continuous.comp (hR.continuous a)).clm_apply
      (hR.continuous b)).tendsto x₀

include hS

/-- A covariant family is given by its member at `0`. -/
private theorem covariant_apply (x : ℝ) (ξ : H) : S x ξ =
    HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S 0 ((R (-x) : H →L[ℂ] H) ξ)) := by
  rw [← hS, zero_add, R_mul hR]

/-- A covariant family has period one. -/
theorem covariant_periodic (x : ℝ) : S (x + 1) = S x := by
  ext ξ
  have := hS 1 x ξ
  rw [hR.map_one] at this
  simpa using this

/-- A covariant family is strongly continuous. No measurable choice is involved. -/
private theorem continuous_covariant (ξ : H) : Continuous fun x ↦ S x ξ := by
  simp only [covariant_apply hR hS _ ξ]
  exact continuous_apply_of_norm_le_one (norm_RR_le) (continuous_RR hR)
    ((S 0).continuous.comp ((hR.continuous ξ).comp continuous_neg))

/-- The inverses of a covariant family are strongly continuous. -/
private theorem continuous_covariant_symm (z : H ⊗̂ H) : Continuous fun x ↦ (S x).symm z := by
  have h (x : ℝ) : (S x).symm z = (R x : H →L[ℂ] H) ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z)) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    have h₁ := hS x 0 ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z))
    rw [zero_add, LinearIsometryEquiv.apply_symm_apply] at h₁
    rw [h₁]
    have h₂ : HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) ∘L
        HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) = 1 :=
      HilbertTensor.ext_tmul fun a b ↦ by simp [R_mul hR]
    exact (congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T z) h₂).symm
  simp only [h]
  exact continuous_apply_of_norm_le_one (norm_R_le) (fun ξ ↦ hR.continuous ξ)
    ((S 0).symm.continuous.comp ((continuous_RR hR z).comp continuous_neg))

end covariant

/-- The gate from one covariant family to another is strongly continuous in both cuts.
`module: transition-gate-rules.continuous` -/
theorem continuous_transitionGate {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (hR : A.IsRotationCovariant R) {S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ)) {S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ)) (z : H ⊗̂ H) :
    Continuous fun p : ℝ × ℝ ↦ (transitionGate (S p.1) (S' p.2)).val z :=
  continuous_apply_of_norm_le_one (T := fun p : ℝ × ℝ ↦
      ((S' p.2).toContinuousLinearEquiv : H →L[ℂ] H ⊗̂ H))
    (fun p ↦ (S' p.2).toLinearIsometry.norm_toContinuousLinearMap_le)
    (fun ξ ↦ (continuous_covariant hR hS' ξ).comp continuous_snd)
    ((continuous_covariant_symm hR hS z).comp continuous_fst)

/-! ### Products of placed gates -/

private theorem placeGate_mem {i j : Fin n} (h : i ≠ j) (V V' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    placePair i j h (transitionGate V V').val ∈
      unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  Unitary.map_mem _ (transitionGate V V').2

private theorem norm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a : K →L[ℂ] K} (ha : a ∈ unitary (K →L[ℂ] K)) : ‖a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv ⟨a, ha⟩).norm_map ξ).le

/-- A product of placed gates is unitary. `module: transition-gate-rules.products_unitary` -/
theorem prod_gates_mem_unitary {ι : Type*} {p q : ι → Fin n} (hpq : ∀ i, p i ≠ q i)
    (V V' : ι → H ≃ₗᵢ[ℂ] H ⊗̂ H) (l : List ι) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (V i) (V' i)).val).prod ∈
      unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  Submonoid.list_prod_mem _ fun b hb ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact placeGate_mem _ _ _

/-- If a unitary `u` carries the transitions `V, V'` to `Vu, Vu'`, its tensor power carries every
product of placed gates to the product of the new gates.
`module: transition-gate-rules.products_covariant` -/
theorem prod_gates_covariant {ι : Type*} {p q : ι → Fin n} (hpq : ∀ i, p i ≠ q i)
    (u : unitary (H →L[ℂ] H)) {V V' Vu Vu' : ι → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i ξ, Vu i ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (V i ξ))
    (h' : ∀ i ξ, Vu' i ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (V' i ξ)) (l : List ι) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (Vu i) (Vu' i)).val).prod *
        HilbertTensorPow.map n (u : H →L[ℂ] H) =
      HilbertTensorPow.map n (u : H →L[ℂ] H) *
        (l.map fun i ↦ placePair (p i) (q i) (hpq i) (transitionGate (V i) (V' i)).val).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc,
      placePair_mul_map _ (transitionGate_covariant u (h i) (h' i)), mul_assoc]

/-- A product of placed gates is strongly continuous in a parameter in which every gate is.
`module: transition-gate-rules.products_continuous` -/
theorem continuous_prod_gates {ι : Type*} {p q : ι → Fin n} (hpq : ∀ i, p i ≠ q i)
    {X : Type*} [TopologicalSpace X] {V V' : X → ι → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hc : ∀ i z, Continuous fun s ↦ (transitionGate (V s i) (V' s i)).val z) (l : List ι)
    (z : HilbertTensorPow H n) : Continuous fun s ↦
      (l.map fun i ↦ placePair (p i) (q i) (hpq i)
        (transitionGate (V s i) (V' s i)).val).prod z := by
  induction l with
  | nil => simpa using continuous_const
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hm (s : X) := placeGate_mem (n := n) (hpq i) (V s i) (V' s i)
    refine continuous_apply_of_norm_le_one (T := fun s ↦ placePair (p i) (q i) (hpq i)
      (transitionGate (V s i) (V' s i)).val) (fun s ↦ norm_le_one (hm s)) (fun w ↦ ?_) ih
    refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    exact (isNormalOn_placePair (E := H) _ _ (hpq i)).tendsto_apply (r := 1)
      (a := fun s ↦ (transitionGate (V s i) (V' s i)).val)
      (b := (transitionGate (V s₀ i) (V' s₀ i)).val)
      (Filter.Eventually.of_forall fun s ↦ ⟨mem_univ _, norm_le_one (transitionGate _ _).2⟩)
      ⟨mem_univ _, norm_le_one (transitionGate _ _).2⟩ (fun ξ ↦ (hc i ξ).tendsto s₀) w

end CftAnyons
