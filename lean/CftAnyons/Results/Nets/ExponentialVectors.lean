/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExponentialMap
import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.ForMathlib.SpanClosureDense
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential vectors

Every complex Hilbert space has an exponential map. Exponential maps are continuous, their target
is separable if their source is, and a unitary of the source acts on the target by
`e f ↦ e (u f)`, strongly continuously.

The exponential vector of `f` is the sequence of the product vectors `f ⊗ ⋯ ⊗ f / √n!` in the
Hilbert sum of the Hilbert tensor powers.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped InnerProductSpace Topology Nat

namespace CftAnyons

universe u

/-! ### Existence -/

section Existence

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The component of degree `n` of the exponential vector of `f`. -/
private noncomputable def expComponent (f : K) (n : ℕ) : HilbertTensorPow K n :=
  ((√(n ! : ℝ) : ℝ) : ℂ)⁻¹ • HilbertTensorPow.ptmul fun _ ↦ f

private theorem inner_expComponent (f g : K) (n : ℕ) :
    ⟪expComponent f n, expComponent g n⟫_ℂ = ⟪f, g⟫_ℂ ^ n / (n ! : ℂ) := by
  have h : ((√(n ! : ℝ) : ℝ) : ℂ) * ((√(n ! : ℝ) : ℝ) : ℂ) = (n ! : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [expComponent, expComponent, inner_smul_left, inner_smul_right, HilbertTensorPow.inner_ptmul,
    map_inv₀, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, h]
  simp [div_eq_inv_mul]

private theorem hasSum_inner_expComponent (f g : K) :
    HasSum (fun n ↦ ⟪expComponent f n, expComponent g n⟫_ℂ) (Complex.exp ⟪f, g⟫_ℂ) := by
  simp_rw [inner_expComponent, Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp _

private theorem memℓp_expComponent (f : K) : Memℓp (expComponent f) 2 := by
  refine memℓp_gen ?_
  have h := (Complex.hasSum_re (hasSum_inner_expComponent f f)).summable
  refine h.congr fun n ↦ ?_
  simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) (expComponent f n)).symm

/-- Every complex Hilbert space has an exponential map into a complex Hilbert space.
`module: exponential-vectors.exists` -/
theorem exists_isExponential (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (e : K → H), IsExponential e := by
  let v : K → lp (fun n ↦ HilbertTensorPow K n) 2 := fun f ↦ ⟨expComponent f, memℓp_expComponent f⟩
  let S := Submodule.span ℂ (range v)
  have hv (f : K) : v f ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Submodule.subset_span ⟨f, rfl⟩)
  let e : K → S.topologicalClosure := fun f ↦ ⟨v f, hv f⟩
  refine ⟨S.topologicalClosure, inferInstance, inferInstance,
    S.isClosed_topologicalClosure.completeSpace_coe, e, fun f g ↦ ?_, ?_⟩
  · exact (lp.hasSum_inner (v f) (v g)).unique (hasSum_inner_expComponent f g)
  · convert Submodule.dense_span_preimage_topologicalClosure (R := ℂ) (range v)
    ext x
    exact exists_congr fun f ↦ Subtype.ext_iff

end Existence

namespace IsExponential

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {e : K → H}

/-! ### Continuity and separability -/

/-- An exponential map is continuous. `module: exponential-vectors.continuous` -/
theorem continuous (he : IsExponential e) : Continuous e := by
  have h (f g : K) : ‖e f - e g‖ ^ 2 =
      (Complex.exp ⟪f, f⟫_ℂ).re - 2 * (Complex.exp ⟪f, g⟫_ℂ).re + (Complex.exp ⟪g, g⟫_ℂ).re := by
    rw [@norm_sub_sq ℂ, @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ _ _ _ _ (e g)]
    simp only [he.inner_apply, RCLike.re_to_complex]
  refine continuous_iff_continuousAt.2 fun g ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun f ↦ √(‖e f - e g‖ ^ 2) := by
    simp_rw [h]
    fun_prop
  simpa using hc.tendsto g

/-- If the source of an exponential map is separable, so is its target.
`module: exponential-vectors.separable` -/
theorem separableSpace (he : IsExponential e) [SeparableSpace K] : SeparableSpace H := by
  have h := ((isSeparable_range he.continuous).span (R := ℂ)).closure
  rwa [he.dense_span.closure_eq, isSeparable_univ_iff] at h

/-! ### Second quantisation of unitaries -/

/-- Bounded operators that agree on the exponential vectors are equal. -/
private theorem ext_clm (he : IsExponential e) {S T : H →L[ℂ] H} (h : ∀ f, S (e f) = T (e f)) :
    S = T :=
  ContinuousLinearMap.ext_on he.dense_span (by rintro _ ⟨f, rfl⟩; exact h f)

/-- A unitary of the source acts by `e f ↦ e (u f)` on the target of an exponential map. This is
a homomorphism of unitary groups, and it preserves strong continuity.
`module: exponential-vectors.unitary` -/
theorem exists_unitary [CompleteSpace K] [CompleteSpace H] (he : IsExponential e) :
    ∃ Γ : unitary (K →L[ℂ] K) →* unitary (H →L[ℂ] H),
      (∀ u f, (Γ u : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f)) ∧
      ∀ {X : Type*} [TopologicalSpace X] (u : X → unitary (K →L[ℂ] K)),
        (∀ f, Continuous fun x ↦ (u x : K →L[ℂ] K) f) →
        ∀ ξ, Continuous fun x ↦ (Γ (u x) : H →L[ℂ] H) ξ := by
  choose V hV using fun u : unitary (K →L[ℂ] K) ↦
    exists_linearIsometry_of_inner_eq e (fun f ↦ e ((u : K →L[ℂ] K) f)) he.dense_span
      fun f g ↦ by simp only [he.inner_apply, Unitary.inner_map_map]
  let W (u : unitary (K →L[ℂ] K)) : H →L[ℂ] H := (V u).toContinuousLinearMap
  have hW (u : unitary (K →L[ℂ] K)) (f : K) : W u (e f) = e ((u : K →L[ℂ] K) f) := hV u f
  have hone : W 1 = 1 := he.ext_clm fun f ↦ by simp [hW]
  have hmul (u w : unitary (K →L[ℂ] K)) : W (u * w) = W u * W w :=
    he.ext_clm fun f ↦ by simp [hW]
  have hstar (u : unitary (K →L[ℂ] K)) : star (W u) * W u = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 (V u).norm_map
  have hinv (u : unitary (K →L[ℂ] K)) : W u * W u⁻¹ = 1 := by rw [← hmul, mul_inv_cancel, hone]
  refine ⟨{ toFun := fun u ↦ ⟨W u, Unitary.mem_iff.2 ⟨hstar u, ?_⟩⟩
            map_one' := Subtype.ext hone
            map_mul' := fun u w ↦ Subtype.ext (hmul u w) }, hW, fun {X} _ u hu ξ ↦ ?_⟩
  · rw [left_inv_eq_right_inv (hstar u) (hinv u), hinv]
  · have hnorm (u : unitary (K →L[ℂ] K)) : ‖W u‖ ≤ 1 := (V u).norm_toContinuousLinearMap_le
    refine continuous_iff_continuousAt.2 fun x₀ ↦
      ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span (T := fun x ↦ W (u x))
        (S := W (u x₀)) he.dense_span zero_le_two (Eventually.of_forall fun x ↦ ?_) ?_ ξ
    · exact (norm_sub_le _ _).trans (by linarith [hnorm (u x), hnorm (u x₀)])
    · rintro _ ⟨f, rfl⟩
      simp only [hW]
      exact (he.continuous.comp (hu f)).tendsto x₀

end IsExponential

end CftAnyons
