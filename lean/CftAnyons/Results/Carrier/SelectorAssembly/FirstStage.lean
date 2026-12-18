/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Defs.LowBand
public import CftAnyons.ForMathlib.InnerMapIsometry
public import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.ForMathlib.LoewnerForm

/-!
# The first stage of the selector assembly

On the one-mark sector `V`, the kernel vectors `η_j ⊗ v` of the clock form an isometry
`U₁ : ⨁_{j < n} ⋂_k Y_k → V`, `U₁ x = ∑_j η_j ⊗ x_j`. If an operator `T` vanishes on these vectors
and its form is at least `Λ` on the one-mark vectors orthogonal to them, then the compression of
`A₁ T` to `V` vanishes on the range of `U₁` and is at least `A₁ Λ` on its orthogonal complement.

This is a part of `module: selector-assembly`, step ⟨1⟩5.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace CftAnyons.Selector

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e} {q : Q}
  {F₀ M₀ G₀ S : Type*} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀]
  [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : F₀ →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}

/-- The kernel vectors of the clock at the sites `j < n` form an isometry from
`⨁_{j < n} ⋂_k Y_k` into the one-mark sector. -/
theorem exists_kernelIsometry (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀)
    (g₀ : G₀) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ g₀ = i₀ f₀) (V : Submodule ℂ (PiLp 2 F))
    (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1) :
    ∃ U₁ : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)) →ₗᵢ[ℂ] ↥V,
      ∀ x, (U₁ x : PiLp 2 F) = ∑ j, c.kernelVec f₀ g₀ j (x j) := by
  have hmem (x : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k))) :
      ∑ j, c.kernelVec f₀ g₀ j (x j) ∈ V := by
    rw [hV]
    intro w hw
    rw [PiLp.sum_apply] at hw
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    by_contra hne
    refine hj (c.kernelVec_apply_of_forall_ne f₀ g₀ j (x j) fun s hs ↦ hne ?_)
    rw [hs, markCount_clockPathWord]
  refine ⟨LinearIsometry.ofInnerMap (fun x ↦ ⟨_, hmem x⟩) fun x y ↦ ?_, fun _ ↦ rfl⟩
  rw [Submodule.coe_inner, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (by simp),
    c.inner_kernelVec f₀ g₀ hf₀ hg₀]
  · simp [Submodule.coe_inner]
  · rw [c.inner_kernelVec f₀ g₀ hf₀ hg₀]
    simp [hj']

/-- The kernel isometry maps a vector at one site to the kernel vector of that site. -/
theorem kernelIsometry_single (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀)
    (g₀ : G₀) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ g₀ = i₀ f₀) (V : Submodule ℂ (PiLp 2 F))
    (U₁ : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)) →ₗᵢ[ℂ] ↥V)
    (hU₁ : ∀ x, (U₁ x : PiLp 2 F) = ∑ j, c.kernelVec f₀ g₀ j (x j)) (j : Fin n)
    (v : ↥(⨅ k, Y k)) :
    (U₁ (PiLp.single 2 j v) : PiLp 2 F) = c.kernelVec f₀ g₀ j v := by
  have h0 (j' : Fin n) : c.kernelVec f₀ g₀ j' 0 = 0 := by
    rw [← norm_eq_zero, c.norm_kernelVec f₀ g₀ hf₀ hg₀, norm_zero]
  rw [hU₁, Finset.sum_eq_single j (fun j' _ hj' ↦ by rw [PiLp.single_eq_of_ne _ hj', h0])
    (by simp), PiLp.single_eq_same]

variable [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] [FiniteDimensional ℂ S]

/-- The first stage: the compression of `A₁ T` to the one-mark sector `V` vanishes on the range of
the kernel isometry and is at least `A₁ Λ` on its orthogonal complement, so that together with a
perturbation `P` with `4 ‖P‖ < A₁ Λ` it is a low band. -/
theorem lowBand_kernelIsometry (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀)
    (g₀ : G₀) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ g₀ = i₀ f₀) (V : Submodule ℂ (PiLp 2 F))
    (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1)
    (U₁ : PiLp 2 (fun _ : Fin n ↦ ↥(⨅ k, Y k)) →ₗᵢ[ℂ] ↥V)
    (hU₁ : ∀ x, (U₁ x : PiLp 2 F) = ∑ j, c.kernelVec f₀ g₀ j (x j))
    (T : PiLp 2 F →L[ℂ] PiLp 2 F) (hT : IsSelfAdjoint T)
    (hker : ∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (∃ v : Fin n → ↥(⨅ k, Y k), x = ∑ j, c.kernelVec f₀ g₀ j (v j)) → T x = 0)
    (Λ : ℝ) (hgap : ∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (∀ j v, ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ = 0) → Λ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ)
    (A₁ : ℝ) (hA₁ : 0 ≤ A₁) (P : ↥V →L[ℂ] ↥V) (hP : IsSelfAdjoint P) (β₁ : ℝ)
    (hPβ : ‖P‖ ≤ β₁) (h4 : 4 * β₁ < A₁ * Λ) :
    LowBand U₁.toContinuousLinearMap (V.subtypeL† ∘L (A₁ • T) ∘L V.subtypeL) P β₁ (A₁ * Λ) := by
  set U := U₁.toContinuousLinearMap
  set L := V.subtypeL
  have hUU : U† ∘L U = 1 := (norm_map_iff_adjoint_comp_self U).mp fun x ↦ U₁.norm_map x
  have hUleft (x) : (U†) (U x) = x := DFunLike.congr_fun hUU x
  have hone (y : ↥V) : ∀ w, (y : PiLp 2 F) w ≠ 0 → markCount w = 1 := (hV _).mp y.2
  have hTU (x) : T (L (U x)) = 0 :=
    hker _ (hone _) ⟨fun j ↦ x j, hU₁ x⟩
  have hC (x) : (L† ∘L (A₁ • T) ∘L L) (U x) = 0 := by
    simp only [comp_apply, smul_apply, hTU, smul_zero, map_zero]
  have hCsa : IsSelfAdjoint (L† ∘L (A₁ • T) ∘L L) :=
    (isSelfAdjoint_real_smul A₁ hT).adjoint_conj L
  refine ⟨hUU, ?_, ?_, hP, hPβ, h4⟩
  · ext y : 1
    exact hC _
  have hQsa := (isPositive_one_sub_comp_adjoint hUU).isSelfAdjoint
  refine le_of_re_inner_le (isSelfAdjoint_real_smul (A₁ * Λ) hQsa) hCsa fun y ↦ ?_
  set r := y - U ((U†) y) with hr
  have hUr : (U†) r = 0 := by
    rw [hr, map_sub, hUleft, sub_self]
  have hyr : RCLike.re ⟪y, ((A₁ * Λ) • (1 - U ∘L U†)) y⟫_ℂ = A₁ * Λ * ‖(r : PiLp 2 F)‖ ^ 2 := by
    rw [re_inner_real_smul_apply, sub_apply, one_apply_eq_self, comp_apply, ← hr]
    have h1 : ⟪y, r⟫_ℂ = ⟪r, r⟫_ℂ := by
      conv_lhs => rw [show y = U ((U†) y) + r by rw [hr]; abel]
      rw [inner_add_left, ← adjoint_inner_right, hUr, inner_zero_right, zero_add]
    rw [h1, inner_self_eq_norm_sq, Submodule.norm_coe]
  have hyC : RCLike.re ⟪y, (L† ∘L (A₁ • T) ∘L L) y⟫_ℂ =
      A₁ * RCLike.re ⟪(r : PiLp 2 F), T r⟫_ℂ := by
    have hy : y = U ((U†) y) + r := by rw [hr]; abel
    have h1 : ⟪y, (L† ∘L (A₁ • T) ∘L L) y⟫_ℂ = ⟪r, (L† ∘L (A₁ • T) ∘L L) r⟫_ℂ := by
      conv_lhs => rw [hy]
      rw [map_add, hC, zero_add, inner_add_left, ← adjoint_inner_left, hCsa.adjoint_eq, hC,
        inner_zero_left, zero_add]
    rw [h1, comp_apply, adjoint_inner_right, comp_apply, re_inner_real_smul_apply]
    rfl
  rw [hyr, hyC, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hgap _ (hone r) fun j v ↦ ?_) hA₁
  rw [← kernelIsometry_single c f₀ g₀ hf₀ hg₀ V U₁ hU₁, ← Submodule.coe_inner]
  change ⟪U (PiLp.single 2 j v), r⟫_ℂ = 0
  rw [← adjoint_inner_right, hUr, inner_zero_right]

end CftAnyons.Selector
