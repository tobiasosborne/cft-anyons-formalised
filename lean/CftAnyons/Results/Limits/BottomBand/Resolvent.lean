/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The resolvent of a perturbed matrix as a power series

The two inputs of `module: bottom-band` on resolvents. First, the resolvent of `D` exists on the
circle `|w| = g / 2` and has norm at most `2 / g` there, if `D` vanishes on the range of an isometry
`J` and is at least `g` on its complement. Second, the resolvent of `D + t V + t ^ 2 W` is a power
series in `t`, with coefficients bounded uniformly on the circle.
-/

@[expose] public section

open ContinuousLinearMap Finset
open scoped InnerProductSpace

namespace CftAnyons.BottomBand

section Free

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The part of `y` off the range of `J`, and the action of `D` on it. -/
theorem sub_apply_mem_orthogonal (J : X →ₗᵢ[ℂ] E) (y : E) :
    y - J (adjoint J.toContinuousLinearMap y) ∈ (LinearMap.range J.toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, rfl⟩
  have h : ⟪J x, y⟫_ℂ = ⟪x, adjoint J.toContinuousLinearMap y⟫_ℂ :=
    (adjoint_inner_right J.toContinuousLinearMap x y).symm
  change ⟪J x, _⟫_ℂ = 0
  rw [inner_sub_right, J.inner_map_map, h, sub_self]

/-- A self-adjoint operator that vanishes on the range of `J` maps into its complement. -/
theorem adjoint_comp_eq_zero {D : E →L[ℂ] E} (hD : IsSelfAdjoint D) {J : X →L[ℂ] E}
    (hJ : D ∘L J = 0) : adjoint J ∘L D = 0 := by
  have h := congr(adjoint $hJ)
  rwa [adjoint_comp, hD.adjoint_eq, map_zero] at h

/-- The free resolvent. On the circle `|w| = g / 2` the operator `w - D` is bounded below by
`g / 2`. -/
theorem norm_le_norm_smul_one_sub_apply {D : E →L[ℂ] E} (hD : IsSelfAdjoint D) (J : X →ₗᵢ[ℂ] E)
    (hJ : D ∘L J.toContinuousLinearMap = 0) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    {w : ℂ} (hw : ‖w‖ = g / 2) (y : E) : g / 2 * ‖y‖ ≤ ‖(w • 1 - D) y‖ := by
  set J' := J.toContinuousLinearMap
  set x := adjoint J' y
  set y' := y - J x
  have hy' : y' ∈ (LinearMap.range J.toLinearMap)ᗮ := sub_apply_mem_orthogonal J y
  have hJx (x : X) : D (J x) = 0 := congr($hJ x)
  have horth (z : E) : ⟪J x, D z⟫_ℂ = 0 := by
    rw [← hD.isSymmetric.apply_clm, hJx, inner_zero_left]
  have hJy : ⟪J x, y'⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hy' _ ⟨x, rfl⟩
  have hsplit : (w • 1 - D) y = w • J x + (w • y' - D y') := by
    have : y = J x + y' := by simp [y']
    conv_lhs => rw [this]
    simp only [sub_apply, smul_apply, one_apply_eq_self, map_add, hJx]
    abel
  have h1 : ‖y‖ ^ 2 = ‖J x‖ ^ 2 + ‖y'‖ ^ 2 := by
    have : y = J x + y' := by simp [y']
    conv_lhs => rw [this]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hJy
  have h2 : ‖(w • 1 - D) y‖ ^ 2 = ‖w • J x‖ ^ 2 + ‖w • y' - D y'‖ ^ 2 := by
    rw [hsplit]
    have : ⟪w • J x, w • y' - D y'⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hJy, horth, mul_zero, sub_zero,
        mul_zero]
    simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ this
  have h3 : g / 2 * ‖y'‖ ≤ ‖w • y' - D y'‖ := by
    rcases (norm_nonneg y').eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    have ha : g / 2 * ‖y'‖ ^ 2 ≤ (⟪y', D y' - w • y'⟫_ℂ).re := by
      have hre : (⟪y', w • y'⟫_ℂ).re ≤ g / 2 * ‖y'‖ ^ 2 := by
        calc (⟪y', w • y'⟫_ℂ).re ≤ ‖⟪y', w • y'⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖y'‖ * ‖w • y'‖ := norm_inner_le_norm _ _
          _ = g / 2 * ‖y'‖ ^ 2 := by rw [norm_smul, hw]; ring
      rw [inner_sub_right, Complex.sub_re]
      linarith [hgap y' hy']
    have hb : (⟪y', D y' - w • y'⟫_ℂ).re ≤ ‖y'‖ * ‖w • y' - D y'‖ := by
      rw [norm_sub_rev (w • y')]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    refine le_of_mul_le_mul_left ?_ h0
    linarith
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, h1, h2, norm_smul, hw]
  nlinarith [pow_le_pow_left₀ (by positivity) h3 2]

/-- **The free resolvent** on the circle `|w| = g / 2`: it exists, has norm at most `2 / g`, and is
`w⁻¹` on the range of `J`. -/
theorem free_resolvent [FiniteDimensional ℂ E] {D : E →L[ℂ] E} (hD : IsSelfAdjoint D)
    (J : X →ₗᵢ[ℂ] E) (hJ : D ∘L J.toContinuousLinearMap = 0) {g : ℝ} (hg : 0 < g)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    {w : ℂ} (hw : ‖w‖ = g / 2) :
    IsUnit (w • 1 - D) ∧ ‖Ring.inverse (w • 1 - D)‖ ≤ 2 / g ∧
      Ring.inverse (w • 1 - D) ∘L J.toContinuousLinearMap = w⁻¹ • J.toContinuousLinearMap ∧
      adjoint J.toContinuousLinearMap ∘L Ring.inverse (w • 1 - D) =
        w⁻¹ • adjoint J.toContinuousLinearMap := by
  have hlow := norm_le_norm_smul_one_sub_apply hD J hJ hg hgap hw
  have hinj : Function.Injective (w • 1 - D : E →L[ℂ] E).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy ↦ ?_
    have h := hlow y
    rw [show (w • 1 - D) y = 0 from hy, norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity))
  have hu : IsUnit (w • 1 - D) := by
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hw0 : w ≠ 0 := by
    rw [← norm_pos_iff, hw]
    positivity
  have hl := Ring.inverse_mul_cancel _ hu
  have hr := Ring.mul_inverse_cancel _ hu
  refine ⟨hu, opNorm_le_bound _ (by positivity) fun y ↦ ?_, ?_, ?_⟩
  · have h := hlow (Ring.inverse (w • 1 - D) y)
    rw [← mul_apply_eq_comp, hr, one_apply_eq_self] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    linarith
  · have h : (w • 1 - D) ∘L J.toContinuousLinearMap = w • J.toContinuousLinearMap := by
      rw [sub_comp, hJ, sub_zero, smul_comp, one_def, id_comp]
    rw [eq_inv_smul_iff₀ hw0, ← comp_smul, ← h, ← comp_assoc, ← ContinuousLinearMap.mul_def, hl,
      one_def, id_comp]
  · have h : adjoint J.toContinuousLinearMap ∘L (w • 1 - D) =
        w • adjoint J.toContinuousLinearMap := by
      rw [comp_sub, adjoint_comp_eq_zero hD hJ, sub_zero, comp_smul, one_def, comp_id]
    rw [eq_inv_smul_iff₀ hw0, ← smul_comp, ← h, comp_assoc, ← ContinuousLinearMap.mul_def, hr,
      one_def, comp_id]

end Free

section Series

/-- The majorant of the coefficients of the resolvent. -/
private def majorant (v u : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => v
  | i + 2 => v * majorant v u (i + 1) + u * majorant v u i

private theorem majorant_nonneg {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (i : ℕ) :
    0 ≤ majorant v u i := by
  induction i using Nat.twoStepInduction with
  | zero => exact zero_le_one
  | one => exact hv
  | more i h1 h2 => rw [majorant]; positivity

private theorem sum_majorant_le {v u : ℝ} (hv : 0 ≤ v) (hu : 0 ≤ u) (h : v + u ≤ 1 / 4) (n : ℕ) :
    ∑ i ∈ range n, majorant v u (i + 1) ≤ 1 / 3 := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp only [range_one, sum_singleton, majorant]; linarith
  | more n h1 h2 =>
    have e : ∑ i ∈ range (n + 2), majorant v u (i + 1) =
        v + v * ∑ i ∈ range (n + 1), majorant v u (i + 1) +
          u * (1 + ∑ i ∈ range n, majorant v u (i + 1)) := by
      rw [sum_range_succ', ← show ∑ i ∈ range (n + 1), majorant v u i =
        1 + ∑ i ∈ range n, majorant v u (i + 1) by rw [sum_range_succ', add_comm]; rfl]
      simp only [majorant, sum_add_distrib, ← mul_sum]
      ring
    rw [e]
    nlinarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of the resolvent of `D + t V + t ^ 2 W`, in terms of the free resolvent. -/
private def coefficient (R V W : E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => R
  | 1 => R * (V * R)
  | i + 2 => coefficient R V W (i + 1) * (V * R) + coefficient R V W i * (W * R)

private theorem norm_coefficient_le {R V W : E →L[ℂ] E} {K r : ℝ} (hr : 0 ≤ r) (hR : ‖R‖ ≤ K)
    (i : ℕ) : ‖coefficient R V W i‖ * r ^ i ≤
      K * majorant (r * ‖V‖ * K) (r ^ 2 * ‖W‖ * K) i := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hR
  have hVR (V : E →L[ℂ] E) : ‖V * R‖ ≤ ‖V‖ * K := (norm_mul_le _ _).trans (by gcongr)
  induction i using Nat.twoStepInduction with
  | zero => simpa [coefficient, majorant] using hR
  | one =>
    calc ‖R * (V * R)‖ * r ^ 1 ≤ K * (‖V‖ * K) * r ^ 1 := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul hR (hVR V) (norm_nonneg _) hK)
      _ = _ := by rw [majorant]; ring
  | more i h1 h2 =>
    set c := coefficient R V W
    set m := majorant (r * ‖V‖ * K) (r ^ 2 * ‖W‖ * K)
    calc ‖c (i + 1) * (V * R) + c i * (W * R)‖ * r ^ (i + 2)
        ≤ (‖c (i + 1)‖ * (‖V‖ * K) + ‖c i‖ * (‖W‖ * K)) * r ^ (i + 2) := by
          gcongr
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact (norm_mul_le _ _).trans (by gcongr; exact hVR V)
          · exact (norm_mul_le _ _).trans (by gcongr; exact hVR W)
      _ = (‖c (i + 1)‖ * r ^ (i + 1)) * (r * ‖V‖ * K) +
          (‖c i‖ * r ^ i) * (r ^ 2 * ‖W‖ * K) := by ring
      _ ≤ (K * m (i + 1)) * (r * ‖V‖ * K) + (K * m i) * (r ^ 2 * ‖W‖ * K) := by gcongr
      _ = K * m (i + 2) := by simp only [m, majorant]; ring

private theorem coefficient_zero_right (R V : E →L[ℂ] E) (i : ℕ) :
    coefficient R V 0 i = R * (V * R) ^ i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [coefficient]
  | one => simp [coefficient]
  | more i h1 h2 => rw [coefficient, h2, zero_mul, mul_zero, add_zero, mul_assoc, ← pow_succ]

private theorem hasSum_coefficient [CompleteSpace E] [FiniteDimensional ℂ E]
    {R V W D : E →L[ℂ] E} {w t : ℂ} (hR : R * (w • 1 - D) = 1)
    (hs : Summable fun i ↦ t ^ i • coefficient R V W i) :
    IsUnit (w • 1 - (D + t • V + t ^ 2 • W)) ∧ HasSum (fun i ↦ t ^ i • coefficient R V W i)
      (Ring.inverse (w • 1 - (D + t • V + t ^ 2 • W))) := by
  set c := coefficient R V W
  set x := ∑' i, t ^ i • c i
  set Y := w • 1 - D
  have hs1 : Summable fun i ↦ t ^ (i + 1) • c (i + 1) := (summable_nat_add_iff 1).mpr hs
  have hx : x = c 0 + ∑' i, t ^ (i + 1) • c (i + 1) := by
    simpa using hs.tsum_eq_zero_add
  have hc (i : ℕ) : t ^ (i + 1 + 1) • c (i + 1 + 1) * Y =
      t • ((t ^ (i + 1) • c (i + 1)) * V) + t ^ 2 • ((t ^ i • c i) * W) := by
    have : c (i + 1 + 1) * Y = c (i + 1) * V + c i * W := by
      simp only [c, coefficient, add_mul, mul_assoc, hR, mul_one]
    rw [smul_mul_assoc, this, smul_add, smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul]
    ring_nf
  have hxY : x * Y = 1 + t • (x * V) + t ^ 2 • (x * W) := by
    calc x * Y = c 0 * Y + (t ^ 1 • c 1 * Y + ∑' i, t ^ (i + 1 + 1) • c (i + 1 + 1) * Y) := by
          rw [hx, add_mul, ← hs1.tsum_mul_right, (hs1.mul_right Y).tsum_eq_zero_add]
      _ = 1 + (t • (c 0 * V) + (t • ((∑' i, t ^ (i + 1) • c (i + 1)) * V) + t ^ 2 • (x * W))) := by
          have h1 : c 1 * Y = c 0 * V := by simp only [c, coefficient, mul_assoc, hR, mul_one]
          simp only [hc]
          rw [((hs1.mul_right V).const_smul t).tsum_add ((hs.mul_right W).const_smul (t ^ 2)),
            (hs1.mul_right V).tsum_const_smul, (hs.mul_right W).tsum_const_smul,
            hs1.tsum_mul_right, hs.tsum_mul_right, smul_mul_assoc, h1, pow_one,
            show c 0 * Y = 1 from hR]
      _ = 1 + t • (x * V) + t ^ 2 • (x * W) := by
          conv_rhs => enter [1, 2, 2, 1]; rw [hx]
          rw [add_mul, smul_add]
          abel
  have hinv : x * (w • 1 - (D + t • V + t ^ 2 • W)) = 1 := by
    have : w • 1 - (D + t • V + t ^ 2 • W) = Y - t • V - t ^ 2 • W := by
      simp only [Y]
      abel
    rw [this, mul_sub, mul_sub, hxY, mul_smul_comm, mul_smul_comm]
    abel
  have hinv' : (w • 1 - (D + t • V + t ^ 2 • W)) * x = 1 := by
    have h : x.toLinearMap * (w • 1 - (D + t • V + t ^ 2 • W)).toLinearMap = 1 := by
      rw [← toLinearMap_mul, hinv]
      rfl
    exact coe_injective (mul_eq_one_comm.mp h)
  have : Ring.inverse (w • 1 - (D + t • V + t ^ 2 • W)) = x :=
    Ring.inverse_unit ⟨_, x, hinv', hinv⟩
  rw [this]
  exact ⟨⟨⟨_, x, hinv', hinv⟩, rfl⟩, hs.hasSum⟩

/-- **The resolvent of `D + t V + t ^ 2 W` as a power series in `t`.** Let the resolvent of `D`
exist on the set `s` and have norm at most `K` there, and let `K (r ‖V‖ + r ^ 2 ‖W‖) ≤ 1 / 4`. The
coefficients `ρ i` are continuous on `s`, and `‖ρ i‖ r ^ i` is at most `K c i` for a summable
sequence `c` whose terms after the first add up to at most `1 / 3`. -/
theorem exists_resolvent_series [CompleteSpace E] [FiniteDimensional ℂ E] (D V W : E →L[ℂ] E)
    {s : Set ℂ} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hs : ∀ w ∈ s, IsUnit (w • 1 - D) ∧ ‖Ring.inverse (w • 1 - D)‖ ≤ K)
    (h : r * ‖V‖ * K + r ^ 2 * ‖W‖ * K ≤ 1 / 4) :
    ∃ (ρ : ℕ → ℂ → E →L[ℂ] E) (c : ℕ → ℝ),
      (∀ w, ρ 0 w = Ring.inverse (w • 1 - D)) ∧
      (∀ w, ρ 1 w = Ring.inverse (w • 1 - D) * (V * Ring.inverse (w • 1 - D))) ∧
      (∀ w, ρ 2 w = Ring.inverse (w • 1 - D) *
        (V * Ring.inverse (w • 1 - D) * V + W) * Ring.inverse (w • 1 - D)) ∧
      (W = 0 → ∀ i w, ρ i w =
        Ring.inverse (w • 1 - D) * (V * Ring.inverse (w • 1 - D)) ^ i) ∧
      (∀ i, ContinuousOn (ρ i) s) ∧
      (∀ i, 0 ≤ c i) ∧ Summable c ∧ ∑' i, c (i + 1) ≤ 1 / 3 ∧
      (∀ i, ∀ w ∈ s, ‖ρ i w‖ * r ^ i ≤ K * c i) ∧
      ∀ t : ℂ, ‖t‖ ≤ r → ∀ w ∈ s,
        IsUnit (w • 1 - (D + t • V + t ^ 2 • W)) ∧
          HasSum (fun i ↦ t ^ i • ρ i w) (Ring.inverse (w • 1 - (D + t • V + t ^ 2 • W))) := by
  have hv : 0 ≤ r * ‖V‖ * K := by positivity
  have hu : 0 ≤ r ^ 2 * ‖W‖ * K := by positivity
  have hc0 := majorant_nonneg hv hu
  have hsum := sum_majorant_le hv hu h
  have hcs : Summable (majorant (r * ‖V‖ * K) (r ^ 2 * ‖W‖ * K)) :=
    (summable_nat_add_iff 1).mp (summable_of_sum_range_le (fun i ↦ hc0 (i + 1)) hsum)
  have hb (i : ℕ) (w : ℂ) (hw : w ∈ s) := norm_coefficient_le (V := V) (W := W) hr (hs w hw).2 i
  have hRc : ContinuousOn (fun w : ℂ ↦ Ring.inverse (w • 1 - D)) s := fun w hw ↦ by
    obtain ⟨u, hu⟩ := (hs w hw).1
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact (ContinuousAt.comp (f := fun w : ℂ ↦ w • (1 : E →L[ℂ] E) - D) h
      (by fun_prop)).continuousWithinAt
  refine ⟨fun i w ↦ coefficient (Ring.inverse (w • 1 - D)) V W i, _, fun w ↦ rfl, fun w ↦ rfl,
    fun w ↦ ?_, ?_, fun i ↦ ?_, hc0, hcs, Real.tsum_le_of_sum_range_le (fun i ↦ hc0 (i + 1)) hsum,
    hb, fun t ht w hw ↦ ?_⟩
  · simp only [coefficient]
    noncomm_ring
  · rintro rfl i w
    exact coefficient_zero_right _ _ i
  · induction i using Nat.twoStepInduction with
    | zero => exact hRc
    | one => exact hRc.mul (continuousOn_const.mul hRc)
    | more i h1 h2 =>
      exact (h2.mul (continuousOn_const.mul hRc)).add (h1.mul (continuousOn_const.mul hRc))
  · refine hasSum_coefficient (Ring.inverse_mul_cancel _ (hs w hw).1) ?_
    refine Summable.of_norm_bounded (hcs.mul_left K) fun i ↦ ?_
    rw [norm_smul, norm_pow, mul_comm]
    exact le_trans (by gcongr) (hb i w hw)

end Series

end CftAnyons.BottomBand
