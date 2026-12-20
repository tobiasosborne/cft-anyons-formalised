/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Purity bounds for finite spectra

Purity above one half gives a unique ground level and controls the weights of excited levels.
Comparisons at one and two temperatures bound the bottom energies of other sectors.
-/

@[expose] public section

open scoped BigOperators

namespace CftAnyons

private theorem sum_sq_le_mul_sum {ι : Type*} (S : Finset ι) (w : ι → ℝ) (c : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, w i ≤ c) :
    ∑ i ∈ S, w i ^ 2 ≤ c * ∑ i ∈ S, w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hc i hi) (hw i hi)

private theorem exp_neg_two_mul (s e : ℝ) :
    Real.exp (-(2 * s * e)) = Real.exp (-(s * e)) ^ 2 := by
  rw [show -(2 * s * e) = -(s * e) + -(s * e) by ring, Real.exp_add, sq]

private theorem exp_neg_mul_sub (s e f : ℝ) :
    Real.exp (-(s * (e - f))) = Real.exp (-(s * e)) / Real.exp (-(s * f)) := by
  rw [show -(s * (e - f)) = -(s * e) - -(s * f) by ring, Real.exp_sub]

private theorem threshold_ratio (q : ℝ) :
    (1 - (1 + q) / 2) / ((1 + q) / 2) = (1 - q) / (1 + q) := by
  rw [show 1 - (1 + q) / 2 = (1 - q) / 2 by ring]
  exact div_div_div_cancel_right₀ two_ne_zero _ _

/-- Purity above one half gives a unique ground level and bounds the Gibbs weights of the ground
and excited levels. `module: purity-gap.ground` -/
theorem exists_gibbs_ground_of_purity {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) (s : ℝ)
    (hs : 0 < s) (r : ℝ) (hr : 1 / 2 < r)
    (h : r * (∑ i, Real.exp (-(s * E i))) ^ 2 ≤ ∑ i, Real.exp (-(2 * s * E i))) :
    ∃ i₀ : ι, (∀ i, i ≠ i₀ → E i₀ < E i) ∧
      (1 + Real.sqrt (2 * r - 1)) / 2 * ∑ i, Real.exp (-(s * E i)) ≤ Real.exp (-(s * E i₀)) ∧
      ∀ i, i ≠ i₀ → Real.exp (-(s * (E i - E i₀))) ≤
        (1 - Real.sqrt (2 * r - 1)) / (1 + Real.sqrt (2 * r - 1)) := by
  classical
  let w (i : ι) := Real.exp (-(s * E i))
  let Z := ∑ i, w i
  have hw (i : ι) : 0 < w i := Real.exp_pos _
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hZ : 0 < Z :=
    (hw i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hw i).le) (Finset.mem_univ i₀))
  let p := w i₀ / Z
  have hpZ : p * Z = w i₀ := div_mul_cancel₀ _ hZ.ne'
  have hpurity : r * Z ^ 2 ≤ ∑ i, w i ^ 2 := by
    simpa only [exp_neg_two_mul, w, Z] using h
  have hrp : r ≤ p := by
    apply (mul_le_mul_iff_left₀ hZ).mp
    rw [hpZ]
    apply (mul_le_mul_iff_left₀ hZ).mp
    calc
      r * Z * Z = r * Z ^ 2 := by ring
      _ ≤ ∑ i, w i ^ 2 := hpurity
      _ ≤ w i₀ * Z :=
        sum_sq_le_mul_sum Finset.univ w _ (fun i _ ↦ (hw i).le) hmax
  have hp : 1 / 2 < p := hr.trans_le hrp
  have hsplit : (∑ i ∈ Finset.univ.erase i₀, w i) = Z - w i₀ := by
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.mem_univ i₀))
  have hrest (i : ι) (hi : i ≠ i₀) : w i ≤ Z - w i₀ := by
    rw [← hsplit]
    exact Finset.single_le_sum (fun k _ ↦ (hw k).le)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hground (i : ι) (hi : i ≠ i₀) : E i₀ < E i := by
    have hhalf : (1 / 2 : ℝ) * Z < w i₀ := (lt_div_iff₀ hZ).mp hp
    have hweight : w i < w i₀ := (hrest i hi).trans_lt (by linarith)
    have hexp := Real.exp_lt_exp.mp hweight
    exact (mul_lt_mul_iff_right₀ hs).mp (by linarith)
  have hsq : ∑ i, w i ^ 2 ≤ w i₀ ^ 2 + (Z - w i₀) ^ 2 := by
    let S := Finset.univ.erase i₀
    rw [← Finset.sum_erase_add _ (fun i ↦ w i ^ 2) (Finset.mem_univ i₀), add_comm]
    apply add_le_add_right
    calc
      ∑ i ∈ S, w i ^ 2 ≤ (Z - w i₀) * ∑ i ∈ S, w i :=
        sum_sq_le_mul_sum S w _ (fun i _ ↦ (hw i).le)
          (fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1)
      _ = (Z - w i₀) ^ 2 := by rw [hsplit, sq]
  have hr_sq : r ≤ p ^ 2 + (1 - p) ^ 2 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hZ)).mp
    calc
      r * Z ^ 2 ≤ w i₀ ^ 2 + (Z - w i₀) ^ 2 := hpurity.trans hsq
      _ = (p ^ 2 + (1 - p) ^ 2) * Z ^ 2 := by rw [← hpZ]; ring
  let q := Real.sqrt (2 * r - 1)
  let a := (1 + q) / 2
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have ha : 0 < a := by dsimp [a]; positivity
  have hqp : q ≤ 2 * p - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith only [hr_sq]⟩
  have hap : a ≤ p := by dsimp [a]; linarith
  have haZ : a * Z ≤ w i₀ := (le_div_iff₀ hZ).mp hap
  refine ⟨i₀, hground, haZ, fun i hi ↦ ?_⟩
  have hratio : Z / w i₀ ≤ 1 / a :=
    (div_le_div_iff₀ (hw i₀) ha).mpr (by simpa only [mul_comm Z a, one_mul] using haZ)
  calc
    Real.exp (-(s * (E i - E i₀))) = w i / w i₀ := exp_neg_mul_sub s _ _
    _ ≤ (Z - w i₀) / w i₀ := div_le_div_of_nonneg_right (hrest i hi) (hw i₀).le
    _ = Z / w i₀ - 1 := by rw [sub_div, div_self (hw i₀).ne']
    _ ≤ 1 / a - 1 := sub_le_sub_right hratio _
    _ = (1 - a) / a := by rw [sub_div, div_self ha.ne']
    _ = (1 - q) / (1 + q) := threshold_ratio q

/-- A bound on another sector's heat sum bounds each of its weights relative to the reference
weight. `module: purity-gap.sector` -/
theorem exp_neg_sector_sub_le {ι : Type*} [Fintype ι] (E : ι → ℝ) (s : ℝ) (i₀ : ι) (a : ℝ)
    (ha : 0 < a) (h₀ : a * ∑ i, Real.exp (-(s * E i)) ≤ Real.exp (-(s * E i₀)))
    {κ : Type*} [Fintype κ] (E' : κ → ℝ) (t : ℝ)
    (ht : ∑ j, Real.exp (-(s * E' j)) ≤ t * ∑ i, Real.exp (-(s * E i))) (j : κ) :
    Real.exp (-(s * (E' j - E i₀))) ≤ t / a := by
  let w₀ := Real.exp (-(s * E i₀))
  let Z := ∑ i, Real.exp (-(s * E i))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  have hZ : 0 < Z := hw₀.trans_le
    (Finset.single_le_sum (fun i _ ↦ (Real.exp_pos (-(s * E i))).le) (Finset.mem_univ i₀))
  have hj : Real.exp (-(s * E' j)) ≤ t * Z :=
    (Finset.single_le_sum (fun k _ ↦ (Real.exp_pos (-(s * E' k))).le)
      (Finset.mem_univ j)).trans ht
  have ht_pos : 0 < t := pos_of_mul_pos_left ((Real.exp_pos _).trans_le hj) hZ.le
  have hZ_le : Z ≤ w₀ / a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm Z a] using h₀)
  rw [exp_neg_mul_sub]
  apply (div_le_iff₀ hw₀).mpr
  calc
    Real.exp (-(s * E' j)) ≤ t * Z := hj
    _ ≤ t * (w₀ / a) := mul_le_mul_of_nonneg_left hZ_le ht_pos.le
    _ = t / a * w₀ := by ring

/-- The purity and sector weight bounds give a common lower bound for all levels other than the
unique ground level. `module: purity-gap.gap` -/
theorem exists_gap_of_purity {ι : Type*} [Fintype ι] [Nonempty ι] (E : ι → ℝ) (s : ℝ)
    (hs : 0 < s) (r : ℝ) (hr : 1 / 2 < r)
    (h : r * (∑ i, Real.exp (-(s * E i))) ^ 2 ≤ ∑ i, Real.exp (-(2 * s * E i)))
    (a : ℝ) (ha : a = (1 + Real.sqrt (2 * r - 1)) / 2)
    {α : Type*} {κ : α → Type*} [∀ x, Fintype (κ x)] (E' : ∀ x, κ x → ℝ) (t : ℝ)
    (ht : ∀ x, ∑ j, Real.exp (-(s * E' x j)) ≤ t * ∑ i, Real.exp (-(s * E i)))
    (m : ℝ) (hm₁ : (1 - a) / a ≤ m) (hm₂ : t / a ≤ m) :
    ∃ i₀ : ι, (∀ i, i ≠ i₀ → E i₀ < E i) ∧
      (∀ i, i ≠ i₀ → E i₀ - s⁻¹ * Real.log m ≤ E i) ∧
      ∀ x j, E i₀ - s⁻¹ * Real.log m ≤ E' x j := by
  obtain ⟨i₀, hground, hweight, hrest⟩ := exists_gibbs_ground_of_purity E s hs r hr h
  have ha_pos : 0 < a := by rw [ha]; positivity
  have henergy (e : ℝ) (he : Real.exp (-(s * (e - E i₀))) ≤ m) :
      E i₀ - s⁻¹ * Real.log m ≤ e := by
    have hm : 0 < m := (Real.exp_pos _).trans_le he
    have hlog := (Real.le_log_iff_exp_le hm).mpr he
    have hdiff : E i₀ - e ≤ Real.log m / s :=
      (le_div_iff₀ hs).mpr (by linarith)
    rw [div_eq_mul_inv, mul_comm (Real.log m)] at hdiff
    linarith
  refine ⟨i₀, hground, fun i hi ↦ henergy (E i) ?_, fun x j ↦ henergy (E' x j) ?_⟩
  · have hratio := threshold_ratio (Real.sqrt (2 * r - 1))
    rw [← ha] at hratio
    exact (hrest i hi).trans (hratio.ge.trans hm₁)
  · rw [← ha] at hweight
    exact (exp_neg_sector_sub_le E s i₀ a ha_pos hweight (E' x) t (ht x) j).trans hm₂

/-- The purity threshold exceeds one half and yields weight ratios strictly below one when the
sector heat ratio is below the threshold. `module: purity-gap.threshold` -/
theorem purity_threshold_lt_one (r : ℝ) (hr : 1 / 2 < r) (hr1 : r ≤ 1) (a : ℝ)
    (ha : a = (1 + Real.sqrt (2 * r - 1)) / 2) (t : ℝ) (ht : t < a) :
    1 / 2 < a ∧ a ≤ 1 ∧ 0 ≤ (1 - a) / a ∧ max ((1 - a) / a) (t / a) < 1 := by
  have hq : 0 < Real.sqrt (2 * r - 1) := Real.sqrt_pos.2 (by linarith)
  have hq₁ : Real.sqrt (2 * r - 1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have ha_half : 1 / 2 < a := by linarith
  have ha₁ : a ≤ 1 := by linarith
  have ha_pos : 0 < a := by linarith
  refine ⟨ha_half, ha₁, div_nonneg (sub_nonneg.mpr ha₁) ha_pos.le, max_lt ?_ ?_⟩
  · apply (div_lt_iff₀ ha_pos).mpr
    rw [one_mul]
    linarith
  · exact (div_lt_iff₀ ha_pos).mpr (by rwa [one_mul])

/-- Bounds on the heat sums at one and two temperatures bound the bottom of a nonempty sector.
`module: purity-gap.bottom` -/
theorem exists_sector_bottom_le {ι : Type*} [Fintype ι] (E : ι → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (i₀ : ι) (a : ℝ) (ha : 0 < a)
    (h₀ : a * ∑ i, Real.exp (-(s * E i)) ≤ Real.exp (-(s * E i₀)))
    {κ : Type*} [Fintype κ] [Nonempty κ] (E' : κ → ℝ) (τ₁ τ₂ : ℝ)
    (h₁ : ∑ j, Real.exp (-(s * E' j)) ≤ τ₁ * ∑ i, Real.exp (-(s * E i)))
    (h₂ : τ₂ * ∑ i, Real.exp (-(2 * s * E i)) ≤ ∑ j, Real.exp (-(2 * s * E' j))) :
    ∃ j : κ, (∀ j', E' j ≤ E' j') ∧ a * τ₂ / τ₁ ≤ Real.exp (-(s * (E' j - E i₀))) ∧
      (0 < s → 0 < τ₂ → E' j ≤ E i₀ + s⁻¹ * Real.log (τ₁ / (a * τ₂))) := by
  obtain ⟨j, -, hmin⟩ := Finset.exists_min_image Finset.univ E' Finset.univ_nonempty
  have hj (j' : κ) : E' j ≤ E' j' := hmin j' (Finset.mem_univ _)
  let w (i : ι) := Real.exp (-(s * E i))
  let v (k : κ) := Real.exp (-(s * E' k))
  let Z := ∑ i, w i
  let Z' := ∑ k, v k
  have hw (i : ι) : 0 < w i := Real.exp_pos _
  have hv (k : κ) : 0 < v k := Real.exp_pos _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ ↦ (hw i).le
  have hZ'_pos : 0 < Z' :=
    (hv j).trans_le (Finset.single_le_sum (fun k _ ↦ (hv k).le) (Finset.mem_univ j))
  have hZ'_bound : Z' ≤ τ₁ * Z := h₁
  have hτ₁ : 0 < τ₁ := pos_of_mul_pos_left (hZ'_pos.trans_le hZ'_bound) hZ
  have hZ_le : Z ≤ w i₀ / a := (le_div_iff₀ ha).mpr (by simpa only [mul_comm Z a] using h₀)
  have hv_le (k : κ) : v k ≤ v j := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hj k) hs)
  have hsq' : ∑ k, v k ^ 2 ≤ v j * Z' :=
    sum_sq_le_mul_sum Finset.univ v _ (fun k _ ↦ (hv k).le) (fun k _ ↦ hv_le k)
  have hsq : w i₀ ^ 2 ≤ ∑ i, w i ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg (w i)) (Finset.mem_univ i₀)
  have htwo : τ₂ * ∑ i, w i ^ 2 ≤ ∑ k, v k ^ 2 := by
    simpa only [exp_neg_two_mul, w, v] using h₂
  have hratio : a * τ₂ / τ₁ ≤ Real.exp (-(s * (E' j - E i₀))) := by
    by_cases hτ₂ : 0 < τ₂
    · have hchain : τ₂ * w i₀ ^ 2 ≤ v j * τ₁ * (w i₀ / a) := calc
        τ₂ * w i₀ ^ 2 ≤ τ₂ * ∑ i, w i ^ 2 := mul_le_mul_of_nonneg_left hsq hτ₂.le
        _ ≤ ∑ k, v k ^ 2 := htwo
        _ ≤ v j * Z' := hsq'
        _ ≤ v j * (τ₁ * Z) := mul_le_mul_of_nonneg_left hZ'_bound (hv j).le
        _ = v j * τ₁ * Z := by rw [mul_assoc]
        _ ≤ v j * τ₁ * (w i₀ / a) := mul_le_mul_of_nonneg_left hZ_le (by positivity)
      rw [exp_neg_mul_sub]
      apply (div_le_div_iff₀ hτ₁ (hw i₀)).mpr
      apply (mul_le_mul_iff_left₀ (hw i₀)).mp
      calc
        a * τ₂ * w i₀ * w i₀ = τ₂ * w i₀ ^ 2 * a := by ring
        _ ≤ v j * τ₁ * w i₀ := (le_div_iff₀ ha).mp (by rwa [mul_div_assoc])
    · exact (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hτ₂)) hτ₁.le).trans (Real.exp_pos _).le
  refine ⟨j, hj, hratio, fun hs_pos hτ₂ ↦ ?_⟩
  have hnum : 0 < a * τ₂ := mul_pos ha hτ₂
  have hlog := (Real.log_le_iff_le_exp (div_pos hnum hτ₁)).mpr hratio
  have hlog_div : Real.log (τ₁ / (a * τ₂)) = -Real.log (a * τ₂ / τ₁) := by
    rw [Real.log_div hτ₁.ne' hnum.ne', Real.log_div hnum.ne' hτ₁.ne']
    ring
  have hdiff : E' j - E i₀ ≤ Real.log (τ₁ / (a * τ₂)) / s := by
    apply (le_div_iff₀ hs_pos).mpr
    rw [hlog_div]
    linarith
  rw [div_eq_mul_inv, mul_comm (Real.log _)] at hdiff
  linarith

end CftAnyons
