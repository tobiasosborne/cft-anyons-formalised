/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Modes.RatioBankUnitary
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Measurability of the ratio-bank fibres -/

@[expose] public section

open Complex MeasureTheory
open scoped InnerProductSpace Real

namespace CftAnyons.RatioBank

variable (d : RatioBank)

local notation "Slots" => Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)
local notation "Waves" => Fin 2 × Fin (2 * d.a) ⊕ Fin 2 × Fin (2 * d.shift)

private noncomputable def lowerOpenLabel (s α : ℝ) (i : ℕ) : ℝ :=
  (⌊s - α⌋ + 1 + (i : ℤ) : ℤ) + α

private noncomputable def lowerClosedLabel (s α : ℝ) (i : ℕ) : ℝ :=
  (⌈s - α⌉ + (i : ℤ) : ℤ) + α

private theorem coarse_label_spec (α : ℝ) (i : Fin (2 * d.a)) :
    let j := lowerOpenLabel (-d.a) α i
    (∃ k : ℤ, j = k + α) ∧ -d.a < j ∧ j ≤ d.a := by
  dsimp [lowerOpenLabel]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h₁ := Int.lt_floor_add_one (-(d.a : ℝ) - α)
  have h₂ := Int.floor_le (-(d.a : ℝ) - α)
  have hi : (i.val : ℝ) + 1 ≤ 2 * d.a := by exact_mod_cast i.isLt
  have hz : (0 : ℝ) ≤ i.val := by positivity
  push_cast
  constructor <;> linarith

private theorem detail_label_spec (α : ℝ) (i : Fin (2 * d.shift)) :
    let q := lowerClosedLabel (-d.shift + d.width) α i
    (∃ k : ℤ, q = k + α) ∧ -d.shift + d.width ≤ q ∧ q < d.shift + d.width := by
  dsimp [lowerClosedLabel]
  refine ⟨⟨_, rfl⟩, ?_⟩
  have h₁ := Int.le_ceil (-(d.shift : ℝ) + d.width - α)
  have h₂ := Int.ceil_lt_add_one (-(d.shift : ℝ) + d.width - α)
  have hi : (i.val : ℝ) + 1 ≤ 2 * d.shift := by exact_mod_cast i.isLt
  have hz : (0 : ℝ) ≤ i.val := by positivity
  push_cast
  constructor <;> linarith

private noncomputable def inputVector (α : ℝ) (w : Waves) : EuclideanSpace ℂ Slots :=
  match w with
  | .inl (δ, i) => d.coarse (planeWaveVec (4 * d.a)
      (lowerOpenLabel (-d.a) α i + 2 * (δ : ℕ) * d.a))
  | .inr (δ, i) => d.detail δ (planeWaveVec (2 * d.shift)
      (lowerClosedLabel (-d.shift + d.width) α i))

private theorem exists_explicit_inputBasis (α : ℝ) :
    ∃ b : OrthonormalBasis Waves ℂ (EuclideanSpace ℂ Slots), ⇑b = d.inputVector α := by
  have hc := d.coarse_label_spec α
  have hd := d.detail_label_spec α
  have h : Orthonormal ℂ (d.inputVector α) := by
    rw [orthonormal_iff_ite]
    rintro (⟨δ,i⟩ | ⟨δ,i⟩) (⟨ε,k⟩ | ⟨ε,k⟩)
    · rw [inputVector, inputVector,
        d.inner_coarse_planeWave (hc i).1 (hc i).2.1 (hc i).2.2 (hc k).1 (hc k).2.1 (hc k).2.2]
      simp [lowerOpenLabel, Fin.ext_iff]
    · simp [inputVector, d.inner_coarse_detail]
    · simp only [inputVector, reduceCtorEq, ite_false]
      exact inner_eq_zero_symm.mp (d.inner_coarse_detail _ _ _)
    · rw [inputVector, inputVector,
        d.inner_detail_planeWave (hd i).1 (hd i).2.1 (hd i).2.2 (hd k).1 (hd k).2.1 (hd k).2.2]
      simp [lowerClosedLabel, Fin.ext_iff]
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (s := Set.univ) (by simp; ring) (h.comp Subtype.val Subtype.val_injective)
  exact ⟨e, funext fun w ↦ he w (Set.mem_univ _)⟩

private theorem measurable_waveVec (n : ℕ) :
    Measurable (planeWaveVec n) := by
  change Measurable (fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ planeWave n x i))
  have h : Continuous (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) :=
    PiLp.continuous_toLp 2 _
  refine h.measurable.comp (Measurable.of_eval fun i ↦ ?_)
  unfold planeWave
  fun_prop

private theorem measurable_openLabel (s : ℝ) (i : ℕ) :
    Measurable (fun α ↦ lowerOpenLabel s α i) := by
  unfold lowerOpenLabel
  fun_prop

private theorem measurable_closedLabel (s : ℝ) (i : ℕ) :
    Measurable (fun α ↦ lowerClosedLabel s α i) := by
  unfold lowerClosedLabel
  fun_prop

private theorem measurable_inputVector (w : Waves) :
    Measurable (fun α ↦ d.inputVector α w) := by
  rcases w with ⟨δ,i⟩ | ⟨δ,i⟩
  · have hj := measurable_openLabel (-d.a) i.val
    exact d.coarse.continuous.measurable.comp
      ((measurable_waveVec _).comp (by fun_prop))
  · exact (d.detail δ).continuous.measurable.comp
      ((measurable_waveVec _).comp (measurable_closedLabel _ _))

private theorem measurable_map_inputVector (hG : Measurable d.G) (w : Waves) :
    Measurable (fun α ↦ d.map α (d.inputVector α w)) := by
  have ha : Measurable d.angle := by unfold angle; fun_prop
  have hp : Measurable d.detailPhase := by unfold detailPhase; fun_prop
  rcases w with ⟨δ,i⟩ | ⟨δ,i⟩
  · let j := fun α ↦ lowerOpenLabel (-d.a) α i
    have hj : Measurable j := measurable_openLabel _ _
    have h : ∀ α, d.map α (d.inputVector α (.inl (δ,i))) =
        (Real.cos (d.angle (j α)) : ℂ) •
          planeWaveVec (4 * d.b) (j α - d.shift + 2 * (δ : ℕ) * d.b) +
        (Real.sin (d.angle (j α)) : ℂ) •
          planeWaveVec (4 * d.b) (j α + d.shift + 2 * (δ : ℕ) * d.b) :=
      fun α ↦ d.map_coarse_planeWave δ (d.coarse_label_spec α i).1
        (d.coarse_label_spec α i).2.1 (d.coarse_label_spec α i).2.2
    simp_rw [h]
    have hw := measurable_waveVec (4 * d.b)
    fun_prop
  · let q := fun α ↦ lowerClosedLabel (-d.shift + d.width) α i
    have hq : Measurable q := measurable_closedLabel _ _
    have h : ∀ α, d.map α (d.inputVector α (.inr (δ,i))) =
        Complex.exp (d.detailPhase (q α - d.shift) * Complex.I) •
          (-(Real.sin (d.angle (q α - d.shift)) : ℂ) •
              planeWaveVec (4 * d.b) (q α - 2 * d.shift + 2 * (δ : ℕ) * d.b) +
            (Real.cos (d.angle (q α - d.shift)) : ℂ) •
              planeWaveVec (4 * d.b) (q α + 2 * (δ : ℕ) * d.b)) := by
      intro α
      have hh := d.detail_label_spec α i
      by_cases h : d.shift - d.width < q α
      · exact d.map_detail_planeWave_of_mixing δ hh.1 h hh.2.2
      · have hle : q α ≤ d.shift - d.width := le_of_not_gt h
        change d.map α (d.detail δ (planeWaveVec _ (q α))) = _
        rw [d.map_detail_planeWave δ hh.1 hh.2.1 hle, d.detailPhase_of_le (by linarith),
          d.angle_of_le (by linarith)]
        simp [q]
    simp_rw [h]
    have hw := measurable_waveVec (4 * d.b)
    fun_prop

/-- The ratio-bank rules make the bank measurable on every fixed input vector.
`db: ratio-bank` -/
theorem measurable_apply_map (hG : Measurable d.G) (v : EuclideanSpace ℂ Slots) :
    Measurable (fun α ↦ d.map α v) := by
  have hsum (α : ℝ) : d.map α v =
      ∑ w : Waves, ⟪d.inputVector α w, v⟫_ℂ • d.map α (d.inputVector α w) := by
    obtain ⟨b,hb⟩ := d.exists_explicit_inputBasis α
    simp_rw [← hb, ← map_smul, ← map_sum, b.sum_repr']
  simp_rw [hsum]
  apply Finset.measurable_sum
  intro w _
  have hinner : Measurable (fun α ↦ ⟪d.inputVector α w, v⟫_ℂ) :=
    (d.measurable_inputVector w).inner measurable_const
  exact hinner.smul (d.measurable_map_inputVector hG w)

end CftAnyons.RatioBank
