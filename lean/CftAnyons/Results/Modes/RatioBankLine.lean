/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LineKernel
public import CftAnyons.Defs.LineReindex
public import CftAnyons.ForMathlib.LpFiniteCoordinates
public import CftAnyons.ForMathlib.LpPointwiseIsometry
public import CftAnyons.Results.Modes.BankLayout
public import CftAnyons.Results.Modes.RatioBankRules
public import CftAnyons.Results.Modes.RatioBankUnitary
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Data.Int.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # The unitary of the ratio bank on the integer line -/

@[expose] public section

open Complex MeasureTheory Set
open scoped InnerProductSpace Real ComplexConjugate lp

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

private theorem measurable_apply_map (hG : Measurable d.G) (v : EuclideanSpace ℂ Slots) :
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


private theorem indexForm_unique {n : ℕ} [NeZero n] {r : Fin n} {m : ℤ} :
    (↑(r : ℕ) + (n : ℤ) * m) / n = m ∧ (↑(r : ℕ) + (n : ℤ) * m) % n = r.val := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  exact (Int.ediv_emod_unique'' hn.ne').2
    ⟨rfl, by positivity, by rw [abs_of_pos hn]; exact_mod_cast r.isLt⟩

private def indexForm (n : ℕ) [NeZero n] : ℤ ≃ Fin n × ℤ where
  toFun x := (⟨(x % n).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have ht := Int.emod_lt_of_pos x hn
    omega⟩, x / n)
  invFun rm := (rm.1 : ℕ) + (n : ℤ) * rm.2
  left_inv x := by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    change (((x % n).toNat : ℕ) : ℤ) + (n : ℤ) * (x / n) = x
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne'), Int.emod_add_mul_ediv]
  right_inv := by
    rintro ⟨r,m⟩
    exact Prod.ext (Fin.ext (by simp [indexForm_unique (r := r) (m := m)]))
      (indexForm_unique (r := r) (m := m)).1

namespace Bloch

local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

private noncomputable def cycleIndex (e : ℤ ≃ ρ × ℤ) := e.trans
  (Equiv.prodCongr (Equiv.refl ρ) (Equiv.neg ℤ))

private noncomputable def transform (e : ℤ ≃ ρ × ℤ) :
    ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ ρ) 2 haar :=
  (LinearIsometryEquiv.ofSurjective
    (lp.reindexIsometry (cycleIndex e) (cycleIndex e).injective)
    (lp.reindexIsometry_surjective (cycleIndex e))).trans
      (Lp.vectorBasis haar fourierBasis).repr.symm

private theorem coeFn_transform_single (e : ℤ ≃ ρ × ℤ) (x : ℤ) :
    transform e (lp.single 2 x 1) =ᵐ[haar] fun t : Circle1 ↦
      EuclideanSpace.single (e x).1 (fourier (-(e x).2) t) := by
  change (Lp.vectorBasis haar fourierBasis).repr.symm
    (lp.reindexIsometry (cycleIndex e) (cycleIndex e).injective (lp.single 2 x 1)) =ᵐ[haar] _
  rw [lp.reindexIsometry_single, HilbertBasis.repr_symm_single]
  refine (Lp.coeFn_vectorBasis haar fourierBasis (cycleIndex e x)).trans ?_
  have h : (fourierBasis (T := 1) (-(e x).2) : Circle1 → ℂ) =ᵐ[haar] fourier (-(e x).2) := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp 2 _
  filter_upwards [h] with t ht
  change EuclideanSpace.single (e x).1 (fourierBasis (-(e x).2) t) = _
  rw [ht]

end Bloch

local notation "Fine" => Fin (4 * d.b)
local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

private noncomputable def layout : Slots ≃ Fine :=
  Equiv.ofBijective _ (bankLayout_bijective d.a d.b d.one_le_a d.a_lt_b)

private noncomputable def inputIndex : ℤ ≃ Slots × ℤ :=
  (indexForm (4 * d.b)).trans (Equiv.prodCongr d.layout.symm (Equiv.refl ℤ))

private theorem inputIndex_symm (s : Slots) (m : ℤ) :
    d.inputIndex.symm (s, m) =
      (bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) + (4 * d.b : ℕ) * m := rfl

private noncomputable def representative (t : Circle1) : ℝ :=
  (AddCircle.equivIoc 1 0 t : ℝ)

private noncomputable def fibre (α : ℝ) :
    EuclideanSpace ℂ Slots ≃ₗᵢ[ℂ] EuclideanSpace ℂ Fine :=
  (d.map_isometryEquiv α).choose

private theorem fibre_apply (α : ℝ) (v : EuclideanSpace ℂ Slots) :
    d.fibre α v = d.map α v := DFunLike.congr_fun (d.map_isometryEquiv α).choose_spec v

private theorem measurable_fibre (hG : Measurable d.G) :
    StronglyMeasurable fun t : Circle1 ↦ (d.fibre (representative t)).toLinearIsometry
      |>.toContinuousLinearMap := by
  let b := EuclideanSpace.basisFun Slots ℂ
  have hre : Measurable representative :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable
  have h (α : ℝ) : (d.fibre α : EuclideanSpace ℂ Slots →L[ℂ] EuclideanSpace ℂ Fine) =
      ∑ i : Slots, (innerSL ℂ (b i)).smulRight (d.map α (b i)) := by
    ext1 v
    rw [sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    change d.fibre α v = _
    rw [d.fibre_apply]
    simp_rw [← map_smul, ← map_sum, b.sum_repr']
  change StronglyMeasurable (fun t : Circle1 ↦
    (d.fibre (representative t) : EuclideanSpace ℂ Slots →L[ℂ] EuclideanSpace ℂ Fine))
  apply Measurable.stronglyMeasurable
  simp_rw [h]
  exact Finset.measurable_sum _ fun i _ ↦
    ((ContinuousLinearMap.smulRightL ℂ _ _ (innerSL ℂ (b i))).continuous.measurable).comp
      ((d.measurable_apply_map hG (b i)).comp hre)

private noncomputable def lineIso (hG : Measurable d.G) :
    ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) :=
  ((Bloch.transform d.inputIndex).trans
    (Lp.pointwiseIsometryEquiv (fun t ↦ d.fibre (representative t))
      (d.measurable_fibre hG))).trans
      (Bloch.transform (indexForm (4 * d.b))).symm

private theorem inner_lineIso (hG : Measurable d.G) (y z : ℤ) :
    ⟪lp.single 2 y 1, d.lineIso hG (lp.single 2 z 1)⟫_ℂ = lineKernel d y z := by
  obtain ⟨⟨r, m'⟩, rfl⟩ := (indexForm (4 * d.b)).symm.surjective y
  obtain ⟨⟨s, m⟩, rfl⟩ := d.inputIndex.symm.surjective z
  let x := (indexForm (4 * d.b)).symm (r, m')
  let u := d.inputIndex.symm (s, m)
  have he₁ : indexForm (4 * d.b) x = (r, m') := (indexForm (4 * d.b)).apply_symm_apply _
  have he₂ : d.inputIndex u = (s, m) := d.inputIndex.apply_symm_apply _
  have hsub : lineKernel d x u = _ := lineKernel_at_periods d d.layout.injective r s m' m
  change ⟪lp.single 2 x 1, d.lineIso hG (lp.single 2 u 1)⟫_ℂ = lineKernel d x u
  rw [hsub, ← (Bloch.transform (indexForm (4 * d.b))).inner_map_map]
  simp only [lineIso, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [L2.inner_def]
  let g (t : Circle1) : ℂ := fourier (m' - m) t *
    (d.map (representative t) (EuclideanSpace.single s 1)) r
  trans ∫ t : Circle1, g t ∂haar
  · apply integral_congr_ae
    have hr := Bloch.coeFn_transform_single (indexForm (4 * d.b)) x
    have hs := Bloch.coeFn_transform_single d.inputIndex u
    rw [he₁] at hr
    rw [he₂] at hs
    let A := fun t : Circle1 ↦ d.fibre (representative t)
    let hA := d.measurable_fibre hG
    let F := Bloch.transform d.inputIndex (lp.single 2 u 1)
    filter_upwards [hr, hs, Lp.coeFn_pointwiseIsometryEquiv A hA F] with t ht hu hv
    change ⟪Bloch.transform (indexForm (4 * d.b)) (lp.single 2 x 1) t,
      Lp.pointwiseIsometryEquiv A hA F t⟫_ℂ = g t
    change Lp.pointwiseIsometryEquiv A hA F t = d.fibre (representative t) (F t) at hv
    change F t = _ at hu
    have hsmul : EuclideanSpace.single s (fourier (-m) t) =
        fourier (-m) t • EuclideanSpace.single s 1 := by
      ext i
      by_cases h : i = s <;> simp [h]
    rw [ht, hv, d.fibre_apply, hu, hsmul, map_smul, EuclideanSpace.inner_single_left,
      PiLp.smul_apply, smul_eq_mul, ← fourier_neg, neg_neg]
    simp only [g]
    rw [sub_eq_add_neg, fourier_add, mul_assoc]
  · have hvol : (volume : Measure Circle1) = haar := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      simp
    rw [← hvol, ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
    apply intervalIntegral.integral_congr_ae'
    · filter_upwards with α hα
      have ha : α ∈ Ioc (0 : ℝ) (0 + 1) := by simpa using hα
      have hr : representative (α : Circle1) = α := by
        unfold representative
        rw [AddCircle.equivIoc_coe_eq ha]
      simp only [g]
      rw [hr, fourier_coe_apply]
      push_cast
      congr 2
      ring
    · filter_upwards with α hα
      exact (not_lt_of_ge zero_le_one (hα.1.trans_le hα.2)).elim

private theorem lineKernel_periodic (y z : ℤ) :
    lineKernel d (y + (4 * d.b : ℕ)) (z + (4 * d.b : ℕ)) = lineKernel d y z := by
  obtain ⟨⟨r,t⟩,rfl⟩ := (indexForm (4 * d.b)).symm.surjective y
  obtain ⟨⟨s,m⟩,rfl⟩ := d.inputIndex.symm.surjective z
  have h₁ : (indexForm (4 * d.b)).symm (r,t) + (4 * d.b : ℕ) =
      (indexForm (4 * d.b)).symm (r,t+1) := by
    change (↑(r : ℕ) : ℤ) + (4 * d.b : ℕ) * t + (4 * d.b : ℕ) =
      (↑(r : ℕ) : ℤ) + (4 * d.b : ℕ) * (t + 1)
    ring
  have h₂ : d.inputIndex.symm (s,m) + (4 * d.b : ℕ) = d.inputIndex.symm (s,m+1) := by
    rw [d.inputIndex_symm, d.inputIndex_symm]
    ring
  rw [h₁, h₂]
  change lineKernel d ((r : ℕ) + (4 * d.b : ℕ) * (t + 1))
      ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) + (4 * d.b : ℕ) * (m + 1)) =
    lineKernel d ((r : ℕ) + (4 * d.b : ℕ) * t)
      ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) + (4 * d.b : ℕ) * m)
  simp_rw [lineKernel_at_periods d d.layout.injective]
  simp

/-- The line kernel is the kernel of a unitary commuting with translation by one bank period.
`module: ratio-bank-line.unitary` -/
theorem lineUnitary (hG : Measurable d.G) :
    ∃ Q : unitary (ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)),
      (∀ y z, ⟪lp.single 2 y 1, Q.1 (lp.single 2 z 1)⟫_ℂ = lineKernel d y z) ∧
      let T := (lineReindex (· + (4 * d.b : ℕ)) (fun _ _ h ↦ add_right_cancel h))
        |>.toContinuousLinearMap
      Q.1 ∘L T = T ∘L Q.1 := by
  refine ⟨Unitary.linearIsometryEquiv.symm (d.lineIso hG), d.inner_lineIso hG, ?_⟩
  let J := lineReindex (· + (4 * d.b : ℕ)) (fun _ _ h ↦ add_right_cancel h)
  change (d.lineIso hG : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) ∘L J.toContinuousLinearMap =
     J.toContinuousLinearMap ∘L (d.lineIso hG : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))
  apply lp.ext_unit_coordinate
  intro z
  apply lp.ext
  funext y
  obtain ⟨y, rfl⟩ := (Equiv.addRight ((4 * d.b : ℕ) : ℤ)).surjective y
  change d.lineIso hG (J (lp.single 2 z 1)) (y + (4 * d.b : ℕ)) =
    J (d.lineIso hG (lp.single 2 z 1)) (y + (4 * d.b : ℕ))
  have h := J.inner_map_map (lp.single 2 y 1) (d.lineIso hG (lp.single 2 z 1))
  have hJ (i : ℤ) : J (lp.single 2 i 1) = lp.single 2 (i + (4 * d.b : ℕ)) 1 :=
    lineReindex_single _ _ _ _
  rw [hJ] at h ⊢
  simp only [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul] at h
  rw [h]
  have hker (p q : ℤ) : d.lineIso hG (lp.single 2 q 1) p = lineKernel d p q := by
    simpa only [lp.inner_single_left, RCLike.inner_apply', map_one, one_mul] using
      d.inner_lineIso hG p q
  rw [hker, hker, d.lineKernel_periodic]

end CftAnyons.RatioBank
