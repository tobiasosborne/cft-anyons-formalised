/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LineKernel
public import CftAnyons.Defs.LineReindex
public import CftAnyons.ForMathlib.LpAdjoint
public import CftAnyons.Results.Modes.BankLayout
public import CftAnyons.Results.Modes.RatioBankLine.FermiBand
public import CftAnyons.Results.Modes.RatioBankLine.FibreMeasurability
public import CftAnyons.Results.Modes.RatioBankUnitary

/-! # The ratio bank on the integer line -/

@[expose] public section

open Complex MeasureTheory Set
open scoped InnerProductSpace InnerProduct Real ComplexConjugate lp

namespace CftAnyons.RatioBank

variable (d : RatioBank)

local notation "Slots" => Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)
local notation "Fine" => Fin (4 * d.b)
local notation "Circle1" => AddCircle (1 : ℝ)
local notation "haar" => (@AddCircle.haarAddCircle 1 (by infer_instance))

private noncomputable def layout : Slots ≃ Fine :=
  Equiv.ofBijective _ (bankLayout_bijective d.a d.b d.one_le_a d.a_lt_b)

private noncomputable def inputIndex : ℤ ≃ Slots × ℤ :=
  (Int.periodEquiv (4 * d.b)).trans (Equiv.prodCongr d.layout.symm (Equiv.refl ℤ))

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
  ((Lp.blochTransform d.inputIndex).trans
    (Lp.pointwiseIsometryEquiv (fun t ↦ d.fibre (representative t))
      (d.measurable_fibre hG))).trans
      (Lp.blochTransform (Int.periodEquiv (4 * d.b))).symm

private theorem inner_lineIso (hG : Measurable d.G) (y z : ℤ) :
    ⟪lp.single 2 y 1, d.lineIso hG (lp.single 2 z 1)⟫_ℂ = lineKernel d y z := by
  obtain ⟨⟨r, m'⟩, rfl⟩ := (Int.periodEquiv (4 * d.b)).symm.surjective y
  obtain ⟨⟨s, m⟩, rfl⟩ := d.inputIndex.symm.surjective z
  let x := (Int.periodEquiv (4 * d.b)).symm (r, m')
  let u := d.inputIndex.symm (s, m)
  have he₁ : Int.periodEquiv (4 * d.b) x = (r, m') :=
    (Int.periodEquiv (4 * d.b)).apply_symm_apply _
  have he₂ : d.inputIndex u = (s, m) := d.inputIndex.apply_symm_apply _
  have hsub : lineKernel d x u = _ := lineKernel_at_periods d d.layout.injective r s m' m
  change ⟪lp.single 2 x 1, d.lineIso hG (lp.single 2 u 1)⟫_ℂ = lineKernel d x u
  rw [hsub, ← (Lp.blochTransform (Int.periodEquiv (4 * d.b))).inner_map_map]
  simp only [lineIso, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [L2.inner_def]
  let g (t : Circle1) : ℂ := fourier (m' - m) t *
    (d.map (representative t) (EuclideanSpace.single s 1)) r
  trans ∫ t : Circle1, g t ∂haar
  · apply integral_congr_ae
    have hr := Lp.coeFn_blochTransform_single (Int.periodEquiv (4 * d.b)) x
    have hs := Lp.coeFn_blochTransform_single d.inputIndex u
    rw [he₁] at hr
    rw [he₂] at hs
    let A := fun t : Circle1 ↦ d.fibre (representative t)
    let hA := d.measurable_fibre hG
    let F := Lp.blochTransform d.inputIndex (lp.single 2 u 1)
    filter_upwards [hr, hs, Lp.coeFn_pointwiseIsometryEquiv A hA F] with t ht hu hv
    change ⟪Lp.blochTransform (Int.periodEquiv (4 * d.b)) (lp.single 2 x 1) t,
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
  obtain ⟨⟨r,t⟩,rfl⟩ := (Int.periodEquiv (4 * d.b)).symm.surjective y
  obtain ⟨⟨s,m⟩,rfl⟩ := d.inputIndex.symm.surjective z
  have h₁ : (Int.periodEquiv (4 * d.b)).symm (r,t) + (4 * d.b : ℕ) =
      (Int.periodEquiv (4 * d.b)).symm (r,t+1) := by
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

private theorem coarse_at_index (s : Fin (4 * d.a)) (m : ℤ) :
    bankCoarseSite d.a d.b ((Int.periodEquiv (4 * d.a)).symm (s,m)) =
      d.inputIndex.symm (.inl s,m) := by
  rw [d.inputIndex_symm]
  change bankCoarseSite d.a d.b ((s : ℕ) + (4 * d.a : ℕ) * m) = _
  push_cast
  rw [bankCoarseSite_add_period d.one_le_a]
  exact congrArg (· + (4 : ℤ) * d.b * m) (bankLayout_inl d.one_le_a d.a_lt_b s).symm

private theorem filled_at_index (s : Fin (2 * d.shift)) (m : ℤ) :
    bankDetailSite d.a d.b 0 ((Int.periodEquiv (2 * d.shift)).symm (s,m)) =
      d.inputIndex.symm (.inr (.inl s),m) := by
  rw [d.inputIndex_symm]
  change bankDetailSite d.a d.b 0 ((s : ℕ) + (2 * d.shift : ℕ) * m) = _
  push_cast
  have hD : (d.shift : ℤ) = (d.b : ℤ) - d.a := Int.ofNat_sub d.a_lt_b.le
  rw [hD, bankDetailSite_add_period d.a_lt_b]
  exact congrArg (· + (4 : ℤ) * d.b * m) (bankLayout_inr_inl d.one_le_a d.a_lt_b s).symm

/-- Distinct coarse slots occupy distinct sites on the line. `db: bank-coarse-site` -/
theorem coarse_injective : Function.Injective (bankCoarseSite d.a d.b) := by
  intro x y h
  obtain ⟨⟨r,m⟩, rfl⟩ := (Int.periodEquiv (4 * d.a)).symm.surjective x
  obtain ⟨⟨s,n⟩, rfl⟩ := (Int.periodEquiv (4 * d.a)).symm.surjective y
  rw [d.coarse_at_index, d.coarse_at_index] at h
  have hh := Prod.mk.inj (d.inputIndex.symm.injective h)
  simp [Sum.inl.inj hh.1, hh.2]

/-- Distinct filled detail slots occupy distinct sites on the line. `db: bank-detail-site` -/
theorem filled_injective : Function.Injective (bankDetailSite d.a d.b 0) := by
  intro x y h
  obtain ⟨⟨r,m⟩, rfl⟩ := (Int.periodEquiv (2 * d.shift)).symm.surjective x
  obtain ⟨⟨s,n⟩, rfl⟩ := (Int.periodEquiv (2 * d.shift)).symm.surjective y
  rw [d.filled_at_index, d.filled_at_index] at h
  have hh := Prod.mk.inj (d.inputIndex.symm.injective h)
  simp [Sum.inl.inj (Sum.inr.inj hh.1), hh.2]

private theorem bloch_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : ℤ ≃ ι × ℤ) (e' : ℤ ≃ κ × ℤ) (g : ι → κ) (f : ℤ → ℤ)
    (hf : Function.Injective f) (V : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ κ)
    (hlabel : ∀ x, e' (f x) = (g (e x).1, (e x).2))
    (hV : ∀ i c, V (EuclideanSpace.single i c) = EuclideanSpace.single (g i) c) :
    (Lp.blochTransform e').toLinearIsometry.toContinuousLinearMap ∘L
      (lineReindex f hf).toContinuousLinearMap =
      V.compLpL 2 haar ∘L (Lp.blochTransform e).toLinearIsometry.toContinuousLinearMap := by
  apply lp.ext_unit_coordinate
  intro x
  change Lp.blochTransform e' (lineReindex f hf (lp.single 2 x 1)) =
    V.compLp (Lp.blochTransform e (lp.single 2 x 1))
  rw [lineReindex_single]
  apply Lp.ext
  have h := Lp.coeFn_blochTransform_single e' (f x)
  rw [hlabel] at h
  filter_upwards [h, Lp.coeFn_blochTransform_single e x,
    V.coeFn_compLp (Lp.blochTransform e (lp.single 2 x 1))] with α h₁ h₂ h₃
  rw [h₁, h₃, h₂, hV]

private noncomputable abbrev standardBloch (p : ℕ) [NeZero p] :=
  Lp.blochTransform (Int.periodEquiv (4 * p))

private theorem coarse_bloch :
    (Lp.blochTransform d.inputIndex).toLinearIsometry.toContinuousLinearMap ∘L
      (lineReindex (bankCoarseSite d.a d.b) d.coarse_injective).toContinuousLinearMap =
      d.coarse.toContinuousLinearMap.compLpL 2 haar ∘L
        (standardBloch d.a).toLinearIsometry.toContinuousLinearMap := by
  apply bloch_reindex (g := Sum.inl)
  · intro x
    obtain ⟨⟨r,m⟩, rfl⟩ := (Int.periodEquiv (4 * d.a)).symm.surjective x
    rw [d.coarse_at_index, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · intro r c
    ext (s | s)
    · change d.coarse (EuclideanSpace.single r c) (.inl s) = _
      simp [d.coarse_apply, Pi.single_apply]
    · change d.coarse (EuclideanSpace.single r c) (.inr s) = _
      simp [d.coarse_apply]

private theorem filled_bloch :
    (Lp.blochTransform d.inputIndex).toLinearIsometry.toContinuousLinearMap ∘L
      (lineReindex (bankDetailSite d.a d.b 0) d.filled_injective).toContinuousLinearMap =
      (d.detail 0).toContinuousLinearMap.compLpL 2 haar ∘L
        LinearIsometry.toContinuousLinearMap
          (Lp.blochTransform (Int.periodEquiv (2 * d.shift))).toLinearIsometry := by
  apply bloch_reindex (g := Sum.inr ∘ Sum.inl)
  · intro x
    obtain ⟨⟨r,m⟩, rfl⟩ := (Int.periodEquiv (2 * d.shift)).symm.surjective x
    rw [d.filled_at_index, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  · intro r c
    ext (s | s | s)
    · change d.detail 0 (EuclideanSpace.single r c) (.inl s) = _
      simp [d.detail_zero_apply]
    · change d.detail 0 (EuclideanSpace.single r c) (.inr (.inl s)) = _
      simp [d.detail_zero_apply, Pi.single_apply]
    · change d.detail 0 (EuclideanSpace.single r c) (.inr (.inr s)) = _
      simp [d.detail_zero_apply]

private noncomputable def runBand (p : ℕ) (α : ℝ) :=
  Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -(p : ℝ) < j ∧ j ≤ p ∧
    x = planeWaveVec (4 * p) j}

local notation "adj" => ContinuousLinearMap.adjoint
private noncomputable abbrev coarseCLM := d.coarse.toContinuousLinearMap
private noncomputable abbrev filledCLM := (d.detail 0).toContinuousLinearMap
private noncomputable abbrev coarseLine :=
  (lineReindex (bankCoarseSite d.a d.b) d.coarse_injective).toContinuousLinearMap
private noncomputable abbrev filledLine :=
  (lineReindex (bankDetailSite d.a d.b 0) d.filled_injective).toContinuousLinearMap

local notation "Bin" => Lp.blochTransform d.inputIndex
local notation "Bc" => standardBloch d.a
local notation "BD" => Lp.blochTransform (Int.periodEquiv (2 * d.shift))
local notation "Bout" => standardBloch d.b

private noncomputable def inputFermi : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  d.coarseLine ∘L fermiProjection (1 / 2) ∘L d.coarseLine† + d.filledLine ∘L d.filledLine†

private theorem coeFn_inputFermi (v : ℓ²(ℤ, ℂ)) :
    Bin (d.inputFermi v) =ᵐ[haar] fun t ↦
      d.coarseCLM ((runBand d.a (representative t)).starProjection (adj d.coarseCLM (Bin v t))) +
        d.filledCLM (adj d.filledCLM (Bin v t)) := by
  have hc := DFunLike.congr_fun d.coarse_bloch (fermiProjection (1 / 2) (adj d.coarseLine v))
  have hd := DFunLike.congr_fun d.filled_bloch (adj d.filledLine v)
  have hc' := ContinuousLinearMap.adjoint_intertwine Bc Bin d.coarseLine
    (d.coarseCLM.compLpL 2 haar) d.coarse_bloch v
  have hd' := ContinuousLinearMap.adjoint_intertwine BD Bin d.filledLine
    (d.filledCLM.compLpL 2 haar) d.filled_bloch v
  change Bc (adj d.coarseLine v) = adj (d.coarseCLM.compLpL 2 haar) (Bin v) at hc'
  change BD (adj d.filledLine v) = adj (d.filledCLM.compLpL 2 haar) (Bin v) at hd'
  rw [ContinuousLinearMap.adjoint_compLp] at hc' hd'
  change Bc (adj d.coarseLine v) = (adj d.coarseCLM).compLp (Bin v) at hc'
  change BD (adj d.filledLine v) = (adj d.filledCLM).compLp (Bin v) at hd'
  change Bin (d.coarseLine (fermiProjection (1 / 2) (adj d.coarseLine v))) =
    d.coarseCLM.compLp (Bc (fermiProjection (1 / 2) (adj d.coarseLine v))) at hc
  change Bin (d.filledLine (adj d.filledLine v)) =
    d.filledCLM.compLp (BD (adj d.filledLine v)) at hd
  change ⇑(Bin (d.coarseLine (fermiProjection (1 / 2) (adj d.coarseLine v)) +
    d.filledLine (adj d.filledLine v))) =ᵐ[haar] _
  rw [map_add, hc, hd, hd']
  filter_upwards [Lp.coeFn_add
      (d.coarseCLM.compLp (Bc (fermiProjection (1 / 2) (adj d.coarseLine v))))
      (d.filledCLM.compLp ((adj d.filledCLM).compLp (Bin v))),
    d.coarseCLM.coeFn_compLp (Bc (fermiProjection (1 / 2) (adj d.coarseLine v))),
    d.filledCLM.coeFn_compLp ((adj d.filledCLM).compLp (Bin v)),
    (adj d.coarseCLM).coeFn_compLp (Bin v), (adj d.filledCLM).coeFn_compLp (Bin v),
    coeFn_bloch_fermi d.a (adj d.coarseLine v)] with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, h₃, h₆, hc', h₄, h₅]
  rfl

private theorem fibre_projection_sum (U : Submodule ℂ (EuclideanSpace ℂ (Fin (4 * d.a))))
    (w : EuclideanSpace ℂ Slots) :
    (U.map d.coarse.toLinearMap ⊔ LinearMap.range (d.detail 0).toLinearMap).starProjection w =
      d.coarseCLM (U.starProjection (adj d.coarseCLM w)) + d.filledCLM (adj d.filledCLM w) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, U.starProjection_apply_mem _, rfl⟩)
      (Submodule.mem_sup_right ⟨_, rfl⟩)
  · apply (Submodule.mem_orthogonal _ _).mpr
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    change ⟪d.coarse y + d.detail 0 z, w - (d.coarse (U.starProjection (adj d.coarseCLM w)) +
      d.detail 0 (adj d.filledCLM w))⟫_ℂ = 0
    rw [inner_sub_right, inner_add_left, inner_add_left, inner_add_right, inner_add_right,
      d.inner_coarse_detail, inner_eq_zero_symm.mp (d.inner_coarse_detail 0 _ _),
      d.coarse.inner_map_map, (d.detail 0).inner_map_map, add_zero, zero_add]
    change ⟪d.coarseCLM y, w⟫_ℂ + ⟪d.filledCLM z, w⟫_ℂ -
      (⟪y, U.starProjection (adj d.coarseCLM w)⟫_ℂ + ⟪z, adj d.filledCLM w⟫_ℂ) = 0
    rw [← ContinuousLinearMap.adjoint_inner_right d.coarseCLM,
      ← ContinuousLinearMap.adjoint_inner_right d.filledCLM,
      ← U.inner_starProjection_left_eq_right, U.starProjection_eq_self_iff.mpr hy, sub_self]

private theorem fibre_intertwine (t : Circle1) (w : EuclideanSpace ℂ Slots) :
    d.fibre (representative t)
        (d.coarseCLM ((runBand d.a (representative t)).starProjection (adj d.coarseCLM w)) +
          d.filledCLM (adj d.filledCLM w)) =
      (runBand d.b (representative t)).starProjection (d.fibre (representative t) w) := by
  let α := representative t
  let e := (d.fibre α).toLinearIsometry
  rw [← d.fibre_projection_sum]
  change e (((runBand d.a α).map d.coarse.toLinearMap ⊔
    LinearMap.range (d.detail 0).toLinearMap).starProjection w) =
    (runBand d.b α).starProjection (e w)
  rw [e.map_starProjection]
  have hcoarse : (runBand d.a α).map d.coarse.toLinearMap =
      Submodule.span ℂ {x | ∃ j, (∃ m : ℤ, j = m + α) ∧ -d.a < j ∧ j ≤ d.a ∧
        x = d.coarse (planeWaveVec (4 * d.a) j)} := by
    rw [runBand, Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    apply Set.ext
    intro x
    constructor
    · rintro ⟨_, ⟨j,h1,h2,h3,rfl⟩,rfl⟩
      exact ⟨j,h1,h2,h3,rfl⟩
    · rintro ⟨j,h1,h2,h3,rfl⟩
      exact ⟨_, ⟨j,h1,h2,h3,rfl⟩, rfl⟩
  have he : e.toLinearMap = d.map α := (d.map_isometryEquiv α).choose_spec
  apply congrArg (fun P : Submodule ℂ (EuclideanSpace ℂ (Fin (4 * d.b))) ↦
    P.starProjection (e w))
  rw [hcoarse, he, runBand]
  have hm := d.map_run α 0
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hm
  rw [hm]

private theorem coeFn_lineIso_bloch (hG : Measurable d.G) (v : ℓ²(ℤ, ℂ)) :
    Bout (d.lineIso hG v) =ᵐ[haar] fun t ↦ d.fibre (representative t) (Bin v t) := by
  change Bout ((Bout).symm
    (Lp.pointwiseIsometryEquiv (fun t ↦ d.fibre (representative t)) (d.measurable_fibre hG)
      (Bin v))) =ᵐ[haar] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Lp.coeFn_pointwiseIsometryEquiv _ _ _

/-- The line operator with the bank kernel carries the input occupation projection to the line
Fermi projection. `module: ratio-bank-line.fermi` -/
theorem lineUnitary_conj_fermi (hG : Measurable d.G)
    (Q : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))
    (hQ : ∀ y z, ⟪lp.single 2 y 1, Q (lp.single 2 z 1)⟫_ℂ = lineKernel d y z) :
    let Jc := (lineReindex (bankCoarseSite d.a d.b) d.coarse_injective).toContinuousLinearMap
    let JF := (lineReindex (bankDetailSite d.a d.b 0) d.filled_injective).toContinuousLinearMap
    Q ∘L (Jc ∘L fermiProjection (1 / 2) ∘L Jc† + JF ∘L JF†) ∘L Q† =
      fermiProjection (1 / 2) := by
  let e := d.lineIso hG
  have hQ' : Q = (e : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) :=
    lp.ext_matrix_entries fun y z ↦ (hQ y z).trans (d.inner_lineIso hG y z).symm
  have hcomm : Q ∘L d.inputFermi = fermiProjection (1 / 2) ∘L Q := by
    rw [hQ']
    ext1 v
    apply (Bout).injective
    apply Lp.ext
    change Bout (e (d.inputFermi v)) =ᵐ[haar] Bout (fermiProjection (1 / 2) (e v))
    filter_upwards [d.coeFn_lineIso_bloch hG (d.inputFermi v), d.coeFn_inputFermi v,
      coeFn_bloch_fermi d.b (e v), d.coeFn_lineIso_bloch hG v] with t hx hy hz hw
    rw [hx, hy, hz, hw]
    exact d.fibre_intertwine t (Bin v t)
  change Q ∘L d.inputFermi ∘L Q† = fermiProjection (1 / 2)
  rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc, hQ']
  ext1 v
  change fermiProjection (1 / 2) (e (adj (e : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) v)) = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  simp

end CftAnyons.RatioBank
