/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Sea
public import CftAnyons.ForMathlib.ExteriorPowerInner
public import CftAnyons.ForMathlib.ExteriorPowerMap
public import CftAnyons.ForMathlib.ExteriorPowerMinors
public import CftAnyons.Results.Modes.PlaneWaves
public import CftAnyons.Results.Modes.RatioBankRouting
public import CftAnyons.Results.Modes.RatioBankRules
public import CftAnyons.Results.Modes.RatioBankUnitary

import CftAnyons.ForMathlib.ExteriorPowerDet
import CftAnyons.ForMathlib.GridInterval
import CftAnyons.ForMathlib.PermInversions

/-! # The bank of any ratio gives the Neveu–Schwarz and Ramond seas the same phase

For ratio bank data `d` and a twist `α ∈ {1/2, 1}`, the second quantisation of `d.map α`
sends the half-filled sea on the coarse ring, wedged with the filled detail ring `0` in the
site basis, to the half-filled sea on the fine ring times an explicit phase
(`RatioBank.extMap_sea`). The phase is the same at the two twists
(`RatioBank.seaPhase_one_eq_half`), and the same formula holds for excited occupation sets
whose changed labels are routed by the bank (`RatioBank.extMap_excited`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Real

namespace CftAnyons.RatioBank

variable (d : RatioBank)

/-- The numerical facts on ratio bank data used in this file. -/
private theorem basic_facts :
    (0 : ℝ) < d.a ∧ (0 : ℝ) < d.b ∧ (0 : ℝ) < d.shift ∧ (d.a : ℝ) + d.shift = d.b ∧
      (0 : ℝ) < d.width ∧ d.width < d.a ∧ d.width < d.shift ∧ (d.a : ℝ) < d.b := by
  have ha : (0 : ℝ) < d.a := by exact_mod_cast NeZero.pos d.a
  have hb : (0 : ℝ) < d.b := by exact_mod_cast NeZero.pos d.b
  have hD : (0 : ℝ) < d.shift := by exact_mod_cast NeZero.pos d.shift
  have hab : (d.a : ℝ) < d.b := by exact_mod_cast d.a_lt_b
  refine ⟨ha, hb, hD, by rw [d.cast_shift]; linarith, d.width_pos, ?_, ?_, hab⟩
  · have := d.width_lt_a; linarith
  · have := d.width_lt_shift; linarith

/-- The two twists `1/2` and `1` lie in `(0, 1]`. -/
private theorem alpha_facts {α : ℝ} (hα : α = 1 / 2 ∨ α = 1) : 0 < α ∧ α ≤ 1 := by
  rcases hα with rfl | rfl <;> norm_num

/-- Translating a label in `ℤ + α` by an integer stays in `ℤ + α`. -/
private theorem grid_add_int {α x : ℝ} (hx : ∃ k : ℤ, x = k + α) (m : ℤ) :
    ∃ k : ℤ, x + m = k + α := by
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k + m, by push_cast; ring⟩

/-- The phase at the Ramond twist equals the phase at the Neveu–Schwarz twist.
`module: ratio-bank-phase.one_phase` -/
theorem seaPhase_one_eq_half :
    let c : ℝ → ℂ := fun α ↦ (starRingEnd ℂ)
        (Matrix.det (Matrix.of fun y k : Fin (2 * d.shift) ↦
          planeWave (2 * d.shift) (k : ℕ) ((y : ℕ) : ℤ))) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) * Complex.I) *
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I)
    c 1 = c (1 / 2) := by
  intro c
  have hexp : ∀ x y : ℝ, Complex.exp (↑x * Complex.I) * Complex.exp (↑y * Complex.I) =
      Complex.exp (↑(x + y) * Complex.I) := by
    intro x y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have key : ∃ n : ℤ,
      -(Real.pi * (1 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
          Real.pi * (-1) ^ (d.shift + 1) * 1 / 2 =
        -(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
          Real.pi * (-1) ^ (d.shift + 1) * 0 / 2 + 2 * Real.pi * n := by
    rcases Nat.even_or_odd d.shift with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (d.shift + 1) = -1 := by
        have hodd : Odd (d.shift + 1) := ⟨t, by omega⟩
        exact hodd.neg_one_pow
      rw [hs]
      have hD : (d.shift : ℝ) = 2 * t := by
        have h2t : d.shift = 2 * t := by omega
        exact_mod_cast h2t
      rw [hD]
      push_cast
      ring
    · refine ⟨-(t : ℤ), ?_⟩
      have hs : ((-1 : ℝ)) ^ (d.shift + 1) = 1 := by
        have heven : Even (d.shift + 1) := ⟨t + 1, by omega⟩
        exact heven.neg_one_pow
      rw [hs]
      have hD : (d.shift : ℝ) = 2 * t + 1 := by exact_mod_cast ht
      rw [hD]
      push_cast
      ring
  obtain ⟨n, hn⟩ := key
  change (starRingEnd ℂ) _ * Complex.exp _ * Complex.exp _ =
    (starRingEnd ℂ) _ * Complex.exp _ * Complex.exp _
  rw [ite_eq_left rfl, ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) = 1)]
  conv_lhs => rw [mul_assoc, hexp]
  conv_rhs => rw [mul_assoc, hexp]
  rw [hn]
  congr 1
  rw [show (↑(-(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
        Real.pi * (-1) ^ (d.shift + 1) * 0 / 2 + 2 * Real.pi * (n : ℝ)) * Complex.I) =
      (↑(-(Real.pi * (1 / 2 - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) +
        Real.pi * (-1) ^ (d.shift + 1) * 0 / 2) * Complex.I) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The excited occupation set on the fine ring has `2 * d.shift` more labels than the
excited occupation set on the coarse ring. -/
theorem card_excited (α : ℝ) (hα : α = 1 / 2 ∨ α = 1) (R P : Finset ℝ)
    (hR : ∀ j ∈ R, (∃ k : ℤ, j = k + α) ∧ -(d.a : ℝ) < j ∧ j ≤ (d.a : ℝ))
    (hP : ∀ j ∈ P, (∃ k : ℤ, j = k + α) ∧ -(2 * (d.a : ℝ)) < j ∧ j ≤ 2 * (d.a : ℝ) ∧
      (j ≤ -(d.a : ℝ) ∨ (d.a : ℝ) < j))
    (_hbound : ∀ j ∈ R ∪ P, d.width ≤ |j| ∧ |j| ≤ 2 * (d.a : ℝ) - d.width) :
    let A : Finset ℝ :=
      ((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ R) ∪ P
    let A' : Finset ℝ :=
      ((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
        R.image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
      P.image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))
    A'.card = A.card + 2 * d.shift := by
  intro A A'
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have hα01 := alpha_facts hα
  set FA : Finset ℝ := Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ) with hFA
  set FB : Finset ℝ := Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ) with hFB
  set r : ℝ → ℝ := fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ) with hr
  have hA : A = (FA \ R) ∪ P := rfl
  have hA' : A' = (FB \ R.image r) ∪ P.image r := rfl
  have hFAcard : FA.card = 2 * d.a := Finset.card_image_gridLabel
  have hFBcard : FB.card = 2 * d.b := Finset.card_image_gridLabel
  have memFA : ∀ {j : ℝ}, j ∈ FA ↔ (∃ t : ℤ, j = t + α) ∧ -(d.a : ℝ) < j ∧ j ≤ (d.a : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα01
  have memFB : ∀ {j : ℝ}, j ∈ FB ↔ (∃ t : ℤ, j = t + α) ∧ -(d.b : ℝ) < j ∧ j ≤ (d.b : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα01
  have hr_apply : ∀ j : ℝ, r j = if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ) :=
    fun j ↦ rfl
  have hr_inj : Function.Injective r := by
    intro x y hxy
    rw [hr_apply, hr_apply] at hxy
    split_ifs at hxy <;> linarith
  have hRsub : R ⊆ FA := fun j hj ↦ memFA.mpr (hR j hj)
  have hPdisj : Disjoint P FA := by
    refine Finset.disjoint_left.mpr fun j hjP hjF ↦ ?_
    obtain ⟨-, h₁, h₂⟩ := memFA.mp hjF
    obtain ⟨-, -, -, h₃ | h₃⟩ := hP j hjP <;> linarith
  have hrRsub : R.image r ⊆ FB := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hg, h₁, h₂⟩ := hR j hj
    rw [memFB]
    by_cases hj0 : 0 < j
    · have hg' : ∃ k : ℤ, r j = k + α := by
        obtain ⟨k, hk⟩ := grid_add_int hg (d.shift : ℤ)
        refine ⟨k, ?_⟩
        rw [hr_apply, ite_eq_left hj0]
        push_cast at hk
        linarith
      exact ⟨hg', by rw [hr_apply, ite_eq_left hj0]; linarith, by
        rw [hr_apply, ite_eq_left hj0]; linarith⟩
    · have hg' : ∃ k : ℤ, r j = k + α := by
        obtain ⟨k, hk⟩ := grid_add_int hg (-(d.shift : ℤ))
        refine ⟨k, ?_⟩
        rw [hr_apply, ite_eq_right hj0]
        push_cast at hk
        linarith
      exact ⟨hg', by rw [hr_apply, ite_eq_right hj0]; linarith, by
        rw [hr_apply, ite_eq_right hj0]; linarith⟩
  have hrPdisj : Disjoint (P.image r) FB := by
    refine Finset.disjoint_left.mpr fun z hzP hzF ↦ ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hzP
    obtain ⟨-, h₁, h₂⟩ := memFB.mp hzF
    obtain ⟨-, -, -, h₃ | h₃⟩ := hP j hj
    · have hj0 : ¬ 0 < j := by linarith
      rw [hr_apply, ite_eq_right hj0] at h₁
      linarith
    · have hj0 : 0 < j := by linarith
      rw [hr_apply, ite_eq_left hj0] at h₂
      linarith
  have hcardA : A.card = 2 * d.a - R.card + P.card := by
    rw [hA, Finset.card_union_of_disjoint (Disjoint.mono Finset.sdiff_subset le_rfl hPdisj.symm),
      Finset.card_sdiff, Finset.inter_eq_left.mpr hRsub, hFAcard]
  have hcardA' : A'.card = 2 * d.b - R.card + P.card := by
    rw [hA', Finset.card_union_of_disjoint
        (Disjoint.mono Finset.sdiff_subset le_rfl hrPdisj.symm), Finset.card_sdiff,
      Finset.inter_eq_left.mpr hrRsub, hFBcard, Finset.card_image_of_injective _ hr_inj,
      Finset.card_image_of_injective _ hr_inj]
  have hRle : R.card ≤ 2 * d.a := by
    have hle := Finset.card_le_card hRsub
    rwa [hFAcard] at hle
  have hab2 : 2 * d.b = 2 * d.a + 2 * d.shift := by
    have hs : d.shift = d.b - d.a := rfl
    have hlt := d.a_lt_b
    omega
  rw [hcardA', hcardA]
  omega

set_option maxHeartbeats 1600000 in
-- The proof is a single long computation with the label sets and the matched families in
-- scope, and exceeds the default heartbeat budget for one command.
/-- The bank at twist `α ∈ {1/2, 1}` acts on an excited occupation set wedged with the
filled detail ring `0` by multiplying with the sea phase. The set `A` is the occupied
coarse label set, obtained by removing the labels `R` from the coarse sea and adding the
labels `P` outside it, and `A'` is the occupied fine label set, obtained from `A` by the
routing `r j = j + d.shift` for `j > 0` and `r j = j - d.shift` for `j < 0`.
`module: ratio-bank-phase.phase_excited` -/
theorem extMap_excited (α : ℝ) (hα : α = 1 / 2 ∨ α = 1) (R P : Finset ℝ)
    (hR : ∀ j ∈ R, (∃ k : ℤ, j = k + α) ∧ -(d.a : ℝ) < j ∧ j ≤ (d.a : ℝ))
    (hP : ∀ j ∈ P, (∃ k : ℤ, j = k + α) ∧ -(2 * (d.a : ℝ)) < j ∧ j ≤ 2 * (d.a : ℝ) ∧
      (j ≤ -(d.a : ℝ) ∨ (d.a : ℝ) < j))
    (hbound : ∀ j ∈ R ∪ P, d.width ≤ |j| ∧ |j| ≤ 2 * (d.a : ℝ) - d.width) :
    let A : Finset ℝ :=
      ((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ R) ∪ P
    let A' : Finset ℝ :=
      ((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
        R.image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
      P.image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))
    let c : ℂ := (starRingEnd ℂ)
        (Matrix.det (Matrix.of fun y k : Fin (2 * d.shift) ↦
          planeWave (2 * d.shift) (k : ℕ) ((y : ℕ) : ℤ))) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) * Complex.I) *
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I)
    exteriorPower.map (A.card + 2 * d.shift) (d.map α)
        (exteriorPower.ιMulti ℂ (A.card + 2 * d.shift)
          (Fin.append
            (fun i : Fin A.card ↦ d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i)))
            (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1)))) =
      c • exteriorPower.ιMulti ℂ (A.card + 2 * d.shift)
        (fun i : Fin (A.card + 2 * d.shift) ↦ planeWaveVec (4 * d.b)
          (A'.orderEmbOfFin (d.card_excited α hα R P hR hP hbound) i)) := by
  intro A A' c
  obtain ⟨ha, hb, hD, habD, hw0, hwa, hwD, hab⟩ := d.basic_facts
  have hα01 := alpha_facts hα
  have hshift1 := d.one_le_shift
  have : NeZero (2 * d.shift) := ⟨by omega⟩
  set FA : Finset ℝ := Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ) with hFAdef
  set FB : Finset ℝ := Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ) with hFBdef
  set W : Finset ℝ := Finset.univ.image fun k : Fin (2 * d.shift) ↦
    α - (d.shift : ℝ) + (k : ℕ) with hWdef
  set r : ℝ → ℝ := fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ) with hrdef
  set f : ℝ → ℝ := fun j ↦ if j < d.width then j - (d.shift : ℝ) else j + (d.shift : ℝ) with hfdef
  set qhat : ℝ → ℝ := fun x ↦ if x < -(d.shift : ℝ) + d.width then
    x + 2 * (d.shift : ℝ) else x with hqhatdef
  set q : Fin (2 * d.shift) → ℝ := fun k ↦ α - (d.shift : ℝ) + (k : ℕ) with hqdef
  set Jset : Finset ℝ := A.filter (fun j ↦ |j| < d.width) with hJdef
  set μ : Fin (A.card + 2 * d.shift) → ℝ :=
    Fin.append (fun i ↦ f (A.orderEmbOfFin rfl i)) (fun k ↦ qhat (q k)) with hμdef
  have hA : A = (FA \ R) ∪ P := rfl
  have hA' : A' = (FB \ R.image r) ∪ P.image r := rfl
  have hFAcard : FA.card = 2 * d.a := Finset.card_image_gridLabel
  have hFBcard : FB.card = 2 * d.b := Finset.card_image_gridLabel
  have hWcard : W.card = 2 * d.shift := Finset.card_image_gridLabel
  have memFA : ∀ {j : ℝ}, j ∈ FA ↔ (∃ t : ℤ, j = t + α) ∧ -(d.a : ℝ) < j ∧ j ≤ (d.a : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα01
  have memFB : ∀ {j : ℝ}, j ∈ FB ↔ (∃ t : ℤ, j = t + α) ∧ -(d.b : ℝ) < j ∧ j ≤ (d.b : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα01
  have memW : ∀ {j : ℝ}, j ∈ W ↔
      (∃ t : ℤ, j = t + α) ∧ -(d.shift : ℝ) < j ∧ j ≤ (d.shift : ℝ) :=
    fun {j} ↦ Finset.mem_image_gridLabel_iff hα01
  have hcardA' : A'.card = A.card + 2 * d.shift := d.card_excited α hα R P hR hP hbound
  set Y : Fin (A.card + 2 * d.shift) → EuclideanSpace ℂ (Fin (4 * d.b)) :=
    fun i ↦ planeWaveVec (4 * d.b) (A'.orderEmbOfFin (d.card_excited α hα R P hR hP hbound) i)
    with hYdef
  set Z : Fin (A.card + 2 * d.shift) → EuclideanSpace ℂ (Fin (4 * d.b)) :=
    d.map α ∘ Fin.append (fun i ↦ d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i)))
      (fun k ↦ d.detail 0 (planeWaveVec (2 * d.shift) (q k))) with hZdef
  set Ŷ : Fin (A.card + 2 * d.shift) → EuclideanSpace ℂ (Fin (4 * d.b)) :=
    fun i ↦ planeWaveVec (4 * d.b) (μ i) with hŶdef
  set B : Matrix (Fin (2 * d.shift)) (Fin (2 * d.shift)) ℂ :=
    Matrix.of fun y k ↦ planeWave (2 * d.shift) (α - (d.shift : ℝ) + (k : ℕ)) ((y : ℕ) : ℤ)
    with hBdef
  set V : Matrix (Fin (2 * d.shift)) (Fin (2 * d.shift)) ℂ :=
    Matrix.of fun y k : Fin (2 * d.shift) ↦ planeWave (2 * d.shift) (k : ℕ) ((y : ℕ) : ℤ)
    with hVdef
  have hc : c = (starRingEnd ℂ) (Matrix.det V) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) * Complex.I) *
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I) := rfl
  have hshift1 := d.one_le_shift
  set cslot : ℝ → Fin (A.card + 2 * d.shift) := fun j ↦
    if h : j ∈ A then Fin.castAdd _ ((A.orderIsoOfFin rfl).symm ⟨j, h⟩)
    else ⟨0, by omega⟩ with hcslotdef
  set dslot : ℝ → Fin (A.card + 2 * d.shift) := fun j ↦
    if h : (if (0 : ℝ) < j then j - (d.shift : ℝ) else j + (d.shift : ℝ)) ∈ W then
      Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨_, h⟩)
    else ⟨0, by omega⟩ with hdslotdef
  have hr_apply : ∀ j, r j = if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ) :=
    fun j ↦ rfl
  have hf_apply : ∀ j, f j = if j < d.width then j - (d.shift : ℝ) else j + (d.shift : ℝ) :=
    fun j ↦ rfl
  have hqhat_apply : ∀ x, qhat x =
      if x < -(d.shift : ℝ) + d.width then x + 2 * (d.shift : ℝ) else x := fun x ↦ rfl
  have hf_mono : StrictMono f := by
    intro a b hab
    rw [hf_apply, hf_apply]
    split_ifs with h1 h2 h2 <;> linarith
  have habs : ∀ j ∈ R ∪ P, d.width ≤ j ∨ j ≤ -d.width := by
    intro j hj
    have hjb := (hbound j hj).1
    rcases abs_choice j with h | h <;> rw [h] at hjb
    · exact Or.inl hjb
    · exact Or.inr (by linarith)
  have hf_eq_r : ∀ j ∈ R ∪ P, f j = r j := by
    intro j hj
    rcases habs j hj with hj0 | hj0
    · rw [hf_apply, ite_eq_right (not_lt.mpr hj0), hr_apply, ite_eq_left (by linarith)]
    · have hjw : j < d.width := by linarith
      rw [hf_apply, ite_eq_left hjw, hr_apply, ite_eq_right (by linarith)]
  have hAgrid : ∀ j ∈ A, ∃ k : ℤ, j = k + α := by
    intro j hj
    rw [hA] at hj
    rcases Finset.mem_union.mp hj with hj | hj
    · exact (memFA.mp (Finset.mem_sdiff.mp hj).1).1
    · exact (hP j hj).1
  have hq_inj : Function.Injective q := by
    intro a b hab
    simp only [hqdef] at hab
    have hcast : ((a : ℕ) : ℝ) = (b : ℕ) := by linarith
    exact Fin.ext (Nat.cast_inj.mp hcast)
  have hq_grid : ∀ k, ∃ t : ℤ, q k = t + α := by
    intro k
    refine ⟨(k : ℤ) - d.shift, ?_⟩
    simp only [hqdef]
    push_cast
    ring
  have hq_bounds : ∀ k, -(d.shift : ℝ) < q k ∧ q k ≤ (d.shift : ℝ) := by
    intro k
    have hmem : q k ∈ W := Finset.mem_image_of_mem q (Finset.mem_univ k)
    exact ⟨(memW.mp hmem).2.1, (memW.mp hmem).2.2⟩
  have hqhat_range : ∀ {x : ℝ}, -(d.shift : ℝ) < x → x ≤ (d.shift : ℝ) →
      -(d.shift : ℝ) + d.width ≤ qhat x ∧ qhat x < (d.shift : ℝ) + d.width := by
    intro x h1 h2
    rw [hqhat_apply]
    split_ifs with h <;> constructor <;> linarith
  have hqhat_grid : ∀ {x : ℝ}, (∃ t : ℤ, x = t + α) → ∃ t : ℤ, qhat x = t + α := by
    intro x hx
    rw [hqhat_apply]
    split_ifs with h
    · obtain ⟨k, hk⟩ := grid_add_int hx (2 * (d.shift : ℤ))
      refine ⟨k, ?_⟩
      push_cast at hk
      linarith
    · exact hx
  have hstage : exteriorPower.map (A.card + 2 * d.shift) (d.map α)
        (exteriorPower.ιMulti ℂ (A.card + 2 * d.shift)
          (Fin.append (fun i ↦ d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i)))
            (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1)))) =
      star (Matrix.det B) • exteriorPower.ιMulti ℂ (A.card + 2 * d.shift) Z := by
    have hz : (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1)) =
        fun y ↦ ∑ k, Bᴴ k y • d.detail 0 (planeWaveVec (2 * d.shift) (q k)) := by
      obtain ⟨e, he⟩ := (Modes.orthonormal_planeWave (2 * d.shift) (α - (d.shift : ℝ))).1
      funext y
      rw [e.single_eq_sum y, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      congr 1
      · rw [Matrix.conjTranspose_apply]
        congr 1
        rw [he k, planeWaveVec_apply]
        rfl
      · rw [he k]
    have hι : exteriorPower.ιMulti ℂ (A.card + 2 * d.shift)
          (Fin.append (fun i ↦ d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i)))
            (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1))) =
        (Matrix.det Bᴴ) • exteriorPower.ιMulti ℂ (A.card + 2 * d.shift)
          (Fin.append (fun i ↦ d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i)))
            (fun k ↦ d.detail 0 (planeWaveVec (2 * d.shift) (q k)))) :=
      exteriorPower.ιMulti_append_sum_smul _ Bᴴ hz
    rw [hι, map_smul, exteriorPower.map_apply_ιMulti, Matrix.det_conjTranspose]
  have hBdet : star (Matrix.det B) = (starRingEnd ℂ) (Matrix.det V) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) *
        Complex.I) := by
    have hB : B = Matrix.diagonal (fun y : Fin (2 * d.shift) ↦
        Complex.exp (↑(2 * Real.pi * (α - (d.shift : ℝ)) * (y : ℕ) / (2 * d.shift)) *
          Complex.I)) * V := by
      ext y k
      simp only [hBdef, hVdef, Matrix.of_apply, planeWave, Matrix.diagonal_mul]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hprod : ∏ y : Fin (2 * d.shift), Complex.exp
          (↑(2 * Real.pi * (α - (d.shift : ℝ)) * (y : ℕ) / (2 * d.shift)) * Complex.I) =
        Complex.exp (↑(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) *
          Complex.I) := by
      have h1 : ∀ y : Fin (2 * d.shift), Complex.exp
            (↑(2 * Real.pi * (α - (d.shift : ℝ)) * (y : ℕ) / (2 * d.shift)) * Complex.I) =
          (Complex.exp (↑(2 * Real.pi * (α - (d.shift : ℝ)) / (2 * d.shift)) *
            Complex.I)) ^ (y : ℕ) := by
        intro y
        have e : (↑(2 * Real.pi * (α - (d.shift : ℝ)) * (y : ℕ) / (2 * d.shift)) : ℂ) *
            Complex.I =
            (y : ℕ) * ((↑(2 * Real.pi * (α - (d.shift : ℝ)) / (2 * d.shift)) : ℂ) *
              Complex.I) := by
          push_cast
          ring
        rw [e, Complex.exp_nat_mul]
      calc ∏ y : Fin (2 * d.shift), Complex.exp
              (↑(2 * Real.pi * (α - (d.shift : ℝ)) * (y : ℕ) / (2 * d.shift)) * Complex.I) =
          ∏ y : Fin (2 * d.shift), (Complex.exp
            (↑(2 * Real.pi * (α - (d.shift : ℝ)) / (2 * d.shift)) * Complex.I)) ^ (y : ℕ) :=
          Finset.prod_congr rfl (fun y _ ↦ h1 y)
        _ = (Complex.exp (↑(2 * Real.pi * (α - (d.shift : ℝ)) / (2 * d.shift)) *
            Complex.I)) ^ (d.shift * (2 * d.shift - 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (2 * d.shift), Finset.sum_range_id,
            show 2 * d.shift * (2 * d.shift - 1) = 2 * (d.shift * (2 * d.shift - 1)) by ring,
            Nat.mul_div_cancel_left _ (by norm_num)]
        _ = Complex.exp (↑(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1)) *
            Complex.I) := by
          have hDne : ((d.shift : ℝ)) ≠ 0 := by positivity
          have e : ((d.shift * (2 * d.shift - 1) : ℕ) : ℝ) *
              (2 * Real.pi * (α - (d.shift : ℝ)) / (2 * d.shift)) =
              Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1) := by
            have hcast : ((2 * d.shift - 1 : ℕ) : ℝ) = 2 * (d.shift : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ 2 * d.shift)]
              push_cast
              ring
            rw [Nat.cast_mul, hcast]
            field_simp
          rw [← Complex.exp_nat_mul]
          congr 1
          rw [← Complex.ofReal_natCast, ← mul_assoc, ← Complex.ofReal_mul, e]
    have hstar : ∀ x : ℝ, star (Complex.exp (↑x * Complex.I)) =
        Complex.exp (↑(-x) * Complex.I) := by
      intro x
      simp [← Complex.exp_conj]
    rw [hB, Matrix.det_mul, Matrix.det_diagonal, hprod, star_mul, hstar, starRingEnd_apply,
      mul_comm]
  have hμmem : ∀ i, μ i ∈ A' := by
    intro i
    rw [hA']
    cases i using Fin.addCases with
    | left i =>
      rw [hμdef, Fin.append_left]
      set j := A.orderEmbOfFin rfl i with hjdef
      have hjA : j ∈ A := Finset.orderEmbOfFin_mem A rfl i
      have hjcases : j ∈ FA \ R ∨ j ∈ P := by
        have hj2 : j ∈ (FA \ R) ∪ P := hA.symm ▸ hjA
        exact Finset.mem_union.mp hj2
      rcases hjcases with hj | hj
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · obtain ⟨hg, h1, h2⟩ := memFA.mp (Finset.mem_sdiff.mp hj).1
          rw [memFB]
          refine ⟨?_, by rw [hf_apply]; split_ifs <;> linarith, by
            rw [hf_apply]; split_ifs <;> linarith⟩
          by_cases hjw : j < d.width
          · obtain ⟨k, hk⟩ := grid_add_int hg (-(d.shift : ℤ))
            exact ⟨k, by rw [hf_apply, ite_eq_left hjw]; push_cast at hk; linarith⟩
          · obtain ⟨k, hk⟩ := grid_add_int hg (d.shift : ℤ)
            exact ⟨k, by rw [hf_apply, ite_eq_right hjw]; push_cast at hk; linarith⟩
        · intro hcon
          obtain ⟨j', hj'R, hjj'⟩ := Finset.mem_image.mp hcon
          have hjj'2 : f j' = f j := by
            rw [hf_eq_r j' (Finset.mem_union_left _ hj'R), hjj']
          exact (Finset.mem_sdiff.mp hj).2 (hf_mono.injective hjj'2 ▸ hj'R)
      · refine Finset.mem_union_right _ ?_
        rw [hf_eq_r j (Finset.mem_union_right _ hj)]
        exact Finset.mem_image_of_mem r hj
    | right k =>
      rw [hμdef, Fin.append_right]
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · obtain ⟨hq1, hq2⟩ := hq_bounds k
        obtain ⟨hr1, hr2⟩ := hqhat_range hq1 hq2
        rw [memFB]
        exact ⟨hqhat_grid (hq_grid k), by linarith, by linarith⟩
      · intro hcon
        obtain ⟨j, hjR, hjj⟩ := Finset.mem_image.mp hcon
        obtain ⟨hq1, hq2⟩ := hq_bounds k
        obtain ⟨hr1, hr2⟩ := hqhat_range hq1 hq2
        have hfjr : f j = qhat (q k) := by
          rw [hf_eq_r j (Finset.mem_union_left _ hjR), hjj]
        rcases habs j (Finset.mem_union_left _ hjR) with hj0 | hj0
        · rw [hf_apply, ite_eq_right (not_lt.mpr hj0)] at hfjr
          linarith
        · have hjw : j < d.width := by linarith
          rw [hf_apply, ite_eq_left hjw] at hfjr
          linarith
  have hcross : ∀ (i : Fin A.card) (k : Fin (2 * d.shift)),
      f (A.orderEmbOfFin rfl i) ≠ qhat (q k) := by
    intro i k hcon
    obtain ⟨hq1, hq2⟩ := hq_bounds k
    obtain ⟨hr1, hr2⟩ := hqhat_range hq1 hq2
    by_cases hjw : A.orderEmbOfFin rfl i < d.width
    · rw [hf_apply, ite_eq_left hjw] at hcon
      linarith
    · rw [hf_apply, ite_eq_right hjw] at hcon
      have hge : d.width ≤ A.orderEmbOfFin rfl i := not_lt.mp hjw
      linarith
  have hμinj : Function.Injective μ := by
    intro a b hab
    cases a using Fin.addCases with
    | left a =>
      cases b using Fin.addCases with
      | left b =>
        rw [hμdef, Fin.append_left, Fin.append_left] at hab
        have h : a = b := (A.orderEmbOfFin rfl).injective (hf_mono.injective hab)
        rw [h]
      | right b =>
        rw [hμdef, Fin.append_left, Fin.append_right] at hab
        exact absurd hab (hcross a b)
    | right a =>
      cases b using Fin.addCases with
      | left b =>
        rw [hμdef, Fin.append_right, Fin.append_left] at hab
        exact absurd hab.symm (hcross b a)
      | right b =>
        rw [hμdef, Fin.append_right, Fin.append_right] at hab
        have h : a = b := by
          apply hq_inj
          obtain ⟨hq1a, hq2a⟩ := hq_bounds a
          obtain ⟨hq1b, hq2b⟩ := hq_bounds b
          rw [hqhat_apply, hqhat_apply] at hab
          split_ifs at hab <;> linarith
        rw [h]
  set x : ℝ → ℝ := fun j ↦ if 0 < j then j - (d.shift : ℝ) else j + (d.shift : ℝ) with hxdef
  have hx_apply : ∀ j, x j = if 0 < j then j - (d.shift : ℝ) else j + (d.shift : ℝ) :=
    fun j ↦ rfl
  have hJmem : ∀ {j : ℝ}, j ∈ Jset ↔ j ∈ A ∧ |j| < d.width := by
    intro j
    rw [hJdef]
    exact Finset.mem_filter
  have hcslot_eq : ∀ {j : ℝ} (hjA : j ∈ A),
      cslot j = Fin.castAdd _ ((A.orderIsoOfFin rfl).symm ⟨j, hjA⟩) := by
    intro j hjA
    simp only [hcslotdef, dite_eq_left hjA]
  have hℓcslot : ∀ {j : ℝ} (hjA : j ∈ A),
      A.orderEmbOfFin rfl ((A.orderIsoOfFin rfl).symm ⟨j, hjA⟩) = j := by
    intro j hjA
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hqk : ∀ {y : ℝ} (hy : y ∈ W),
      q ((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩) = y := by
    intro y hy
    have h1 : W.orderEmbOfFin hWcard ((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩) = y := by
      rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    have h2 : W.orderEmbOfFin hWcard ((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩) =
        α - (d.shift : ℝ) + (((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩ : Fin (2 * d.shift)) : ℕ) :=
      Finset.orderEmbOfFin_image_gridLabel hWcard _
    rw [h2] at h1
    exact h1
  have hxmem : ∀ j ∈ Jset, x j ∈ W := by
    intro j hj
    obtain ⟨hjA, hjabs⟩ := hJmem.mp hj
    have hg := hAgrid j hjA
    rw [memW, hx_apply]
    by_cases hj0 : 0 < j
    · rw [ite_eq_left hj0]
      obtain ⟨k, hk⟩ := grid_add_int hg (-(d.shift : ℤ))
      refine ⟨⟨k, by push_cast at hk; linarith⟩, by linarith, by
        have hlt := abs_lt.mp hjabs
        linarith⟩
    · rw [ite_eq_right hj0]
      obtain ⟨k, hk⟩ := grid_add_int hg (d.shift : ℤ)
      refine ⟨⟨k, by push_cast at hk; linarith⟩, by
        have hlt := abs_lt.mp hjabs
        linarith, by linarith⟩
  have hdslot_eq : ∀ {j : ℝ} (hj : j ∈ Jset),
      dslot j = Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨x j, hxmem j hj⟩) := by
    intro j hj
    have h1 : dslot j = if h : (if 0 < j then j - (d.shift : ℝ)
        else j + (d.shift : ℝ)) ∈ W then
        Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨_, h⟩) else ⟨0, by omega⟩ := rfl
    rw [h1, dite_eq_left (hxmem j hj)]
  have hcslot_lt : ∀ j ∈ Jset, (cslot j : ℕ) < A.card := by
    intro j hj
    rw [hcslot_eq (hJmem.mp hj).1, Fin.val_castAdd]
    exact Fin.isLt _
  have hdslot_ge : ∀ j ∈ Jset, A.card ≤ (dslot j : ℕ) := by
    intro j hj
    rw [hdslot_eq hj, Fin.val_natAdd]
    exact Nat.le_add_right _ _
  have hdisj : ∀ j ∈ Jset, ∀ j' ∈ Jset, j ≠ j' →
      cslot j ≠ cslot j' ∧ dslot j ≠ dslot j' ∧ cslot j ≠ dslot j' := by
    intro j hj j' hj' hjne
    refine ⟨?_, ?_, fun hcon ↦ by
      have h1 := hcslot_lt j hj
      have h2 := hdslot_ge j' hj'
      have h3 := congrArg Fin.val hcon
      omega⟩
    · intro hcon
      apply hjne
      have hsymm : (A.orderIsoOfFin rfl).symm ⟨j, (hJmem.mp hj).1⟩ =
          (A.orderIsoOfFin rfl).symm ⟨j', (hJmem.mp hj').1⟩ := by
        refine Fin.ext ?_
        have h1 := congrArg Fin.val hcon
        rw [hcslot_eq, hcslot_eq, Fin.val_castAdd, Fin.val_castAdd] at h1
        exact h1
      have h2 := congrArg (A.orderIsoOfFin rfl) hsymm
      simp only [OrderIso.apply_symm_apply] at h2
      exact congrArg Subtype.val h2
    · intro hcon
      apply hjne
      have hsymm : (W.orderIsoOfFin hWcard).symm ⟨x j, hxmem j hj⟩ =
          (W.orderIsoOfFin hWcard).symm ⟨x j', hxmem j' hj'⟩ := by
        refine Fin.ext ?_
        have h1 := congrArg Fin.val hcon
        rw [hdslot_eq hj, hdslot_eq hj', Fin.val_natAdd, Fin.val_natAdd] at h1
        omega
      have hx : x j = x j' := by
        have h2 := congrArg (W.orderIsoOfFin hWcard) hsymm
        simp only [OrderIso.apply_symm_apply] at h2
        exact congrArg Subtype.val h2
      have hjabs := (hJmem.mp hj).2
      have hj'abs := (hJmem.mp hj').2
      have hlt := abs_lt.mp hjabs
      have hlt' := abs_lt.mp hj'abs
      rw [hx_apply, hx_apply] at hx
      by_cases hj0 : 0 < j <;> by_cases hj'0 : 0 < j' <;> split_ifs at hx <;> linarith
  have hhne : ∀ j ∈ Jset, cslot j ≠ dslot j := by
    intro j hj hcon
    have h1 := hcslot_lt j hj
    have h2 := hdslot_ge j hj
    have h3 := congrArg Fin.val hcon
    omega
  have hZc : ∀ i : Fin A.card, Z (Fin.castAdd _ i) =
      d.map α (d.coarse (planeWaveVec (4 * d.a) (A.orderEmbOfFin rfl i))) := fun i ↦ by
    simp only [hZdef, Function.comp_apply, Fin.append_left]
  have hZd : ∀ k : Fin (2 * d.shift), Z (Fin.natAdd _ k) =
      d.map α (d.detail 0 (planeWaveVec (2 * d.shift) (q k))) := fun k ↦ by
    simp only [hZdef, Function.comp_apply, Fin.append_right]
  have hwave_qhat : ∀ k, planeWaveVec (2 * d.shift) (q k) =
      planeWaveVec (2 * d.shift) (qhat (q k)) := by
    intro k
    rw [hqhat_apply]
    split_ifs with h
    · have e : q k + 2 * (d.shift : ℝ) = q k + (1 : ℤ) * ((2 * d.shift : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e]
      exact (Modes.planeWaveVec_add_int_mul (2 * d.shift) (q k) 1).symm
    · rfl
  have hqhat_inj : ∀ {x y : ℝ}, -(d.shift : ℝ) < x → x ≤ (d.shift : ℝ) →
      -(d.shift : ℝ) < y → y ≤ (d.shift : ℝ) → qhat x = qhat y → x = y := by
    intro x y hx1 hx2 hy1 hy2 h
    rw [hqhat_apply, hqhat_apply] at h
    split_ifs at h <;> linarith
  have hqhat_x : ∀ j ∈ Jset, qhat (x j) = j + (d.shift : ℝ) := by
    intro j hj
    have hjabs := (hJmem.mp hj).2
    rw [hqhat_apply, hx_apply]
    by_cases hj0 : 0 < j
    · rw [ite_eq_left hj0, ite_eq_left (by have hlt := abs_lt.mp hjabs; linarith)]
      ring
    · have hlt := abs_lt.mp hjabs
      rw [ite_eq_right hj0, ite_eq_right (not_lt.mpr (by linarith))]
  have hsingle : ∀ i, (∀ j ∈ Jset, i ≠ cslot j ∧ i ≠ dslot j) → Z i = Ŷ i := by
    intro i hi
    cases i using Fin.addCases with
    | left i =>
      set j := A.orderEmbOfFin rfl i with hjdef
      have hjA : j ∈ A := Finset.orderEmbOfFin_mem A rfl i
      have hjJ : j ∉ Jset := by
        intro hjJ
        refine (hi j hjJ).1 ?_
        rw [hcslot_eq hjA]
        congr 1
        refine (A.orderIsoOfFin rfl).injective ?_
        rw [OrderIso.apply_symm_apply]
        exact Subtype.ext (Finset.coe_orderIsoOfFin_apply A rfl i)
      have hjw : d.width ≤ |j| := by
        by_contra h
        exact hjJ (hJmem.mpr ⟨hjA, not_le.mp h⟩)
      have hjb2 : |j| ≤ 2 * (d.a : ℝ) - d.width := by
        have hjcases : j ∈ FA \ R ∨ j ∈ P := by
          have hj2 : j ∈ (FA \ R) ∪ P := hA.symm ▸ hjA
          exact Finset.mem_union.mp hj2
        rcases hjcases with hj | hj
        · obtain ⟨-, h1, h2⟩ := memFA.mp (Finset.mem_sdiff.mp hj).1
          have hle : |j| ≤ (d.a : ℝ) := abs_le.mpr ⟨by linarith, h2⟩
          linarith
        · exact (hbound j (Finset.mem_union_right _ hj)).2
      have hroute := d.map_planeWave_of_routed α j (hAgrid j hjA)
      rw [hZc i]
      change d.map α (d.coarse (planeWaveVec (4 * d.a) j)) =
        planeWaveVec (4 * d.b) (μ (Fin.castAdd (2 * d.shift) i))
      rw [hμdef, Fin.append_left]
      by_cases hj0 : j ≤ 0
      · have h1 : -2 * (d.a : ℝ) + d.width ≤ j := by
          have hle : -j ≤ 2 * (d.a : ℝ) - d.width := le_trans (neg_le_abs j) hjb2
          linarith
        have h2 : j ≤ -d.width := by
          have hge : d.width ≤ -j := by rwa [abs_of_nonpos hj0] at hjw
          linarith
        rw [hroute.2 h1 h2, hf_apply, ite_eq_left (by linarith)]
      · have hpos : 0 < j := not_le.mp hj0
        have h1 : d.width ≤ j := by rwa [abs_of_pos hpos] at hjw
        have h2 : j ≤ 2 * (d.a : ℝ) - d.width := by rwa [abs_of_pos hpos] at hjb2
        rw [hroute.1 h1 h2, hf_apply, ite_eq_right (not_lt.mpr h1)]
    | right k =>
      have hjJ : qhat (q k) - (d.shift : ℝ) ∉ Jset := by
        intro hjJ
        refine (hi _ hjJ).2 ?_
        have hxq : x (qhat (q k) - (d.shift : ℝ)) = q k := by
          refine hqhat_inj (memW.mp (hxmem _ hjJ)).2.1 (memW.mp (hxmem _ hjJ)).2.2
            (hq_bounds k).1 (hq_bounds k).2 ?_
          rw [hqhat_x _ hjJ]
          ring
        have hsymm : (W.orderIsoOfFin hWcard).symm
            ⟨x (qhat (q k) - (d.shift : ℝ)), hxmem _ hjJ⟩ = k :=
          hq_inj (by rw [hqk, hxq])
        rw [hdslot_eq hjJ, hsymm]
      have hle : qhat (q k) ≤ (d.shift : ℝ) - d.width := by
        by_contra hlt
        apply hjJ
        obtain ⟨hq1, hq2⟩ := hq_bounds k
        obtain ⟨hr1, hr2⟩ := hqhat_range hq1 hq2
        push Not at hlt
        have habsj : |qhat (q k) - (d.shift : ℝ)| < d.width :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        refine hJmem.mpr ⟨?_, habsj⟩
        rw [hA]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [memFA]
          obtain ⟨t, ht⟩ := grid_add_int (hqhat_grid (hq_grid k)) (-(d.shift : ℤ))
          have hlt2 := abs_lt.mp habsj
          exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith⟩
        · intro hjR
          have hle2 := (hbound _ (Finset.mem_union_left _ hjR)).1
          linarith
      rw [hZd k]
      change d.map α (d.detail 0 (planeWaveVec (2 * d.shift) (q k))) =
        planeWaveVec (4 * d.b) (μ (Fin.natAdd A.card k))
      rw [hμdef, Fin.append_right, hwave_qhat k]
      have hB2 := d.map_detail_planeWave 0 (hqhat_grid (hq_grid k))
        (hqhat_range (hq_bounds k).1 (hq_bounds k).2).1 hle
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hB2
      exact hB2
  have hpair : ∀ j ∈ Jset, ∃ c₁ c₂ d₁ d₂ : ℂ,
      Z (cslot j) = c₁ • Ŷ (cslot j) + c₂ • Ŷ (dslot j) ∧
        Z (dslot j) = d₁ • Ŷ (cslot j) + d₂ • Ŷ (dslot j) ∧
        Complex.exp (↑(d.detailPhase j) * Complex.I) = c₁ * d₂ - c₂ * d₁ := by
    intro j hj
    have hjA := (hJmem.mp hj).1
    have hjabs := (hJmem.mp hj).2
    obtain ⟨hcoarse, hdetail, -⟩ := (d.map_blocks α).1 0 j (hAgrid j hjA) hjabs
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hcoarse hdetail
    have hŶc : Ŷ (cslot j) = planeWaveVec (4 * d.b) (j - (d.shift : ℝ)) := by
      change planeWaveVec (4 * d.b) (μ (cslot j)) = _
      rw [hcslot_eq hjA, hμdef, Fin.append_left, hℓcslot hjA, hf_apply,
        ite_eq_left (abs_lt.mp hjabs).2]
    have hŶd : Ŷ (dslot j) = planeWaveVec (4 * d.b) (j + (d.shift : ℝ)) := by
      change planeWaveVec (4 * d.b) (μ (dslot j)) = _
      rw [hdslot_eq hj, hμdef, Fin.append_right, hqk (hxmem j hj), hqhat_x j hj]
    have hwavex : planeWaveVec (2 * d.shift) (x j) =
        planeWaveVec (2 * d.shift) (j + (d.shift : ℝ)) := by
      rw [hx_apply]
      by_cases hj0 : 0 < j
      · rw [ite_eq_left hj0]
        have e : (j + (d.shift : ℝ)) = (j - (d.shift : ℝ)) + (1 : ℤ) * ((2 * d.shift : ℕ) : ℝ) := by
          push_cast
          ring
        rw [e, Modes.planeWaveVec_add_int_mul]
      · rw [ite_eq_right hj0]
    refine ⟨(Real.cos (d.angle j) : ℂ), (Real.sin (d.angle j) : ℂ),
      Complex.exp (↑(d.detailPhase j) * Complex.I) * (-(Real.sin (d.angle j) : ℂ)),
      Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ), ?_, ?_, ?_⟩
    · rw [hŶc, hŶd, hcslot_eq hjA, hZc, hℓcslot hjA]
      exact hcoarse
    · rw [hŶc, hŶd, hdslot_eq hj, hZd, hqk (hxmem j hj), hwavex, hdetail, smul_add, smul_smul,
        smul_smul]
    · have ht : ((Real.cos (d.angle j) : ℂ)) ^ 2 + ((Real.sin (d.angle j) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (d.angle j)
      have hcalc : (Real.cos (d.angle j) : ℂ) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * (Real.cos (d.angle j) : ℂ)) -
          (Real.sin (d.angle j) : ℂ) *
            (Complex.exp (↑(d.detailPhase j) * Complex.I) * (-(Real.sin (d.angle j) : ℂ))) =
          Complex.exp (↑(d.detailPhase j) * Complex.I) *
            (((Real.cos (d.angle j) : ℂ)) ^ 2 + ((Real.sin (d.angle j) : ℂ)) ^ 2) := by ring
      rw [hcalc, ht, mul_one]
  have hpairs : exteriorPower.ιMulti ℂ (A.card + 2 * d.shift) Z =
      (∏ j ∈ Jset, Complex.exp (↑(d.detailPhase j) * Complex.I)) •
        exteriorPower.ιMulti ℂ (A.card + 2 * d.shift) Ŷ :=
    exteriorPower.ιMulti_eq_prod_smul_of_pairs Z Ŷ cslot dslot _ Jset hdisj hhne hsingle hpair
  obtain ⟨σ, hσemb, hσlt⟩ := Equiv.Perm.exists_perm_orderEmbOfFin_eq hcardA' μ hμmem hμinj
  have hŶ : Ŷ = Y ∘ σ := by
    funext i
    change planeWaveVec (4 * d.b) (μ i) =
      planeWaveVec (4 * d.b) (A'.orderEmbOfFin hcardA' (σ i))
    rw [hσemb i]
  have hq_mono : StrictMono q := by
    intro a b hab
    simp only [hqdef]
    have hcast : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    linarith
  have hcrosscard : ((Finset.univ ×ˢ Finset.univ).filter
        fun ij : Fin A.card × Fin (2 * d.shift) ↦
          qhat (q ij.2) < f (A.orderEmbOfFin rfl ij.1)).card =
      (Finset.univ.filter (fun i ↦ d.width ≤ A.orderEmbOfFin rfl i)).card * (2 * d.shift) := by
    have hset : (Finset.univ ×ˢ Finset.univ).filter
          (fun ij : Fin A.card × Fin (2 * d.shift) ↦
            qhat (q ij.2) < f (A.orderEmbOfFin rfl ij.1)) =
        (Finset.univ.filter (fun i ↦ d.width ≤ A.orderEmbOfFin rfl i)) ×ˢ Finset.univ := by
      ext ⟨i, k⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true]
      obtain ⟨hq1, hq2⟩ := hq_bounds k
      obtain ⟨hr1, hr2⟩ := hqhat_range hq1 hq2
      constructor
      · intro h
        by_contra hlt
        push Not at hlt
        rw [hf_apply, ite_eq_left hlt] at h
        linarith
      · intro h
        rw [hf_apply, ite_eq_right (not_lt.mpr h)]
        linarith
    rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hddcard : ((Finset.univ.sigma fun b : Fin (2 * d.shift) ↦ Finset.Iio b).filter
        fun ab ↦ qhat (q ab.1) < qhat (q ab.2)).card =
      (Finset.univ.filter (fun k ↦ q k < -(d.shift : ℝ) + d.width)).card *
        (2 * d.shift - (Finset.univ.filter (fun k ↦ q k < -(d.shift : ℝ) + d.width)).card) := by
    have hbij : ((Finset.univ.sigma fun b : Fin (2 * d.shift) ↦ Finset.Iio b).filter
          fun ab ↦ qhat (q ab.1) < qhat (q ab.2)).card =
        ((Finset.univ.filter (fun k ↦ q k < -(d.shift : ℝ) + d.width)) ×ˢ
          (Finset.univ.filter (fun k ↦ ¬ q k < -(d.shift : ℝ) + d.width))).card := by
      refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1)) ?_ ?_ ?_
      · intro ab hab
        obtain ⟨hmem, hineq⟩ := Finset.mem_filter.mp hab
        have hlt : ab.2 < ab.1 := Finset.mem_Iio.mp (Finset.mem_sigma.mp hmem).2
        have hmono : q ab.2 < q ab.1 := hq_mono hlt
        obtain ⟨hq1a, hq2a⟩ := hq_bounds ab.2
        obtain ⟨hq1b, hq2b⟩ := hq_bounds ab.1
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _, ?_⟩
        · by_contra hna
          rw [hqhat_apply, hqhat_apply, ite_eq_right hna] at hineq
          split_ifs at hineq with hb
          · linarith
          · linarith
        · intro hbU
          rw [hqhat_apply, hqhat_apply, ite_eq_left hbU] at hineq
          split_ifs at hineq with ha
          · linarith
          · linarith
      · rintro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ h
        have h1 : a₁ = a₂ := congrArg Prod.fst h
        have h2 : b₁ = b₂ := congrArg Prod.snd h
        cases h1
        cases h2
        rfl
      · rintro ⟨a, b⟩ hab
        rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hab
        obtain ⟨⟨-, ha⟩, -, hb⟩ := hab
        have hlt : a < b := by
          by_contra hle
          push Not at hle
          have hle2 := hq_mono.monotone hle
          linarith
        refine ⟨⟨b, a⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_Iio.mpr hlt⟩, ?_⟩, rfl⟩
        obtain ⟨hq1a, hq2a⟩ := hq_bounds a
        obtain ⟨hq1b, hq2b⟩ := hq_bounds b
        rw [hqhat_apply, hqhat_apply, ite_eq_left ha, ite_eq_right hb]
        linarith
    have hnot : (Finset.univ.filter (fun k ↦ ¬ q k < -(d.shift : ℝ) + d.width)).card =
        2 * d.shift - (Finset.univ.filter (fun k ↦ q k < -(d.shift : ℝ) + d.width)).card := by
      have h := Finset.card_filter_add_card_filter_not
        (fun k : Fin (2 * d.shift) ↦ q k < -(d.shift : ℝ) + d.width)
        (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at h
      omega
    rw [hbij, Finset.card_product, hnot]
  have hUm : (Finset.univ.filter (fun k ↦ q k < -(d.shift : ℝ) + d.width)).card =
      (Jset.filter (fun j ↦ 0 < j)).card := by
    refine Finset.card_bij (fun k _ ↦ q k + (d.shift : ℝ)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨hq1, hq2⟩ := hq_bounds k
      rw [Finset.mem_filter]
      refine ⟨?_, by linarith⟩
      refine hJmem.mpr ⟨?_, ?_⟩
      · rw [hA]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [memFA]
          obtain ⟨t, ht⟩ := grid_add_int (hq_grid k) (d.shift : ℤ)
          exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith⟩
        · intro hjR
          have hle := (hbound _ (Finset.mem_union_left _ hjR)).1
          rw [abs_of_pos (by linarith : (0:ℝ) < q k + d.shift)] at hle
          linarith [hk.2]
      · rw [abs_of_pos (by linarith : (0:ℝ) < q k + d.shift)]
        linarith [hk.2]
    · intro a _ b _ h
      apply hq_inj
      linarith
    · intro j hj
      rw [Finset.mem_filter] at hj
      obtain ⟨hjA, hjabs⟩ := hJmem.mp hj.1
      have hmemW : j - (d.shift : ℝ) ∈ W := by
        rw [memW]
        obtain ⟨t, ht⟩ := grid_add_int (hAgrid j hjA) (-(d.shift : ℤ))
        have hlt := abs_lt.mp hjabs
        exact ⟨⟨t, by push_cast at ht; linarith⟩, by linarith, by linarith [hj.2]⟩
      refine ⟨(W.orderIsoOfFin hWcard).symm ⟨j - (d.shift : ℝ), hmemW⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hqk hmemW]
        have hlt := abs_lt.mp hjabs
        linarith
      · rw [hqk hmemW, sub_add_cancel]
  have hcard : ((Finset.univ.sigma fun b : Fin (A.card + 2 * d.shift) ↦ Finset.Iio b).filter
        fun ab ↦ μ ab.1 < μ ab.2).card =
      (Finset.univ.filter (fun i ↦ d.width ≤ A.orderEmbOfFin rfl i)).card * (2 * d.shift) +
        (Jset.filter (fun j ↦ 0 < j)).card *
          (2 * d.shift - (Jset.filter (fun j ↦ 0 < j)).card) := by
    have hmono1 : StrictMono (fun i ↦ f (A.orderEmbOfFin rfl i)) :=
      fun a b hab ↦ hf_mono ((A.orderEmbOfFin rfl).strictMono hab)
    rw [hμdef, Equiv.Perm.card_inversions_append,
      Equiv.Perm.card_inversions_eq_zero_of_strictMono hmono1, hcrosscard, hddcard, hUm, zero_add]
  have hsign : exteriorPower.ιMulti ℂ (A.card + 2 * d.shift) Ŷ =
      ((-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card) •
        exteriorPower.ιMulti ℂ (A.card + 2 * d.shift) Y := by
    have hmle : (Jset.filter (fun j ↦ 0 < j)).card ≤ 2 * d.shift := by
      rw [← hUm]
      have h := Finset.card_filter_le Finset.univ (fun k : Fin (2 * d.shift) ↦
        q k < -(d.shift : ℝ) + d.width)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    have hsignval : σ.sign = (-1 : ℤˣ) ^ (Jset.filter (fun j ↦ 0 < j)).card := by
      have hval : ∀ n : ℕ, (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = (-1 : ℤ) ^ n := fun n ↦ by simp
      refine Units.ext ?_
      rw [Equiv.Perm.sign_eq_neg_one_pow_inversions μ σ hσlt, hcard, hval, hval]
      rcases Nat.even_or_odd (Jset.filter (fun j ↦ 0 < j)).card with hm | hm
      · have hN : Even ((Finset.univ.filter (fun i ↦ d.width ≤ A.orderEmbOfFin rfl i)).card *
            (2 * d.shift) + (Jset.filter (fun j ↦ 0 < j)).card *
            (2 * d.shift - (Jset.filter (fun j ↦ 0 < j)).card)) :=
          Even.add (Even.mul_left ⟨d.shift, by ring⟩ _) (hm.mul_right _)
        rw [hN.neg_one_pow, hm.neg_one_pow]
      · have hodd : Odd (2 * d.shift - (Jset.filter (fun j ↦ 0 < j)).card) := by
          obtain ⟨t, ht⟩ := hm
          exact ⟨d.shift - t - 1, by omega⟩
        have hN : Odd ((Finset.univ.filter (fun i ↦ d.width ≤ A.orderEmbOfFin rfl i)).card *
            (2 * d.shift) + (Jset.filter (fun j ↦ 0 < j)).card *
            (2 * d.shift - (Jset.filter (fun j ↦ 0 < j)).card)) :=
          Even.add_odd (Even.mul_left ⟨d.shift, by ring⟩ _) (hm.mul hodd)
        rw [hN.neg_one_pow, hm.neg_one_pow]
    rw [hŶ, AlternatingMap.map_perm, hsignval]
    have hsmul : ∀ (n : ℕ) (w : ⋀[ℂ]^(A.card + 2 * d.shift) (EuclideanSpace ℂ (Fin (4 * d.b)))),
        ((-1 : ℤˣ) ^ n) • w = ((-1 : ℂ) ^ n) • w := by
      intro n w
      simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]
    exact hsmul _ _
  have hprod : (∏ j ∈ Jset, Complex.exp (↑(d.detailPhase j) * Complex.I)) *
        (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card =
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I) := by
    have hgrid_neg : ∀ j ∈ A, ∃ t : ℤ, -j = t + α := by
      intro j hjA
      obtain ⟨k, hk⟩ := hAgrid j hjA
      rcases hα with hα | hα
      · exact ⟨-k - 1, by rw [hk, hα]; push_cast; ring⟩
      · exact ⟨-k - 2, by rw [hk, hα]; push_cast; ring⟩
    have hJsymm : ∀ j ∈ Jset, -j ∈ Jset := by
      intro j hj
      obtain ⟨hjA, hjabs⟩ := hJmem.mp hj
      refine hJmem.mpr ⟨?_, by rwa [abs_neg]⟩
      rw [hA]
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
      · rw [memFA]
        have hlt := abs_lt.mp hjabs
        exact ⟨hgrid_neg j hjA, by linarith, by linarith⟩
      · intro hjR
        have hle := (hbound _ (Finset.mem_union_left _ hjR)).1
        rw [abs_neg] at hle
        linarith
    have h0mem : ((0 : ℝ) ∈ Jset) ↔ α = 1 := by
      constructor
      · intro h0
        obtain ⟨hjA, -⟩ := hJmem.mp h0
        obtain ⟨k, hk⟩ := hAgrid 0 hjA
        rcases hα with hα | hα
        · exfalso
          rw [hα] at hk
          have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
          have h3 : 2 * k = (-1 : ℤ) := by exact_mod_cast h2
          omega
        · exact hα
      · intro hα1
        refine hJmem.mpr ⟨?_, by rw [abs_zero]; exact hw0⟩
        rw [hA]
        refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
        · rw [memFA]
          exact ⟨⟨-1, by rw [hα1]; norm_num⟩, by linarith, by linarith [ha]⟩
        · intro hjR
          have hle := (hbound _ (Finset.mem_union_left _ hjR)).1
          rw [abs_zero] at hle
          linarith
    have hsum : ∑ j ∈ Jset, d.G (j / d.width) =
        ((Jset.filter (fun j ↦ 0 < j)).card : ℝ) + (if α = 1 then 1 / 2 else 0) := by
      have h := Finset.sum_eq_card_filter_pos Jset hJsymm (fun j ↦ d.G (j / d.width)) (by
        intro y
        have h2 := d.isSymmetricTransition.map_neg (y / d.width)
        rwa [← neg_div] at h2)
      have hif : (if (0 : ℝ) ∈ Jset then (1 : ℝ) / 2 else 0) =
          (if α = 1 then (1 : ℝ) / 2 else 0) := by
        by_cases hα1 : α = 1
        · rw [ite_eq_left hα1, ite_eq_left (h0mem.mpr hα1)]
        · rw [ite_eq_right hα1, ite_eq_right (fun hh ↦ hα1 (h0mem.mp hh))]
      rwa [hif] at h
    have hsum' : ∑ j ∈ Jset, d.detailPhase j =
        Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
          (((Jset.filter (fun j ↦ 0 < j)).card : ℝ) + (if α = 1 then 1 / 2 else 0)) := by
      simp only [detailPhase, ← Finset.mul_sum, hsum]
    have hexpm : Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
          ((Jset.filter (fun j ↦ 0 < j)).card : ℝ)) * Complex.I) =
        (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card := by
      have e : (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
            ((Jset.filter (fun j ↦ 0 < j)).card : ℝ)) : ℂ) * Complex.I =
          ((Jset.filter (fun j ↦ 0 < j)).card : ℕ) *
            ((↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1)) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [e, Complex.exp_nat_mul]
      congr 1
      rcases Nat.even_or_odd (d.shift + 1) with h | h
      · rw [h.neg_one_pow]
        simp [Complex.exp_pi_mul_I]
      · rw [h.neg_one_pow,
          show (↑(Real.pi * (-1 : ℝ)) : ℂ) * Complex.I = -(↑Real.pi * Complex.I) by
            push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
        simp
    calc (∏ j ∈ Jset, Complex.exp (↑(d.detailPhase j) * Complex.I)) *
            (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card =
        Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
            (((Jset.filter (fun j ↦ 0 < j)).card : ℝ) + (if α = 1 then 1 / 2 else 0))) *
            Complex.I) * (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card := by
          rw [← Complex.exp_sum]
          congr 2
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum']
      _ = Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
            (if α = 1 then (1 : ℝ) else 0) / 2) * Complex.I) := by
          have hsplit : (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
                (((Jset.filter (fun j ↦ 0 < j)).card : ℝ) +
                  (if α = 1 then (1 : ℝ) / 2 else 0))) : ℂ) * Complex.I =
              (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
                ((Jset.filter (fun j ↦ 0 < j)).card : ℝ)) : ℂ) * Complex.I +
                (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) /
                  2) : ℂ) * Complex.I := by
            split_ifs <;> push_cast <;> ring
          rw [hsplit, Complex.exp_add, hexpm]
          calc ((-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card *
                Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
                  (if α = 1 then (1 : ℝ) else 0) / 2) * Complex.I)) *
                (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card =
              Complex.exp (↑(Real.pi * (-1 : ℝ) ^ (d.shift + 1) *
                  (if α = 1 then (1 : ℝ) else 0) / 2) * Complex.I) *
                ((-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card *
                  (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card) := by ring
            _ = _ := by rw [← mul_pow]; norm_num
  rw [hstage, hpairs, hsign, smul_smul, smul_smul, hc, hBdet]
  congr 1
  calc (starRingEnd ℂ (Matrix.det V) *
        Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) *
          Complex.I) * (∏ j ∈ Jset, Complex.exp (↑(d.detailPhase j) * Complex.I))) *
          (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card =
      (starRingEnd ℂ (Matrix.det V) *
        Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) *
          Complex.I)) * ((∏ j ∈ Jset, Complex.exp (↑(d.detailPhase j) * Complex.I)) *
          (-1 : ℂ) ^ (Jset.filter (fun j ↦ 0 < j)).card) := by ring
    _ = _ := by rw [hprod]

/-- The bank at twist `α ∈ {1/2, 1}` sends the half-filled sea on the coarse ring wedged
with the filled detail ring `0` in the site basis to the half-filled sea on the fine ring
times the sea phase. `module: ratio-bank-phase.phase` -/
theorem extMap_sea (α : ℝ) (hα : α = 1 / 2 ∨ α = 1) :
    let c : ℂ := (starRingEnd ℂ)
        (Matrix.det (Matrix.of fun y k : Fin (2 * d.shift) ↦
          planeWave (2 * d.shift) (k : ℕ) ((y : ℕ) : ℤ))) *
      Complex.exp (↑(-(Real.pi * (α - (d.shift : ℝ)) * (2 * (d.shift : ℝ) - 1))) * Complex.I) *
      Complex.exp (↑(Real.pi * (-1) ^ (d.shift + 1) * (if α = 1 then (1 : ℝ) else 0) / 2) *
        Complex.I)
    exteriorPower.map ((4 * d.b) / 2) (d.map α)
        (exteriorPower.ιMulti ℂ ((4 * d.b) / 2)
          ((Fin.append
            (fun k : Fin (2 * d.a) ↦
              d.coarse (planeWaveVec (4 * d.a) (α - (d.a : ℝ) + (k : ℕ))))
            (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1))) ∘
          Fin.cast (by
            have hlt := d.a_lt_b
            have hs : d.shift = d.b - d.a := rfl
            omega))) =
      c • sea (4 * d.b) α := by
  intro c
  have hSeq : ((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
        ∅) ∪ ∅ =
      Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ) := by simp
  have hTeq : ((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
        (∅ : Finset ℝ).image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
        (∅ : Finset ℝ).image (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ)) =
      Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ) := by simp
  have hScard : (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
        ∅) ∪ ∅).card = 2 * d.a := by
    rw [hSeq]
    exact Finset.card_image_gridLabel
  have hAval : ∀ (hc : (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
          ∅) ∪ ∅).card =
        (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card)
      (i : Fin (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
        ∅) ∪ ∅).card),
      (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).orderEmbOfFin
        hc i = α - (d.a : ℝ) + (i : ℕ) := by
    rw [hSeq]
    exact fun hc i ↦ Finset.orderEmbOfFin_image_gridLabel hc i
  have hBval : ∀ (hc : (((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
          (∅ : Finset ℝ).image
            (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
          (∅ : Finset ℝ).image
            (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))).card =
        (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card +
          2 * d.shift)
      (i : Fin ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
        ∅) ∪ ∅).card + 2 * d.shift)),
      (((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
        (∅ : Finset ℝ).image
          (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
        (∅ : Finset ℝ).image
          (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))).orderEmbOfFin
        hc i = α - (d.b : ℝ) + (i : ℕ) := by
    rw [hTeq]
    exact fun hc i ↦ Finset.orderEmbOfFin_image_gridLabel hc i
  have hdeg : (4 * d.b) / 2 =
      (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card +
        2 * d.shift := by
    rw [hScard]
    have hlt := d.a_lt_b
    have hs : d.shift = d.b - d.a := rfl
    omega
  have hdeg' : (4 * d.b) / 2 = 2 * d.a + 2 * d.shift := by
    have hlt := d.a_lt_b
    have hs : d.shift = d.b - d.a := rfl
    omega
  have h' : exteriorPower.map
        ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card +
          2 * d.shift) (d.map α)
        (exteriorPower.ιMulti ℂ
          ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card +
            2 * d.shift)
          (Fin.append (fun i : Fin (((Finset.univ.image
                fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card ↦
            d.coarse (planeWaveVec (4 * d.a)
              ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
                ∅) ∪ ∅).orderEmbOfFin rfl i)))
            (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1)))) =
      c • exteriorPower.ιMulti ℂ
        ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card +
          2 * d.shift)
        (fun i : Fin ((((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
              ∅) ∪ ∅).card + 2 * d.shift) ↦ planeWaveVec (4 * d.b)
          ((((Finset.univ.image fun k : Fin (2 * d.b) ↦ α - (d.b : ℝ) + (k : ℕ)) \
            (∅ : Finset ℝ).image
              (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))) ∪
            (∅ : Finset ℝ).image
              (fun j ↦ if 0 < j then j + (d.shift : ℝ) else j - (d.shift : ℝ))).orderEmbOfFin
            (d.card_excited α hα ∅ ∅ (by simp) (by simp) (by simp)) i)) :=
    d.extMap_excited α hα ∅ ∅ (by simp) (by simp) (by simp)
  simp only [hAval, hBval] at h'
  have key := congrArg
    (cast (congrArg (fun n ↦ ↥(⋀[ℂ]^n (EuclideanSpace ℂ (Fin (4 * d.b))))) hdeg.symm)) h'
  rw [exteriorPower.map_cast hdeg.symm, exteriorPower.ιMulti_cast hdeg.symm,
    exteriorPower.cast_smul hdeg.symm, exteriorPower.ιMulti_cast hdeg.symm] at key
  have hss : hdeg.symm.symm = hdeg := rfl
  rw [hss] at key
  have hfam : (Fin.append (fun i : Fin (((Finset.univ.image
          fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card ↦
        d.coarse (planeWaveVec (4 * d.a) (α - (d.a : ℝ) + (i : ℕ))))
        (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1))) ∘
        Fin.cast hdeg =
      (Fin.append (fun k : Fin (2 * d.a) ↦
        d.coarse (planeWaveVec (4 * d.a) (α - (d.a : ℝ) + (k : ℕ))))
        (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1))) ∘
        Fin.cast hdeg' := by
    funext i
    by_cases hi : (i : ℕ) < 2 * d.a
    · have e1 : Fin.cast hdeg i = Fin.castAdd (2 * d.shift) ⟨(i : ℕ), by rwa [hScard]⟩ :=
        Fin.ext rfl
      have e2 : Fin.cast hdeg' i = Fin.castAdd (2 * d.shift) ⟨(i : ℕ), hi⟩ := Fin.ext rfl
      rw [Function.comp_apply, Function.comp_apply, e1, e2, Fin.append_left, Fin.append_left]
    · have hi2 := i.isLt
      have e1 : Fin.cast hdeg i = Fin.natAdd
          (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \ ∅) ∪ ∅).card
          ⟨(i : ℕ) - 2 * d.a, by omega⟩ := by
        apply Fin.ext
        change (i : ℕ) = (((Finset.univ.image fun k : Fin (2 * d.a) ↦ α - (d.a : ℝ) + (k : ℕ)) \
          ∅) ∪ ∅).card + ((i : ℕ) - 2 * d.a)
        rw [hScard]
        omega
      have e2 : Fin.cast hdeg' i = Fin.natAdd (2 * d.a) ⟨(i : ℕ) - 2 * d.a, by omega⟩ := by
        apply Fin.ext
        change (i : ℕ) = 2 * d.a + ((i : ℕ) - 2 * d.a)
        omega
      rw [Function.comp_apply, Function.comp_apply, e1, e2, Fin.append_right, Fin.append_right]
  rw [hfam] at key
  rw [sea_four_mul d.b α]
  change exteriorPower.map ((4 * d.b) / 2) (d.map α)
      (exteriorPower.ιMulti ℂ ((4 * d.b) / 2)
        ((Fin.append (fun k : Fin (2 * d.a) ↦
          d.coarse (planeWaveVec (4 * d.a) (α - (d.a : ℝ) + (k : ℕ))))
          (fun y : Fin (2 * d.shift) ↦ d.detail 0 (EuclideanSpace.single y 1))) ∘
          Fin.cast hdeg')) =
    c • exteriorPower.ιMulti ℂ ((4 * d.b) / 2)
      (fun k : Fin ((4 * d.b) / 2) ↦ planeWaveVec (4 * d.b) (α - (d.b : ℝ) + (k : ℕ)))
  exact key

end CftAnyons.RatioBank
