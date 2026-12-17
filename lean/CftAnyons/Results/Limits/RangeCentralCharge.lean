/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeMode
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Lattice commutator range and central charge -/

@[expose] public section

open scoped InnerProductSpace BigOperators Topology
open Filter Finset

namespace CftAnyons

private theorem sum_zmod_signed {N R : ℕ} [NeZero N] (hN : 2 * R < N)
    (F : ZMod N → ℂ) (h0 : F 0 = 0)
    (hF : ∀ r, R < r.valMinAbs.natAbs → F r = 0) :
    ∑ r, F r = ∑ r ∈ Icc 1 R, (F (r : ZMod N) + F (-(r : ZMod N))) := by
  classical
  let S := Icc 1 R
  let p : ℕ → ZMod N := fun r ↦ r
  let q : ℕ → ZMod N := fun r ↦ -(r : ZMod N)
  have hp {r} (hr : r ∈ S) : (p r).valMinAbs = (r : ℤ) := by
    have := (mem_Icc.mp hr).2
    exact ZMod.valMinAbs_natCast_of_le_half (by omega)
  have hq {r} (hr : r ∈ S) : (q r).valMinAbs = -(r : ℤ) := by
    have := (mem_Icc.mp hr).2
    apply (ZMod.valMinAbs_spec _ _).2
    push_cast
    exact ⟨rfl, by constructor <;> omega⟩
  have hpq : Disjoint (S.image p) (S.image q) := by
    refine disjoint_left.2 fun x hx hy ↦ ?_
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    obtain ⟨u, hu, he⟩ := mem_image.mp hy
    have he' := congrArg ZMod.valMinAbs he
    rw [hq hu, hp hr] at he'
    have := (mem_Icc.mp hr).1
    omega
  calc
    ∑ r, F r = ∑ r ∈ S.image p ∪ S.image q, F r := by
      symm
      refine sum_subset (subset_univ _) fun r _ hr ↦ ?_
      by_cases hz : r = 0
      · simpa [hz] using h0
      apply hF
      by_contra! hle
      have hpos : 1 ≤ r.valMinAbs.natAbs :=
        Nat.pos_of_ne_zero fun hn ↦ hz ((ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp hn))
      have hm : r.valMinAbs.natAbs ∈ S := mem_Icc.mpr ⟨hpos, hle⟩
      rcases Int.natAbs_eq r.valMinAbs with he | he
      · exact hr (mem_union_left _ (mem_image.mpr ⟨_, hm, by
          exact ZMod.valMinAbs_inj.mp ((hp hm).trans he.symm)⟩))
      · exact hr (mem_union_right _ (mem_image.mpr ⟨_, hm, by
          exact ZMod.valMinAbs_inj.mp ((hq hm).trans he.symm)⟩))
    _ = _ := by
      rw [sum_union hpq, sum_image, sum_image, sum_add_distrib]
      · intro r hr u hu he
        have he' := congrArg ZMod.valMinAbs he
        rw [hq hr, hq hu] at he'
        omega
      · intro r hr u hu he
        have he' := congrArg ZMod.valMinAbs he
        rw [hp hr, hp hu] at he'
        omega

private theorem stdAddChar_sub_neg {N : ℕ} [NeZero N] (s m : ℤ)
    (hs : s = 1 ∨ s = -1) (r : ℕ) :
    ZMod.stdAddChar (((s * m : ℤ) : ZMod N) * (r : ZMod N)) -
      ZMod.stdAddChar (-(((s * m : ℤ) : ZMod N) * (r : ZMod N))) =
      2 * Complex.I * (s : ℂ) * (Real.sin (r * m * (2 * Real.pi / N)) : ℂ) := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_neg, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  push_cast [-Complex.ofReal_sin]
  let x : ℝ := r * m * (2 * Real.pi / N)
  have h₁ : 2 * (Real.pi : ℂ) * Complex.I * (s * m * r) / N =
      (s : ℂ) * x * Complex.I := by push_cast [x]; ring
  have h₂ : 2 * (Real.pi : ℂ) * Complex.I * (-(s * m * r)) / N =
      -((s : ℂ) * x * Complex.I) := by rw [← h₁]; ring
  rw [h₁, h₂]
  change Complex.exp ((s : ℂ) * x * Complex.I) - Complex.exp (-((s : ℂ) * x * Complex.I)) =
    2 * Complex.I * (s : ℂ) * ↑(Real.sin x)
  rw [Complex.ofReal_sin]
  rcases hs with rfl | rfl <;> simp [Complex.sin, neg_mul] <;> ring_nf <;>
    simp [Complex.I_sq, sub_eq_add_neg]

/-- The commutator expectation is a finite sine sum. `module: range-central-charge.fourier` -/
theorem inner_latticeMode_comm_eq_sum_sin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N R : ℕ} [NeZero N] (hN : 2 * R < N)
    (h : ZMod N → (H →L[ℂ] H)) (hR : CommRange R h h)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℝ) (Ω : H) (m : ℤ) :
    let κ : ℂ := N / (2 * Real.pi)
    let L := latticeMode (fun j ↦ κ • h j) s a
    let b : ℕ → ℂ := fun r ↦ (N : ℂ)⁻¹ *
      ∑ l, ⟪Ω, (h (l + r) * h l - h l * h (l + r)) Ω⟫_ℂ
    ⟪Ω, (L m * L (-m) - L (-m) * L m) Ω⟫_ℂ =
      2 * Complex.I * s * κ ^ 2 * N *
        ∑ r ∈ Icc 1 R, b r * Real.sin (r * m * (2 * Real.pi / N)) := by
  let : LieRing (H →L[ℂ] H) := LieRing.ofAssociativeRing
  dsimp only
  let κ : ℂ := N / (2 * Real.pi)
  let d : ZMod N := (s * m : ℤ)
  let B (r : ZMod N) := ∑ l, ⟪Ω, (⁅h (l + r), h l⁆ : H →L[ℂ] H) Ω⟫_ℂ
  have hB (r : ZMod N) : B (-r) = -B r := by
    unfold B
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.subRight r)
    intro l
    change ⟪Ω, (⁅h (l + -r), h l⁆ : H →L[ℂ] H) Ω⟫_ℂ =
      -⟪Ω, (⁅h ((l - r) + r), h (l - r)⁆ : H →L[ℂ] H) Ω⟫_ℂ
    rw [← sub_eq_add_neg, sub_add_cancel, ← lie_skew (h l) (h (l - r)),
      neg_apply, inner_neg_right, neg_neg]
  change ⟪Ω, (⁅latticeMode (fun j ↦ κ • h j) s a m,
    latticeMode (fun j ↦ κ • h j) s a (-m)⁆ : H →L[ℂ] H) Ω⟫_ℂ = _
  rw [lie_latticeMode_latticeMode _ _ _ _ _ _]
  simp only [latticeMode, Complex.ofReal_zero, zero_smul, ite_self, add_zero]
  rw [sum_lie_sum univ univ
    (fun j ↦ ZMod.stdAddChar (d * j) • κ • h j)
    (fun l ↦ ZMod.stdAddChar (((s * -m : ℤ) : ZMod N) * l) • κ • h l)]
  simp only [lie_smul, smul_lie, sum_apply, smul_apply,
    inner_sum, inner_smul_right]
  have hphase (j l : ZMod N) :
      ZMod.stdAddChar (d * j) * ZMod.stdAddChar ((((s * -m : ℤ) : ZMod N)) * l) =
        ZMod.stdAddChar (d * (j - l)) := by
    rw [← AddChar.map_add_eq_mul, mul_neg, Int.cast_neg, neg_mul, mul_sub, sub_eq_add_neg]
  calc
    _ = ∑ j : ZMod N, ∑ l : ZMod N, κ ^ 2 * (ZMod.stdAddChar (d * (j - l)) *
        ⟪Ω, (⁅h j, h l⁆ : H →L[ℂ] H) Ω⟫_ℂ) := by
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ ?_
      rw [← hphase]
      ring
    _ = κ ^ 2 * ∑ r : ZMod N, ZMod.stdAddChar (d * r) * B r := by
      simp only [← mul_sum, B]
      congr 1
      rw [sum_comm]
      simp only [mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun l _ ↦ ?_
      apply Fintype.sum_equiv (Equiv.subRight l)
      intro j
      simp
    _ = _ := by
      rw [sum_zmod_signed hN _ (by simp [B]) (fun r hr ↦ by
        have hz (l : ZMod N) := hR (l + r) l (by simpa [add_comm l r] using hr)
        simp [B, hz])]
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      simp only [hB, mul_neg, ← sub_eq_add_neg, ← sub_mul]
      rw [stdAddChar_sub_neg s m hs]
      have hne : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
      change κ ^ 2 * (_ * B (r : ZMod N)) =
        2 * Complex.I * s * κ ^ 2 * N * (((N : ℂ)⁻¹ * B (r : ZMod N)) * _)
      let u : ℂ := Real.sin (r * m * (2 * Real.pi / N))
      change κ ^ 2 * (_ * u * B (r : ZMod N)) = _ * (((N : ℂ)⁻¹ * B (r : ZMod N)) * u)
      calc
        _ = (2 * Complex.I * s * κ ^ 2) * (B (r : ZMod N) * u) := by ring
        _ = (2 * Complex.I * s * κ ^ 2) * (((N : ℂ) * (N : ℂ)⁻¹) *
            (B (r : ZMod N) * u)) := by rw [mul_inv_cancel₀ hne, one_mul]
        _ = _ := by ring

private theorem tendsto_latticeAngle :
    Tendsto (fun N : ℕ+ ↦ 2 * Real.pi / (N : ℕ)) atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp tendsto_PNat_val_atTop_atTop

section Limits

variable {H : ℕ+ → Type*} [∀ N, NormedAddCommGroup (H N)]
  [∀ N, InnerProductSpace ℂ (H N)]

/-- Range one forces the central charge to vanish. `module: range-central-charge.range_one` -/
theorem eq_zero_of_commRange_one
    (h : ∀ N : ℕ+, ZMod (N : ℕ) → (H N →L[ℂ] H N))
    (C : ℝ) (_hC : ∀ᶠ N in atTop, ∀ j, ‖h N j‖ ≤ C)
    (hR : ∀ᶠ N in atTop, CommRange 1 (h N) (h N))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ+ → ℝ) (Ω : ∀ N, H N)
    (_hΩ : ∀ N, ‖Ω N‖ = 1) (c : ℂ) :
    let κ : ℕ+ → ℂ := fun N ↦ (N : ℕ) / (2 * Real.pi)
    let L := fun N m ↦ latticeMode (fun j ↦ κ N • h N j) s (a N) m
    let f : ℕ+ → ℤ → ℂ :=
      fun N m ↦ ⟪Ω N, (L N m * L N (-m) - L N (-m) * L N m) (Ω N)⟫_ℂ
    Tendsto (fun N ↦ f N 1) atTop (𝓝 0) →
      Tendsto (fun N ↦ f N 2) atTop (𝓝 (c / 2)) → c = 0 := by
  intro κ L f h₁ h₂
  let θ (N : ℕ+) : ℝ := 2 * Real.pi / (N : ℕ)
  have he : (fun N ↦ 2 * (Real.cos (θ N) : ℂ) * f N 1) =ᶠ[atTop] (fun N ↦ f N 2) := by
    filter_upwards [hR, tendsto_PNat_val_atTop_atTop.eventually_gt_atTop 2] with N hRN hN
    let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    have H₁ := inner_latticeMode_comm_eq_sum_sin (R := 1) (by omega) (h N) hRN s hs (a N) (Ω N) 1
    have H₂ := inner_latticeMode_comm_eq_sum_sin (R := 1) (by omega) (h N) hRN s hs (a N) (Ω N) 2
    change 2 * (Real.cos (θ N) : ℂ) * f N 1 = f N 2
    change f N 1 = _ at H₁
    change f N 2 = _ at H₂
    rw [H₁, H₂]
    norm_num [-Complex.ofReal_sin, -Complex.ofReal_cos, show Icc 1 1 = {1} from by decide]
    change _ = _ * (_ * (Real.sin (2 * θ N) : ℂ))
    rw [Real.sin_two_mul]
    push_cast [-Complex.ofReal_sin, -Complex.ofReal_cos]
    ring
  have hc : Tendsto (fun N ↦ (Real.cos (θ N) : ℂ)) atTop (𝓝 1) := by
    simpa [θ, Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_cos.continuousAt.tendsto.comp tendsto_latticeAngle))
  have hz : Tendsto (fun N ↦ f N 2) atTop (𝓝 0) :=
    (by simpa using (hc.const_mul 2).mul h₁ : Tendsto _ _ _).congr' he
  exact (div_eq_zero_iff.mp (tendsto_nhds_unique h₂ hz)).resolve_right (by norm_num)

private theorem norm_normalized_comm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} [NeZero N] (h : ZMod N → (H →L[ℂ] H)) {C : ℝ} (hC : ∀ j, ‖h j‖ ≤ C)
    (Ω : H) (hΩ : ‖Ω‖ = 1) (r : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ l, ⟪Ω, (h (l + r) * h l - h l * h (l + r)) Ω⟫_ℂ‖ ≤ 2 * C ^ 2 := by
  have hC₀ := (norm_nonneg (h 0)).trans (hC 0)
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ l, ‖⟪Ω, (h (l + r) * h l - h l * h (l + r)) Ω⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _l : ZMod N, (2 * C ^ 2) := by
      gcongr with l
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hΩ, one_mul]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hΩ, mul_one]
      refine (norm_sub_le _ _).trans ?_
      calc
        _ ≤ ‖h (l + r)‖ * ‖h l‖ + ‖h l‖ * ‖h (l + r)‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ C * C + C * C := by gcongr <;> apply hC
        _ = _ := by ring
    _ = _ := by
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
      simp [ZMod.card, ← mul_assoc, hN]

private theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx]
  field_simp

private theorem abs_one_sub_cos_le (x : ℝ) : |1 - Real.cos x| ≤ x ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  have hp := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  have he : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by linarith
  rw [he, abs_of_nonneg (by positivity)]
  have hs := (sq_le_sq.mpr (Real.abs_sin_le_abs (x := x / 2)))
  nlinarith

-- heartbeats: elaborating the eventual Fourier identities requires repeated dependent coercions.
set_option maxHeartbeats 400000 in
-- The range-two identity and rate proof elaborate coercions across the varying spaces.
/-- Range two fixes the second-neighbour limit and bounds the first moment and central charge.
`module: range-central-charge.range_two` -/
theorem tendsto_of_commRange_two
    (h : ∀ N : ℕ+, ZMod (N : ℕ) → (H N →L[ℂ] H N))
    (C : ℝ) (hC : ∀ᶠ N in atTop, ∀ j, ‖h N j‖ ≤ C)
    (hR : ∀ᶠ N in atTop, CommRange 2 (h N) (h N))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ+ → ℝ) (Ω : ∀ N, H N)
    (hΩ : ∀ N, ‖Ω N‖ = 1) (c : ℂ) :
    let κ : ℕ+ → ℂ := fun N ↦ (N : ℕ) / (2 * Real.pi)
    let L := fun N m ↦ latticeMode (fun j ↦ κ N • h N j) s (a N) m
    let f : ℕ+ → ℤ → ℂ :=
      fun N m ↦ ⟪Ω N, (L N m * L N (-m) - L N (-m) * L N m) (Ω N)⟫_ℂ
    let b : ℕ+ → ℕ → ℂ := fun N r ↦ ((N : ℕ) : ℂ)⁻¹ *
      ∑ l, ⟪Ω N, (h N (l + r) * h N l - h N l * h N (l + r)) (Ω N)⟫_ℂ
    Tendsto (fun N ↦ f N 1) atTop (𝓝 0) →
    Tendsto (fun N ↦ f N 2) atTop (𝓝 (c / 2)) →
    Tendsto (fun N ↦ b N 2) atTop (𝓝 (Complex.I * c / (48 * Real.pi * s))) ∧
      (∃ K : ℝ, ∀ᶠ N in atTop, ‖b N 1 + 2 * b N 2‖ ≤ K / ((N : ℕ) : ℝ) ^ 2) ∧
      ‖c‖ ≤ 96 * Real.pi * C ^ 2 := by
  intro κ L f b h₁ h₂
  let θ (N : ℕ+) : ℝ := 2 * Real.pi / (N : ℕ)
  let P (N : ℕ+) : ℂ := -24 * Real.pi * Complex.I * s *
    (Real.sinc (2 * θ N) : ℂ) * (Real.sinc (3 * θ N / 2) : ℂ) *
    (Real.sinc (θ N / 2) : ℂ)
  let Q (N : ℕ+) : ℂ := Complex.I * s / Real.pi * (Real.sinc (θ N) : ℂ)
  let D (N : ℕ+) : ℂ := 2 * (Real.cos (θ N) : ℂ)
  have hsin (u : ℝ) : Real.sin (4 * u) - 2 * Real.cos u * Real.sin (2 * u) =
      -4 * Real.sin (2 * u) * Real.sin (3 * u / 2) * Real.sin (u / 2) := by
    rw [show 4 * u = 2 * (2 * u) by ring, Real.sin_two_mul]
    have hc := Real.cos_sub_cos (2 * u) u
    rw [show (2 * u + u) / 2 = 3 * u / 2 by ring, show (2 * u - u) / 2 = u / 2 by ring] at hc
    linear_combination 2 * Real.sin (2 * u) * hc
  have he : ∀ᶠ N in atTop,
      f N 2 - D N * f N 1 = P N * b N 2 ∧
      f N 1 = Q N * ((N : ℕ) : ℂ) ^ 2 * (b N 1 + D N * b N 2) := by
    filter_upwards [hR, tendsto_PNat_val_atTop_atTop.eventually_gt_atTop 4] with N hRN hN
    let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    have hF (m : ℤ) : f N m = 2 * Complex.I * s * κ N ^ 2 * (N : ℕ) *
        (b N 1 * (Real.sin (m * θ N) : ℂ) + b N 2 * (Real.sin (2 * m * θ N) : ℂ)) := by
      simpa [f, L, κ, b, θ, show Icc 1 2 = {1, 2} from by decide] using
        inner_latticeMode_comm_eq_sum_sin (R := 2) (by omega) (h N) hRN s hs (a N) (Ω N) m
    have hn : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hdouble : (Real.sin (2 * θ N) : ℂ) =
        2 * (Real.sin (θ N) : ℂ) * (Real.cos (θ N) : ℂ) := by
      exact_mod_cast Real.sin_two_mul (θ N)
    have hquad : (Real.sin (4 * θ N) : ℂ) - D N * (Real.sin (2 * θ N) : ℂ) =
        -4 * (Real.sin (2 * θ N) : ℂ) * (Real.sin (3 * θ N / 2) : ℂ) *
          (Real.sin (θ N / 2) : ℂ) := by
      dsimp [D]
      exact_mod_cast hsin (θ N)
    have hfirst : f N 1 = 2 * Complex.I * s * κ N ^ 2 * (N : ℕ) *
        (Real.sin (θ N) : ℂ) * (b N 1 + D N * b N 2) := by
      rw [hF]
      norm_num [-Complex.ofReal_sin, -Complex.ofReal_cos]
      rw [hdouble]
      unfold D
      ring
    constructor
    · have hdiff : f N 2 - D N * f N 1 = 2 * Complex.I * s * κ N ^ 2 * (N : ℕ) *
          ((Real.sin (4 * θ N) : ℂ) - D N * (Real.sin (2 * θ N) : ℂ)) * b N 2 := by
        rw [hF 2, hF 1]
        norm_num [-Complex.ofReal_sin, -Complex.ofReal_cos]
        rw [hdouble]
        unfold D
        ring
      rw [hdiff, hquad, sin_eq_mul_sinc (2 * θ N), sin_eq_mul_sinc (3 * θ N / 2),
        sin_eq_mul_sinc (θ N / 2)]
      dsimp [P, κ, θ]
      push_cast
      field_simp
      ring
    · rw [hfirst, sin_eq_mul_sinc (θ N)]
      dsimp [Q, κ, θ]
      push_cast
      field_simp
  have hs₀ : (s : ℂ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hsn : ‖(s : ℂ)‖ = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsinc (d : ℝ) : Tendsto (fun N ↦ (Real.sinc (d * θ N) : ℂ)) atTop (𝓝 1) := by
    simpa [θ, Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_sinc.continuousAt.tendsto.comp (tendsto_latticeAngle.const_mul d)))
  have hP : Tendsto P atTop (𝓝 (-24 * Real.pi * Complex.I * (s : ℂ))) := by
    simpa [P, mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using ((((hsinc 2).const_mul (-24 * Real.pi * Complex.I * (s : ℂ))).mul
        (hsinc (3 / 2))).mul (hsinc (1 / 2)))
  have hQ : Tendsto Q atTop (𝓝 (Complex.I * (s : ℂ) / Real.pi)) := by
    simpa [Q] using (hsinc 1).const_mul (Complex.I * (s : ℂ) / Real.pi)
  have hD : Tendsto D atTop (𝓝 2) := by
    simpa [D, θ, Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_cos.continuousAt.tendsto.comp tendsto_latticeAngle)).const_mul 2
  have hPlim : (-24 * Real.pi * Complex.I * (s : ℂ)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) hs₀
  have hlim : Tendsto (fun N ↦ b N 2) atTop (𝓝 (Complex.I * c / (48 * Real.pi * s))) := by
    have hquot := (h₂.sub (hD.mul h₁)).div hP hPlim
    have hval : (c / 2 - 2 * 0) / (-24 * Real.pi * Complex.I * (s : ℂ)) =
         Complex.I * c / (48 * Real.pi * s) := by
      field_simp
      ring_nf
      simp [Complex.I_sq]
    rw [hval] at hquot
    apply hquot.congr'
    filter_upwards [he, hP.eventually_ne hPlim] with N hN hPN
    exact (div_eq_iff hPN).2 (hN.1.trans (mul_comm _ _))
  have hb : ∀ᶠ N in atTop, ‖b N 2‖ ≤ 2 * C ^ 2 := by
    filter_upwards [hC] with N hCN
    let : NeZero (N : ℕ) := ⟨N.ne_zero⟩
    exact norm_normalized_comm_le (h N) hCN (Ω N) (hΩ N) 2
  have hQnorm : Tendsto (fun N ↦ ‖Q N‖) atTop (𝓝 (1 / Real.pi)) := by
    have h := hQ.norm
    rw [norm_div, norm_mul, Complex.norm_I, hsn, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
    exact h
  have hQlower : ∀ᶠ N in atTop, 1 / (2 * Real.pi) < ‖Q N‖ :=
    hQnorm.eventually_const_lt (by gcongr; linarith [Real.pi_pos] :
      1 / (2 * Real.pi) < 1 / Real.pi)
  have hfsmall : ∀ᶠ N in atTop, ‖f N 1‖ < 1 :=
    (show Tendsto (fun N ↦ ‖f N 1‖) atTop (𝓝 0) by simpa using h₁.norm).eventually_lt_const
      zero_lt_one
  refine ⟨hlim, ⟨2 * Real.pi + 16 * Real.pi ^ 2 * C ^ 2, ?_⟩, ?_⟩
  · filter_upwards [he, hb, hQlower, hfsmall]
      with N hN hbN hQN hf
    let n : ℝ := (N : ℕ)
    have hn : 0 < n := by dsimp [n]; exact_mod_cast N.pos
    have hpos : 0 < 1 / (2 * Real.pi) := by positivity
    have hQnz : Q N ≠ 0 := norm_pos_iff.mp (hpos.trans hQN)
    have hnz : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast N.ne_zero
    have hsum : b N 1 + 2 * b N 2 =
        f N 1 / (Q N * ((N : ℕ) : ℂ) ^ 2) + 2 * (1 - (Real.cos (θ N) : ℂ)) * b N 2 := by
      rw [hN.2, mul_div_cancel_left₀ _ (mul_ne_zero hQnz (pow_ne_zero _ hnz))]
      unfold D
      ring
    rw [hsum]
    refine (norm_add_le _ _).trans ?_
    have hf' : ‖f N 1‖ ≤ 1 := by simpa using hf.le
    have hdiv : ‖f N 1 / (Q N * ((N : ℕ) : ℂ) ^ 2)‖ ≤ 2 * Real.pi / n ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, ← div_div]
      gcongr
      calc
        ‖f N 1‖ / ‖Q N‖ ≤ 1 / (1 / (2 * Real.pi)) := by gcongr
        _ = _ := by simp
    have hcos : ‖1 - (Real.cos (θ N) : ℂ)‖ ≤ θ N ^ 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact abs_one_sub_cos_le _
    calc
      _ ≤ 2 * Real.pi / n ^ 2 + 2 * (θ N ^ 2) * (2 * C ^ 2) := by
        refine add_le_add hdiv ?_
        rw [norm_mul, norm_mul, Complex.norm_two]
        gcongr
      _ = _ := by dsimp [θ, n]; ring
  · have hh := le_of_tendsto hlim.norm hb
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, hsn, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hh
    norm_num at hh
    have := (div_le_iff₀ (show 0 < 48 * Real.pi by positivity)).mp hh
    nlinarith

end Limits

end CftAnyons
