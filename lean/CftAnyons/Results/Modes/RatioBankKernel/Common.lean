/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LineKernel
public import CftAnyons.Results.Modes.BankLayout
public import CftAnyons.Results.Modes.PlaneWaves

/-! # Expanding a matrix element of the line kernel in its stream's plane waves -/

@[expose] public section

open scoped InnerProductSpace Real ComplexConjugate BigOperators
open Complex Set MeasureTheory

namespace CftAnyons.RatioBank

local notation "phase" => fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)

variable (d : RatioBank)

private theorem planeWave_at_periods {n : ℕ} [NeZero n] {α j : ℝ}
    (hj : ∃ k : ℤ, j = k + α) (v : Fin n) (m : ℤ) :
    planeWave n j ((v : ℕ) + (n : ℤ) * m) =
      phase (2 * π * α * m) * planeWave n j v := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  obtain ⟨k, rfl⟩ := hj
  unfold planeWave
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rw [show 2 * π * ((k : ℝ) + α) * ((v : ℕ) + (n : ℝ) * m) / n =
    2 * π * ((k : ℝ) + α) * (v : ℕ) / n + 2 * π * α * m + 2 * π * (k * m : ℤ) by
      push_cast
      field_simp
      ring]
  simp only [ofReal_add, add_mul, exp_add]
  rw [show ((↑(2 * π * (k * m : ℤ)) : ℂ) * I) = (k * m : ℤ) * (2 * π * I) by
    push_cast; ring, exp_int_mul_two_pi_mul_I, mul_one]
  ring

private theorem phase_mul_planeWave_mul_conj {n M : ℕ} [NeZero n] [NeZero M] {α j k : ℝ}
    (hj : ∃ t : ℤ, j = t + α) (hk : ∃ t : ℤ, k = t + α)
    (v : Fin M) (u : Fin n) (m' m : ℤ) (c : ℂ) :
    phase (2 * π * α * (m' - m)) * (conj (planeWave n j u) * (c * planeWave M k v)) =
      c * planeWave M k ((v : ℕ) + (M : ℤ) * m') *
        conj (planeWave n j ((u : ℕ) + (n : ℤ) * m)) := by
  rw [planeWave_at_periods hj, planeWave_at_periods hk, map_mul, ← exp_conj,
    map_mul, conj_ofReal, conj_I, mul_neg]
  have h : phase (2 * π * α * (m' - m)) =
      phase (2 * π * α * m') * exp (-(↑(2 * π * α * m) * I)) := by
    dsimp only
    rw [← exp_add]
    apply congrArg exp
    push_cast
    ring
  rw [h]
  ring

/-- A stream's matrix element is the integral of the sum of its plane-wave contributions at
the full integer coordinates. `module: ratio-bank-kernel.coarse` -/
theorem lineKernel_eq_integral_wave_sum {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    (e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)))
    (u : Fin n) (s : Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift))
    (hs : e (EuclideanSpace.single u 1) = EuclideanSpace.single s 1)
    (v : Fin (4 * d.b)) (m' m L : ℤ) (c : ℝ → ι → ℂ) (k : ℝ → ι → ℝ)
    (hgrid : ∀ (α : ℝ) (i : Fin n) (r : ι), ∃ t : ℤ, k (L + i.val + α) r = t + α)
    (hmap : ∀ α ∈ Ioc (0 : ℝ) 1, ∀ i : Fin n,
      let j : ℝ := L + i.val + α;
      d.map α (e (planeWaveVec n j)) =
        ∑ r, c j r • planeWaveVec (4 * d.b) (k j r)) :
    lineKernel d ((v : ℕ) + (4 * d.b : ℕ) * m')
        ((bankLayout d.a d.b d.one_le_a d.a_lt_b s : ℕ) + (4 * d.b : ℕ) * m) =
      ∫ α in 0..1, ∑ i : Fin n, ∑ r : ι,
        let j : ℝ := L + i.val + α;
        c j r * planeWave (4 * d.b) (k j r) ((v : ℕ) + (4 * d.b : ℕ) * m') *
          conj (planeWave n j ((u : ℕ) + (n : ℤ) * m)) := by
  rw [lineKernel_at_periods d (bankLayout_bijective d.a d.b d.one_le_a d.a_lt_b).injective]
  apply intervalIntegral.integral_congr_ae'
  · filter_upwards with α hα
    obtain ⟨b, hb⟩ := (Modes.orthonormal_planeWave n ((L : ℝ) + α)).1
    have hb' (i : Fin n) : b i = planeWaveVec n ((L : ℝ) + i.val + α) := by
      rw [hb]
      congr 1
      ring
    have he := b.sum_repr' (EuclideanSpace.single u (1 : ℂ))
    rw [← hs, ← he]
    change _ * PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Fin (4 * d.b) ↦ ℂ) v
      (d.map α (e (∑ i, _ • b i))) = _
    simp only [map_sum, map_smul, EuclideanSpace.inner_single_right, one_mul, hb',
      hmap α hα, smul_eq_mul, Finset.mul_sum]
    simp only [PiLp.projₗ_apply, planeWaveVec_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro r _
    exact phase_mul_planeWave_mul_conj ⟨L + i.val, by push_cast; rfl⟩ (hgrid α i r) v u m' m _
  · filter_upwards with α hα
    exact (not_lt_of_ge zero_le_one (hα.1.trans_le hα.2)).elim

end CftAnyons.RatioBank
