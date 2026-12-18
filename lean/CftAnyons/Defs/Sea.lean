/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PlaneWave
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # The half-filled sea

For a ring of `n` sites and a twist `α`, the half-filled sea is the wedge of the plane waves
whose labels fill the lower half of the band. When `4 ∣ n` and `α ∈ {1/2, 1}`, the labels used
below are exactly the elements of `(ℤ + α) ∩ (-n/4, n/4]`, in increasing order
(`CftAnyons.sea_labels`).
-/

@[expose] public section

namespace CftAnyons

/-- The half-filled sea on a ring of `n` sites at twist `α`: the wedge, in increasing order,
of the plane waves of labels `α - n/4 + k` for `k < n/2`. For `4 ∣ n` and `α ∈ {1/2, 1}` these
are exactly the labels of `(ℤ + α) ∩ (-n/4, n/4]`. `db: half-filled-sea` -/
noncomputable def sea (n : ℕ) (α : ℝ) : ⋀[ℂ]^(n / 2) (EuclideanSpace ℂ (Fin n)) :=
  exteriorPower.ιMulti ℂ (n / 2)
    (fun k : Fin (n / 2) ↦ planeWaveVec n (α - (n : ℝ) / 4 + (k : ℕ)))

/-- The labels of the half-filled sea are strictly increasing, and for `4 ∣ n` and
`α ∈ {1/2, 1}` they are exactly the labels `j ∈ ℤ + α` with `-n/4 < j ≤ n/4`. At `α = 1` the
label `n/4` is occupied and the label `-n/4` is not. `db: half-filled-sea` -/
theorem sea_labels {n : ℕ} (hn : 4 ∣ n) {α : ℝ} (hα : α = 1 / 2 ∨ α = 1) :
    Set.range (fun k : Fin (n / 2) ↦ α - (n : ℝ) / 4 + (k : ℕ)) =
        {j | (∃ m : ℤ, j = m + α) ∧ -(n : ℝ) / 4 < j ∧ j ≤ (n : ℝ) / 4} ∧
      StrictMono (fun k : Fin (n / 2) ↦ α - (n : ℝ) / 4 + (k : ℕ)) := by
  obtain ⟨m, rfl⟩ := hn
  have hα0 : (0 : ℝ) < α := by rcases hα with rfl | rfl <;> norm_num
  have hα1 : α ≤ 1 := by rcases hα with rfl | rfl <;> norm_num
  have h2 : (4 * m) / 2 = 2 * m := by omega
  have h4 : ((4 * m : ℕ) : ℝ) / 4 = m := by push_cast; ring
  constructor
  · ext j
    constructor
    · rintro ⟨k, rfl⟩
      have hk : (k : ℕ) < 2 * m := h2 ▸ k.isLt
      refine ⟨⟨(k : ℤ) - m, by rw [h4]; push_cast; ring⟩, by rw [h4]; push_cast; linarith,
        by rw [h4]; have hkm : ((k : ℕ) : ℝ) ≤ 2 * m - 1 := by
             have : (k : ℕ) + 1 ≤ 2 * m := hk
             have hcast : ((k : ℕ) : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast this
             linarith
           push_cast; linarith⟩
    · rintro ⟨⟨t, rfl⟩, h₁, h₂⟩
      have h4n : (-((4 * m : ℕ) : ℝ)) / 4 = -(m : ℝ) := by rw [neg_div, h4]
      rw [h4n] at h₁
      rw [h4] at h₂
      have ht₁ : -m ≤ t := by
        by_contra h
        push Not at h
        have hcast : (t : ℝ) ≤ -(m : ℝ) - 1 := by
          have : t + 1 ≤ -(m : ℤ) := by omega
          have := Int.cast_le (R := ℝ).mpr this
          push_cast at this
          linarith
        linarith
      have ht₂ : t < m := by
        by_contra h
        push Not at h
        have hcast : (m : ℝ) ≤ t := by exact_mod_cast h
        linarith
      have hnonneg : 0 ≤ t + (m : ℤ) := by omega
      exact ⟨⟨(t + m).toNat, by rw [h2]; omega⟩, by
          rw [h4]
          have hcast : (((t + (m : ℤ)).toNat : ℕ) : ℝ) = (t : ℝ) + (m : ℝ) := by
            have h := Int.toNat_of_nonneg hnonneg
            exact_mod_cast h
          simp only
          rw [hcast]
          ring⟩
  · intro a b hab
    simp only
    have hcast : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    linarith

/-- The half-filled sea on `4 * m` sites, with its labels written as `α - m + k`.
`db: half-filled-sea` -/
theorem sea_four_mul (m : ℕ) (α : ℝ) :
    sea (4 * m) α = exteriorPower.ιMulti ℂ ((4 * m) / 2)
      (fun k : Fin ((4 * m) / 2) ↦ planeWaveVec (4 * m) (α - (m : ℝ) + (k : ℕ))) := by
  unfold sea
  congr 1
  funext k
  congr 1
  have h4 : ((4 * m : ℕ) : ℝ) / 4 = m := by push_cast; ring
  rw [h4]

end CftAnyons
