/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticVacuumModel
import CftAnyons.Results.Carrier.NeutralRingSchedule

/-!
# The numbers of the static tower

A unit site has unit copies in blocks of logarithmic length for the letters of the chain. The
constant of the logarithm depends on the site only. It is fixed before the rings, the parameters of
the links and the thresholds for the numbers of blocks, so the thresholds may depend on it.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A unit site has a static schedule for all rings, all parameters `τ` and all lower bounds `R₀` on
the numbers of blocks, with one constant `a` of the site in the bound on the sizes of the blocks.
`module: static-schedule.exists` -/
theorem UnitSite.exists_staticSchedule (u : UnitSite C) : ∃ a : ℝ, 0 < a ∧
    ∀ (n d : ℕ → ℕ) [∀ k, NeZero (n k)] (τ : ℕ → ℝ) (_ : ∀ k, 0 < τ k) (R₀ : ℕ → ℕ),
      ∃ W : StaticSchedule u.unitaryObj.obj.1 n d,
        W.logBound = a ∧ W.τ = τ ∧ ∀ k, R₀ k ≤ W.R k := by
  classical
  refine ⟨3 * u.power, by have := u.power_pos; positivity, fun n d _ τ hτ R₀ ↦ ?_⟩
  let A (k : ℕ) := ChainLetter (LinkLetter (n k) (d k))
    (LinkLetter (n k) (d k) × LinkLetter (n k) (d k))
  let R (k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), (2 + R₀ i + Fintype.card (A i))
  have hR (k : ℕ) : 2 + R₀ k + Fintype.card (A k) ≤ R k :=
    Finset.single_le_sum (f := fun i ↦ 2 + R₀ i + Fintype.card (A i)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.self_mem_range_succ k)
  have hRm (k : ℕ) : R k ≤ R (k + 1) := by
    simp only [R]; rw [Finset.sum_range_succ _ (k + 1)]; omega
  let q (k : ℕ) := Nat.clog 2 (R k)
  have hq (k : ℕ) : R k ≤ 2 ^ q k := Nat.le_pow_clog (by norm_num) _
  have hq0 (k : ℕ) : 0 < q k := Nat.clog_pos (by norm_num) (show 2 ≤ R k by have := hR k; omega)
  have hlog (k : ℕ) : (q k : ℝ) ≤ 3 * (1 + Real.log (n k * R k : ℕ)) := by
    have h1 : 2 ^ (q k - 1) < R k := 
      (Nat.lt_clog_iff_pow_lt (by norm_num)).1 (Nat.sub_lt (hq0 k) one_pos)
    have h2 : ((q k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n k * R k : ℕ) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast h1.le.trans (Nat.le_mul_of_pos_left _ (NeZero.pos (n k)))
    have h3 : (q k : ℝ) = ((q k - 1 : ℕ) : ℝ) + 1 := by
      have := hq0 k; exact_mod_cast (Nat.sub_add_cancel this).symm
    have h4 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
      linarith
    have h5 : (0 : ℝ) ≤ ((q k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hb (k : ℕ) : ∃ b : A k → (𝟙_ C ⟶ tensorPow u.unitaryObj.obj.1 (q k * u.power)),
      IsUnitCopies b := by
    have hc : Fintype.card (A k) ≤ Fintype.card (Fin (q k) → Fin 2) := by
      simp only [Fintype.card_fun, Fintype.card_fin]; have := hR k; have := hq k; omega
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    have h := u.isUnitCopies.unitWord (q k)
    have hF := blockPowerIso_isUnitary u.obj.1 u.power (q k)
    have key (x y : A k) :
        (unitWord u.copies (q k) (f x) ≫ (blockPowerIso u.obj.1 u.power (q k)).hom) ≫
          DaggerCategory.dagger
            (unitWord u.copies (q k) (f y) ≫ (blockPowerIso u.obj.1 u.power (q k)).hom) =
          unitWord u.copies (q k) (f x) ≫
            DaggerCategory.dagger (unitWord u.copies (q k) (f y)) := by
      rw [DaggerCategory.dagger_comp, Category.assoc, hF.dagger_hom, Iso.hom_inv_id_assoc]
    exact ⟨fun x ↦ unitWord u.copies (q k) (f x) ≫ (blockPowerIso u.obj.1 u.power (q k)).hom,
      fun x ↦ (key x x).trans (h.1 _),
      fun x y hxy ↦ (key x y).trans (h.2 _ _ fun e ↦ hxy (f.injective e))⟩
  choose b hb using hb
  refine ⟨⟨R, fun k ↦ q k * u.power, τ, fun k ↦ by have := hR k; omega,
    fun k ↦ Nat.mul_pos (hq0 k) u.power_pos, hτ, fun k ↦ ?_, 3 * u.power,
    by have := u.power_pos; positivity, fun k ↦ ?_, b, hb⟩, rfl, rfl,
    fun k ↦ by have := hR k; change R₀ k ≤ R k; omega⟩
  · have h1 : q k * u.power * R k ≤ q (k + 1) * u.power * R (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.clog_mono_right 2 (hRm k))) (hRm k)
    have h2 : 0 < q (k + 1) * u.power * R (k + 1) :=
      Nat.mul_pos (Nat.mul_pos (hq0 _) u.power_pos) (by have := hR (k + 1); omega)
    linarith [mul_assoc 2 (q (k + 1) * u.power) (R (k + 1))]
  · push_cast
    have := mul_le_mul_of_nonneg_right (hlog k) (Nat.cast_nonneg (α := ℝ) u.power)
    push_cast at this
    linarith
end CategoryTheory.Center
