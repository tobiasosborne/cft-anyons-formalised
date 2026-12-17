/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalModeSystem
public import CftAnyons.Results.Limits.LiftForms
public import CftAnyons.Results.Limits.LocalCommutatorBound

/-!
# Differences of local-mode brackets

Bracket forms converge on the lifted domain. At fixed signed total index, locality bounds
the fourth differences of the lattice brackets by a constant divided by the ring size.
Their limits therefore have vanishing fourth differences.
-/

@[expose] public section

open Filter Finset Function fwdDiff
open scoped InnerProduct InnerProductSpace Topology

namespace CftAnyons.LocalModeSystem

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

private theorem stdAddChar_star {N : ℕ} [NeZero N] (x : ZMod N) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

private theorem adjoint_mode (i : ι) (s : ℤˣ) (m : ℤ) :
    (M.mode i s m)† = M.mode i s (-m) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  by_cases hm : m = 0 <;>
    simp [latticeMode, hm, star_add, star_sum, star_smul, stdAddChar_star,
      (M.isSelfAdjoint_density i s _).star_eq, mul_neg, neg_mul]

private theorem tendsto_adjoint_mode (s : ℤˣ) (m : ℤ) (ξ : M.dom) :
    Tendsto (fun i ↦ M.S.J i (((M.mode i s m)†) (M.lifts.lift i ξ)))
      l (𝓝 (M.L s (-m) ξ : 𝓗)) := by
  simpa only [M.adjoint_mode] using M.tendsto_mode s (-m) ξ

/-- On the common domain the mode of index `-m` is the form adjoint of the mode of index `m`.
`module: bracket-differences.adjoint` -/
theorem inner_L_neg [l.NeBot] (s : ℤˣ) (m : ℤ) (η ξ : M.dom) :
    ⟪(M.L s (-m) η : 𝓗), (ξ : 𝓗)⟫_ℂ = ⟪(η : 𝓗), M.L s m ξ⟫_ℂ :=
  M.S.inner_adjoint_eq_of_tendsto M.lifts (fun i ↦ M.mode i s m)
    (M.dom.subtype.comp (M.L s m)) (M.dom.subtype.comp (M.L s (-m)))
    (M.tendsto_mode s m) (M.tendsto_adjoint_mode s m) η ξ

private theorem tendsto_inner_mode_mul [l.NeBot] (s s' : ℤˣ) (m n : ℤ) (η ξ : M.dom) :
    Tendsto (fun i ↦ ⟪M.lifts.lift i η, (M.mode i s m * M.mode i s' n) (M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 ⟪(η : 𝓗), (M.L s m (M.L s' n ξ) : 𝓗)⟫_ℂ) := by
  rw [← M.inner_L_neg s m η (M.L s' n ξ)]
  exact M.S.tendsto_inner_lift_mul M.lifts (fun i ↦ M.mode i s m) (fun i ↦ M.mode i s' n)
    (M.dom.subtype.comp (M.L s (-m))) (M.dom.subtype.comp (M.L s' n))
    (M.tendsto_adjoint_mode s m) (M.tendsto_mode s' n) η ξ

/-- Stage mode brackets converge as forms on lifts of the common domain.
`module: bracket-differences.bracket_forms` -/
theorem tendsto_inner_bracket (s s' : ℤˣ) (m n : ℤ) (η ξ : M.dom) :
    Tendsto (fun i ↦ ⟪M.lifts.lift i η, ⁅M.mode i s m, M.mode i s' n⁆ (M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 ⟪(η : 𝓗), ⁅M.L s m, M.L s' n⁆ ξ⟫_ℂ) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  simpa only [Ring.lie_def, sub_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    Submodule.coe_sub, inner_sub_right] using
    (M.tendsto_inner_mode_mul s s' m n η ξ).sub (M.tendsto_inner_mode_mul s' s n m η ξ)

private theorem fwdDiff_iter_mode_bracket (i : ι) (s s' : ℤˣ) (k : ℤ) (n : ℤ → ℤ)
    (hn : ∀ m, (s' : ℤ) * n m = (s : ℤ) * (k - m)) (p : ℕ) (m : ℤ) :
    ((Δ_[1])^[p] (fun m ↦ ⁅M.mode i s m, M.mode i s' (n m)⁆)) m =
      ∑ j : ZMod (M.N i), ∑ t : ZMod (M.N i),
        (ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (j - t)) ^ m *
          ZMod.stdAddChar ((((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t) *
          (ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (j - t)) - 1) ^ p) •
          ⁅M.density i s j, M.density i s' t⁆ := by
  let z (x : ZMod (M.N i) × ZMod (M.N i)) :=
    ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (x.1 - x.2))
  let w (t : ZMod (M.N i)) := ZMod.stdAddChar ((((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t)
  have heq : (fun m ↦ ⁅M.mode i s m, M.mode i s' (n m)⁆) =
      fun m : ℤ ↦ ∑ x, z x ^ m • (w x.2 • ⁅M.density i s x.1, M.density i s' x.2⁆) := by
    funext m
    rw [latticeMode_lie, ← Finset.univ_product_univ, Finset.sum_product]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ ?_
    have hphase : (((s : ℤ) * m : ℤ) : ZMod (M.N i)) * j +
        (((s' : ℤ) * n m : ℤ) : ZMod (M.N i)) * t =
        m • (((s : ℤ) : ZMod (M.N i)) * (j - t)) + (((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t := by
      rw [hn, zsmul_eq_mul]
      push_cast
      ring
    simp only [hphase, z, w, AddChar.map_add_eq_mul, ZMod.stdAddChar_apply,
      AddChar.map_zsmul_eq_zpow, smul_smul]
  rw [heq, fwdDiff_iter_sum_zpow_smul z (fun x ↦ Circle.coe_ne_zero _),
    ← Finset.univ_product_univ, Finset.sum_product]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun t _ ↦ by
    simp only [smul_smul, z, w]
    congr 1
    ring

private theorem eventually_norm_fwdDiff_four_mode_bracket (s s' : ℤˣ) (k : ℤ) (n : ℤ → ℤ)
    (hn : ∀ m, (s' : ℤ) * n m = (s : ℤ) * (k - m)) (m : ℤ) :
    ∀ᶠ i in l, ‖((Δ_[1])^[4] (fun m ↦ ⁅M.mode i s m, M.mode i s' (n m)⁆)) m‖ ≤
      4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 4 / M.N i := by
  filter_upwards [M.eventually_commRange] with i hi
  let u (j t : ZMod (M.N i)) :=
    ZMod.stdAddChar (((s : ℤ) : ZMod (M.N i)) * (j - t)) ^ m *
      ZMod.stdAddChar ((((s : ℤ) * k : ℤ) : ZMod (M.N i)) * t)
  have hu (j t) : ‖u j t‖ ≤ 1 := by simp [u, ZMod.stdAddChar_apply, norm_zpow]
  have h := norm_sum_commutator_phase_le (M.density i s) (M.density i s') (M.C * M.N i)
    (M.norm_density_le i s) (M.norm_density_le i s') (hi s s') (s : ℤ)
    (Int.isUnit_eq_one_or s.isUnit) 4 (by decide) u hu
  rw [M.fwdDiff_iter_mode_bracket i s s' k n hn 4 m]
  simp only [Ring.lie_def]
  refine h.trans_eq ?_
  have hN : (M.N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  field_simp

private theorem tendsto_inner_fwdDiff_iter_bracket (s s' : ℤˣ) (n : ℤ → ℤ) (η ξ : M.dom)
    (p : ℕ) (m : ℤ) :
    Tendsto (fun i ↦ ⟪M.lifts.lift i η,
      ((Δ_[1])^[p] (fun m ↦ ⁅M.mode i s m, M.mode i s' (n m)⁆)) m (M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 ⟪(η : 𝓗), ((Δ_[1])^[p] (fun m ↦ ⁅M.L s m, M.L s' (n m)⁆)) m ξ⟫_ℂ) := by
  induction p generalizing m with
  | zero => exact M.tendsto_inner_bracket s s' m (n m) η ξ
  | succ p ih =>
    simpa only [iterate_succ_apply', fwdDiff, sub_apply, LinearMap.sub_apply,
      Submodule.coe_sub, inner_sub_right] using (ih (m + 1)).sub (ih m)

private theorem fwdDiff_four_bracket_eq_zero [l.NeBot] (s s' : ℤˣ) (k : ℤ) (n : ℤ → ℤ)
    (hn : ∀ m, (s' : ℤ) * n m = (s : ℤ) * (k - m)) (m : ℤ) :
    ((Δ_[1])^[4] (fun m ↦ ⁅M.L s m, M.L s' (n m)⁆)) m = 0 := by
  let K : ℝ := 4 * M.R * M.C ^ 2 * (2 * Real.pi * M.R) ^ 4
  have hN : Tendsto (fun i ↦ (M.N i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp M.tendsto_N
  have hK : Tendsto (fun i ↦ K / (M.N i : ℝ)) l (𝓝 0) := tendsto_const_nhds.div_atTop hN
  ext ξ
  let x : M.dom := ((Δ_[1])^[4] (fun m ↦ ⁅M.L s m, M.L s' (n m)⁆)) m ξ
  change (x : 𝓗) = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hzero : Tendsto (fun i ↦ ⟪M.lifts.lift i x,
      ((Δ_[1])^[4] (fun m ↦ ⁅M.mode i s m, M.mode i s' (n m)⁆)) m (M.lifts.lift i ξ)⟫_ℂ)
      l (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun i ↦ ‖M.lifts.lift i x‖ *
      (K / M.N i * ‖M.lifts.lift i ξ‖)) ?_ ?_
    · filter_upwards [M.eventually_norm_fwdDiff_four_mode_bracket s s' k n hn m] with i hi
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · simpa only [zero_mul, mul_zero] using
        (M.S.tendsto_norm_lift M.lifts x).mul (hK.mul (M.S.tendsto_norm_lift M.lifts ξ))
  exact tendsto_nhds_unique (M.tendsto_inner_fwdDiff_iter_bracket s s' n x ξ 4 m) hzero

/-- The fourth differences of the limiting brackets vanish at fixed total index for equal
chiralities, and at fixed signed total index for opposite chiralities.
`module: bracket-differences.fourth_diff` -/
theorem fwdDiff_four_bracket [l.NeBot] (s : ℤˣ) (k m : ℤ) :
    ((Δ_[1])^[4] (fun m ↦ ⁅M.L s m, M.L s (k - m)⁆)) m = 0 ∧
    ((Δ_[1])^[4] (fun m ↦ ⁅M.L s m, M.L (-s) (m - k)⁆)) m = 0 :=
  ⟨M.fwdDiff_four_bracket_eq_zero s s k (fun m ↦ k - m) (fun _ ↦ rfl) m,
    M.fwdDiff_four_bracket_eq_zero s (-s) k (fun m ↦ m - k)
      (fun m ↦ by simp only [Units.val_neg]; ring) m⟩

end CftAnyons.LocalModeSystem
