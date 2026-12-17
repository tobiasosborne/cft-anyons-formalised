/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.CentralTermScalar

/-!
# Virasoro relations for limiting local modes

The Ward identities determine the cubic part of the limiting brackets. Coarse locality
and irreducibility make the central elements real scalars. A vacuum vector computes the
corresponding charge by a squared norm.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace

namespace CftAnyons.LocalModeSystem

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝓗 : Type*}
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  (M : LocalModeSystem l H 𝓗)

/-- The limiting modes form two commuting Virasoro families with real central charges.
`module: virasoro-limit.relations` -/
theorem exists_isVirasoro [l.NeBot]
    (hW : ∀ s : ℤˣ, @IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s))
    (hmix : ∀ (s : ℤˣ) (i : ℤ), i ∈ ({-1, 0, 1} : Set ℤ) → ∀ n, ⁅M.L s i, M.L (-s) n⁆ = 0)
    (𝒜 : Set (𝓗 →L[ℂ] 𝓗)) (h𝒜 : ∀ T, (∀ A ∈ 𝒜, T * A = A * T) → ∃ z : ℂ, T = z • 1)
    (hloc : ∀ A ∈ 𝒜, M.CoarselyLocal A) :
    ∃ c : ℤˣ → ℝ, (∀ s, @IsVirasoro ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s) (((c s : ℝ) : ℂ) • (1 : Module.End ℂ M.dom))) ∧
      (∀ m n, ⁅M.L 1 m, M.L (-1) n⁆ = 0) := by
  let : LieRing (Module.End ℂ M.dom) := LieRing.ofAssociativeRing
  choose b hb using fun s ↦ M.exists_central_scalar s (hW s) 𝒜 h𝒜 hloc
  refine ⟨fun s ↦ 12 * b s, fun s ↦ ?_, ?_⟩
  · have h := (lie_bracket_eq_of_mobiusWard_of_fwdDiff (M.L s) (hW s)
      (fun k m ↦ (M.fwdDiff_four_bracket s k m).1)).2
    have hz : ⁅M.L s 2, M.L s (-2)⁆ - (4 : ℂ) • M.L s 0 =
        ((6 * b s : ℝ) : ℂ) • 1 := by
      exact LinearMap.ext fun ξ ↦ Subtype.ext (hb s ξ)
    rw [hz, smul_smul, smul_smul] at h
    convert h using 2
    push_cast
    ring
  · apply lie_bracket_eq_zero_of_fwdDiff (K := ℂ)
    · intro m
      simpa using hW 1 0 (by simp) m
    · exact hmix 1 0 (by simp)
    · exact fun k m ↦ (M.fwdDiff_four_bracket 1 k m).2

/-- A unit vacuum vector annihilated by modes zero and two computes the central charge
from the norm of the mode of index minus two. `module: virasoro-limit.vacuum` -/
theorem centralCharge_eq_norm_sq [l.NeBot] (c : ℝ) (Ω : M.dom) (hΩ : ‖(Ω : 𝓗)‖ = 1)
    (s : ℤˣ) (h0 : M.L s 0 Ω = 0) (h2 : M.L s 2 Ω = 0)
    (hc : @IsVirasoro ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing
      LieAlgebra.ofAssociativeAlgebra (M.L s) ((c : ℂ) • 1)) :
    c = 2 * ‖(M.L s (-2) Ω : 𝓗)‖ ^ 2 := by
  have h : ⁅M.L s 2, M.L s (-2)⁆ =
      (4 : ℂ) • M.L s 0 + (1 / 2 : ℂ) • ((c : ℂ) • 1) := by
    have hl : (((2 : ℤ) : ℂ) - ((-2 : ℤ) : ℂ)) = 4 := by norm_num
    have hz : (2 : ℤ) + (-2) = 0 := by decide
    have hr : (((((2 : ℤ) : ℂ) ^ 3 - ((2 : ℤ) : ℂ)) / 12) *
        (if (2 : ℤ) + (-2) = 0 then 1 else 0)) = 1 / 2 := by norm_num
    have hh := hc 2 (-2)
    rw [hl, hr, hz] at hh
    exact hh
  have heq : ⟪(M.L s (-2) Ω : 𝓗), (M.L s (-2) Ω : 𝓗)⟫_ℂ = (c : ℂ) / 2 := by
    rw [M.inner_L_neg s 2 Ω (M.L s (-2) Ω)]
    have happly := congrArg (fun T : Module.End ℂ M.dom ↦ T Ω) h
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, h2, map_zero, sub_zero,
      LinearMap.add_apply, LinearMap.smul_apply, h0, smul_zero, zero_add, one_apply_eq_self]
      at happly
    rw [smul_smul (1 / 2 : ℂ) (c : ℂ)] at happly
    simp only [happly, Submodule.coe_smul, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
    ring
  have hr := congrArg Complex.re heq
  rw [inner_self_eq_norm_sq_to_K] at hr
  change (((‖(M.L s (-2) Ω : 𝓗)‖ : ℝ) : ℂ) ^ 2).re = _ at hr
  have hc' : (c : ℂ) / 2 = ((c / 2 : ℝ) : ℂ) := by norm_cast
  rw [hc', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at hr
  linarith

end CftAnyons.LocalModeSystem
