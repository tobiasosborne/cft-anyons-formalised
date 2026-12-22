/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.MovingSector
import CftAnyons.Results.Nets.CutCode
import CftAnyons.Results.Nets.CutCodeError
import CftAnyons.Results.Nets.MovingSector
import CftAnyons.Results.Nets.SectorMoveDefect

/-! # The code of a sector: isometry, shift and comparison error

The code of a sector lives on the same words, grids and circuits as the code of the cuts. On a grid
that resolves the hats it is an isometry. The shift of the bins acts on it as the rotation of period
one by one bin. An operator that refines the fibres of the cuts takes the code of an irreducible
sector to its code of the next stage up to a small error in norm. The refining operator does not
depend on the sector, so one circuit serves all sectors. -/

@[expose] public section

open Set

namespace CftAnyons.MovingSectorData

open scoped HilbertTensor InnerProduct
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {D : MovingVacuumData A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π) (k : ℕ)

section code

variable {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {n g : ℕ}
  [NeZero n]

/-- On a grid that resolves the hats the code of the sector is an isometry.
`module: sector-cut-code.isometry` -/
theorem adjoint_comp_cutCode (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    (E.cutCode k b B)† ∘L E.cutCode k b B = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun η ↦ ?_
  rw [cutCode_apply]
  exact D.norm_sum_cutLaw_smul_movingFibre k hg hL b B (norm_nonneg η)
    fun x ↦ (E.movingSector k _).norm_map η

/-- The shift of the bins acts on the code of the sector as the rotation of period one by one bin.
`module: sector-cut-code.shift` -/
theorem shift_comp_cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) :
    S ∘L E.cutCode k b B =
      E.cutCode k b B ∘L (E.rot ((1 / n : ℝ) : UnitAddCircle) : K →L[ℂ] K) := by
  ext η
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cutCode_apply, cutCode_apply]
  exact D.shift_sum_cutLaw_smul_movingFibre k b B hS (v := fun x ↦ E.movingSector k x η)
    (v' := fun x ↦ E.movingSector k x ((E.rot ((1 / n : ℝ) : UnitAddCircle) : K →L[ℂ] K) η))
    fun x ↦ E.movingSector_covariant k (1 / n) η x

end code

/-- The comparison error of the code of an irreducible sector: there is a grid size from which on
every bounded operator that refines the fibres of the configurations of nonzero amplitude takes the
code of stage `k` to the code of stage `k + 1` up to the error `δ` in norm. The grid size depends
only on the data, the representation, `k` and `δ`. `module: sector-cut-code.error` -/
theorem exists_refinement_error_le (hA : A.IsStronglyAdditive) (hπ : A.IsLocallyNormalFamily univ π)
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ {n n' g g' M : ℕ} [NeZero n] [NeZero n'], n' = 2 * n →
      0 < g' → ∀ hg : 2 * g' = M * g, L₀ ≤ n * g → 64 * D.q * 4 ^ (k + 1) ∣ n' * g' →
      ∀ {J 𝒟 𝒟' : Type} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
        (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount D.m (k + 1))) g' J) ℂ 𝒟')
        (V : 𝒟 →L[ℂ] 𝒟'), (∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg
          B B' x V) →
          ‖V ∘L E.cutCode k b B - E.cutCode (k + 1) b B'‖ ≤ δ := by
  obtain ⟨h, hh, hdef⟩ := E.exists_move_defect_le k hA hπ hirr hδ
  obtain ⟨L₀, hL₀⟩ := exists_nat_one_div_lt hh
  refine ⟨L₀ + 1, fun {n n' g g' M _ _} hn hg' hg hL₀L hL {J 𝒟 𝒟' _ _ _ _ _ _} b B B' V hV ↦ ?_⟩
  refine E.norm_comp_cutCode_sub_le b k hn hg' hL B B' hV hδ.le (le_trans ?_ hL₀.le)
    hdef
  gcongr
  exact_mod_cast hL₀L

end CftAnyons.MovingSectorData
