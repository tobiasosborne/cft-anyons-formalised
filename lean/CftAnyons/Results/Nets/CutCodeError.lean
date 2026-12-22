/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutCode
public import CftAnyons.Results.Nets.CutCodeError.Comparison
import CftAnyons.Results.Nets.VacuumMoveDefect

/-! # The comparison error of the code of the cuts

An operator that refines the fibres of the configurations of the cuts takes the code of stage `k` to
the code of stage `k + 1` up to a small error in norm, on every sufficiently fine grid.

Both codes are sums over the old cuts on the fine grid and the new cuts, with vectors in pairwise
orthogonal fibres. In the refined code the old cuts have moved from a parent place to a child place.
The squares of the weights add up to one, so the error is at most the largest cost of such a move.
-/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- The comparison error of the code of the cuts: for a strongly additive irreducible net, a stage
`k` and `δ > 0` there is a grid size from which on every bounded operator that refines the fibres of
the configurations of nonzero amplitude takes the code of stage `k` to the code of stage `k + 1` up
to the error `δ` in norm. The grid size depends only on the data, `k` and `δ`.
`module: cut-code-error.error` -/
theorem exists_refinement_error_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ)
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
          ‖V ∘L D.cutCode k b B - D.cutCode (k + 1) b B'‖ ≤ δ := by
  obtain ⟨h, hh, hdef⟩ := D.exists_move_defect_le hA hirr k hδ
  obtain ⟨L₀, hL₀⟩ := exists_nat_one_div_lt hh
  refine ⟨L₀ + 1, fun {n n' g g' M _ _} hn hg' hg hL₀L hL {J 𝒟 𝒟' _ _ _ _ _ _} b B B' V hV ↦ ?_⟩
  rw [← D.cutCode_vacuumSector, ← D.cutCode_vacuumSector]
  simp only [movingVacuum_eq_cutGates] at hdef
  refine D.vacuumSector.norm_comp_cutCode_sub_le b k hn hg' hL B B' hV hδ.le (le_trans ?_ hL₀.le)
    hdef
  gcongr
  exact_mod_cast hL₀L

end MovingVacuumData

end CftAnyons
