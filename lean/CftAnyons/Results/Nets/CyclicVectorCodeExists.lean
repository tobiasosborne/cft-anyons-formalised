/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleDiffeo
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.LocalRigidity
public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Results.Nets.CyclicVectorCodeExists.Explicit
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.CutCodeLifts
import CftAnyons.Results.Nets.MovingVacuumDataExists

/-! # A net with the standing hypotheses has a cyclic vector code

The part `CftAnyons.Results.Nets.CyclicVectorCodeExists.Explicit` constructs the code of the cuts in
explicit form, for given lifts of the observables. Here the lifts are those of the module
`cut-code-lifts`, and no further representation of the net is involved. The data of a moving vacuum
exist for a net with the standing hypotheses. -/

@[expose] public section

namespace CftAnyons

open scoped InnerProduct
open ContinuousLinearMap

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

include D in
/-- A strongly additive irreducible net on a separable space with data of a moving vacuum has a
cyclic vector code with circuits of depth `8` and width `4` and with `8 * 2 ^ k` bins at stage `k`.
`module: cyclic-vector-code-exists.of_data` -/
theorem exists_cyclicVectorCode [TopologicalSpace.SeparableSpace H] (hA : A.IsStronglyAdditive)
    (hirr : A.IsIrreducible) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ ∀ k, C.n k = 8 * 2 ^ k := by
  obtain ⟨C, _, _, _, _, _, _, ⟨hd, hw, hn, -⟩, -⟩ := D.exists_explicit_code hA hirr 0
    (ι := Empty) (L := fun _ ↦ ℂ) (π := fun _ _ _ ↦ 0) nofun fun {I K} h ↦ by
      -- The lifts of one stage act on the code as the observables do.
      obtain ⟨k₀, hk₀⟩ := D.exists_cutCode_lifts hA h
      refine ⟨k₀, fun k hk g J 𝒟 _ _ _ b B ↦ ?_⟩
      obtain ⟨j, r, hr, hrn, hK, hΛ⟩ := hk₀ k hk rfl
      obtain ⟨Λ, hΛ⟩ := hΛ b B
      refine ⟨Λ, fun a ↦
        ⟨⟨j, r, hr, hrn, hK, (hΛ a).1⟩, (hΛ a).2.1, (hΛ a).2.2.1, ?_, nofun⟩⟩
      rw [cutCode, comp_finsetSum, finsetSum_comp]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [comp_smul, smul_comp]
      by_cases hx : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) = 0
      · simp [hx]
      · rw [(hΛ a).2.2.2 x hx]
  exact ⟨C, hd, hw, hn⟩

end MovingVacuumData

/-- A net on a separable space that is rotation covariant, strongly additive, Haag dual, spatially
split and locally rigid, with projectively continuous local implementers of the circle
diffeomorphisms, has a cyclic vector code for its rotations with circuits of depth `8` and width `4`
and with `8 * 2 ^ k` bins at stage `k`.
`module: cyclic-vector-code-exists.net` -/
theorem CircleNet.exists_cyclicVectorCode {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hsplit : A.HasSpatialSplit)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hUc : IsProjectivelyContinuous U) (hrigid : A.HasLocalRigidity) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ ∀ k, C.n k = 8 * 2 ^ k :=
  have ⟨D, _⟩ := A.exists_movingVacuumData hadd hHD hrigid hsplit U hU hUc R hR
  D.exists_cyclicVectorCode hadd (hsplit.isIrreducible hHD)

end CftAnyons
