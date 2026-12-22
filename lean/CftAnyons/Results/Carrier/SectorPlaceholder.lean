/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord
public import CftAnyons.Defs.TrialTest
public import CftAnyons.Defs.ClockPathChart
public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.SparsePrefixSpace

/-! Placeholders for `sector-clock-form` and `sector-clock-chart` until they are on main. Never merged. -/

@[expose] public section

universe v u

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace TensorProduct

namespace CategoryTheory.Center

/-- placeholder -/
theorem sectorHamiltonian_comp_wordSectorMap {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] [DecidableEq Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    (p : Q → ℂ) (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    let J := wordSectorMap z a' X v
    let s : ℝ := ((n * R : ℕ) : ℝ) ^ 2
    adjoint J ∘L J = 1 ∧
      LinearMap.range J.toLinearMap =
        ⨅ j, LinearMap.ker (unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) j).toLinearMap ∧
      sectorHamiltonian z a' X X' v h p K ∘L J = J ∘L
        (s ^ 54 • clockSelector s⁻¹ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) +
          s ^ 20 • (markHopping p (sectorHop z a' X X' v h) - (2 * (1 - (clockNorm (n * R))⁻¹)) • 1) +
          blockDiag (sectorProgram z a' X X' v h K)) := by sorry

/-- placeholder -/
theorem sectorHop_sectorProgram_bounds {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, IsSelfAdjoint (K q)) :
    (∀ e, ‖sectorHop z a' X X' v h e‖ ≤ 1) ∧ (∀ w, IsSelfAdjoint (sectorProgram z a' X X' v h K w)) ∧
      ((∀ q, ‖K q‖ ≤ (n * R : ℕ)) →
        ‖blockDiag (sectorProgram z a' X X' v h K)‖ ≤ 2 * ((n * R : ℕ) : ℝ) ^ 6) := by sorry

/-- placeholder -/
theorem exists_sectorPathChart {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Q : Type*} [Fintype Q] [DecidableEq Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] (c' : Q → C)
    [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
    (hn : 2 ≤ n) (hR : 2 ≤ R) [Nonempty V] (h : 2 ≤ n * R)
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hK : ∀ q, ∀ x ∈ sparsePrefixSpace n R V (n * R), K q x ∈ sparsePrefixSpace n R V (n * R)) :
    let N := n * R
    let S := EuclideanSpace ℂ (Fin N → Option V)
    let δ : ℝ := ((N : ℝ) ^ 2)⁻¹
    let Y : Fin (N - 1) → Submodule ℂ S := fun k ↦ sparsePrefixSpace n R V (k + 2)
    ∃ (i₀ : ∀ q, HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q))
      (j₀ : ∀ q, HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] HomSpace z.1 a' (T.swept q ⊗ T.probe q))
      (c : ∀ q, ClockPathChart (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h) (rowTarget z a' X X' v h) q
        (HomSpace z.1 a' (T.mark q)) (HomSpace z.1 a' (T.swept q ⊗ T.probe q))
        (HomSpace z.1 a' (T.mark q)) S (i₀ q) (j₀ q) (N - 1) le_rfl Y),
      -- the two comparison maps
      (∀ q f, i₀ q f = T.start z q f) ∧ (∀ q g, j₀ q g = T.back z c' q g) ∧
      -- the idle coordinates of the sparse words
      (∀ q (j : Fin N) (f : z.1 ⟶ T.mark q) (d : Fin N → Option V),
        EuclideanSpace.single d (1 : ℂ) ∈ sparsePrefixSpace n R V N →
        (((c q).idle j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] EuclideanSpace.single d (1 : ℂ)) :
          RingSpace z a' X N) = f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ d j, trivial⟩⟩)
            (fun i ↦ v ⟨.R, ⟨fun _ ↦ d i, trivial⟩⟩) N j id) ∧
      -- the idle hop, across the seam with the inverse of the inverse twist
      (∀ q (e : HopEdge Q N) (j : Fin N), e.src = clockPathWord q j .idle →
        ∀ (f : z.1 ⟶ T.mark q) (τ : ℂ), τ ≠ 0 → inverseTwist z a' ≫ f = τ • f →
        ∀ x : ↥(⨅ k, Y k),
        (blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt (sectorHop z a' X X' v h e)
          (PiLp.single 2 (clockPathWord q j .idle)
            (((c q).idle j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] (x : S)))) :
            PiLp 2 fun w ↦ wordSector z a' X v w)
            (clockPathWord q (finRotate N j) .idle) =
          ((c q).idle (finRotate N j)).symm ((if (j : ℕ) + 1 = N then τ⁻¹ else 1 : ℂ) •
            ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] (x : S)))) ∧
      -- the program: at the final head it is `K q`, on all other path words it is zero
      (∀ q (j : Fin N) (k : Fin (N - 1)), (k : ℕ) + 2 = N →
        ∀ x : wordSector z a' X v (clockPathWord q j (.branch (Fin.castLE le_rfl k))),
        (((c q).branch j k (sectorProgram z a' X X' v h K _ x)) : HomSpace z.1 a' (T.mark q) ⊗[ℂ] S) =
          ((clockNorm N / δ ^ 2 : ℝ) : ℂ) • (K q).toLinearMap.lTensor (HomSpace z.1 a' (T.mark q))
            ((c q).branch j k x : HomSpace z.1 a' (T.mark q) ⊗[ℂ] S)) ∧
      ∀ q (j : Fin N) (u : ClockStep N), (∀ k : Fin (N - 1), (k : ℕ) + 2 = N → u ≠ .branch k) →
        sectorProgram z a' X X' v h K (clockPathWord q j u) = 0 := by sorry

end CategoryTheory.Center
