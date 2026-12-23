/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InverseTwist
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.Defs.TrialTest
import CftAnyons.Results.Carrier.SectorWordLimit.Puncture
import CftAnyons.Results.Carrier.SectorWordLimit.Transfer
import CftAnyons.Results.Carrier.SparseCode
import CftAnyons.Results.Carrier.SparseProgram

/-!
# The heat, the evolution and the band of the ring Hamiltonian at a listed puncture

At a puncture that one trial alone selects, the ring Hamiltonian of the energies `K q` behaves like
the energy `K q₀` on the spin words. The error depends on the number `N` of cells only through a
threshold that comes from the given numbers.

## Main results

* `CategoryTheory.Center.exists_traceNorm_exp_sectorHamiltonian_sub_le`: the heat.
* `CategoryTheory.Center.exists_norm_exp_sectorHamiltonian_comp_sub_le`: the evolution.
* `CategoryTheory.Center.exists_sectorHamiltonian_band`: the low band.
-/

public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing ContinuousLinearMap Module CftAnyons
  CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProduct InnerProductSpace TensorProduct

namespace CategoryTheory.Center

/-- At a puncture that exactly one trial selects, the heat of the ring Hamiltonian of the energies
`K q` is the heat of `K q₀` on the spin words up to `ε` in trace norm, if the ring has at least `N₀`
cells. `N₀` depends on the five numbers only, not on the trials, the site, the letters or the
puncture. The phase `p q₀ ^ N` is the `inverseTwist` of the puncture. That this scalar is the
inverse of the ribbon twist is not proved. `module: sector-word-limit.heat` -/
theorem exists_traceNorm_exp_sectorHamiltonian_sub_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ t c₀ Mtr ε : ℝ} (hσ : 0 < σ) (ht : 0 < t) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a')
      (_ : Real.log (Module.finrank ℂ (RingSpace z a' X (n * R))) ≤ ((n * R : ℕ) : ℝ) ^ 2)
      (_ : -c₀ • 1 ≤ K q₀)
      (_ : (LinearMap.trace ℂ (SpinWords n d)
        (NormedSpace.exp (-(t / 2) • K q₀) : SpinWords n d →L[ℂ] SpinWords n d)).re ≤ Mtr),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      traceNorm (NormedSpace.exp (-t • H) - D ∘L NormedSpace.exp (-t • K q₀) ∘L adjoint D) ≤ ε := by
  sorry

/-- At a puncture that exactly one trial selects, the unitary evolution of the ring Hamiltonian on
the range of the idle comparison is the evolution of `K q₀` on the spin words up to `ε` in norm,
uniformly for `|t| ≤ T₀`. `module: sector-word-limit.evolution` -/
theorem exists_norm_exp_sectorHamiltonian_comp_sub_le {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ T₀ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a') (t : ℝ) (_ : |t| ≤ T₀),
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let D := sectorComparison z a' X v (by omega) p q₀ f₀
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K q₀)‖ ≤ ε := by
  sorry

/-- At a puncture that exactly one trial selects, the ring Hamiltonian has an invariant band, the
range of an isometry `W` of the sparse code, which is close to the idle comparison. On it the matrix
elements are those of the program operator of `K q₀` up to `ε`, and on the complement the Hamiltonian
is at least `N ^ 36 / 4`. `module: sector-word-limit.band` -/
theorem exists_sectorHamiltonian_band {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Q : Type*} [Fintype Q] (T : TrialObjects C Q) (c' : Q → C)
      [∀ q, ExactPairing (T.probe q) (c' q)] [∀ q, IsStandard (T.probe q) (c' q)]
      (X X' : C) [ExactPairing X X'] [IsStandard X X'] {n R d : ℕ} [NeZero n] [NeZero d]
      (_ : 2 ≤ n) (hR : 2 ≤ R) (h : 2 ≤ n * R) (_ : N₀ ≤ n * R) (_ : d ^ n ≤ n * R)
      (v : ∀ a : SectorLetter Q n R (Fin d), T.obj a.1 ⟶ X) (_ : IsObjectCopies v)
      (p : Q → ℂ) (_ : ∀ q, ‖p q‖ = 1) (K : Q → SpinWords n d →L[ℂ] SpinWords n d)
      (_ : ∀ q, IsSelfAdjoint (K q)) (_ : ∀ q, ‖K q‖ < (n * R : ℕ))
      (z : Center C) (_ : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
      (_ : T.HasGap z a' c' σ) (q₀ : Q) (f₀ : z.1 ⟶ T.mark q₀) (_ : T.Selects z a' c' q₀ f₀)
      (_ : p q₀ ^ (n * R) • 𝟙 z.1 = inverseTwist z a'),
      let B := programOnData (show 0 < R by omega) (K q₀)
      let H := sectorHamiltonian z a' X X' v h p (fun q ↦ programOnData (by omega) (K q))
      let E := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace E := FiniteDimensional.completeSpace ℂ _
      ∃ W : E →ₗᵢ[ℂ] RingSpace z a' X (n * R),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L E.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          sectorComparison z a' X v (by omega) p q₀ f₀‖ ≤ ε ∧
        (∀ x y : E, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), B y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  sorry

end CategoryTheory.Center
