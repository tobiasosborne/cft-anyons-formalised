/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Defs.ClockPathChart
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord
public import CftAnyons.Defs.SparsePrefixSpace
public import CftAnyons.Results.Carrier.SparseCode
public import CftAnyons.Results.Carrier.SparseProgram

/-!
# The idle comparison and the coherent idle embedding

On the word sectors the idle comparison of a trial is the coherent idle embedding of a path chart,
composed with the insertion of the spin words at the offset `0`.

## Main results

* `CategoryTheory.Center.sectorComparison_eq`: the comparison.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing ContinuousLinearMap Module CftAnyons
  CftAnyons.UnitChart
open scoped CategoryTheory.DaggerCategory InnerProduct InnerProductSpace TensorProduct

namespace CategoryTheory

namespace Center

section Comparison

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R d : ℕ}

/-- The map of the word sectors on a vector of one sector. `db: word-sector-map` -/
private theorem wordSectorMap_single [Fintype Q] [DecidableEq Q] (z : Center C) (a' X : C)
    [ExactPairing z.1 a'] (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X)
    (w : Fin (n * R) → ClockLetter Q (n * R)) (x : wordSector z a' X v w) :
    wordSectorMap z a' X v (PiLp.single 2 w x) = (x : RingSpace z a' X (n * R)) := by
  classical
  rw [wordSectorMap, _root_.sum_apply, Finset.sum_eq_single w (fun w' _ hw ↦ ?_) (by simp)]
  · simp
  · simp [PiLp.single_eq_of_ne, hw]

/-- A sum of rank-one maps on a basis vector. -/
private theorem sum_toSpanSingleton_comp_innerSL_single {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (a : ι → G) (w : ι) :
    (∑ w' : ι, toSpanSingleton ℂ (a w') ∘L
      innerSL ℂ (EuclideanSpace.single w' (1 : ℂ) : EuclideanSpace ℂ ι))
        (EuclideanSpace.single w 1) = a w := by
  rw [_root_.sum_apply, Finset.sum_eq_single w (fun w' _ hw ↦ ?_) (by simp)]
  · simp
  · rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      EuclideanSpace.orthonormal_single.inner_eq_zero hw, map_zero]

/-- A real and a complex factor. -/
private theorem real_smul_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (r : ℝ) (a : ℂ)
    (x : G) : r • a • x = ((r : ℂ) * a) • x := by
  rw [mul_smul, Complex.coe_smul]

/-- The idle comparison on the basis vector of a spin word. `db: sector-idle-comparison` -/
private theorem sectorComparison_single [NeZero n] (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (hR : 0 < R) (p : Q → ℂ) (q : Q)
    (f : z.1 ⟶ T.mark q) (w : ZMod n → Fin d) :
    let x := sparseWord (n := n) (R := R) ⟨0, hR⟩ (w ∘ ZMod.finEquiv n)
    sectorComparison z a' X v hR p q f (EuclideanSpace.single w 1) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) • ∑ j : Fin (n * R), p q ^ (j : ℕ) •
        (f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ x j, trivial⟩⟩) (fun i ↦ v ⟨.R, ⟨fun _ ↦ x i, trivial⟩⟩)
          (n * R) j id) : z.1 ⟶ tensorPow X (n * R)) : RingSpace z a' X (n * R)) := by
  classical
  exact sum_toSpanSingleton_comp_innerSL_single _ w

/-- The idle comparison is the coherent idle embedding of a path chart after the insertion of the
spin words at the offset `0`, mapped to the ring. Of the chart only the idle coordinates of the
sparse words are used. `module: sector-word-limit.heat` -/
theorem sectorComparison_eq [Fintype Q] [DecidableEq Q] [NeZero n] (hn : 2 ≤ n) (hR : 2 ≤ R)
    (z : Center C) (a' X : C) [ExactPairing z.1 a']
    {v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X}
    {M : MoveEdge Q (n * R) → Type*} [∀ e, NormedAddCommGroup (M e)]
    [∀ e, InnerProductSpace ℂ (M e)] [∀ e, FiniteDimensional ℂ (M e)] {δ : ℝ}
    {α : ∀ e : MoveEdge Q (n * R), wordSector z a' X v e.src →L[ℂ] M e}
    {β : ∀ e : MoveEdge Q (n * R), wordSector z a' X v e.tgt →L[ℂ] M e} {q : Q}
    {M₀ G₀ : Type*} [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀] [FiniteDimensional ℂ M₀]
    [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀] [FiniteDimensional ℂ G₀]
    {i₀ : HomSpace z.1 a' (T.mark q) →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀}
    (c : ClockPathChart (F := fun w ↦ wordSector z a' X v w) δ α β q (HomSpace z.1 a' (T.mark q))
      M₀ G₀ (EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))) i₀ j₀ (n * R - 1) le_rfl
      fun k ↦ sparsePrefixSpace n R (Fin d) (k + 2))
    (hword : ∀ (j : Fin (n * R)) (f : z.1 ⟶ T.mark q) (x : Fin (n * R) → Option (Fin d)),
      EuclideanSpace.single x (1 : ℂ) ∈ sparsePrefixSpace n R (Fin d) (n * R) →
      (((c.idle j).symm ((f : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ]
          EuclideanSpace.single x (1 : ℂ))) : RingSpace z a' X (n * R)) =
        f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ x j, trivial⟩⟩)
          (fun i ↦ v ⟨.R, ⟨fun _ ↦ x i, trivial⟩⟩) (n * R) j id)
    (p : Q → ℂ) (f₀ : z.1 ⟶ T.mark q) :
    sectorComparison z a' X v (show 0 < R by omega) p q f₀ =
      wordSectorMap z a' X v ∘L (c.idleEmbedding (f₀ : HomSpace z.1 a' (T.mark q)) (p q) ∘L
        adjoint (⨅ k : Fin (n * R - 1), sparsePrefixSpace n R (Fin d) (k + 2)).subtypeL) ∘L
          sparseInsert n R d ⟨0, by omega⟩ := by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.ext fun w ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, coe_coe]
  let e := sparseWord (n := n) (R := R) ⟨0, by omega⟩ (w ∘ ZMod.finEquiv n)
  have hE : sparseInsert n R d ⟨0, by omega⟩ (EuclideanSpace.single w 1) =
      EuclideanSpace.single e 1 := by
    rw [sparseInsert_single]
  have heX : EuclideanSpace.single e (1 : ℂ) ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
    have h := (sparseInsert_isometry (d := d) (n := n) (⟨0, by omega⟩ : Fin R)).2
      (EuclideanSpace.single w 1)
    rwa [hE] at h
  have heY : EuclideanSpace.single e (1 : ℂ) ∈
      ⨅ k : Fin (n * R - 1), sparsePrefixSpace n R (Fin d) (k + 2) := by
    rw [(sparsePrefixSpace_spec n R (Fin d) (by omega)).2.2.1 (by nlinarith)]
    exact heX
  have hJ : adjoint (⨅ k : Fin (n * R - 1), sparsePrefixSpace n R (Fin d) (k + 2)).subtypeL
      (EuclideanSpace.single e (1 : ℂ)) = ⟨_, heY⟩ := by
    rw [Submodule.adjoint_subtypeL]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_, heY⟩ : ↥(⨅ k : Fin (n * R - 1), sparsePrefixSpace n R (Fin d) (k + 2)))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hE, hJ]
  have hΦ := c.idleEmbedding_apply (F := fun w ↦ wordSector z a' X v w)
    (f₀ := (f₀ : HomSpace z.1 a' (T.mark q))) (p q) ⟨_, heY⟩
  refine Eq.trans ?_ ((congrArg (wordSectorMap z a' X v) hΦ).trans
    (map_sum (wordSectorMap z a' X v) _ _)).symm
  refine (sectorComparison_single z a' X v (show 0 < R by omega) p q f₀ w).trans ?_
  refine (Finset.smul_sum (N := RingSpace z a' X (n * R))).trans
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  refine Eq.trans ?_ ((map_smul (wordSectorMap z a' X v) _ _).trans (congrArg (_ • ·)
    ((wordSectorMap_single z a' X v _ _).trans (hword j f₀ e heX)))).symm
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  exact real_smul_smul (G := RingSpace z a' X (n * R)) _ _ _

end Comparison

end Center

end CategoryTheory
