/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.ForMathlib.FinCyclic
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.MovingVacuum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Moving the cuts of a sector by a small amount costs little in norm

An intertwiner from a family with scalar commutant is a multiple of an isometry. The moving sector
depends continuously on the cuts only vector by vector, but the error of a small move of the cuts
intertwines the representation with one pasted representation. So its norm is that of its value at
any unit vector, which is continuous on a compact space of configurations. Of the representation
only the compatibility with adjoints and the scalar commutant are used. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow ContinuousLinearMap

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] {A : CircleNet H}

/-! ### Intertwiners from a family with scalar commutant -/

/-- An operator that commutes with all local algebras of an irreducible net is a scalar.
Auxiliary to `module: vacuum-move-defect.norm`. -/
theorem CircleNet.IsIrreducible.exists_eq_smul_one (hA : A.IsIrreducible) (T : H →L[ℂ] H)
    (hT : ∀ I, ∀ a ∈ A.algebras I, Commute T a) : ∃ c : ℂ, T = c • 1 := by
  obtain ⟨c, hc⟩ := hA (Set.mem_centralizer_iff.mpr fun a ha ↦ by
    obtain ⟨I, ha⟩ := mem_iUnion.mp ha
    exact (hT I a ha).eq.symm)
  exact ⟨c, hc.symm⟩

/-- An intertwiner from a family with scalar commutant is a multiple of an isometry. The factor is
the norm of its value at any unit vector. Auxiliary to `module: vacuum-move-defect.norm`. -/
theorem CircleNet.IsNetIntertwiner.norm_apply_eq {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (ρ I a)) → ∃ c : ℂ, T = c • 1)
    (hρ : ∀ I, ∀ a ∈ A.algebras I, star (ρ I a) = ρ I (star a))
    (hπ : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : K →L[ℂ] K'} (hS : A.IsNetIntertwiner ρ π S) {η : K} (hη : ‖η‖ = 1) (ξ : K) :
    ‖S ξ‖ = ‖S η‖ * ‖ξ‖ := by
  obtain ⟨z, hz⟩ := hirr (S† ∘L S) fun I a ha ↦ by
    have h := congrArg adjoint (hS I (star a) (star_mem ha))
    rw [adjoint_comp, adjoint_comp, ← hπ I a ha, ← hρ I a ha, star_eq_adjoint, star_eq_adjoint,
      adjoint_adjoint, adjoint_adjoint] at h
    exact calc (S† ∘L S) ∘L ρ I a = S† ∘L (π I a ∘L S) := by rw [hS I a ha]; rfl
      _ = (S† ∘L π I a) ∘L S := rfl
      _ = ρ I a ∘L (S† ∘L S) := by rw [h]; rfl
  have hz' (ξ : K) : ‖S ξ‖ ^ 2 = ‖z‖ * ‖ξ‖ ^ 2 := by
    have h : ⟪ξ, (S† ∘L S) ξ⟫_ℂ = z * (‖ξ‖ : ℂ) ^ 2 := by
      rw [hz]; simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h
    simpa using congrArg norm h
  have hv : ‖S η‖ ^ 2 = ‖z‖ := by simpa [hη] using hz' η
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [mul_pow, hv, hz'])

/-! ### The gates of one pass of moves -/

namespace MovingVacuumData

variable {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- The configurations of the cuts of stage `k`. -/
private abbrev Cuts (k : ℕ) : Type := Fin (cutCount D.m k) → UnitAddCircle

private theorem sub_one_ne (k : ℕ) (i : Fin (cutCount D.m k)) : i - 1 ≠ i :=
  Fin.sub_one_ne_self (D.two_le_cutCount k) i

/-- The gates are strongly continuous in the old and the new cuts on the circle, because the
projection from real cuts is an open quotient map. -/
private theorem continuous_moveGates (k : ℕ) (z : HilbertTensorPow H (cutCount D.m k)) :
    Continuous fun p : D.Cuts k × D.Cuts k ↦
      (moveGates (fun i ↦ D.W k (p.1 i)) fun i ↦ D.W (k + 1) (p.2 i)).val z := by
  have hq : IsOpenQuotientMap fun (x : Fin (cutCount D.m k) → ℝ) i ↦ (x i : UnitAddCircle) :=
    .piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  rw [← (hq.prodMap hq).continuous_comp_iff]
  exact (CircleNet.change_all_family D.rotation (S := fun a ↦ D.W k a) (S' := fun a ↦ D.W (k + 1) a)
    (fun u x ↦ D.covariant_W k x u) (fun u x ↦ D.covariant_W (k + 1) x u) (D.sub_one_ne k)
    (fun x x' ↦ moveGates_val (fun i ↦ D.W k (x i)) (fun i ↦ D.W (k + 1) (x' i))
      (D.sub_one_ne k))).2 z

end MovingVacuumData

/-! ### The moved sector -/

namespace MovingSectorData

variable {R : ℝ → unitary (H →L[ℂ] H)} {D : MovingVacuumData A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π) (k : ℕ)

/-- Stage `k` at the cuts `x`, with the cuts moved to `x'` and to the radius of stage `k + 1`. -/
private noncomputable def moved (x x' : D.Cuts k) : K →L[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
    (E.movingSector k x).toContinuousLinearMap

private theorem norm_moved (x x' : D.Cuts k) (η : K) : ‖E.moved k x x' η‖ = ‖η‖ :=
  ((Unitary.linearIsometryEquiv (moveGates (fun i ↦ D.W k (x i))
    fun i ↦ D.W (k + 1) (x' i))).norm_map _).trans ((E.movingSector k x).norm_map η)

private theorem continuous_moved (η : K) :
    Continuous fun p : D.Cuts k × D.Cuts k ↦ E.moved k p.1 p.2 η :=
  continuous_apply_of_norm_le_one (fun _ ↦ norm_le_one_of_mem_unitary (moveGates _ _).2)
    (D.continuous_moveGates k) ((D.continuous_cutGates k (E.J.continuous.comp
      ((E.continuous_rot η).comp (continuous_apply 0).neg))).comp continuous_fst)

/-- The error of moving the cuts from `x` to `x'`. -/
private noncomputable def defect (x x' : D.Cuts k) : K →L[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (cutLaw D.ξ (cutJitter D.q) k x : ℂ) • E.moved k x x' -
    (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) • E.moved k x' x'

/-- The error, applied to one vector, is continuous in the old and the new cuts. -/
private theorem continuous_defect (η : K) :
    Continuous fun p : D.Cuts k × D.Cuts k ↦ E.defect k p.1 p.2 η := by
  have hF : Continuous fun x : D.Cuts k ↦ (cutLaw D.ξ (cutJitter D.q) k x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_cutLaw D.ξ (cutJitter D.q) k)
  have h₁ := E.continuous_moved k η
  have h₂ := h₁.comp (by fun_prop : Continuous fun p : D.Cuts k × D.Cuts k ↦ (p.2, p.2))
  simp only [defect, sub_apply, smul_apply]
  exact ((hF.comp continuous_fst).smul h₁).sub ((hF.comp continuous_snd).smul h₂)

variable (hA : A.IsStronglyAdditive) (hstar : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
  (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1)
include hA hstar hirr

/-- For small moves the error is a multiple of an isometry. If an amplitude vanishes, this is clear.
Otherwise both terms intertwine the representation with the same pasted representation at the new
cuts. -/
private theorem norm_defect_apply {x x' : D.Cuts k}
    (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1)) {η : K} (hη : ‖η‖ = 1) (ξ : K) :
    ‖E.defect k x x' ξ‖ = ‖E.defect k x x' η‖ * ‖ξ‖ := by
  by_cases hx : cutLaw D.ξ (cutJitter D.q) k x = 0
  · simp [defect, hx, norm_smul, norm_moved, hη]
  by_cases hx' : cutLaw D.ξ (cutJitter D.q) k x' = 0
  · simp [defect, hx', norm_smul, norm_moved, hη]
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨-, y', -, hy', -, -, -, hc, -⟩ := D.exists_lift k hx hxx' s hs
  obtain ⟨⟨π₁, hπ⟩, h₁⟩ := E.exists_isPasted_and_isNetIntertwiner_moveGates hA k hx hxx' hy' hc
  have h₂ := (E.exists_isPasted_and_isNetIntertwiner_moveGates hA k hx'
    (fun i ↦ by simpa using (cutRadius_pos D.q_pos (k + 1)).le) hy' hc).2 π₁ hπ
  have h : A.IsNetIntertwiner π π₁ (E.defect k x x') := fun I a ha ↦ by
    rw [defect, comp_sub, sub_comp, comp_smul, comp_smul, smul_comp, smul_comp]
    exact congrArg₂ (_ • · - _ • ·) (h₁ π₁ hπ I a ha) (h₂ I a ha)
  exact h.norm_apply_eq hirr hstar
    (fun I a ha ↦ ((hπ.family.rep I (mem_univ I)).map_star I rfl a ha).symm) hη ξ

/-- Moving stage `k` of a sector from the cuts `x` to `x'` agrees up to `δ` in norm with stage `k`
built at `x'`, with their amplitudes, if the cuts move by at most some `h` that depends only on `k`,
`δ` and the data. The representation is compatible with adjoints and has scalar commutant.
Auxiliary to `module: vacuum-move-defect.defect` and `module: sector-move-defect.defect`. -/
theorem exists_move_defect_le_of_star {δ : ℝ} (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x' η)‖ ≤ δ * ‖η‖ := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact ⟨1, one_pos, fun x x' _ η ↦ by simp [Subsingleton.elim η 0]⟩
  obtain ⟨ω, hω⟩ := exists_norm_eq K zero_le_one
  obtain ⟨h₀, hh₀, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (E.continuous_defect k ω)) δ hδ
  have hρ := cutRadius_pos D.q_pos (k + 1)
  refine ⟨min (cutRadius D.q (k + 1)) (h₀ / 2), by positivity, fun x x' hxx' η ↦ ?_⟩
  refine (E.norm_defect_apply k hA hstar hirr (fun i ↦ (hxx' i).trans (min_le_left _ _)) hω
    η).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg η))
  have hd : dist (x, x') (x, x) < h₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine ((dist_pi_le_iff (by positivity)).2 fun i ↦ ?_).trans_lt (half_lt_self hh₀)
    rw [dist_eq_norm]
    exact (hxx' i).trans (min_le_right _ _)
  have h₁ := h hd
  rw [dist_eq_norm] at h₁
  simpa [defect] using h₁.le

end MovingSectorData

end CftAnyons
