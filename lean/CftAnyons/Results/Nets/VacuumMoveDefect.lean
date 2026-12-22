/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingVacuum
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.MovingVacuum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Moving the cuts of the vacuum by a small amount costs little in norm

For an irreducible net the norm of an intertwiner from the vacuum is the norm of its value on the
vacuum vector. The moving vacuum depends continuously on the cuts only vector by vector, but the
error of a small move of the cuts intertwines the vacuum with one pasted representation. So its
norm is that of one vector, which is continuous on a compact space of configurations. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### The norm of an intertwiner -/

/-- For an irreducible net an intertwiner from the vacuum is a multiple of an isometry, so its norm
is that of its value on the vacuum. `module: vacuum-move-defect.norm` -/
theorem CircleNet.IsVacuumIntertwiner.norm_eq {A : CircleNet H} (hA : A.IsIrreducible)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hstar : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : H →L[ℂ] K} (hS : A.IsVacuumIntertwiner π S) : ‖S‖ = ‖S A.vacuum‖ := by
  obtain ⟨z, hz⟩ : S† ∘L S ∈ range fun z : ℂ ↦ z • (1 : H →L[ℂ] H) := by
    refine hA (Set.mem_centralizer_iff.mpr fun a ha ↦ ?_)
    obtain ⟨I, ha⟩ := mem_iUnion.mp ha
    have h := congrArg adjoint (hS I (star a) (star_mem ha))
    rw [adjoint_comp, adjoint_comp, ← hstar I a ha, star_eq_adjoint, star_eq_adjoint,
      adjoint_adjoint, adjoint_adjoint] at h
    calc a ∘L (S† ∘L S) = (S† ∘L π I a) ∘L S := by rw [h]; rfl
      _ = S† ∘L (S ∘L a) := by rw [← hS I a ha]; rfl
  have hz' (ξ : H) : ‖S ξ‖ ^ 2 = ‖z‖ * ‖ξ‖ ^ 2 := by
    have h : ⟪ξ, (S† ∘L S) ξ⟫_ℂ = z * (‖ξ‖ : ℂ) ^ 2 := by
      rw [← hz]; simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K] at h
    simpa using congrArg norm h
  have hv : ‖S A.vacuum‖ ^ 2 = ‖z‖ := by simpa [A.vacuum_norm] using hz' A.vacuum
  refine le_antisymm (S.opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_) ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hv, hz']
  · simpa [A.vacuum_norm] using S.le_opNorm A.vacuum

/-! ### The moved vacuum -/

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- The configurations of the cuts of stage `k`. -/
private abbrev Cuts (k : ℕ) : Type := Fin (cutCount D.m k) → UnitAddCircle

private theorem sub_one_ne (k : ℕ) (i : Fin (cutCount D.m k)) : i - 1 ≠ i := fun he ↦ by
  have hm : 2 ≤ D.m := by
    obtain ⟨j, hj⟩ := D.even
    have := NeZero.ne D.m
    omega
  have hn : 2 ≤ cutCount D.m k := by
    rw [cutCount_eq]; exact hm.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h := congrArg Fin.val (sub_eq_self.1 he)
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h
  exact one_ne_zero h

/-- Stage `k` at the cuts `x`, with the cuts moved to `x'` and to the radius of stage `k + 1`. -/
private noncomputable def moved (k : ℕ) (x x' : D.Cuts k) :
    H →L[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
    (D.movingVacuum k x).toContinuousLinearMap

private theorem norm_moved (k : ℕ) (x x' : D.Cuts k) (η : H) :
    ‖D.moved k x x' η‖ = ‖η‖ :=
  ((Unitary.linearIsometryEquiv (moveGates (fun i ↦ D.W k (x i))
    fun i ↦ D.W (k + 1) (x' i))).norm_map _).trans ((D.movingVacuum k x).norm_map η)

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

private theorem continuous_moved (k : ℕ) (η : H) :
    Continuous fun p : D.Cuts k × D.Cuts k ↦ D.moved k p.1 p.2 η := by
  let G (p : D.Cuts k × D.Cuts k) :=
    moveGates (fun i ↦ D.W k (p.1 i)) fun i ↦ D.W (k + 1) (p.2 i)
  have hJ := (D.continuous_movingVacuum k η).comp (continuous_fst (Y := D.Cuts k))
  refine continuous_iff_continuousAt.2 fun p₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (hJ.tendsto p₀)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1
    ((D.continuous_moveGates k (D.movingVacuum k p₀.1 η)).tendsto p₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) (by simpa using h₁.add h₂)
  calc ‖(G p).val (D.movingVacuum k p.1 η) - (G p₀).val (D.movingVacuum k p₀.1 η)‖
      = ‖(G p).val (D.movingVacuum k p.1 η - D.movingVacuum k p₀.1 η) +
          ((G p).val (D.movingVacuum k p₀.1 η) - (G p₀).val (D.movingVacuum k p₀.1 η))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans_eq
        (congrArg (· + _) ((Unitary.linearIsometryEquiv (G p)).norm_map _))

/-- The error of moving the cuts from `x` to `x'`. -/
private noncomputable def defect (k : ℕ) (x x' : D.Cuts k) :
    H →L[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (cutLaw D.ξ (cutJitter D.q) k x : ℂ) • D.moved k x x' -
    (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) • D.moved k x' x'

/-- The error, applied to the vacuum, is continuous in the old and the new cuts. -/
private theorem continuous_defect_vacuum (k : ℕ) :
    Continuous fun p : D.Cuts k × D.Cuts k ↦ D.defect k p.1 p.2 A.vacuum := by
  have hF : Continuous fun x : D.Cuts k ↦ (cutLaw D.ξ (cutJitter D.q) k x : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_cutLaw D.ξ (cutJitter D.q) k)
  have h₁ := D.continuous_moved k A.vacuum
  have h₂ := h₁.comp (by fun_prop : Continuous fun p : D.Cuts k × D.Cuts k ↦ (p.2, p.2))
  simp only [defect, sub_apply, smul_apply]
  exact ((hF.comp continuous_fst).smul h₁).sub ((hF.comp continuous_snd).smul h₂)

/-- For small moves the norm of the error is at most that of its value on the vacuum. If an
amplitude vanishes, the error is a multiple of an isometry. Otherwise both terms intertwine the
vacuum with the same pasted representation at the new cuts. -/
private theorem norm_defect_apply_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ)
    {x x' : D.Cuts k} (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1)) (η : H) :
    ‖D.defect k x x' η‖ ≤ ‖D.defect k x x' A.vacuum‖ * ‖η‖ := by
  by_cases hx : cutLaw D.ξ (cutJitter D.q) k x = 0
  · simp [defect, hx, norm_smul, norm_moved, A.vacuum_norm]
  by_cases hx' : cutLaw D.ξ (cutJitter D.q) k x' = 0
  · simp [defect, hx', norm_smul, norm_moved, A.vacuum_norm]
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x 0)
  obtain ⟨-, y', -, hy', -, -, -, hc, -⟩ := D.exists_lift k hx hxx' s hs
  obtain ⟨⟨π, hπ⟩, h₁⟩ := D.isVacuumIntertwiner_moveGates hA k hx hxx' hy' hc
  have h₂ := (D.isVacuumIntertwiner_moveGates hA k hx'
    (fun i ↦ by simpa using (cutRadius_pos D.q_pos (k + 1)).le) hy' hc).2 π hπ
  have h : A.IsVacuumIntertwiner π (D.defect k x x') := fun I a ha ↦ by
    rw [defect, comp_sub, sub_comp, comp_smul, comp_smul, smul_comp, smul_comp]
    exact congrArg₂ (_ • · - _ • ·) (h₁ π hπ I a ha) (h₂ I a ha)
  rw [← h.norm_eq hirr fun I a ha ↦ ((hπ.family.rep I (mem_univ I)).map_star I rfl a ha).symm]
  exact le_opNorm _ η

/-- Moving stage `k` from the cuts `x` to `x'` agrees up to `δ` in norm with stage `k` built at
`x'`, with their amplitudes, if the cuts move by at most some `h` that depends only on `k`, `δ` and
the data. `module: vacuum-move-defect.defect` -/
theorem exists_move_defect_le (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
            (D.movingVacuum k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (D.movingVacuum k x' η)‖ ≤ δ * ‖η‖ := by
  have hc := D.continuous_defect_vacuum k
  obtain ⟨h₀, hh₀, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) δ hδ
  have hρ := cutRadius_pos D.q_pos (k + 1)
  refine ⟨min (cutRadius D.q (k + 1)) (h₀ / 2), by positivity, fun x x' hxx' η ↦ ?_⟩
  refine (D.norm_defect_apply_le hA hirr k (fun i ↦ (hxx' i).trans (min_le_left _ _)) η).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg η))
  have hd : dist (x, x') (x, x) < h₀ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    refine ((dist_pi_le_iff (by positivity)).2 fun i ↦ ?_).trans_lt (half_lt_self hh₀)
    rw [dist_eq_norm]
    exact (hxx' i).trans (min_le_right _ _)
  have h₁ := h hd
  rw [dist_eq_norm] at h₁
  simpa [defect] using h₁.le

end MovingVacuumData

end CftAnyons
