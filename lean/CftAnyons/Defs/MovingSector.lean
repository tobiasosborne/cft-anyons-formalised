/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutCode
public import CftAnyons.Defs.NetIntertwiner

/-! # Moving sectors over the data of a moving vacuum

The gates that carry a vacuum isometry from the reference cuts to a configuration of the cuts do not
see the source of the isometry. Applied to a reference isometry of any representation of the net
they give its moving sector, and with the weights and fibres of the code of the cuts its code. The
moving vacuum and the code of the cuts are the case of the vacuum. That the moving sector
intertwines the representation with a pasted representation is not claimed here. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-! ### The gates of all stages -/

namespace MovingVacuumData

variable (D : MovingVacuumData A R)

/-- The isometry `G_k(x)` from the copies at the reference cuts to those at the configuration `x` of
stage `k`: the recursion of the moving vacuum without its source. `db: cut-gates` -/
noncomputable def cutGates : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (HilbertTensorPow H D.m →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x =>
    (Unitary.linearIsometryEquiv
      ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H),
        map_mem_unitary (D.rotation.onCircle (x (0 : Fin D.m))).2⟩).toLinearIsometry.comp
      (Unitary.linearIsometryEquiv
        (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).toLinearIsometry
  | k + 1, z =>
    (Unitary.linearIsometryEquiv (insertGates (fun i ↦ D.S (z (oddLabel i)))
      fun i ↦ D.W (k + 1) (z (oddLabel i)))).toLinearIsometry.comp
      ((fillSlots evenLabel A.vacuum A.vacuum_norm).comp
        ((Unitary.linearIsometryEquiv (moveGates (fun i ↦ D.W k (z (evenLabel i)))
          fun i ↦ D.W (k + 1) (z (evenLabel i)))).toLinearIsometry.comp
          (cutGates k (z ∘ evenLabel))))

/-- Stage `0`: move all cuts in the frame of cut `0`, and rotate every copy forward.
`db: cut-gates` -/
theorem cutGates_zero_apply (x : Fin (cutCount D.m 0) → UnitAddCircle)
    (ζ : HilbertTensorPow H D.m) :
    D.cutGates 0 x ζ =
      HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H)
        ((moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m))).val ζ) := rfl

/-- Stage `k + 1`: move the old cuts to the new radius, fill the fresh slots with the vacuum, and
apply the gates of the new cuts. `db: cut-gates` -/
theorem cutGates_succ_apply (k : ℕ) (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle)
    (ζ : HilbertTensorPow H D.m) :
    D.cutGates (k + 1) z ζ =
      (insertGates (fun i ↦ D.S (z (oddLabel i))) fun i ↦ D.W (k + 1) (z (oddLabel i))).val
        (fillSlots evenLabel A.vacuum A.vacuum_norm
          ((moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i))).val
            (D.cutGates k (z ∘ evenLabel) ζ))) := rfl

/-- The anchor of a configuration of stage `k + 1` is the anchor of its old cuts.
Auxiliary to `db: cut-gates`. -/
theorem comp_evenLabel_zero {k : ℕ} (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) :
    (z ∘ evenLabel : Fin (cutCount D.m k) → UnitAddCircle) 0 = z 0 :=
  congrArg z (Fin.ext (by change 2 * (0 : Fin (cutCount D.m k)).val = 0; simp))

/-- The moving vacuum is the reference isometry between a rotation back by cut `0` and the gates.
`db: cut-gates`, `db: moving-vacuum` -/
theorem movingVacuum_eq_cutGates (k : ℕ) (x : Fin (cutCount D.m k) → UnitAddCircle) (η : H) :
    D.movingVacuum k x η =
      D.cutGates k x (D.J ((D.rotation.onCircle (-x 0) : H →L[ℂ] H) η)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine (D.movingVacuum_succ_apply k x η).trans
      (Eq.trans ?_ (D.cutGates_succ_apply k x _).symm)
    rw [ih, D.comp_evenLabel_zero]

end MovingVacuumData

/-! ### The data -/

/-- What the moving sector of a family `π` of maps of the net is built from, over the data of a
moving vacuum: rotations of period one that implement the rotations of the net, and an isometry that
intertwines `π` with a pasted representation at the reference cuts. `db: moving-sector-data` -/
structure MovingSectorData (D : MovingVacuumData A R)
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) where
  /-- The rotations on the space of `π`, as a function on the circle. -/
  rot : UnitAddCircle → unitary (K →L[ℂ] K)
  /-- The rotation by a sum is the product of the rotations. -/
  rot_add : ∀ x y, rot (x + y) = rot x * rot y
  /-- The rotations are strongly continuous. -/
  continuous_rot : ∀ ξ : K, Continuous fun x ↦ (rot x : K →L[ℂ] K) ξ
  /-- The rotations implement the rotations of the net. -/
  covariant_rot : ∀ (u : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (rot u : K →L[ℂ] K) * π I a * star (rot u : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * u) • I) ((R u : H →L[ℂ] H) * a * star (R u : H →L[ℂ] H))
  /-- The isometry at the reference cuts. -/
  J : K →ₗᵢ[ℂ] HilbertTensorPow H D.m
  /-- `J` intertwines `π` with a pasted representation at the reference cuts. -/
  isNetIntertwiner_J : ∃ π₀, A.IsPasted D.ξ D.r D.V π₀ ∧
    A.IsNetIntertwiner π π₀ J.toContinuousLinearMap

/-- The vacuum as data of a moving sector: the rotations and the vacuum isometry of the data of the
moving vacuum. It is the example of `MovingSectorData`. `db: vacuum-sector-data` -/
noncomputable def MovingVacuumData.vacuumSector (D : MovingVacuumData A R) :
    MovingSectorData D (fun _ a ↦ a) where
  rot := D.rotation.onCircle
  rot_add := D.rotation.onCircle_add
  continuous_rot := D.rotation.continuous_onCircle
  covariant_rot _ _ _ _ := rfl
  J := D.J
  isNetIntertwiner_J := D.isVacuumIntertwiner_J

/-! ### The moving sector and its code -/

namespace MovingSectorData

variable {D : MovingVacuumData A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  (E : MovingSectorData D π) (k : ℕ)

/-- The isometry from the space of `π` at the configuration `x` of stage `k`: rotate back by cut
`0`, apply the reference isometry, then all gates. It is defined and an isometry for every
configuration. `db: moving-sector` -/
noncomputable def movingSector (x : Fin (cutCount D.m k) → UnitAddCircle) :
    K →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (D.cutGates k x).comp (E.J.comp (Unitary.linearIsometryEquiv (E.rot (-x 0))).toLinearIsometry)

/-- The value of the moving sector at a vector. `db: moving-sector` -/
theorem movingSector_apply (x : Fin (cutCount D.m k) → UnitAddCircle) (η : K) :
    E.movingSector k x η = D.cutGates k x (E.J ((E.rot (-x 0) : K →L[ℂ] K) η)) := rfl

/-- The recursion of the moving sector is the step from the even entries of `z` to `z`, as for the
moving vacuum. `db: moving-sector`, `db: cut-step` -/
theorem movingSector_succ_apply (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) (η : K) :
    E.movingSector (k + 1) z η =
      cutStep (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm (z ∘ evenLabel) z
        (E.movingSector k (z ∘ evenLabel) η) := by
  rw [movingSector_apply, movingSector_apply, D.comp_evenLabel_zero]
  rfl

variable {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {n g : ℕ} [NeZero n]

/-- The code of the sector at stage `k` on a ring of `n` bins with `g` places each: the code of the
cuts with the moving sector in place of the moving vacuum. `db: sector-cut-code` -/
noncomputable def cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) : K →L[ℂ] 𝒟 :=
  ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
    (((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
      (movingFibre D.rotation.onCircle b B x ∘L
        (E.movingSector k fun i ↦ gridPoint (x i)).toContinuousLinearMap)

/-- The value of the code at a vector is a finite sum over the configurations.
`db: sector-cut-code` -/
theorem cutCode_apply (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) (η : K) :
    E.cutCode k b B η = ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      (((√(n * g) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
        movingFibre D.rotation.onCircle b B x (E.movingSector k (fun i ↦ gridPoint (x i)) η) := by
  simp [cutCode]

/-- The code of the vacuum data is the code of the cuts. `db: sector-cut-code`, `db: cut-code` -/
theorem _root_.CftAnyons.MovingVacuumData.cutCode_vacuumSector (D : MovingVacuumData A R)
    (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    D.vacuumSector.cutCode k b B = D.cutCode k b B := by
  ext η
  simp only [cutCode_apply, MovingVacuumData.cutCode_apply, D.movingVacuum_eq_cutGates]
  rfl

end MovingSectorData

end CftAnyons
