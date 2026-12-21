/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparseClock
public import CftAnyons.Results.Carrier.SparseCode
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Rotation of decorated clock words and the sparse code -/

@[expose] public section

namespace CftAnyons.UnitChart

open Module

variable {n R : ℕ} {V : Type*} [Fintype V]

local notation "N" => n * R
local notation "Data" => Fin (n * R) → Option V
local notation "S" => EuclideanSpace ℂ Data
local notation "W" => Fin (n * R) → ClockLetter Unit (n * R)

open Classical in
/-- Moving a letter and its payload together is a permutation of the basis of the word sum.
`module: unit-chart.chart` -/
theorem exists_decoratedRotation :
    ∃ U : PiLp 2 (Fibre n R V) ≃ₗᵢ[ℂ] PiLp 2 (Fibre n R V),
      ∀ (w : W) (x : ∀ i, Payload n R V (w i)),
        U (PiLp.single 2 w (EuclideanSpace.single x 1)) =
          PiLp.single 2 (w ∘ (finRotate N).symm)
            (EuclideanSpace.single (fun i ↦ x ((finRotate N).symm i)) (1 : ℂ)) := by
  let rot : W ≃ W := (finRotate N).arrowCongr (Equiv.refl _)
  let e (w : W) : (∀ i, Payload n R V (w i)) ≃ (∀ i, Payload n R V (rot w i)) :=
    Equiv.piCongrLeft' (fun i ↦ Payload n R V (w i)) (finRotate N)
  let b := Pi.orthonormalBasis (fun w : W ↦ EuclideanSpace.basisFun
    (∀ i, Payload n R V (w i)) ℂ)
  let Q : (Σ w : W, ∀ i, Payload n R V (w i)) ≃ (Σ w : W, ∀ i, Payload n R V (w i)) :=
    Equiv.sigmaCongr rot e
  let P := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ Q
  refine ⟨b.repr.trans (P.trans b.repr.symm), fun w x ↦ ?_⟩
  have hb (p : Σ w : W, ∀ i, Payload n R V (w i)) :
      b p = PiLp.single 2 p.1 (EuclideanSpace.single p.2 1) := by
    simp [b]
  rw [← hb ⟨w, x⟩, LinearIsometryEquiv.trans_apply, b.repr_self,
    LinearIsometryEquiv.trans_apply, EuclideanSpace.piLpCongrLeft_single,
    OrthonormalBasis.repr_symm_single, hb]
  rfl

variable [DecidableEq V]

/-- A power of the right word shift translates the data indices by the negative exponent.
`module: unit-chart.chart` -/
theorem wordShift_pow_single {m : ℕ} [NeZero m] (d : Fin m → Option V) (k : ℕ) :
    (wordShift m (Option V) ^ k) (EuclideanSpace.single d 1) =
      EuclideanSpace.single (fun i ↦ d (i - Fin.ofNat m k)) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change wordShift m (Option V) ((wordShift m (Option V) ^ k) (EuclideanSpace.single d 1)) = _
    rw [ih, wordShift_single]
    congr 1
    funext i
    simp only [Function.comp_apply, finRotate_symm_apply, sub_sub]
    congr 2
    apply Fin.ext
    simp [Fin.add_def, Fin.ofNat, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm]

omit [DecidableEq V] in
private theorem wordShift_period (m : ℕ) [NeZero m] :
    wordShift m (Option V) ^ m = 1 := by
  classical
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply (EuclideanSpace.basisFun _ ℂ).toBasis.ext
  intro d
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, wordShift_pow_single]
  simp

section

omit [DecidableEq V]

private noncomputable def extendRotation (X : Submodule ℂ S) [X.HasOrthogonalProjection]
    (T : X ≃ₗᵢ[ℂ] X) : S ≃ₗᵢ[ℂ] S :=
  let D := X.orthogonalDecomposition
  let C := WithLp.linearEquiv 2 ℂ (X × Xᗮ)
  let T' : WithLp 2 (X × Xᗮ) ≃ₗᵢ[ℂ] WithLp 2 (X × Xᗮ) :=
    { toLinearEquiv := C.trans ((T.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ _)).trans C.symm)
      norm_map' := by
        intro x
        rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          WithLp.prod_norm_sq_eq_of_L2]
        change ‖T x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
        rw [LinearIsometryEquiv.norm_map] }
  D.trans (T'.trans D.symm)

private theorem extendRotation_apply (X : Submodule ℂ S) [X.HasOrthogonalProjection]
    (T : X ≃ₗᵢ[ℂ] X) (x : S) :
    extendRotation X T x =
      (T (X.orthogonalProjectionOnto x) : S) + (Xᗮ.orthogonalProjectionOnto x : S) := by
  rw [extendRotation, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    Submodule.orthogonalDecomposition_apply]
  rfl

private theorem extendRotation_apply_submodule (X : Submodule ℂ S) [X.HasOrthogonalProjection]
    (T : X ≃ₗᵢ[ℂ] X) (x : X) : extendRotation X T x = (T x : S) := by
  rw [extendRotation_apply, X.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (X.le_orthogonal_orthogonal x.2)]
  simp

private theorem extendRotation_apply_orthogonal (X : Submodule ℂ S) [X.HasOrthogonalProjection]
    (T : X ≃ₗᵢ[ℂ] X) (x : Xᗮ) : extendRotation X T x = (x : S) := by
  rw [extendRotation_apply, Xᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
    X.orthogonalProjectionOnto_apply_of_mem_orthogonal x.2]
  simp

end

/-- The sparse code rotation, extended by the identity on the orthogonal complement. Its
powers preserve every subspace containing the code, and make one full turn in `n * R` steps.
`module: unit-chart.chart` -/
theorem exists_codeRotation [NeZero N] (hn : 1 ≤ n) :
    let X := sparsePrefixSpace n R V N
    ∃ Sh : S ≃ₗᵢ[ℂ] S,
      (∀ k (v : X), (Sh ^ k) v = (wordShift N (Option V) ^ k) v) ∧
      (∀ v : Xᗮ, Sh v = (v : S)) ∧ Sh ^ N = 1 ∧
      (∀ (Y : Submodule ℂ S), X ≤ Y → ∀ k v, (Sh ^ k) v ∈ Y ↔ v ∈ Y) := by
  intro X
  obtain ⟨_, T, _, hT, _, _, _⟩ := exists_sparseEmbedding n R V hn
  let Sh := extendRotation X T
  have hpow (k : ℕ) (v : X) : (Sh ^ k) v = ((T ^ k) v : S) := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change Sh ((Sh ^ k) v) = ((T ((T ^ k) v) : X) : S)
      rw [ih, extendRotation_apply_submodule]
  have hpow' (k : ℕ) (v : X) : ((T ^ k) v : S) = (wordShift N (Option V) ^ k) v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      change (T ((T ^ k) v) : S) = wordShift N (Option V) ((wordShift N (Option V) ^ k) v)
      rw [hT, ih]
  have horth (v : Xᗮ) : Sh v = (v : S) := extendRotation_apply_orthogonal X T v
  have horthPow (k : ℕ) (v : Xᗮ) : (Sh ^ k) v = (v : S) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change Sh ((Sh ^ k) v) = _
      rw [ih, horth]
  have hdecomp (v : S) : v =
      (X.orthogonalProjectionOnto v : S) + (Xᗮ.orthogonalProjectionOnto v : S) := by
    calc
      v = X.orthogonalDecomposition.symm (X.orthogonalDecomposition v) :=
        (X.orthogonalDecomposition.symm_apply_apply v).symm
      _ = _ := by rw [X.orthogonalDecomposition_apply]; rfl
  refine ⟨Sh, fun k v ↦ (hpow k v).trans (hpow' k v), horth, ?_, ?_⟩
  · apply LinearIsometryEquiv.ext
    intro v
    nth_rw 1 [hdecomp v]
    rw [map_add, hpow, hpow', wordShift_period, horthPow]
    change (X.orthogonalProjectionOnto v : S) + (Xᗮ.orthogonalProjectionOnto v : S) = v
    exact (hdecomp v).symm
  · intro Y hXY k v
    conv_lhs => rw [hdecomp v, map_add, hpow, horthPow]
    conv_rhs => rw [hdecomp v]
    exact (Y.add_mem_iff_right (hXY ((T ^ k) (X.orthogonalProjectionOnto v)).2)).trans
      (Y.add_mem_iff_right (hXY (X.orthogonalProjectionOnto v).2)).symm

end CftAnyons.UnitChart
