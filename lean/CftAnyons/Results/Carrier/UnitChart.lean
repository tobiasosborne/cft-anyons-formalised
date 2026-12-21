/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitChart.Edges
public import CftAnyons.Results.Carrier.UnitChart.Program
public import CftAnyons.Results.Carrier.UnitChart.Rotation

/-! # The sparse unit clock path chart -/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators

namespace CftAnyons.UnitChart

open Module

noncomputable section

private def toTensorRange {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    (Y : Submodule ℂ S) : Y ≃ₗᵢ[ℂ] (Y.subtype.lTensor ℂ).range :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((TensorProduct.lidIsometry ℂ S).symm.toLinearEquiv.toLinearMap ∘ₗ
          Y.subtype).codRestrict (Y.subtype.lTensor ℂ).range
        (fun v ↦ ⟨(1 : ℂ) ⊗ₜ v, rfl⟩)
      norm_map' v := (TensorProduct.lidIsometry ℂ S).symm.norm_map (v : S) }
    (fun v ↦ by
      obtain ⟨z, hz⟩ := v.2
      refine ⟨TensorProduct.lidIsometry ℂ Y z, Subtype.ext ?_⟩
      change ((1 : ℂ) ⊗ₜ ((TensorProduct.lidIsometry ℂ Y z : Y) : S)) = v.1
      calc
        _ = Y.subtype.lTensor ℂ ((TensorProduct.lidIsometry ℂ Y).symm
            (TensorProduct.lidIsometry ℂ Y z)) := rfl
        _ = _ := by rw [LinearIsometryEquiv.symm_apply_apply, hz])

local notation "Path" => clockPathWord ()

section

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
local notation "N" => n * R
local notation "W" => Fin (n * R) → ClockLetter Unit (n * R)
local notation "F" => Fibre n R V
local notation "Data" => Fin (n * R) → Option V
local notation "S" => EuclideanSpace ℂ Data

omit [DecidableEq V] in
private theorem row_norm (B : ∀ (j : Fin N) (s : ClockStep N), F (Path j s) →ₗᵢ[ℂ] S)
    (A : Fin N → S ≃ₗᵢ[ℂ] S) (δ : ℝ) (j : Fin N) (s t : ClockStep N)
    (a : Fin N) (u w : W) (hs : u = Path j s) (ht : w = Path j t)
    (hB : ∀ v : F (Path j t), B j s (pairMap a v) = B j t v)
    (v : PiLp 2 F) :
    ‖pairMap a (v w) - (δ : ℂ) • v u‖ =
      ‖(1 : ℂ) ⊗ₜ[ℂ] A j (B j t (v (Path j t))) -
        (δ : ℂ) • ((1 : ℂ) ⊗ₜ A j (B j s (v (Path j s))))‖ := by
  subst u w
  let T := (TensorProduct.lidIsometry ℂ S).symm
  change _ = ‖T (A j (B j t (v (Path j t)))) - (δ : ℂ) • T (A j (B j s (v (Path j s))))‖
  simp only [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map, ← hB]
  rw [LinearIsometry.norm_map]

private def ontoSubspace {w : W} (B : F w →ₗᵢ[ℂ] S) (Y : Submodule ℂ S)
    (hB : B.toLinearMap.range = Y) : F w ≃ₗᵢ[ℂ] Y :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := B.toLinearMap.codRestrict Y (fun v ↦ hB ▸ LinearMap.mem_range_self _ v)
      norm_map' := B.norm_map } (fun y ↦ by
    obtain ⟨x, hx⟩ := show y.1 ∈ B.toLinearMap.range from hB.symm ▸ y.2
    exact ⟨x, Subtype.ext hx⟩)

private def ontoSpace {w : W} (B : F w →ₗᵢ[ℂ] S) (hB : B.toLinearMap.range = ⊤) : F w ≃ₗᵢ[ℂ] S :=
  LinearIsometryEquiv.ofSurjective B (LinearMap.range_eq_top.mp hB)

private def branchCoordinates {w : W} (B : F w →ₗᵢ[ℂ] S) (A : S ≃ₗᵢ[ℂ] S)
    (Y : Submodule ℂ S) (hB : B.toLinearMap.range = Y)
    (hA : ∀ v, A v ∈ Y ↔ v ∈ Y) : F w ≃ₗᵢ[ℂ] (Y.subtype.lTensor ℂ).range :=
  (ontoSubspace (A.toLinearIsometry.comp B) Y (by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact (hA _).mpr (hB ▸ LinearMap.mem_range_self B.toLinearMap v)
    · intro hy
      obtain ⟨x, hx⟩ := show A.symm y ∈ B.toLinearMap.range from
        hB.symm ▸ (hA _).mp (by rwa [LinearIsometryEquiv.apply_symm_apply])
      exact ⟨x, by change A (B x) = y; rw [show B x = A.symm y from hx, A.apply_symm_apply]⟩)).trans
    (toTensorRange Y)

end

local instance {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    CompleteSpace (sparsePrefixSpace n R V k) :=
  FiniteDimensional.completeSpace ℂ _

-- The unused-instance linters replace the dependent `let W` by an opaque placeholder,
-- so their traversal cannot typecheck `w i` in the registered signature.
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
open Classical in
/-- The sparse word clock has a selector chart, equal compressed programs at all marks, and
the decorated cyclic rotation. `module: unit-chart.chart` -/
theorem sparse_chart (n R : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (hn : 2 ≤ n) (hR : 2 ≤ R) [Nonempty V] (δ : ℝ) (hδ : 0 < δ)
    (L : sparsePrefixSpace n R V (n * R) →L[ℂ] sparsePrefixSpace n R V (n * R))
    (hL : ∀ v w : sparsePrefixSpace n R V (n * R), ⟪v, L w⟫_ℂ = ⟪L v, w⟫_ℂ) :
    let N := n * R
    let W := Fin N → ClockLetter Unit N
    let F := Fibre n R V
    let S := EuclideanSpace ℂ (Fin N → Option V)
    let X := sparsePrefixSpace n R V N
    let Y : Fin (N - 1) → Submodule ℂ S := fun k ↦ sparsePrefixSpace n R V (k + 2)
    let K := X.subtypeL ∘L L ∘L X.orthogonalProjectionOnto
    let h : ∀ e : HopEdge Unit N, F e.src →L[ℂ] F e.tgt := fun e ↦ pairMap e.1.2.1
    let κ : ∀ w : W, F w →L[ℂ] F w := program δ K
    (∀ e, ‖h e‖ ≤ 1) ∧ (∀ w, IsSelfAdjoint (κ w)) ∧
    ‖blockDiag κ‖ ≤ N * ((1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2) / δ ^ 2) * ‖L‖ ∧
    ∃ c : ClockPathChart (F := F) (M := fun e : MoveEdge Unit N ↦ F e.src) δ
        (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) ()
        ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id (N - 1) le_rfl Y,
      (∀ (e : HopEdge Unit N) (j : Fin N), e.src = clockPathWord () j .idle →
        ∀ v : ↥(⨅ k, Y k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ (v : S)))))
            (clockPathWord () (finRotate N j) .idle) =
          (c.idle (finRotate N j)).symm ((1 : ℂ) ⊗ₜ (v : S))) ∧
      (∀ (j : Fin N) (d : Fin N → Option V)
        (x : ∀ i, Payload n R V (clockPathWord () j .idle i)),
        EuclideanSpace.single d (1 : ℂ) ∈ X → (∀ i, List.ofFn (x i).1 = [d i]) →
          c.idle j (EuclideanSpace.single x 1) = (1 : ℂ) ⊗ₜ EuclideanSpace.single d 1) ∧
      (∀ j v v', ⟪c.kernelVec 1 1 j v', blockDiag κ (c.kernelVec 1 1 j v)⟫_ℂ = ⟪(v' : S), K v⟫_ℂ) ∧
      ∃ (U : PiLp 2 F ≃ₗᵢ[ℂ] PiLp 2 F) (Sh : S ≃ₗᵢ[ℂ] S),
        (∀ (w : W) (x : ∀ i, Payload n R V (w i)),
          U (PiLp.single 2 w (EuclideanSpace.single x 1)) =
            PiLp.single 2 (w ∘ (finRotate N).symm)
              (EuclideanSpace.single (fun i ↦ x ((finRotate N).symm i)) (1 : ℂ))) ∧
        (∀ v : X, Sh v = wordShift N (Option V) v) ∧
        (∀ v : Xᗮ, Sh v = (v : S)) ∧
        (∀ (j : Fin N) (v : S),
          U (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ v))) =
            PiLp.single 2 (clockPathWord () (finRotate N j) .idle)
              ((c.idle (finRotate N j)).symm ((1 : ℂ) ⊗ₜ Sh v))) := by
  classical
  intro N W F S X Y K h κ
  let Data := Fin N → Option V
  have hN : 2 ≤ N :=
    calc 2 ≤ n := hn
         _ ≤ n * R := Nat.le_mul_of_pos_right _ (by omega)
  let : NeZero N := ⟨by omega⟩
  have hNcast : (n : ℝ) * (R : ℝ) = (N : ℝ) := (Nat.cast_mul _ _).symm
  have hspec := sparsePrefixSpace_spec n R V (by omega)
  have hY : (⨅ k, Y k) = X := hspec.2.2.1 hN
  have hXY (k : Fin (N - 1)) : X ≤ Y k := by rw [← hY]; exact iInf_le Y k
  obtain ⟨B, hBrange, hBsingle, hBpair⟩ := exists_fibreCoordinates (n := n) (R := R) (V := V)
    (by omega)
  obtain ⟨Sh, hShpow, hShorth, hShperiod, hShmem⟩ := exists_codeRotation (R := R) (V := V)
    (by omega : 1 ≤ n)
  let A (j : Fin N) := Sh ^ j.val
  have hK : IsSelfAdjoint K := by
    have hL' := (ContinuousLinearMap.eq_adjoint_iff L L).mpr (fun x y ↦ (hL x y).symm)
    change star (X.subtypeL ∘L L ∘L X.orthogonalProjectionOnto) = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, X.adjoint_subtypeL, X.adjoint_orthogonalProjectionOnto,
      ← hL', ContinuousLinearMap.comp_assoc]
  have hKN : ‖K‖ ≤ ‖L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left
      (norm_nonneg _) (Submodule.norm_subtypeL_le X) |>.trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg L) X.orthogonalProjectionOnto_norm_le)))
  obtain ⟨hSA, hBound⟩ := program_bounds δ K hK
  refine ⟨fun e ↦ ?_, hSA, hBound.trans ?_, ?_⟩
  · obtain ⟨E, _, hE⟩ := hop_isometry (V := V) e
    change ‖pairMap e.1.2.1‖ ≤ 1
    rw [hE]
    exact LinearIsometry.norm_toContinuousLinearMap_le _
  · rw [← hNcast]
    gcongr
  let T := (TensorProduct.lidIsometry ℂ S).symm
  let C (j : Fin N) (s : ClockStep N) (hs : (B j s).toLinearMap.range = ⊤) :=
    ((ontoSpace (B j s) hs).trans (A j)).trans T
  have hid (z : ℂ ⊗[ℂ] S) : (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ).rTensor S z = z :=
    LinearMap.rTensor_id_apply _ _ z
  have hrow (j : Fin N) (s t : ClockStep N) (e : MoveEdge Unit N)
      (hs : e.src = Path j s) (ht : e.tgt = Path j t)
      (hp : ∀ v : F (Path j t), B j s (pairMap e.1.2.1 v) = B j t v)
      (v : PiLp 2 F) :
      ‖moveRow δ (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) e v‖ =
        ‖T (A j (B j t (v (Path j t)))) -
          (e.weight δ : ℂ) • T (A j (B j s (v (Path j s))))‖ :=
    row_norm B A (e.weight δ) j s t e.1.2.1 e.src e.tgt hs ht hp v
  let c : ClockPathChart (F := F) (M := fun e : MoveEdge Unit N ↦ F e.src) δ
      (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) ()
      ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id (N - 1) le_rfl Y :=
    { length := Or.inr rfl
      antitone := fun k l hkl ↦ hspec.1 (Nat.add_le_add_right hkl 2)
      idle := fun j ↦ C j .idle (hBrange j .idle)
      sweep := fun j y ↦ C j (.sweep y) (hBrange j (.sweep y))
      done := fun j ↦ C j .done (hBrange j .done)
      branch := fun j k ↦ branchCoordinates (B j (.branch k)) (A j) (Y k)
        (hBrange j (.branch k)) (hShmem _ (hXY k) j.val)
      absent := fun _ _ h₀ ↦ False.elim (by omega)
      row_start := by
        intro j y _ e hs ht v
        rw [hrow j .idle (.sweep y) e hs ht (hBpair _ _ _ _ trivial),
          weight_pathWord e j .idle hs, ite_eq_left rfl, hid]
        rfl
      row_sweep := by
        intro j y y' _ e hs ht v
        rw [hrow j (.sweep y) (.sweep y') e hs ht (hBpair _ _ _ _ trivial),
          weight_pathWord e j (.sweep y) hs, ite_eq_right (by intro h; cases h)]
        simp only [Complex.ofReal_one, one_smul]
        rfl
      row_done := by
        intro j y _ e hs ht v
        rw [hrow j .done (.sweep y) e hs ht (hBpair _ _ _ _ trivial),
          weight_pathWord e j .done hs, ite_eq_right (by intro h; cases h), hid]
        simp only [Complex.ofReal_one, one_smul]
        rfl
      row_branch := by
        intro j k hk e hs ht v
        rw [hrow j .idle (.branch k) e hs ht (hBpair _ _ _ _ ⟨hk, idle_move_site e j hs⟩),
          weight_pathWord e j .idle hs, ite_eq_left rfl]
        rfl
      row_extend := by
        intro j k k' hk e hs ht v
        rw [hrow j (.branch k) (.branch k') e hs ht
          (hBpair _ _ _ _ ⟨hk, branch_move_site e j k hs⟩),
          weight_pathWord e j (.branch k) hs, ite_eq_right (by intro h; cases h)]
        simp only [Complex.ofReal_one, one_smul]
        rfl
      row_absent := fun _ _ h₀ _ _ ↦ False.elim (by omega) }
  have hidle (j : Fin N) (z : F (Path j .idle)) : c.idle j z = T (A j (B j .idle z)) := rfl
  have hrelative (j : Fin N) (d : Data) (x : ∀ i, Payload n R V (Path j .idle i))
      (hx : ∀ i, List.ofFn (x i).1 = [d i]) :
      B j .idle (EuclideanSpace.single x 1) = EuclideanSpace.single (fun i ↦ d (j + i)) 1 := by
    obtain ⟨d', hd', hlist⟩ := hBsingle j .idle x
    rw [hd']
    congr 1
    funext i
    have hh := (hx (j + i)).symm.trans (hlist (j + i))
    simp only [Nat.not_lt_zero, ite_false, add_sub_cancel_left, ofFn_extract_single,
      List.cons.injEq, and_true] at hh
    exact hh.symm
  have hrelativeList (j : Fin N) (x : ∀ i, Payload n R V (Path j .idle i)) :
      ∃ d : Data, (∀ i, List.ofFn (x i).1 = [d i]) := by
    obtain ⟨d, _, hlist⟩ := hBsingle j .idle x
    refine ⟨fun i ↦ d (i - j), ?_⟩
    intro i
    simpa only [Nat.not_lt_zero, ite_false, ofFn_extract_single] using hlist i
  have hphysical (j : Fin N) (d : Data) (x : ∀ i, Payload n R V (Path j .idle i))
      (hd : EuclideanSpace.single d (1 : ℂ) ∈ X) (hx : ∀ i, List.ofFn (x i).1 = [d i]) :
      c.idle j (EuclideanSpace.single x 1) = (1 : ℂ) ⊗ₜ EuclideanSpace.single d 1 := by
    let v := (A j).symm (EuclideanSpace.single d 1)
    have hv : v ∈ X := (hShmem X le_rfl _ _).mp (by rwa [show (Sh ^ j.val) v =
      EuclideanSpace.single d 1 from (A j).apply_symm_apply _])
    have he : B j .idle (EuclideanSpace.single x 1) = v := by
      apply (wordShift N (Option V) ^ j.val).injective
      rw [hrelative j d x hx, wordShift_pow_single, ← hShpow j.val ⟨v, hv⟩]
      change _ = A j ((A j).symm (EuclideanSpace.single d 1))
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [Fin.ofNat_val_eq_self, add_comm j, sub_add_cancel]
    rw [hidle, he, show A j v = EuclideanSpace.single d 1 from (A j).apply_symm_apply _]
    rfl
  refine ⟨c, ?_, hphysical, ?_, ?_⟩
  · intro e j hs v
    let I (l : Fin N) := (T.trans (c.idle l).symm).toLinearEquiv.toLinearMap
    have hI (l : Fin N) (d : Data) (x : ∀ i, Payload n R V (Path l .idle i))
        (hd : EuclideanSpace.single d (1 : ℂ) ∈ X) (hx : ∀ i, List.ofFn (x i).1 = [d i]) :
        I l (EuclideanSpace.single d 1) = EuclideanSpace.single x 1 := by
      change (c.idle l).symm ((1 : ℂ) ⊗ₜ EuclideanSpace.single d 1) = _
      rw [← hphysical l d x hd hx, LinearIsometryEquiv.symm_apply_apply]
    have hmem : (v : S) ∈ X := hY ▸ v.2
    exact idleHop hN (by omega) I hI e j hs ⟨v, hmem⟩
  · intro j v v'
    let k : Fin (N - 1) := ⟨N - 2, by omega⟩
    have hk : k.val + 2 = N := by dsimp [k]; omega
    let t : Fin N := j + ⟨N - 1, by omega⟩
    have hrel : ((t - j : Fin N) : ℕ) = N - 1 := by simp only [t, add_sub_cancel_left]
    have htj : finRotate N t = j := by
      rw [finRotate_apply, show t = j + (⟨N - 1, by omega⟩ : Fin N) from rfl, add_assoc]
      have hlast : (⟨N - 1, by omega⟩ : Fin N) + 1 = 0 := by
        apply Fin.ext
        simp only [Fin.add_def, Fin.val_one', Nat.add_mod_mod, Fin.val_zero,
          Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
      rw [hlast, add_zero]
    let w := Path j (.branch k)
    have ht : payloadLength (w t) = N ∧ (∃ i hi hn, w t = .G () i hi hn) := by
      have hhead : w t = .G () (k.val + 1) (by omega) (by omega) := by
        simp only [w, clockPathWord, hrel]
        split_ifs <;> first | rfl | omega
      exact ⟨(congrArg payloadLength hhead).trans hk, ⟨_, _, _, hhead⟩⟩
    have hzero (i : Fin N) (hi : i ≠ t) : payloadLength (w i) = 0 := by
      have hj : ((i - j : Fin N) : ℕ) < N - 1 := by
        have hne : ((i - j : Fin N) : ℕ) ≠ N - 1 :=
          fun h ↦ hi (sub_left_inj.mp (Fin.ext (h.trans hrel.symm)))
        have := (i - j).isLt
        omega
      simp only [w, clockPathWord]
      split_ifs <;> first | rfl | omega
    have hread (x : ∀ i, Payload n R V (w i)) :
        B j (.branch k) (EuclideanSpace.single x 1) =
          EuclideanSpace.single (fun l ↦ (x t).1 (Fin.cast ht.1.symm l)) 1 := by
      obtain ⟨d, hd, hx⟩ := hBsingle j (.branch k) x
      rw [hd]
      congr 1
      apply List.ofFn_injective
      have hh := hx t
      simp only [hk, hrel] at hh
      rw [ite_eq_left (by omega : N - 1 < N),
        ite_eq_right (by omega : ¬ N - 1 + 1 < N)] at hh
      rw [show N - 1 + 1 = N by omega, List.extract_eq_take_drop, List.drop_zero,
        Nat.sub_zero, List.take_of_length_le (List.length_ofFn.le)] at hh
      rw [← List.ofFn_congr ht.1 (x t).1]
      exact hh.symm
    let Z : ℝ := 1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2
    let a : ℝ := Z ^ (-(1 / 2 : ℝ))
    have hZ : 0 < Z := by dsimp [Z]; positivity
    let input (u : ↥(⨅ k, Y k)) : (Y k |>.subtype.lTensor ℂ).range :=
      ⟨(1 : ℂ) ⊗ₜ (u : S), ⟨(1 : ℂ) ⊗ₜ ⟨u, (iInf_le Y k) u.2⟩, rfl⟩⟩
    let x (u : ↥(⨅ k, Y k)) := (c.branch j k).symm (input u)
    have hx (u : ↥(⨅ k, Y k)) :
        (wordShift N (Option V) ^ j.val) (B j (.branch k) (x u)) = (u : S) := by
      have he : T (A j (B j (.branch k) (x u))) = T (u : S) :=
        congrArg Subtype.val ((c.branch j k).apply_symm_apply (input u))
      have he' := T.injective he
      have hmem : (u : S) ∈ X := hY ▸ u.2
      have hmem' : B j (.branch k) (x u) ∈ X := (hShmem X le_rfl _ _).mp (he' ▸ hmem)
      exact (hShpow j.val ⟨_, hmem'⟩).symm.trans he'
    have hvec (u : ↥(⨅ k, Y k)) :
        c.kernelVec 1 1 j u w = ((a : ℂ) * δ) • x u := c.kernelVec_apply_branch 1 1 j k u
    have hp : ⟪x v', κ w (x v)⟫_ℂ = ((Z / δ ^ 2 : ℝ) : ℂ) * ⟪(v' : S), K v⟫_ℂ := by
      have he := program_final_head δ K w t ht hzero (B j (.branch k)) hread (x v) (x v')
      dsimp only at he
      rw [htj, hx, hx] at he
      simpa only [Z, κ, hNcast] using he
    rw [PiLp.inner_apply, Finset.sum_eq_single w, blockDiag_apply, hvec, hvec]
    · have ha : a * a = Z⁻¹ := Real.rpow_neg_half_mul_self hZ.le
      have hδZ : (δ ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ hδ.ne'
      have hscalar : a * δ * a * δ * (Z / δ ^ 2) = 1 := by
        calc
          _ = (a * a) * Z * (δ ^ 2 / δ ^ 2) := by ring
          _ = _ := by rw [ha, inv_mul_cancel₀ hZ.ne', div_self hδZ, one_mul]
      simp only [map_smul, inner_smul_left, inner_smul_right, hp, ← Complex.ofReal_mul,
        Complex.conj_ofReal, ← mul_assoc, hscalar, Complex.ofReal_one, one_mul]
    · intro u _ hu
      rw [blockDiag_apply]
      by_cases hw : ∃ s, u = Path j s
      · obtain ⟨s, rfl⟩ := hw
        have hzero' : κ (Path j s) = 0 := by
          apply program_eq_zero
          rintro i ⟨hl, l, hh₁, hh₂, hh⟩
          obtain ⟨k', rfl, hkl, _⟩ := path_head_index hh
          have hsize : l + 1 = N := (congrArg payloadLength hh).symm.trans hl
          have he : k' = k := Fin.ext (by omega)
          exact hu (by rw [he])
        rw [hzero', zero_apply, inner_zero_right]
      · rw [c.kernelVec_apply_of_forall_ne 1 1 j v' (fun s hs ↦ hw ⟨s, hs⟩), inner_zero_left]
    · simp
  · obtain ⟨U, hU⟩ := exists_decoratedRotation (n := n) (R := R) (V := V)
    refine ⟨U, Sh, hU, fun v ↦ ?_, hShorth, fun j v ↦ ?_⟩
    · simpa only [pow_one] using hShpow 1 v
    let j' := finRotate N j
    have hj' : Path j .idle ∘ (finRotate N).symm = Path j' .idle := by
      funext i
      simp only [Function.comp_apply, clockPathWord_idle_apply, Equiv.symm_apply_eq, j']
    have hA : A j' = Sh * A j := by
      have hjv : j'.val = (j.val + 1) % N := by
        simp only [j', finRotate_apply, Fin.add_def, Fin.val_one', Nat.add_mod_mod]
      change Sh ^ j'.val = Sh * Sh ^ j.val
      rw [hjv, ← pow_eq_pow_mod _ hShperiod, pow_succ']
    have hrotate (w w' : W) (hw : w ∘ (finRotate N).symm = w')
        (x : ∀ i, Payload n R V (w i)) :
        ∃ y : ∀ i, Payload n R V (w' i),
          (∀ i, List.ofFn (y i).1 = List.ofFn (x ((finRotate N).symm i)).1) ∧
          U (PiLp.single 2 w (EuclideanSpace.single x 1)) =
            PiLp.single 2 w' (EuclideanSpace.single y 1) := by
      subst w'
      exact ⟨_, fun _ ↦ rfl, hU w x⟩
    let D (l : Fin N) := ontoSpace (B l .idle) (hBrange l .idle)
    let I (l : Fin N) : F (Path l .idle) →ₗ[ℂ] PiLp 2 F :=
      (WithLp.linearEquiv 2 ℂ (∀ w, F w)).symm.toLinearMap ∘ₗ
        (LinearMap.single ℂ F (Path l .idle))
    have hi (l : Fin N) (z : F (Path l .idle)) : I l z = PiLp.single 2 (Path l .idle) z := rfl
    have hUD : U.toLinearEquiv.toLinearMap ∘ₗ I j =
        I j' ∘ₗ (D j').symm.toLinearEquiv.toLinearMap ∘ₗ (D j).toLinearEquiv.toLinearMap := by
      apply (EuclideanSpace.basisFun _ ℂ).toBasis.ext
      intro x
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hi]
      obtain ⟨y, hlist, hUy⟩ := hrotate _ _ hj' x
      rw [hUy]
      have hD : D j' (EuclideanSpace.single y 1) = D j (EuclideanSpace.single x 1) := by
        obtain ⟨d, hd⟩ := hrelativeList j x
        rw [show D j' (EuclideanSpace.single y 1) = B j' .idle (EuclideanSpace.single y 1) from rfl,
          show D j (EuclideanSpace.single x 1) = B j .idle (EuclideanSpace.single x 1) from rfl,
          hrelative j d x hd, hrelative j' (d ∘ (finRotate N).symm) y
            (fun i ↦ (hlist i).trans (hd _))]
        congr 1
        funext i
        simp only [Function.comp_apply, j', finRotate_apply, finRotate_symm_apply]
        congr 1
        abel
      rw [← hD, LinearIsometryEquiv.symm_apply_apply]
    have hI (l : Fin N) (u : S) :
        (c.idle l).symm ((1 : ℂ) ⊗ₜ u) = (D l).symm ((A l).symm u) := by
      apply (c.idle l).injective
      rw [LinearIsometryEquiv.apply_symm_apply, hidle]
      change (1 : ℂ) ⊗ₜ u = T (A l (D l ((D l).symm ((A l).symm u))))
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      rfl
    rw [hI, hI, ← hi, ← hi]
    have hp := congrArg (fun Q : F (Path j .idle) →ₗ[ℂ] PiLp 2 F ↦
      Q ((D j).symm ((A j).symm v))) hUD
    change U (I j ((D j).symm ((A j).symm v))) =
      I j' ((D j').symm (D j ((D j).symm ((A j).symm v)))) at hp
    rw [hp, LinearIsometryEquiv.apply_symm_apply]
    congr 2
    apply (A j').injective
    rw [LinearIsometryEquiv.apply_symm_apply, hA]
    change Sh (A j ((A j).symm v)) = Sh v
    rw [LinearIsometryEquiv.apply_symm_apply]


end

end CftAnyons.UnitChart
