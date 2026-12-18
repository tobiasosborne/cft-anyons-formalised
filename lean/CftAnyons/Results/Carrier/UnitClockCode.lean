/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector

/-! # The unit-only clock code -/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators

namespace CftAnyons.UnitClock

noncomputable section

/-- The identity hop and the scalar endpoint comparison. `module: unit-clock-code.scalar` -/
theorem scalar_input {n : ℕ} (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    : (∀ _e : HopEdge Unit n, ‖ContinuousLinearMap.id ℂ S‖ ≤ 1) ∧
    (∀ f g : ℂ, ∃ f' g', (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) f' = (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) g' ∧
      Real.sqrt 2 ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤
        ‖(LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) f - (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) g‖ ^ 2) ∧
    (∀ f g : ℂ, (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) f = (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) g →
      ∃ a : ℂ, f = a • (1 : ℂ)) := by
  refine ⟨fun _ ↦ ContinuousLinearMap.norm_id_le, ?_, fun f _ _ ↦ ⟨f, by simp⟩⟩
  intro f g
  refine ⟨(f + g) / 2, (f + g) / 2, rfl, ?_⟩
  change Real.sqrt 2 ^ 2 * (‖f - (f + g) / 2‖ ^ 2 + ‖g - (f + g) / 2‖ ^ 2) ≤ ‖f - g‖ ^ 2
  rw [show f - (f + g) / 2 = (f - g) / 2 by ring,
    show g - (f + g) / 2 = -(f - g) / 2 by ring, norm_div, norm_div, norm_neg,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  linarith

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

private def branchIso : S ≃ₗᵢ[ℂ] ((⊤ : Submodule ℂ S).subtype.lTensor ℂ).range where
  toLinearEquiv :=
    { toFun := fun v ↦ ⟨(1 : ℂ) ⊗ₜ v, ⟨(1 : ℂ) ⊗ₜ ⟨v, Submodule.mem_top⟩, rfl⟩⟩
      invFun := fun v ↦ TensorProduct.lidIsometry ℂ S (v : ℂ ⊗[ℂ] S)
      left_inv := fun v ↦ by simp
      right_inv := fun v ↦ Subtype.ext ((TensorProduct.lidIsometry ℂ S).symm_apply_apply _)
      map_add' := fun x y ↦ Subtype.ext (TensorProduct.tmul_add _ _ _)
      map_smul' := fun a x ↦ Subtype.ext (TensorProduct.tmul_smul _ _ _) }
  norm_map' := fun v ↦ by simp

private theorem branchIso_symm_apply (v : ((⊤ : Submodule ℂ S).subtype.lTensor ℂ).range) :
    branchIso.symm v = TensorProduct.lidIsometry ℂ S (v : ℂ ⊗[ℂ] S) := rfl

private theorem coe_branchIso_apply (v : S) :
    (branchIso v : ℂ ⊗[ℂ] S) = (TensorProduct.lidIsometry ℂ S).symm v := rfl

private theorem id_rTensor_apply (x : ℂ ⊗[ℂ] S) :
    (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ).rTensor S x = x :=
  LinearMap.rTensor_id_apply _ _ x

open Classical in
private theorem weight_pathWord {δ : ℝ} (e : MoveEdge Unit n) (j : Fin n) (s : ClockStep n)
    (hs : e.src = clockPathWord () j s) : e.weight δ = if s = .idle then δ else 1 := by
  have hm := e.2
  change ClockLetter.Move (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) e.1.2.2 at hm
  generalize he : (e.src e.1.2.1, e.src (finRotate _ e.1.2.1)) = p at hm
  have h := congrArg Prod.fst he
  generalize hb : e.1.2.2 = b at hm
  unfold MoveEdge.weight
  cases hm with
  | b0r_ah q | b0r_pg q _ =>
      change e.src e.1.2.1 = .B0 q at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_left (clockPathWord_eq_B0_iff.mp (hs ▸ h)).1]
  | hr_lh q =>
      change e.src e.1.2.1 = .H q at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]
  | lb1_ha q =>
      change e.src e.1.2.1 = .L q at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]
  | gr_dg q hi hh =>
      change e.src e.1.2.1 = .G q _ _ _ at h
      have hn : s ≠ .idle := by
        intro h'
        rw [hs, h', clockPathWord_idle_apply] at h
        split_ifs at h
      rw [show e.1.1 e.1.2.1 = _ from h, ite_eq_right hn]

variable [CompleteSpace S]

private def chart (hn : 2 ≤ n) (δ : ℝ) :
    ClockPathChart (F := fun _ : Fin n → ClockLetter Unit n ↦ S)
      (M := fun _ : MoveEdge Unit n ↦ S) δ
      (fun _ ↦ ContinuousLinearMap.id ℂ S) (fun _ ↦ ContinuousLinearMap.id ℂ S) ()
      ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id (n - 1) le_rfl (fun _ ↦ ⊤) where
  length := Or.inr rfl
  antitone := fun _ _ _ ↦ le_rfl
  idle := fun _ ↦ (TensorProduct.lidIsometry ℂ S).symm
  sweep := fun _ _ ↦ (TensorProduct.lidIsometry ℂ S).symm
  done := fun _ ↦ (TensorProduct.lidIsometry ℂ S).symm
  branch := fun _ _ ↦ branchIso
  absent := fun _ _ h ↦ False.elim (by omega)
  row_start := by
    intro j y _ e hs ht x
    change ‖x e.tgt - (e.weight δ : ℂ) • x e.src‖ = _
    rw [weight_pathWord e j .idle hs, ite_eq_left rfl, hs, ht, id_rTensor_apply]
    simp only [← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  row_sweep := by
    intro j y y' _ e hs ht x
    change ‖x e.tgt - (e.weight δ : ℂ) • x e.src‖ = _
    rw [weight_pathWord e j (.sweep y) hs, ite_eq_right (by intro h; cases h), hs, ht]
    simp only [Complex.ofReal_one, one_smul]
    simp only [← map_sub, LinearIsometryEquiv.norm_map]
  row_done := by
    intro j y _ e hs ht x
    change ‖x e.tgt - (e.weight δ : ℂ) • x e.src‖ = _
    rw [weight_pathWord e j .done hs, ite_eq_right (by intro h; cases h), hs, ht, id_rTensor_apply]
    simp only [Complex.ofReal_one, one_smul]
    simp only [← map_sub, LinearIsometryEquiv.norm_map]
  row_branch := by
    intro j k _ e hs ht x
    change ‖x e.tgt - (e.weight δ : ℂ) • x e.src‖ = _
    rw [weight_pathWord e j .idle hs, ite_eq_left rfl, hs, ht]
    simp only [coe_branchIso_apply, ← map_smul, ← map_sub, LinearIsometryEquiv.norm_map]
  row_extend := by
    intro j k k' _ e hs ht x
    change ‖x e.tgt - (e.weight δ : ℂ) • x e.src‖ = _
    rw [weight_pathWord e j (.branch (Fin.castLE le_rfl k)) hs,
      ite_eq_right (by intro h; cases h), hs, ht]
    simp only [Complex.ofReal_one, one_smul]
    simp only [coe_branchIso_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  row_absent := fun _ _ h _ _ ↦ False.elim (by omega)

private theorem hop_tgt (hn : 2 ≤ n) (e : HopEdge Unit n) (j : Fin n)
    (hs : e.src = clockPathWord () j .idle) : e.tgt = clockPathWord () (finRotate n j) .idle := by
  have he : e.src e.1.2.1 = .B0 e.1.2.2 := e.2.1
  have hj := (clockPathWord_eq_B0_iff.mp (hs ▸ he)).2.1
  change replacePair e.src e.1.2.1 (.R, .B0 e.1.2.2) = _
  rw [hj, hs, show e.1.2.2 = () from Subsingleton.elim _ _, replacePair_clockPathWord_idle hn]

open Classical in
/-- An explicit chart with the idle hop, final-head program and spin rotation.
`module: unit-clock-code.chart` -/
theorem exists_chart {n : ℕ} (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    [CompleteSpace S] (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 < δ) (K : S →L[ℂ] S) (Sh : S ≃ₗᵢ[ℂ] S) :
    let W := Fin n → ClockLetter Unit n
    let Z := 1 + (2 * n - 1 : ℝ) * δ ^ 2
    let κ : ∀ _ : W, S →L[ℂ] S := fun w ↦
      if ∃ (j : Fin n) (k : Fin (n - 1)), k.val + 2 = n ∧ w = clockPathWord () j (.branch k)
      then ((Z / δ ^ 2 : ℝ) : ℂ) • K else 0
    ∃ c : ClockPathChart (F := fun _ : W ↦ S) (M := fun _ : MoveEdge Unit n ↦ S) δ
        (fun _ ↦ ContinuousLinearMap.id ℂ S) (fun _ ↦ ContinuousLinearMap.id ℂ S) ()
        ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id (n - 1) le_rfl (fun _ ↦ ⊤),
      -- K4: the idle hop with θ = 1
      (∀ (e : HopEdge Unit n) (j : Fin n), e.src = clockPathWord () j .idle → ∀ v : S,
        (blockOp (F := fun _ : W ↦ S) e.src e.tgt (ContinuousLinearMap.id ℂ S)
          (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ v))))
            (clockPathWord () (finRotate n j) .idle) =
          (c.idle (finRotate n j)).symm
            ((if (j : ℕ) + 1 = n then (1 : ℂ) else 1) • ((1 : ℂ) ⊗ₜ v))) ∧
      -- K5: the program on the final head, with equal blocks K
      (∀ j v v', ⟪c.kernelVec 1 1 j v', blockDiag κ (c.kernelVec 1 1 j v)⟫_ℂ = ⟪(v' : S), K v⟫_ℂ) ∧
      -- K6: the rotation, with θ = 1 and spin shift Sh
      (∃ U : PiLp 2 (fun _ : W ↦ S) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : W ↦ S), ∀ j (v : S),
        U (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ v))) =
          PiLp.single 2 (clockPathWord () (finRotate n j) .idle)
            ((c.idle (finRotate n j)).symm
              ((if (j : ℕ) + 1 = n then (1 : ℂ) else 1) • ((1 : ℂ) ⊗ₜ Sh v)))) := by
  classical
  intro W Z κ
  let c := chart (S := S) hn δ
  refine ⟨c, ?_, ?_, ?_⟩
  · intro e j hs v
    rw [blockOp_apply, hop_tgt hn e j hs, PiLp.single_eq_same]
    simp only [ContinuousLinearMap.id_apply, hs, PiLp.single_eq_same, ite_self, one_smul]
    rfl
  · intro j v v'
    let k : Fin (n - 1) := ⟨n - 2, by omega⟩
    let a : ℝ := Z ^ (-(1 / 2 : ℝ))
    have hZ : 0 < Z := by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) (sq_nonneg δ))
    have hz : (1 + ((n : ℝ) + (↑(n - 1) : ℝ)) * δ ^ 2) = Z := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      dsimp [Z]
      ring
    let w : W := clockPathWord () j (.branch k)
    have hκ : κ w = ((Z / δ ^ 2 : ℝ) : ℂ) • K := ite_eq_left ⟨j, k, by dsimp [k]; omega, rfl⟩
    have hvec (s : ↥(⨅ _ : Fin (n - 1), (⊤ : Submodule ℂ S))) :
        c.kernelVec 1 1 j s w = ((a : ℂ) * δ) • (s : S) := by
      change c.kernelVec 1 1 j s (clockPathWord () j (.branch (Fin.castLE le_rfl k))) = _
      rw [c.kernelVec_apply_branch, hz]
      change _ • branchIso.symm _ = _
      simp [branchIso_symm_apply, a]
    rw [PiLp.inner_apply, Finset.sum_eq_single w, blockDiag_apply, hκ, hvec, hvec]
    · have ha : a * a = Z⁻¹ := Real.rpow_neg_half_mul_self hZ.le
      have hδZ : (δ ^ 2 : ℝ) ≠ 0 := pow_ne_zero _ hδ.ne'
      have hscalar : (a * δ) * (Z / δ ^ 2) * (a * δ) = 1 := by
        calc
          _ = (a * a) * Z * (δ ^ 2 / δ ^ 2) := by ring
          _ = _ := by rw [ha, inv_mul_cancel₀ hZ.ne', div_self hδZ, one_mul]
      simp only [smul_apply, map_smul, smul_smul, inner_smul_left,
        inner_smul_right, ← Complex.ofReal_mul, Complex.conj_ofReal, ← mul_assoc,
        hscalar, Complex.ofReal_one, one_mul]
    · intro u _ hu
      rw [blockDiag_apply]
      by_cases hp : ∃ (j' : Fin n) (l : Fin (n - 1)),
          l.val + 2 = n ∧ u = clockPathWord () j' (.branch l)
      · obtain ⟨j', l, hl, rfl⟩ := hp
        have hne : j' ≠ j := fun he ↦ hu (by
          have hkl : l = k := Fin.ext (by dsimp [k]; omega)
          simp [he, hkl, w])
        rw [c.kernelVec_apply_of_ne 1 1 hne, inner_zero_left]
      · have hk₀ : κ u = 0 := ite_eq_right hp
        rw [hk₀, zero_apply, inner_zero_right]
    · simp
  · let rot : W ≃ W := Equiv.arrowCongr (finRotate n) (Equiv.refl _)
    let U : PiLp 2 (fun _ : W ↦ S) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : W ↦ S) :=
      (LinearIsometryEquiv.piLpCongrRight 2 (fun _ : W ↦ Sh)).trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ S rot)
    have hrot (j : Fin n) :
        rot (clockPathWord () j .idle) = clockPathWord () (finRotate n j) .idle := by
      funext t
      change clockPathWord () j .idle ((finRotate n).symm t) = _
      simp only [clockPathWord_idle_apply, Equiv.symm_apply_eq]
    refine ⟨U, fun j v ↦ ?_⟩
    simp only [U, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_single,
      LinearIsometryEquiv.piLpCongrLeft_single, hrot, ite_self, one_smul]
    simp [c, chart]

end

end CftAnyons.UnitClock
