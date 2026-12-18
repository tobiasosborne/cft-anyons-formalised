/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.ForMathlib.FinRotate
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The comparison operator of a unit-only chart

A chart of the unit-only code that satisfies the idle hop K4 and the program identity K5 of
`module: unit-clock-code` has idle coordinates `v ↦ V v` with one unitary `V` of the spin space,
equal on all sites, and `V` commutes with the program `K`. So the comparison operator
`D' e^{-tK} D'†` of `module: selector-assembly` is `D e^{-tK} D†` for the plain coherent idle
embedding `D`.

This is a part of `module: selector-unit-limit`, step ⟨1⟩2.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace
open scoped TensorProduct InnerProductSpace InnerProduct

namespace CftAnyons.UnitClock

noncomputable section

variable {r : ℕ}

private theorem rotate_add (j t : Fin (r + 2)) :
    finRotate (r + 2) (j + t) = j + finRotate (r + 2) t := by
  simp [finRotate_apply, add_assoc]

/-- The two kinds of branch moves: out of the idle word, and one step along the branch. -/
private abbrev BranchStep (r : ℕ) := Unit ⊕ Fin r

private def bSource : BranchStep r → ClockStep (r + 2)
  | .inl _ => .idle
  | .inr k => .branch k.castSucc

private def bTarget : BranchStep r → ClockStep (r + 2)
  | .inl _ => .branch ⟨0, by omega⟩
  | .inr k => .branch k.succ

private def bOffset : BranchStep r → Fin (r + 2)
  | .inl _ => 0
  | .inr k => k.succ.castSucc

private def bPair : BranchStep r → ClockLetter Unit (r + 2) × ClockLetter Unit (r + 2)
  | .inl _ => (.P (), .G () 1 (by omega) (by omega))
  | .inr k =>
      (.D () (k.val + 1) (by omega) (by have := k.isLt; omega),
        .G () (k.val + 2) (by omega) (by have := k.isLt; omega))

/-- The branch move at site `j`. -/
private def branchEdge (j : Fin (r + 2)) (s : BranchStep r) : MoveEdge Unit (r + 2) := by
  refine ⟨⟨clockPathWord () j (bSource s), j + bOffset s, bPair s⟩, ?_⟩
  change ClockLetter.Move (clockPathWord () j _ (j + bOffset s),
    clockPathWord () j _ (finRotate _ (j + bOffset s))) _
  have hn (t : Fin (r + 2)) (ht : t.val + 1 < r + 2) :
      (finRotate _ t).val = t.val + 1 := by rw [val_finRotate, Nat.mod_eq_of_lt ht]
  rw [rotate_add, clockPathWord_add, clockPathWord_add]
  rcases s with _ | k
  · simpa [bSource, bOffset, bPair, clockPathWord] using
      (ClockLetter.Move.b0r_pg () (by omega : 2 ≤ r + 2))
  · have hk := k.isLt
    have hr := hn (k.succ.castSucc : Fin (r + 2)) (by simp)
    simp only [bSource, bOffset, bPair, clockPathWord, sub_zero, hr,
      Fin.val_castSucc, Fin.val_succ]
    simpa using (ClockLetter.Move.gr_dg (n := r + 2) () (i := k.val + 1) (by omega) (by omega))

private theorem branchEdge_src (j : Fin (r + 2)) (s : BranchStep r) :
    (branchEdge j s).src = clockPathWord () j (bSource s) := rfl

private theorem branchEdge_tgt (j : Fin (r + 2)) (s : BranchStep r) :
    (branchEdge j s).tgt = clockPathWord () j (bTarget s) := by
  funext t
  change replacePair (clockPathWord () j (bSource s)) (j + bOffset s) (bPair s) t = _
  rw [show t = j + (t - j) from (add_sub_cancel j t).symm]
  generalize t - j = d
  simp only [replacePair, Function.update_apply, rotate_add, add_right_inj, clockPathWord_add]
  generalize hd : d.val = a
  have ha : a < r + 2 := hd ▸ d.isLt
  have hn (b : Fin (r + 2)) (hb : b.val + 1 < r + 2) :
      (finRotate _ b).val = b.val + 1 := by rw [val_finRotate, Nat.mod_eq_of_lt hb]
  rcases s with _ | k
  all_goals simp only [bSource, bOffset, bTarget, bPair, clockPathWord, sub_zero,
    Fin.ext_iff, hd, Fin.val_zero, Fin.val_succ, Fin.val_castSucc]
  · rw [hn _ (by simp)]
    norm_num
    repeat' first | rfl | omega | split
  · have hk := k.isLt
    rw [hn _ (by simp)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    repeat' first | rfl | omega | split
    congr 1; omega

private theorem branchEdge_weight_inl (δ : ℝ) (j : Fin (r + 2)) :
    (branchEdge j (.inl ())).weight δ = δ := by
  simp only [MoveEdge.weight, branchEdge, bSource, bOffset, add_zero]
  rw [clockPathWord_idle_apply]
  simp

private theorem branchEdge_weight_inr (δ : ℝ) (j : Fin (r + 2)) (k : Fin r) :
    (branchEdge j (.inr k)).weight δ = 1 := by
  have hk := k.isLt
  have h : clockPathWord () j (bSource (.inr k)) (j + bOffset (.inr k)) =
      .G () (k.val + 1) (by omega) (by omega) := by
    rw [clockPathWord_add]
    simp [bSource, bOffset, clockPathWord]
  simp only [MoveEdge.weight, branchEdge]
  rw [h]

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [CompleteSpace S] {δ : ℝ}

omit [FiniteDimensional ℂ S] [CompleteSpace S] in
/-- Step ⟨2⟩1: the idle hop K4 makes all idle coordinates `v ↦ (c.idle j)⁻¹ (1 ⊗ v)` equal to
one unitary. -/
private theorem exists_idle_symm_eq
    (c : ClockPathChart (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S)
      (M := fun _ : MoveEdge Unit (r + 2) ↦ S) δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
      (fun _ ↦ ContinuousLinearMap.id ℂ S) () ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id
      (r + 2 - 1) le_rfl (fun _ ↦ ⊤))
    (hK4 : ∀ (e : HopEdge Unit (r + 2)) (j : Fin (r + 2)), e.src = clockPathWord () j .idle →
      ∀ v : S,
      (blockOp (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S) e.src e.tgt
        (ContinuousLinearMap.id ℂ S)
        (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ v))))
          (clockPathWord () (finRotate (r + 2) j) .idle) =
        (c.idle (finRotate (r + 2) j)).symm
          ((if (j : ℕ) + 1 = r + 2 then (1 : ℂ) else 1) • ((1 : ℂ) ⊗ₜ v))) :
    ∃ U : S ≃ₗᵢ[ℂ] S, ∀ j v, (c.idle j).symm ((1 : ℂ) ⊗ₜ v) = U v := by
  have hstep (j : Fin (r + 2)) (v : S) :
      (c.idle (finRotate (r + 2) j)).symm ((1 : ℂ) ⊗ₜ v) = (c.idle j).symm ((1 : ℂ) ⊗ₜ v) := by
    have hne : finRotate (r + 2) j ≠ j := by
      rw [finRotate_apply]
      intro h
      simp at h
    let e : HopEdge Unit (r + 2) :=
      ⟨(clockPathWord () j .idle, j, ()), by simp [clockPathWord_idle_apply],
        by simp [clockPathWord_idle_apply]⟩
    have hsrc : e.src = clockPathWord () j .idle := rfl
    have htgt : e.tgt = clockPathWord () (finRotate (r + 2) j) .idle :=
      replacePair_clockPathWord_idle (by omega) () j
    have h := hK4 e j rfl v
    rw [blockOp_apply, htgt] at h
    simpa [hsrc] using h.symm
  let U : S ≃ₗᵢ[ℂ] S := (TensorProduct.lidIsometry ℂ S).symm.trans (c.idle 0).symm
  refine ⟨U, fun j v ↦ ?_⟩
  have key : ∀ i (hi : i < r + 2),
      (c.idle ⟨i, hi⟩).symm ((1 : ℂ) ⊗ₜ v) = (c.idle 0).symm ((1 : ℂ) ⊗ₜ v) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hr : (⟨i + 1, hi⟩ : Fin (r + 2)) = finRotate (r + 2) ⟨i, by omega⟩ := by
        ext; rw [val_finRotate, Nat.mod_eq_of_lt hi]
      rw [hr, hstep, ih]
  exact key j.val j.isLt

omit [FiniteDimensional ℂ S] [CompleteSpace S] in
/-- Step ⟨2⟩2: the branch rows force every branch coordinate to agree with the idle one. -/
private theorem branch_apply (hδ : 0 < δ)
    (c : ClockPathChart (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S)
      (M := fun _ : MoveEdge Unit (r + 2) ↦ S) δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
      (fun _ ↦ ContinuousLinearMap.id ℂ S) () ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id
      (r + 2 - 1) le_rfl (fun _ ↦ ⊤)) (U : S ≃ₗᵢ[ℂ] S)
    (hU : ∀ j v, (c.idle j).symm ((1 : ℂ) ⊗ₜ v) = U v) (j : Fin (r + 2)) (k : Fin (r + 1))
    (v : S) : (c.branch j k (U v) : ℂ ⊗[ℂ] S) = (1 : ℂ) ⊗ₜ v := by
  have hidle : c.idle j (U v) = (1 : ℂ) ⊗ₜ v := by
    rw [← hU j v, LinearIsometryEquiv.apply_symm_apply]
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  induction k using Fin.induction with
  | zero =>
    let e := branchEdge j (.inl ())
    have h₁ : e.src = clockPathWord () j .idle := rfl
    have h₂ : e.tgt = clockPathWord () j (.branch (Fin.castLE le_rfl (0 : Fin (r + 1)))) := by
      rw [branchEdge_tgt]
      simp only [bTarget, Fin.castLE_rfl, id]
      rfl
    let x : PiLp 2 (fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S) :=
      PiLp.single 2 (clockPathWord () j .idle) (U v) +
        PiLp.single 2 (clockPathWord () j (.branch (Fin.castLE le_rfl (0 : Fin (r + 1)))))
          ((δ : ℂ) • U v)
    have hne : clockPathWord () j (.branch (Fin.castLE le_rfl (0 : Fin (r + 1)))) ≠
        clockPathWord () j (.idle : ClockStep (r + 2)) := by
      simp [clockPathWord_inj]
    have hx₁ : x (clockPathWord () j .idle) = U v := by simp [x, clockPathWord_inj]
    have hx₂ : x (clockPathWord () j (.branch (Fin.castLE le_rfl (0 : Fin (r + 1))))) =
        (δ : ℂ) • U v := by
      simp [x, clockPathWord_inj]
    have hrow := c.row_branch j (0 : Fin (r + 1)) rfl e h₁ h₂ x
    have hl : moveRow δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
        (fun _ ↦ ContinuousLinearMap.id ℂ S) e x = 0 := by
      simp only [moveRow, sub_apply, comp_apply, smul_apply, PiLp.proj_apply, id_apply]
      rw [h₁, h₂, hx₁, hx₂, show e.weight δ = δ from branchEdge_weight_inl δ j, sub_self]
    rw [hl, norm_zero, hx₁, hx₂, hidle, LinearIsometryEquiv.map_smul, Submodule.coe_smul,
      ← smul_sub] at hrow
    have := (smul_eq_zero.mp (norm_eq_zero.mp hrow.symm)).resolve_left hδ0
    exact sub_eq_zero.mp this
  | succ k ih =>
    let e := branchEdge j (.inr k)
    have h₁ : e.src = clockPathWord () j (.branch (Fin.castLE le_rfl k.castSucc)) := by
      rw [branchEdge_src]
      simp only [bSource, Fin.castLE_rfl, id]
    have h₂ : e.tgt = clockPathWord () j (.branch (Fin.castLE le_rfl k.succ)) := by
      rw [branchEdge_tgt]
      simp only [bTarget, Fin.castLE_rfl, id]
    let x : PiLp 2 (fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S) :=
      PiLp.single 2 (clockPathWord () j (.branch (Fin.castLE le_rfl k.castSucc))) (U v) +
        PiLp.single 2 (clockPathWord () j (.branch (Fin.castLE le_rfl k.succ))) (U v)
    have hne : clockPathWord () j (.branch (Fin.castLE le_rfl k.succ)) ≠
        clockPathWord () j (.branch (Fin.castLE le_rfl k.castSucc) : ClockStep (r + 2)) := by
      simp only [ne_eq, clockPathWord_inj, true_and, ClockStep.branch.injEq, Fin.castLE_rfl, id]
      exact (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne'
    have hcs : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ : k.castSucc < k.succ).ne
    have hx₁ : x (clockPathWord () j (.branch (Fin.castLE le_rfl k.castSucc))) = U v := by
      simp [x, clockPathWord_inj, hcs]
    have hx₂ : x (clockPathWord () j (.branch (Fin.castLE le_rfl k.succ))) = U v := by
      simp [x, clockPathWord_inj, hcs.symm]
    have hrow := c.row_extend j k.castSucc k.succ (by simp) e h₁ h₂ x
    have hl : moveRow δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
        (fun _ ↦ ContinuousLinearMap.id ℂ S) e x = 0 := by
      simp only [moveRow, sub_apply, comp_apply, smul_apply, PiLp.proj_apply, id_apply]
      rw [h₁, h₂, hx₁, hx₂, show e.weight δ = 1 from branchEdge_weight_inr δ j k,
        Complex.ofReal_one, one_smul, sub_self]
    rw [hl, norm_zero, hx₁, hx₂, ih] at hrow
    exact sub_eq_zero.mp (norm_eq_zero.mp hrow.symm)

omit [FiniteDimensional ℂ S] [CompleteSpace S] in
/-- Step ⟨2⟩3: the program identity K5 says `V† K V = K` for the idle coordinates `V`. -/
private theorem inner_apply_apply (hδ : 0 < δ)
    (c : ClockPathChart (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S)
      (M := fun _ : MoveEdge Unit (r + 2) ↦ S) δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
      (fun _ ↦ ContinuousLinearMap.id ℂ S) () ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id
      (r + 2 - 1) le_rfl (fun _ ↦ ⊤)) (U : S ≃ₗᵢ[ℂ] S)
    (hU : ∀ j v, (c.idle j).symm ((1 : ℂ) ⊗ₜ v) = U v) (K : S →L[ℂ] S)
    (κ : (Fin (r + 2) → ClockLetter Unit (r + 2)) → (S →L[ℂ] S))
    (hκ₁ : ∀ j (k : Fin (r + 2 - 1)), k.val + 2 = r + 2 →
      κ (clockPathWord () j (.branch k)) =
        (((1 + (2 * ((r + 2 : ℕ) : ℝ) - 1) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) • K)
    (hκ₀ : ∀ w, (∀ j (k : Fin (r + 2 - 1)), k.val + 2 = r + 2 →
      w ≠ clockPathWord () j (.branch k)) → κ w = 0)
    (hK5 : ∀ j v v', ⟪c.kernelVec 1 1 j v',
      blockDiag (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S) κ
        (c.kernelVec 1 1 j v)⟫_ℂ = ⟪(v' : S), K v⟫_ℂ)
    (v v' : S) : ⟪U v', K (U v)⟫_ℂ = ⟪v', K v⟫_ℂ := by
  have hmem (x : S) : x ∈ ⨅ _ : Fin (r + 2 - 1), (⊤ : Submodule ℂ S) := by simp
  let kl : Fin (r + 1) := Fin.last r
  let ws := clockPathWord () (0 : Fin (r + 2)) (.branch (Fin.castLE le_rfl kl))
  let Zk : ℝ := 1 + (((r + 2 : ℕ) : ℝ) + ((r + 2 - 1 : ℕ) : ℝ)) * δ ^ 2
  let a : ℂ := ((Zk ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * δ
  -- the final branch component of a kernel vector
  have hbr (x : S) : c.kernelVec 1 1 0 ⟨x, hmem x⟩ ws = a • U x := by
    rw [ClockPathChart.kernelVec_apply_branch]
    congr 1
    rw [LinearIsometryEquiv.symm_apply_eq]
    ext1
    rw [branch_apply hδ c U hU]
    simp
  have hZ : Zk = 1 + (2 * ((r + 2 : ℕ) : ℝ) - 1) * δ ^ 2 := by
    simp only [Zk]; push_cast; ring
  -- the program meets only the final branch word
  have hB (x : S) : blockDiag (F := fun _ : (Fin (r + 2) → ClockLetter Unit (r + 2)) ↦ S) κ
      (c.kernelVec 1 1 0 ⟨x, hmem x⟩) =
        PiLp.single 2 ws ((((Zk / δ ^ 2 : ℝ) : ℂ)) • K (a • U x)) := by
    ext w
    rw [blockDiag_apply]
    by_cases hw : w = ws
    · subst hw
      rw [hκ₁ 0 (Fin.castLE le_rfl kl) (by simp [kl]), hbr, hZ]
      simp only [PiLp.single_apply, ↓reduceIte, smul_apply]
    · simp only [PiLp.single_apply, hw, ↓reduceIte]
      by_cases hP : ∃ (j : Fin (r + 2)) (k : Fin (r + 2 - 1)), k.val + 2 = r + 2 ∧
          w = clockPathWord () j (.branch k)
      · obtain ⟨j, k, hk, rfl⟩ := hP
        by_cases hj : j = 0
        · subst hj
          exact absurd (by
            simp only [ws, Fin.castLE_rfl, id, kl]
            congr 2
            ext; simp; omega) hw
        · rw [ClockPathChart.kernelVec_apply_of_ne _ _ _ hj, map_zero]
      · push Not at hP
        rw [hκ₀ w fun j k hk h ↦ hP j k hk h, zero_apply]
  have h := hK5 0 ⟨v, hmem v⟩ ⟨v', hmem v'⟩
  rw [hB, PiLp.inner_single_right, hbr] at h
  rw [← h, inner_smul_left, map_smul, inner_smul_right, inner_smul_right]
  have hZ0 : 0 < Zk := by
    have : (0 : ℝ) ≤ 2 * ((r + 2 : ℕ) : ℝ) - 1 := by
      push_cast; linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)]
    rw [hZ]; linarith [mul_nonneg this (sq_nonneg δ)]
  have hpow : (Zk ^ (-(1 / 2 : ℝ))) ^ 2 = Zk⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]
    norm_num [Real.rpow_neg_one]
  have hscal : (starRingEnd ℂ) a * (((Zk / δ ^ 2 : ℝ) : ℂ) * a) = 1 := by
    simp only [a, map_mul, Complex.conj_ofReal]
    have : (Zk ^ (-(1 / 2 : ℝ))) ^ 2 * δ ^ 2 * (Zk / δ ^ 2) = 1 := by
      rw [hpow]; field_simp
    calc _ = (((Zk ^ (-(1 / 2 : ℝ))) ^ 2 * δ ^ 2 * (Zk / δ ^ 2) : ℝ) : ℂ) := by
          push_cast; ring
      _ = 1 := by rw [this]; simp
  linear_combination (-⟪U v', K (U v)⟫_ℂ) * hscal

/-- `module: selector-unit-limit`, step ⟨1⟩2: for a unit-only chart with the idle hop K4 and the
program identity K5, the comparison operator of `module: selector-assembly` is
`D e^{-tK} D†` for the coherent idle embedding `D v = n^{-1/2} ∑_j |idle_j, v⟩`. -/
theorem comparison_eq {n : ℕ} (hn : 2 ≤ n) (hδ : 0 < δ) (K : S →L[ℂ] S)
    (c : ClockPathChart (F := fun _ : (Fin n → ClockLetter Unit n) ↦ S)
      (M := fun _ : MoveEdge Unit n ↦ S) δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
      (fun _ ↦ ContinuousLinearMap.id ℂ S) () ℂ ℂ ℂ S LinearIsometry.id LinearIsometry.id
      (n - 1) le_rfl (fun _ ↦ ⊤))
    (hK4 : ∀ (e : HopEdge Unit n) (j : Fin n), e.src = clockPathWord () j .idle → ∀ v : S,
      (blockOp (F := fun _ : (Fin n → ClockLetter Unit n) ↦ S) e.src e.tgt
        (ContinuousLinearMap.id ℂ S)
        (PiLp.single 2 (clockPathWord () j .idle) ((c.idle j).symm ((1 : ℂ) ⊗ₜ v))))
          (clockPathWord () (finRotate n j) .idle) =
        (c.idle (finRotate n j)).symm
          ((if (j : ℕ) + 1 = n then (1 : ℂ) else 1) • ((1 : ℂ) ⊗ₜ v)))
    (κ : (Fin n → ClockLetter Unit n) → (S →L[ℂ] S))
    (hκ₁ : ∀ j (k : Fin (n - 1)), k.val + 2 = n →
      κ (clockPathWord () j (.branch k)) = (((1 + (2 * n - 1 : ℝ) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) • K)
    (hκ₀ : ∀ w, (∀ j (k : Fin (n - 1)), k.val + 2 = n → w ≠ clockPathWord () j (.branch k)) →
      κ w = 0)
    (hK5 : ∀ j v v', ⟪c.kernelVec 1 1 j v',
      blockDiag (F := fun _ : (Fin n → ClockLetter Unit n) ↦ S) κ (c.kernelVec 1 1 j v)⟫_ℂ =
        ⟪(v' : S), K v⟫_ℂ)
    (t : ℝ) :
    let J := (⨅ _ : Fin (n - 1), (⊤ : Submodule ℂ S)).subtypeL
    let D := ∑ j : Fin n, (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      ((PiLp.continuousLinearEquiv 2 ℂ
        (fun _ : (Fin n → ClockLetter Unit n) ↦ S)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℂ (fun _ : (Fin n → ClockLetter Unit n) ↦ S)
          (clockPathWord () j .idle))
    (c.idleEmbedding 1 1 ∘L J†) ∘L exp (-t • K) ∘L (c.idleEmbedding 1 1 ∘L J†)† =
      D ∘L exp (-t • K) ∘L D† := by
  intro J D
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  obtain ⟨U, hU⟩ := exists_idle_symm_eq c hK4
  have hUK := inner_apply_apply hδ c U hU K κ (fun j k hk ↦ by rw [hκ₁ j k hk])
    hκ₀ hK5
  let V : S →L[ℂ] S := U.toLinearIsometry.toContinuousLinearMap
  have hVadj : V† = U.symm.toLinearIsometry.toContinuousLinearMap := by
    refine ((eq_adjoint_iff _ _).mpr fun x y ↦ ?_).symm
    simp only [V, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hVV : V ∘L V† = 1 := by
    ext x; simp [hVadj, V]
  have hKV : V† ∘L K ∘L V = K := by
    ext1 x
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [comp_apply, comp_apply, adjoint_inner_right]
    exact hUK x y
  have hcomm : Commute V K := by
    change V ∘L K = K ∘L V
    calc V ∘L K = V ∘L (V† ∘L K ∘L V) := by rw [hKV]
      _ = (V ∘L V†) ∘L K ∘L V := by simp only [comp_assoc]
      _ = K ∘L V := by rw [hVV]; exact one_mul (K ∘L V)
  have hE : Commute V (exp (-t • K)) := (hcomm.smul_right (-t)).exp_right
  have hJ (x : S) : ((ContinuousLinearMap.adjoint J x : ↥(⨅ _ : Fin (r + 2 - 1),
      (⊤ : Submodule ℂ S))) : S) = x := by
    simp only [J, Submodule.adjoint_subtypeL]
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  have hD : c.idleEmbedding 1 1 ∘L J† = D ∘L V := by
    ext1 x
    rw [comp_apply, ClockPathChart.idleEmbedding_apply, comp_apply]
    simp only [D, hJ, hU, one_pow, mul_one, sum_apply, smul_apply, comp_apply]
    rfl
  rw [hD, adjoint_comp]
  have h1 : V ∘L exp (-t • K) ∘L V† = exp (-t • K) := by
    rw [← comp_assoc, show V ∘L exp (-t • K) = exp (-t • K) ∘L V from hE, comp_assoc, hVV]
    exact mul_one _
  calc (D ∘L V) ∘L exp (-t • K) ∘L (V† ∘L D†) = D ∘L (V ∘L exp (-t • K) ∘L V†) ∘L D† := by
        simp only [comp_assoc]
    _ = _ := by rw [h1]

end

end CftAnyons.UnitClock
