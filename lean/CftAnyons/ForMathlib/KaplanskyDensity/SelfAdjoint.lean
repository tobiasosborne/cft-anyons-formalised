/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.StrongDensity
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.StarSubalgebra

/-! # Kaplansky density for self-adjoint operators -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

private theorem inner_sq (D : 𝓑) (hs : IsSelfAdjoint D) (v : H) :
    ⟪v, D (D v)⟫_ℂ = (‖D v‖ : ℂ) ^ 2 := by
  rw [← adjoint_inner_left, ← star_eq_adjoint, hs.star_eq, inner_self_eq_norm_sq_to_K]
  norm_cast

private theorem exists_inverse_one_add_sq (A : StarSubalgebra ℂ 𝓑)
    (hA : IsClosed (A : Set 𝓑)) (D : 𝓑) (hD : IsSelfAdjoint D) :
    ∃ G : 𝓑, (D ∈ A → G ∈ A) ∧ IsSelfAdjoint G ∧ Commute D G ∧
      (1 + D * D) * G = 1 ∧ G * (1 + D * D) = 1 := by
  let c : ℝ := (1 + ‖D‖ ^ 2)⁻¹
  let r := c * ‖D‖ ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrc : r + c = 1 := by dsimp [r, c]; field_simp; ring
  let Q : 𝓑 := r • (1 : 𝓑) - c • (D * D)
  have hQ : ‖Q‖ < 1 := by
    refine lt_of_le_of_lt (Q.opNorm_le_bound hr fun v ↦ ?_) (by linarith)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
    change ‖r • v - c • D (D v)‖ ^ 2 ≤ _
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sq D hD,
      norm_smul, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hr]
    simp only [RCLike.smul_re, ← Complex.ofReal_pow]
    have h := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm (D v)) 2
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg c)
    have h'' : 0 ≤ r * c * ‖D v‖ ^ 2 := by positivity
    dsimp [r] at h' h'' ⊢
    nlinarith
  let G : 𝓑 := c • ∑' m : ℕ, Q ^ m
  have hQsa : IsSelfAdjoint Q :=
    ((IsSelfAdjoint.all r).smul (IsSelfAdjoint.one (R := 𝓑))).sub
      ((IsSelfAdjoint.all c).smul (by simpa only [pow_two] using hD.pow 2))
  have hDQ : Commute D Q :=
    ((Commute.one_right D).smul_right r).sub_right (((Commute.refl D).mul_right
      (Commute.refl D)).smul_right c)
  have hEq : 1 - Q = c • (1 + D * D) := by
    dsimp [Q]
    rw [show (1 : 𝓑) - (r • (1 : 𝓑) - c • (D * D)) =
      (1 - r • (1 : 𝓑)) + c • (D * D) by abel, smul_add]
    have he : (1 : 𝓑) - r • (1 : 𝓑) = c • (1 : 𝓑) := by
      calc
        _ = (1 - r : ℝ) • (1 : 𝓑) := by rw [sub_smul, one_smul]
        _ = _ := by rw [show (1 : ℝ) - r = c by linarith]
    rw [he]
  refine ⟨G, ?_, (IsSelfAdjoint.all c).smul (IsSelfAdjoint.tsum fun n ↦ hQsa.pow n),
    (Commute.tsum_right D fun n : ℕ ↦ hDQ.pow_right n).smul_right c, ?_, ?_⟩
  · intro hm
    have hmQ : Q ∈ A := sub_mem (A.toSubalgebra.smul_mem (one_mem A) (r : ℂ))
      (A.toSubalgebra.smul_mem (mul_mem hm hm) (c : ℂ))
    exact A.toSubalgebra.smul_mem (tsum_mem (s := A.toSubalgebra.toAddSubmonoid) hA
      fun n ↦ pow_mem hmQ n) (c : ℂ)
  · rw [show (1 + D * D) * G = (1 - Q) * (∑' m : ℕ, Q ^ m) by
      rw [hEq, smul_mul_assoc, mul_smul_comm]]
    exact mul_neg_geom_series Q hQ
  · rw [show G * (1 + D * D) = (∑' m : ℕ, Q ^ m) * (1 - Q) by
      rw [hEq, mul_smul_comm, smul_mul_assoc]]
    exact geom_series_mul_neg Q hQ

omit [CompleteSpace H] in
private theorem norm_le_one_of_mul_eq_one {D G : 𝓑} (h : D * G = 1)
    (hD : ∀ v, ‖v‖ ≤ ‖D v‖) : ‖G‖ ≤ 1 :=
  G.opNorm_le_bound zero_le_one fun v ↦ by
    simpa [← mul_apply_eq_comp, h] using hD (G v)

private theorem norm_le_one_of_add_sq_mul_eq_one (D G : 𝓑) (hD : IsSelfAdjoint D)
    (h : (1 + D * D) * G = 1) : ‖G‖ ≤ 1 := by
  apply norm_le_one_of_mul_eq_one h
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change _ ≤ ‖v + D (D v)‖ ^ 2
  rw [norm_add_sq (𝕜 := ℂ), inner_sq D hD]
  rw [show RCLike.re ((‖D v‖ : ℂ) ^ 2) = ‖D v‖ ^ 2 from
    RCLike.re_ofReal_pow _ _]
  linarith [sq_nonneg ‖D v‖, sq_nonneg ‖D (D v)‖]

private theorem norm_two_smul_mul_le (D G : 𝓑) (hD : IsSelfAdjoint D)
    (h : (1 + D * D) * G = 1) : ‖(2 : ℝ) • (D * G)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  have hv : v = G v + D (D (G v)) := by
    simpa only [mul_apply_eq_comp, add_apply, one_apply_eq_self] using
      (DFunLike.congr_fun h v).symm
  have he : ‖G v + D (D (G v))‖ ^ 2 - 4 * ‖D (G v)‖ ^ 2 =
      ‖G v - D (D (G v))‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), inner_sq D hD]
    rw [show RCLike.re ((‖D (G v)‖ : ℂ) ^ 2) = ‖D (G v)‖ ^ 2 from
      RCLike.re_ofReal_pow _ _]
    ring
  rw [one_mul, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_apply_eq_comp]
  apply (sq_le_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [← hv] at he
  nlinarith [sq_nonneg ‖G v - D (D (G v))‖]

private theorem resolvent (D G : 𝓑) (hD : IsSelfAdjoint D) (hDG : Commute D G)
    (hl : (1 + D * D) * G = 1)
    (z : ℂ) (hz : z * z = -1) (hzr : z.re = 0) (hzn : ‖z‖ = 1) :
    (D + z • (1 : 𝓑)) * ((D - z • (1 : 𝓑)) * G) = 1 ∧
      ((D - z • (1 : 𝓑)) * G) * (D + z • (1 : 𝓑)) = 1 ∧
      ‖(D - z • (1 : 𝓑)) * G‖ ≤ 1 := by
  have hprod : (D + z • (1 : 𝓑)) * (D - z • (1 : 𝓑)) = 1 + D * D := by
    rw [mul_sub, add_mul, smul_mul_assoc, one_mul, mul_smul_comm, add_mul,
      mul_one, smul_mul_assoc, one_mul, smul_add, smul_smul, hz, neg_one_smul]
    abel
  have hcomm : Commute (D + z • (1 : 𝓑)) (D - z • (1 : 𝓑)) :=
    ((Commute.refl D).sub_right ((Commute.one_right D).smul_right z)).add_left
      (((Commute.one_left D).sub_right ((Commute.refl (1 : 𝓑)).smul_right z)).smul_left z)
  have hcommG : Commute (D + z • (1 : 𝓑)) G :=
    hDG.add_left ((Commute.one_left G).smul_left z)
  have hh : (D + z • (1 : 𝓑)) * ((D - z • (1 : 𝓑)) * G) = 1 := by
    rw [← mul_assoc, hprod, hl]
  refine ⟨hh, ?_, norm_le_one_of_mul_eq_one hh ?_⟩
  · rw [mul_assoc, ← hcommG.eq, ← mul_assoc, ← hcomm.eq, hprod, hl]
  · intro v
    have hsym : ⟪D v, v⟫_ℂ = ⟪v, D v⟫_ℂ := by
      rw [← adjoint_inner_right, ← star_eq_adjoint, hD.star_eq]
    have him : (⟪D v, v⟫_ℂ).im = 0 := by
      have := inner_im_symm (𝕜 := ℂ) (D v) v
      rw [← hsym] at this
      change (⟪D v, v⟫_ℂ).im = -(⟪D v, v⟫_ℂ).im at this
      linarith
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change _ ≤ ‖D v + z • v‖ ^ 2
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right]
    change _ ≤ _ + 2 * (z * ⟪D v, v⟫_ℂ).re + _
    rw [Complex.mul_re, hzr, him, norm_smul, hzn]
    simp

omit [CompleteSpace H] in
private theorem resolvent_sub_bound {D S R P : 𝓑} (z : ℂ)
    (hR : R * (D + z • (1 : 𝓑)) = 1) (hP : (S + z • (1 : 𝓑)) * P = 1)
    (hRn : ‖R‖ ≤ 1) (v : H) :
    ‖R v - P v‖ ≤ ‖S (P v) - D (P v)‖ := by
  have he : R - P = R * ((S - D) * P) := by
    have hh : S - D = (S + z • (1 : 𝓑)) - (D + z • (1 : 𝓑)) := by abel
    rw [hh, sub_mul, mul_sub, hP, mul_one, ← mul_assoc, hR, one_mul]
  have := R.le_of_opNorm_le hRn ((S - D) (P v))
  calc
    _ = ‖R ((S - D) (P v))‖ := congrArg norm (DFunLike.congr_fun he v)
    _ ≤ _ := by simpa only [sub_apply, one_mul] using this

omit [CompleteSpace H] in
private theorem resolvent_add (D G : 𝓑) :
    (D - Complex.I • (1 : 𝓑)) * G + (D - (-Complex.I) • (1 : 𝓑)) * G =
      (2 : ℝ) • (D * G) := by
  rw [← add_mul, neg_smul, sub_neg_eq_add, show
    D - Complex.I • (1 : 𝓑) + (D + Complex.I • (1 : 𝓑)) = D + D by abel,
    ← two_smul ℝ D, smul_mul_assoc]

omit [CompleteSpace H] in
private theorem norm_mul_self_sub_mul_self_le (X Y : 𝓑) (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    ‖X * X - Y * Y‖ ≤ 2 * ‖X - Y‖ := by
  rw [show X * X - Y * Y = X * (X - Y) + (X - Y) * Y by noncomm_ring]
  calc
    _ ≤ ‖X * (X - Y)‖ + ‖(X - Y) * Y‖ := norm_add_le _ _
    _ ≤ ‖X‖ * ‖X - Y‖ + ‖X - Y‖ * ‖Y‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ _ := by
      simpa only [two_mul, one_mul, mul_one] using
        add_le_add (mul_le_mul_of_nonneg_right hx (norm_nonneg (X - Y)))
          (mul_le_mul_of_nonneg_left hy (norm_nonneg (X - Y)))

private theorem exists_iterate (B : Subalgebra ℂ 𝓑) (U : 𝓑) (hU : U ∈ B)
    (hu : IsSelfAdjoint U) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hUn : ‖U‖ ≤ ρ)
    (m : ℕ) :
    ∃ S : 𝓑, S ∈ B ∧ IsSelfAdjoint S ∧
      ‖S - (1 / 2 : ℝ) • (U * (1 + S * S))‖ ≤ ρ ^ (m + 1) / 2 := by
  let next (S : 𝓑) := (1 / 2 : ℝ) • (U * (1 + S * S))
  let S : ℕ → 𝓑 := Nat.rec 0 fun _ s ↦ next s
  have hs (m : ℕ) : S m ∈ B ∧ IsSelfAdjoint (S m) ∧ Commute U (S m) ∧ ‖S m‖ ≤ 1 := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      change next (S m) ∈ B ∧ IsSelfAdjoint (next (S m)) ∧ Commute U (next (S m)) ∧
        ‖next (S m)‖ ≤ 1
      obtain ⟨hm, hsa, hc, hn⟩ := ih
      have hc' : Commute U (1 + S m * S m) :=
        (Commute.one_right U).add_right (hc.mul_right hc)
      have hnext : IsSelfAdjoint (1 + S m * S m) :=
        (IsSelfAdjoint.one (R := 𝓑)).add (by simpa only [pow_two] using hsa.pow 2)
      refine ⟨?_,
        (IsSelfAdjoint.all (1 / 2 : ℝ)).smul ((hu.commute_iff hnext).mp hc'),
        ((Commute.refl U).mul_right hc').smul_right _, ?_⟩
      · change ((1 / 2 : ℝ) : ℂ) • (U * (1 + S m * S m)) ∈ B
        exact B.smul_mem (mul_mem hU (add_mem (one_mem B) (mul_mem hm hm))) _
      have hpr : ‖1 + S m * S m‖ ≤ 1 + 1 := (norm_add_le _ _).trans
        (add_le_add (norm_id_le (𝕜 := ℂ) (E := H))
          ((norm_mul_le _ _).trans (by
            simpa using mul_le_mul hn hn (norm_nonneg _) zero_le_one)))
      calc
        ‖next (S m)‖ = (1 / 2 : ℝ) * ‖U * (1 + S m * S m)‖ := by
          simp [next, norm_smul]
        _ ≤ (1 / 2 : ℝ) * (ρ * (1 + 1)) := by
          gcongr; exact (norm_mul_le _ _).trans
            (mul_le_mul hUn hpr (norm_nonneg _) hρ)
        _ ≤ 1 := by linarith
  have hdiff (m : ℕ) : ‖S m - next (S m)‖ ≤ ρ ^ (m + 1) / 2 := by
    induction m with
    | zero =>
      simpa [S, next, norm_smul, div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right hUn (show 0 ≤ (2 : ℝ)⁻¹ by positivity)
    | succ m ih =>
      change ‖next (S m) - next (next (S m))‖ ≤ _
      rw [show next (S m) - next (next (S m)) =
        (1 / 2 : ℝ) • (U * (S m * S m - next (S m) * next (S m))) by
          simp only [next, ← smul_sub, ← mul_sub, add_sub_add_left_eq_sub]]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsq := norm_mul_self_sub_mul_self_le (S m) (next (S m)) (hs m).2.2.2
        (hs (m + 1)).2.2.2
      calc
        _ ≤ (1 / 2 : ℝ) * (ρ * (2 * ‖S m - next (S m)‖)) := by
          gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hUn hsq (norm_nonneg _) hρ)
        _ ≤ (1 / 2 : ℝ) * (ρ * (2 * (ρ ^ (m + 1) / 2))) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  exact ⟨S m, (hs m).1, (hs m).2.1, hdiff m⟩

/-- A self-adjoint contraction in the double centralizer is approximable on a finite family
of vectors by self-adjoint contractions in the closed algebra.
`module: kaplansky-density.selfadjoint` -/
theorem exists_norm_le_one_forall_norm_sub_lt
    (A : StarSubalgebra ℂ 𝓑) (hA : IsClosed (A : Set 𝓑)) (T : 𝓑)
    (hT : T ∈ Set.centralizer (Set.centralizer (A : Set 𝓑)))
    (hsa : IsSelfAdjoint T) (h1 : ‖T‖ ≤ 1)
    {n : ℕ} (ξ : Fin n → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ A, IsSelfAdjoint a ∧ ‖a‖ ≤ 1 ∧ ∀ i, ‖T (ξ i) - a (ξ i)‖ < ε := by
  classical
  let L : ℝ := 1 + ∑ j, ‖ξ j‖
  have hL : 0 < L := by dsimp [L]; positivity
  have hξ (i : Fin n) : ‖ξ i‖ ≤ L :=
    (Finset.single_le_sum (f := fun j ↦ ‖ξ j‖) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
      (by dsimp [L]; linarith)
  obtain ⟨t, ht, ht'⟩ := exists_between (show 0 < min 1 (ε / 3 / L) by positivity)
  have ht1 : t < 1 := ht'.trans_le (min_le_left _ _)
  have htL : t * L < ε / 3 := (lt_div_iff₀ hL).mp (ht'.trans_le (min_le_right _ _))
  let ρ := 1 - t
  have hρ : 0 < ρ := sub_pos.mpr ht1
  have hρ' : ρ < 1 := by dsimp [ρ]; linarith
  let U := ρ • T
  have hUn : ‖U‖ ≤ ρ := by
    simpa [U, norm_smul, Real.norm_of_nonneg hρ.le] using
      mul_le_mul_of_nonneg_left h1 hρ.le
  let B := Subalgebra.centralizer ℂ (Set.centralizer (A : Set 𝓑))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 / L by positivity) hρ'
  have hmL : ρ ^ (m + 1) * L < ε / 3 := (lt_div_iff₀ hL).mp
    ((by simpa [pow_succ] using mul_le_mul_of_nonneg_left hρ'.le (pow_nonneg hρ.le m) :
      ρ ^ (m + 1) ≤ ρ ^ m).trans_lt hm)
  obtain ⟨S, hS, hSsa, hSr⟩ := exists_iterate B U (B.smul_mem hT (ρ : ℂ))
    ((IsSelfAdjoint.all ρ).smul hsa) hρ.le hρ'.le hUn m
  obtain ⟨G, _, _, hSG, hGl, _⟩ := exists_inverse_one_add_sq A hA S hSsa
  let F (D G : 𝓑) := (2 : ℝ) • (D * G)
  have hres : ‖F S G - U‖ ≤ ρ ^ (m + 1) := by
    rw [show F S G - U =
      (2 : ℝ) • ((S - (1 / 2 : ℝ) • (U * (1 + S * S))) * G) by
        simp only [F, sub_mul, smul_mul_assoc, mul_assoc, hGl, mul_one, smul_sub, smul_smul,
          show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (2 : ℝ) * ((ρ ^ (m + 1) / 2) * 1) := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul hSr
          (norm_le_one_of_add_sq_mul_eq_one S G hSsa hGl) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  let R (D G : 𝓑) (z : ℂ) := (D - z • (1 : 𝓑)) * G
  let ζ : Fin (n + n) → H := fun i ↦
    Sum.elim (fun j ↦ R S G Complex.I (ξ j)) (fun j ↦ R S G (-Complex.I) (ξ j))
      (finSumFinEquiv.symm i)
  obtain ⟨D, hD, hDsa, hDξ⟩ := exists_isSelfAdjoint_forall_norm_sub_lt A S hS ζ
    (show 0 < ε / 6 by positivity) hSsa
  obtain ⟨J, hJ, hJsa, hDJ, hJl, _⟩ := exists_inverse_one_add_sq A hA D hDsa
  have hD₁ := resolvent D J hDsa hDJ hJl Complex.I Complex.I_mul_I (by simp) (by simp)
  have hD₂ := resolvent D J hDsa hDJ hJl (-Complex.I) (by simp [Complex.I_mul_I])
    (by simp) (by simp)
  have hS₁ := resolvent S G hSsa hSG hGl Complex.I Complex.I_mul_I (by simp) (by simp)
  have hS₂ := resolvent S G hSsa hSG hGl (-Complex.I) (by simp [Complex.I_mul_I])
    (by simp) (by simp)
  refine ⟨F D J, A.toSubalgebra.smul_mem (mul_mem hD (hJ hD)) (2 : ℂ),
    (IsSelfAdjoint.all (2 : ℝ)).smul ((hDsa.commute_iff hJsa).mp hDJ),
    norm_two_smul_mul_le D J hDsa hJl, fun i ↦ ?_⟩
  have hvec₁ : ‖T (ξ i) - U (ξ i)‖ < ε / 3 := by
    rw [show T (ξ i) - U (ξ i) = t • T (ξ i) by
      change _ - (1 - t) • T (ξ i) = _
      rw [sub_smul, one_smul, sub_sub_cancel]]
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_le_mul_of_nonneg_left ((T.le_of_opNorm_le h1 _).trans (by simpa using hξ i))
      ht.le).trans_lt htL
  have hvec₂ : ‖U (ξ i) - F S G (ξ i)‖ < ε / 3 := by
    rw [norm_sub_rev, ← sub_apply]
    exact ((le_opNorm _ _).trans
      (mul_le_mul hres (hξ i) (norm_nonneg _) (by positivity))).trans_lt hmL
  have hvec₃ : ‖F S G (ξ i) - F D J (ξ i)‖ < ε / 3 := by
    have ha := (resolvent_sub_bound Complex.I hD₁.2.1 hS₁.1 hD₁.2.2 (ξ i)).trans_lt
      (by simpa only [ζ, Equiv.symm_apply_apply, Sum.elim_inl, R] using
        hDξ (finSumFinEquiv (Sum.inl i)))
    have hb := (resolvent_sub_bound (-Complex.I) hD₂.2.1 hS₂.1 hD₂.2.2 (ξ i)).trans_lt
      (by simpa only [ζ, Equiv.symm_apply_apply, Sum.elim_inr, R] using
        hDξ (finSumFinEquiv (Sum.inr i)))
    rw [norm_sub_rev]
    change ‖((2 : ℝ) • (D * J)) (ξ i) - ((2 : ℝ) • (S * G)) (ξ i)‖ < _
    rw [← resolvent_add, ← resolvent_add, add_apply, add_apply,
      add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith [add_lt_add ha hb])
  have htri (u v w : H) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  calc
    _ ≤ ‖T (ξ i) - U (ξ i)‖ + ‖U (ξ i) - F D J (ξ i)‖ := htri _ _ _
    _ ≤ ‖T (ξ i) - U (ξ i)‖ + (‖U (ξ i) - F S G (ξ i)‖ +
        ‖F S G (ξ i) - F D J (ξ i)‖) := add_le_add_right (htri _ _ _) _
    _ < ε := by linarith [add_lt_add hvec₁ (add_lt_add hvec₂ hvec₃)]

end CftAnyons.StarSubalgebra
