/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.HardcoreHopping

/-! # The hopping bound on the space of clock words -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ}

open Classical in
private def markSites (w : Fin n → ClockLetter Q n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (w i).IsMark

private theorem mem_markSites (w : Fin n → ClockLetter Q n) (i : Fin n) :
    i ∈ markSites w ↔ (w i).IsMark := by
  simp [markSites]

private theorem card_markSites (w : Fin n → ClockLetter Q n) :
    (markSites w).card = markCount w := by
  classical
  rw [markCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private theorem hopSrc_inj_of_site {e f : HopEdge Q n}
    (hj : e.1.2.1 = f.1.2.1) (hw : e.src = f.src) : e = f := by
  have he : e.src e.1.2.1 = .B0 e.1.2.2 := e.2.1
  have hf : f.src f.1.2.1 = .B0 f.1.2.2 := f.2.1
  have hq : e.1.2.2 = f.1.2.2 := ClockLetter.B0.inj (he.symm.trans (by rwa [hw, hj]))
  exact Subtype.ext (Prod.ext hw (Prod.ext hj hq))

private theorem hop_restore (e : HopEdge Q n) :
    replacePair e.tgt e.1.2.1 (.B0 e.1.2.2, .R) = e.src := by
  funext i
  have he : e.src e.1.2.1 = .B0 e.1.2.2 := e.2.1
  have hf : e.src (finRotate n e.1.2.1) = .R := e.2.2
  simp only [replacePair, HopEdge.tgt, Function.update_apply]
  split <;> (try split) <;> first | rfl | simp_all only

private theorem hopTgt_inj_of_site {e f : HopEdge Q n}
    (hj : e.1.2.1 = f.1.2.1) (hw : e.tgt = f.tgt) : e = f := by
  have he : e.tgt (finRotate n e.1.2.1) = .B0 e.1.2.2 := congrArg Prod.snd e.tgt_pair
  have hf : f.tgt (finRotate n f.1.2.1) = .B0 f.1.2.2 := congrArg Prod.snd f.tgt_pair
  have hq : e.1.2.2 = f.1.2.2 := ClockLetter.B0.inj (he.symm.trans (by rwa [hw, hj]))
  apply hopSrc_inj_of_site hj
  rw [← hop_restore e, hw, hj, hq, hop_restore]

private theorem hop_markSites_tgt (e : HopEdge Q n) :
    markSites e.tgt = insert (finRotate n e.1.2.1) ((markSites e.src).erase e.1.2.1) := by
  ext i
  simp only [mem_markSites, Finset.mem_insert, Finset.mem_erase, e.isMark_tgt_iff]
  by_cases hs : i = finRotate n e.1.2.1
  · subst i
    rw [Equiv.swap_apply_right]
    change (e.1.1 e.1.2.1).IsMark ↔ _
    simp [e.2.1, ClockLetter.IsMark]
  by_cases hj : i = e.1.2.1
  · subst i
    rw [Equiv.swap_apply_left]
    change (e.1.1 (finRotate n e.1.2.1)).IsMark ↔ _
    rw [e.2.2]
    simp only [ClockLetter.IsMark, hs, false_or, ne_eq, not_true_eq_false, false_and]
  rw [Equiv.swap_apply_of_ne_of_ne hj hs]
  simp only [hj, hs, ne_eq, not_false_eq_true, true_and, false_or]

private def config (w : Fin n → ClockLetter Q n) :
    Σ k : Fin (n + 1), Set.powersetCard (Fin n) (k : ℕ) := by
  have hc : (markSites w).card ≤ n := by simpa using Finset.card_le_univ (markSites w)
  exact ⟨⟨(markSites w).card, Nat.lt_succ_of_le hc⟩, ⟨markSites w, rfl⟩⟩

private theorem config_eq_iff {w : Fin n → ClockLetter Q n} {k : Fin (n + 1)}
    {A : Set.powersetCard (Fin n) (k : ℕ)} :
    config w = ⟨k, A⟩ ↔ markSites w = A.val := by
  constructor
  · exact congrArg fun c : Σ k : Fin (n + 1), Set.powersetCard (Fin n) (k : ℕ) ↦ c.2.val
  · intro he
    have hk : (config w).1 = k := Fin.ext (by
      change (markSites w).card = k.val
      rw [he]
      exact A.property)
    cases hk
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext he))

private def moveOf (e : HopEdge Q n) : Σ k : Fin (n + 1), HardcoreMove n (k : ℕ) :=
  ⟨(config e.src).1, ⟨((config e.src).2, e.1.2.1), by
    change e.1.2.1 ∈ markSites e.src ∧ finRotate n e.1.2.1 ∉ markSites e.src
    simp only [mem_markSites]
    change (e.1.1 e.1.2.1).IsMark ∧ ¬ (e.1.1 (finRotate n e.1.2.1)).IsMark
    rw [e.2.1, e.2.2]
    simp [ClockLetter.IsMark]⟩⟩

private theorem moveOf_source {e : HopEdge Q n} {k : Fin (n + 1)} {m : HardcoreMove n (k : ℕ)}
    (he : moveOf e = ⟨k, m⟩) : markSites e.src = m.source.val :=
  congrArg (fun g : Σ j : Fin (n + 1), HardcoreMove n (j : ℕ) ↦ g.2.source.val) he

private theorem moveOf_site {e : HopEdge Q n} {k : Fin (n + 1)} {m : HardcoreMove n (k : ℕ)}
    (he : moveOf e = ⟨k, m⟩) : e.1.2.1 = m.val.2 :=
  congrArg (fun g : Σ j : Fin (n + 1), HardcoreMove n (j : ℕ) ↦ g.2.val.2) he

private theorem moveOf_target {e : HopEdge Q n} {k : Fin (n + 1)} {m : HardcoreMove n (k : ℕ)}
    (he : moveOf e = ⟨k, m⟩) : markSites e.tgt = m.target.val := by
  rw [hop_markSites_tgt, moveOf_site he, moveOf_source he]
  rfl

variable [Fintype Q] [DecidableEq Q] {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]

private theorem hop_contraction (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1)
    (s : Finset (HopEdge Q n)) (hs : Set.InjOn HopEdge.src (s : Set (HopEdge Q n)))
    (ht : Set.InjOn HopEdge.tgt (s : Set (HopEdge Q n))) :
    ‖∑ e ∈ s, p e.1.2.2 • blockOp e.src e.tgt (h e)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [sum_apply, smul_apply, blockOp_apply]
  have hsingle (e : HopEdge Q n) :
      p e.1.2.2 • PiLp.single 2 e.tgt (h e (x e.src)) =
        PiLp.single 2 e.tgt (p e.1.2.2 • h e (x e.src)) := by
    ext w
    by_cases hw : w = e.tgt
    · subst w
      simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_eq_same]
    · simp [PiLp.single_eq_of_ne _ hw]
  simp_rw [hsingle]
  rw [PiLp.norm_sq_sum_single s HopEdge.tgt ht]
  apply le_trans _ (PiLp.sum_sq_component_le s HopEdge.src hs x)
  apply Finset.sum_le_sum
  intro e _
  rw [norm_smul, hp, one_mul, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [one_mul] using (h e).le_of_opNorm_le (hh e) (x e.src)

private def hoppingDiagonal (n k : ℕ) : ℝ :=
  2 * (k : ℝ) - ((k : ℝ) - 1) / (n : ℝ) ^ 2

private theorem re_inner_hopBlock (p : Q → ℂ)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (e : HopEdge Q n) (x y : PiLp 2 F) :
    RCLike.re ⟪y, (p e.1.2.2 • blockOp e.src e.tgt (h e)) x⟫_ℂ =
      RCLike.re ⟪y e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ := by
  rw [smul_apply, inner_smul_right, blockOp_apply, PiLp.inner_single_right, ← inner_smul_right]

private theorem hopping_form [∀ w, CompleteSpace (F w)] (p : Q → ℂ)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (x : PiLp 2 F) :
    RCLike.re ⟪x, markHopping p h x⟫_ℂ =
      (∑ w, hoppingDiagonal n (markCount w) * ‖x w‖ ^ 2) -
        2 * ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ := by
  let T (e : HopEdge Q n) := p e.1.2.2 • blockOp e.src e.tgt (h e)
  change RCLike.re ⟪x, blockDiag (fun w ↦ (hoppingDiagonal n (markCount w) : ℂ) • 1) x -
    (∑ e, (T e + (T e).adjoint)) x⟫_ℂ = _
  rw [inner_sub_right, map_sub, re_inner_blockDiag_real]
  congr 1
  simp only [sum_apply, inner_sum, map_sum, add_apply, inner_add_right, map_add,
    ContinuousLinearMap.adjoint_inner_right]
  simp_rw [inner_re_symm (T _ x) x]
  simp_rw [show ∀ e, RCLike.re ⟪x, T e x⟫_ℂ =
    RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ from fun e ↦ re_inner_hopBlock p h e x x]
  rw [Finset.sum_add_distrib, two_mul]

/-- Word components in a group are represented by a vector that is zero outside that group. -/
private def groupVector (A : Finset (Fin n)) (x : PiLp 2 F) : PiLp 2 F :=
  WithLp.toLp 2 fun w ↦ if markSites w = A then x w else 0

omit [DecidableEq Q] [∀ w, InnerProductSpace ℂ (F w)] in
private theorem group_diagonal (g : ℕ → ℝ) (x : PiLp 2 F) :
    (∑ k : Fin (n + 1), ∑ A : Set.powersetCard (Fin n) (k : ℕ),
      g k * ‖groupVector A.val x‖ ^ 2) =
      ∑ w, g (markCount w) * ‖x w‖ ^ 2 := by
  classical
  rw [Finset.sum_sigma', Finset.univ_sigma_univ, ← Finset.sum_fiberwise Finset.univ config]
  apply Finset.sum_congr rfl
  intro c _
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : config w = c
  · have hs : markSites w = c.2.val := config_eq_iff.mp hw
    have hc : markCount w = (c.1 : ℕ) := (card_markSites w).symm.trans (congrArg
      (fun a : Σ k : Fin (n + 1), Set.powersetCard (Fin n) (k : ℕ) ↦ a.1.val) hw)
    simp [groupVector, hw, hs, hc]
  · have hs : markSites w ≠ c.2.val := fun h ↦ hw (config_eq_iff.mpr h)
    simp [groupVector, hs, hw]

open Classical in
private def groupHop (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (k : Fin (n + 1)) (m : HardcoreMove n (k : ℕ)) : PiLp 2 F →L[ℂ] PiLp 2 F :=
  ∑ e ∈ Finset.univ.filter (fun e ↦ moveOf e = ⟨k, m⟩),
    p e.1.2.2 • blockOp e.src e.tgt (h e)

private theorem groupHop_norm (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1)
    (k : Fin (n + 1)) (m : HardcoreMove n (k : ℕ)) : ‖groupHop p h k m‖ ≤ 1 := by
  classical
  apply hop_contraction p hp h hh
  · intro e he f hf hs
    apply hopSrc_inj_of_site _ hs
    exact (moveOf_site (Finset.mem_filter.mp he).2).trans
      (moveOf_site (Finset.mem_filter.mp hf).2).symm
  · intro e he f hf ht
    apply hopTgt_inj_of_site _ ht
    exact (moveOf_site (Finset.mem_filter.mp he).2).trans
      (moveOf_site (Finset.mem_filter.mp hf).2).symm

private theorem group_edges (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (x : PiLp 2 F) :
    (∑ k : Fin (n + 1), ∑ m : HardcoreMove n (k : ℕ),
      RCLike.re ⟪groupVector m.target.val x, groupHop p h k m (groupVector m.source.val x)⟫_ℂ) =
      ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ := by
  classical
  rw [Finset.sum_sigma', Finset.univ_sigma_univ, ← Finset.sum_fiberwise Finset.univ moveOf]
  apply Finset.sum_congr rfl
  intro a _
  simp only [groupHop, sum_apply, inner_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hm := (Finset.mem_filter.mp he).2
  rw [re_inner_hopBlock]
  simp [groupVector, moveOf_target hm, moveOf_source hm]

omit [Fintype Q] [DecidableEq Q] in
/-- A hop with a phase and a contraction costs at most the squared norms at its two ends. -/
theorem hop_inner_bound (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1)
    (x : PiLp 2 F) (e : HopEdge Q n) :
    -2 * RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ ≤ ‖x e.tgt‖ ^ 2 + ‖x e.src‖ ^ 2 := by
  have hh' : ‖h e (x e.src)‖ ≤ ‖x e.src‖ := by
    simpa only [one_mul] using (h e).le_of_opNorm_le (hh e) (x e.src)
  have he := re_inner_le_norm (𝕜 := ℂ) (x e.tgt) (-(p e.1.2.2 • h e (x e.src)))
  rw [inner_neg_right, map_neg, norm_neg, norm_smul, hp, one_mul] at he
  have hp' := he.trans (mul_le_mul_of_nonneg_left hh' (norm_nonneg _))
  nlinarith only [hp', sq_nonneg (‖x e.tgt‖ - ‖x e.src‖)]

omit [Fintype Q] [DecidableEq Q] in
private theorem hopSrc_inj_one {e f : HopEdge Q n} (he : markCount e.src = 1)
    (hsrc : e.src = f.src) : e = f := by
  obtain ⟨i, hi⟩ := markCount_eq_one_iff.mp he
  have h₁ : (e.src e.1.2.1).IsMark := by
    change (e.1.1 e.1.2.1).IsMark
    rw [e.2.1]
    trivial
  have h₂ : (e.src f.1.2.1).IsMark := by
    rw [hsrc]
    change (f.1.1 f.1.2.1).IsMark
    rw [f.2.1]
    trivial
  exact hopSrc_inj_of_site (((hi _).mp h₁).trans ((hi _).mp h₂).symm) hsrc

omit [Fintype Q] [DecidableEq Q] in
private theorem hopTgt_inj_one {e f : HopEdge Q n} (he : markCount e.src = 1)
    (htgt : e.tgt = f.tgt) : e = f := by
  obtain ⟨i, hi⟩ := markCount_eq_one_iff.mp (e.markCount_tgt.trans he)
  have h₁ : (e.tgt (finRotate n e.1.2.1)).IsMark := by
    rw [show e.tgt _ = .B0 e.1.2.2 from congrArg Prod.snd e.tgt_pair]
    trivial
  have h₂ : (e.tgt (finRotate n f.1.2.1)).IsMark := by
    rw [htgt, show f.tgt _ = .B0 f.1.2.2 from congrArg Prod.snd f.tgt_pair]
    trivial
  exact hopTgt_inj_of_site ((finRotate n).injective
    (((hi _).mp h₁).trans ((hi _).mp h₂).symm)) htgt

end

/-- Away from mark count one, the hopping form has an inverse-square size lower bound.
`module: selector-hopping.form_ge` -/
theorem le_markHopping_of_ne_one
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1) (hn : 2 ≤ n) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w ≠ 1) :
    ((n : ℝ) ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, markHopping p h x⟫_ℂ := by
  classical
  let v (k : Fin (n + 1)) (A : Set.powersetCard (Fin n) (k : ℕ)) : PiLp 2 F :=
    groupVector A.val x
  have hform := hopping_form p h x
  have hdiag := group_diagonal (hoppingDiagonal n) x
  have hnorm := group_diagonal (fun _ ↦ 1) x
  simp only [one_mul, ← PiLp.norm_sq_eq_of_L2] at hnorm
  have hedges := group_edges p h x
  rw [hform, ← hdiag, ← hedges, ← hnorm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  have hBound := Carrier.hardcore_hopping_mark_count n k hn (fun _ ↦ PiLp 2 F)
    (groupHop p h k) (groupHop_norm p hp h hh k) (v k)
  change ((n : ℝ) ^ 2)⁻¹ * (∑ A, ‖v k A‖ ^ 2) ≤
    (∑ A, hoppingDiagonal n k * ‖v k A‖ ^ 2) -
      2 * ∑ m, RCLike.re ⟪v k m.target, groupHop p h k m (v k m.source)⟫_ℂ
  rw [← Finset.mul_sum]
  by_cases hk : (k : ℕ) = 1
  · have hv (A : Set.powersetCard (Fin n) (k : ℕ)) : v k A = 0 := by
      ext w
      by_cases hw : markSites w = A.val
      · have hc : markCount w = 1 := by rw [← card_markSites, hw, A.property, hk]
        simp [v, groupVector, hw, not_imp_comm.mp (hx w) (not_not.mpr hc)]
      · simp [v, groupVector, hw]
    simp only [hv, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero,
      map_zero, inner_zero_right, sub_zero, le_refl]
  · rw [hoppingDiagonal, sub_mul, sub_right_comm, ← one_div]
    exact hBound.2 hk

/-- On mark count one, the hopping form is twice the squared norm minus twice the sum over the hop
edges. -/
theorem re_inner_markHopping_of_one
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    RCLike.re ⟪x, markHopping p h x⟫_ℂ = 2 * ‖x‖ ^ 2 -
      2 * ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ := by
  rw [hopping_form, PiLp.norm_sq_eq_of_L2]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : x w = 0
  · simp [hw]
  · simp [hx w hw, hoppingDiagonal]

/-- On mark count one, the hopping form is at most four times the squared norm.
`module: selector-hopping.one_mark` -/
theorem markHopping_le_of_one
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    RCLike.re ⟪x, markHopping p h x⟫_ℂ ≤ 4 * ‖x‖ ^ 2 := by
  classical
  rw [re_inner_markHopping_of_one p h x hx]
  let s := Finset.univ.filter fun e : HopEdge Q n ↦ markCount e.src = 1
  have hfilter :
      (∑ e ∈ s, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ) =
        ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ := by
    apply Finset.sum_filter_of_ne
    intro e _ he
    by_contra hn
    have hsrc : x e.src = 0 := not_imp_comm.mp (hx _) hn
    exact he (by simp [hsrc])
  have hs : Set.InjOn HopEdge.src (s : Set (HopEdge Q n)) :=
    fun e he _ _ hsrc ↦ hopSrc_inj_one (Finset.mem_filter.mp he).2 hsrc
  have ht : Set.InjOn HopEdge.tgt (s : Set (HopEdge Q n)) :=
    fun e he _ _ htgt ↦ hopTgt_inj_one (Finset.mem_filter.mp he).2 htgt
  rw [← hfilter, sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := s) fun e _ ↦ hop_inner_bound p hp h hh x e
  rw [Finset.sum_add_distrib] at hsum
  linarith only [hsum, PiLp.sum_sq_component_le s HopEdge.src hs x,
    PiLp.sum_sq_component_le s HopEdge.tgt ht x]

/-- On mark count one, the hopping form is nonnegative. Changing the phases `p` into `-p` changes
the sign of the hops, and the form for `-p` is at most `4 ‖x‖²`. -/
theorem re_inner_markHopping_nonneg_of_one
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    0 ≤ RCLike.re ⟪x, markHopping p h x⟫_ℂ := by
  have h4 := markHopping_le_of_one (-p) (fun q ↦ by simp [hp]) h hh x hx
  rw [re_inner_markHopping_of_one _ h x hx] at h4 ⊢
  simp only [Pi.neg_apply, neg_smul, inner_neg_right, map_neg, Finset.sum_neg_distrib] at h4
  linarith

/-- Mark hopping is self-adjoint. -/
theorem isSelfAdjoint_markHopping
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
    (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) :
    IsSelfAdjoint (markHopping p h) := by
  have hd : IsSelfAdjoint (blockDiag (F := F) fun w ↦
      ((2 * (markCount w : ℝ) - ((markCount w : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) • 1) :=
    isSelfAdjoint_blockDiag fun w ↦
      (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)).smul (IsSelfAdjoint.one _)
  have hs := isSelfAdjoint_sum (R := PiLp 2 F →L[ℂ] PiLp 2 F) Finset.univ
    fun (e : HopEdge Q n) _ ↦ IsSelfAdjoint.add_star_self (p e.1.2.2 • blockOp e.src e.tgt (h e))
  exact hd.sub hs

end CftAnyons.Selector
