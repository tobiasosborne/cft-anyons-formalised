/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryCompression
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.Results.Carrier.ReducingSector
public import CftAnyons.Results.Carrier.SelectorHopping
public import CftAnyons.Results.Carrier.SelectorSectors

/-!
# The mark-count sectors of the selector assembly

The operator `K = A₁ C + A₂ (G - b) + B` of the selector assembly preserves every sector of words
with a prescribed set of mark counts. Off one mark its form is at least
`μ = A₂ (n⁻² - b) - ‖B‖`, so it commutes with the projection onto the one-mark sector. On one mark
the form of the hopping `G` lies between `0` and `4`, so `‖G - b‖ ≤ 4` there for `0 ≤ b ≤ 2`.

This is a part of `module: selector-assembly`, steps ⟨1⟩1 to ⟨1⟩4.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

namespace CftAnyons.Selector

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]

/-- An operator that keeps every sector of a labelling of the summands keeps every union of such
sectors. -/
private theorem apply_ne_zero_of_label {W : Type*} [Finite W] {E : W → Type*}
    [∀ w, NormedAddCommGroup (E w)] [∀ w, InnerProductSpace ℂ (E w)] {α : Type*}
    (f : W → α) (T : PiLp 2 E →L[ℂ] PiLp 2 E)
    (hT : ∀ a (x : PiLp 2 E), (∀ w, x w ≠ 0 → f w = a) → ∀ w, T x w ≠ 0 → f w = a)
    (P : α → Prop) (x : PiLp 2 E) (hx : ∀ w, x w ≠ 0 → P (f w)) :
    ∀ w, T x w ≠ 0 → P (f w) := by
  classical
  have := Fintype.ofFinite W
  let r (a : α) : PiLp 2 E := WithLp.toLp 2 fun w ↦ if f w = a then x w else 0
  have hr : x = ∑ a ∈ Finset.univ.image f, r a := by
    ext w
    rw [PiLp.sum_apply, Finset.sum_eq_single (f w) (fun a _ ha ↦ by simp [r, Ne.symm ha])
      (by simp)]
    simp [r]
  intro w hw
  rw [hr, map_sum, PiLp.sum_apply] at hw
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hfa := hT a (r a) (fun w' h ↦ by by_contra hne; simp [r, hne] at h) w ha
  obtain ⟨w', hw'⟩ : ∃ w', r a w' ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact ha (by rw [show r a = 0 from PiLp.ext h, map_zero]; rfl)
  have hfw' : f w' = a := by by_contra hne; simp [r, hne] at hw'
  have hxw' : x w' ≠ 0 := by simpa [r, hfw'] using hw'
  rw [hfa, ← hfw']
  exact hx w' hxw'

omit [Fintype Q] [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] in
/-- The vectors supported on words whose mark counts satisfy `P` form a subspace. -/
theorem exists_markSector (P : ℕ → Prop) :
    ∃ V : Submodule ℂ (PiLp 2 F), ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → P (markCount w) :=
  ⟨{ carrier := {x | ∀ w, x w ≠ 0 → P (markCount w)}
     add_mem' := fun {x y} hx hy w h ↦ by
       by_cases hxw : x w = 0
       · exact hy w (by simpa [hxw] using h)
       · exact hx w hxw
     zero_mem' := fun w h ↦ absurd rfl h
     smul_mem' := fun c x hx w h ↦ hx w fun h' ↦ h (by simp [h']) }, fun _ ↦ Iff.rfl⟩

variable {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]

omit [DecidableEq Q] in
/-- The clock selector keeps every sector of prescribed mark counts. -/
theorem clockSelector_apply_ne_zero (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (P : ℕ → Prop) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, clockSelector δ α β x w ≠ 0 → P (markCount w) := by
  classical
  let f (w : Fin n → ClockLetter Q n) : Finset (Fin n) := Finset.univ.filter fun t ↦ (w t).IsMark
  have hf (w : Fin n → ClockLetter Q n) : markCount w = (f w).card := by
    rw [markCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset (w : Fin n → ClockLetter Q n) (a : Finset (Fin n)) :
      f w = a ↔ ∀ t, (w t).IsMark ↔ t ∈ (a : Set (Fin n)) := by
    simp [f, Finset.ext_iff]
  intro w hw
  rw [hf]
  refine apply_ne_zero_of_label f _ (fun a y hy w hw ↦ ?_) (fun a ↦ P a.card) x
    (fun w hw ↦ by rw [← hf]; exact hx w hw) w hw
  exact (hset w a).mpr <| clockSelector_preserves_marks δ α β (a : Set (Fin n)) y
    (fun w' h ↦ (hset w' a).mp (hy w' h)) w hw

omit [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)] in
/-- Mark hopping keeps every sector of prescribed mark counts. -/
theorem markHopping_apply_ne_zero (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (P : ℕ → Prop) (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, markHopping p h x w ≠ 0 → P (markCount w) :=
  apply_ne_zero_of_label markCount _ (fun k y hy ↦
    markHopping_preserves_count (M := fun _ ↦ ℂ) 0 0 0 p h k y hy) P x hx

/-- The selector assembly `A₁ C + A₂ (G - b) + blockDiag κ` keeps every sector of prescribed mark
counts. -/
theorem selector_apply_ne_zero (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (κ : ∀ w, F w →L[ℂ] F w) (A₁ A₂ b : ℝ) (P : ℕ → Prop) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → P (markCount w)) :
    ∀ w, (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + blockDiag κ) x w ≠ 0 →
      P (markCount w) := by
  intro w hw
  by_contra hP
  have hC := not_imp_comm.mp (clockSelector_apply_ne_zero δ α β P x hx w) hP
  have hG := not_imp_comm.mp (markHopping_apply_ne_zero p h P x hx w) hP
  have hx' := not_imp_comm.mp (hx w) hP
  apply hw
  simp [hC, hG, hx']

omit [∀ w, FiniteDimensional ℂ (F w)] in
/-- Mark hopping is self-adjoint. -/
theorem isSelfAdjoint_markHopping (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) :
    IsSelfAdjoint (markHopping p h) := by
  have hd : IsSelfAdjoint (blockDiag (F := F) fun w ↦
      ((2 * (markCount w : ℝ) - ((markCount w : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) • 1) :=
    isSelfAdjoint_blockDiag fun w ↦
      (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)).smul (IsSelfAdjoint.one _)
  have hs := isSelfAdjoint_sum (R := PiLp 2 F →L[ℂ] PiLp 2 F) Finset.univ
    fun (e : HopEdge Q n) _ ↦ IsSelfAdjoint.add_star_self (p e.1.2.2 • blockOp e.src e.tgt (h e))
  exact hd.sub hs

/-- The selector assembly is self-adjoint. -/
theorem isSelfAdjoint_selector (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (κ : ∀ w, F w →L[ℂ] F w) (hκ : ∀ w, IsSelfAdjoint (κ w)) (A₁ A₂ b : ℝ) :
    IsSelfAdjoint (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + blockDiag κ) := by
  have hC := (nonneg_iff_isPositive.mp (clockSelector_nonneg δ α β)).isSelfAdjoint
  exact (((IsSelfAdjoint.all A₁).smul hC).add ((IsSelfAdjoint.all A₂).smul
    ((isSelfAdjoint_markHopping p h).sub ((IsSelfAdjoint.all b).smul (IsSelfAdjoint.one _))))).add
    (isSelfAdjoint_blockDiag hκ)

omit [DecidableEq Q] [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)] in
/-- The form of the selector assembly splits into the forms of its parts. -/
private theorem re_inner_selector (C G B : PiLp 2 F →L[ℂ] PiLp 2 F) (A₁ A₂ b : ℝ) (x : PiLp 2 F) :
    RCLike.re ⟪x, (A₁ • C + A₂ • (G - b • 1) + B) x⟫_ℂ =
      A₁ * RCLike.re ⟪x, C x⟫_ℂ + A₂ * (RCLike.re ⟪x, G x⟫_ℂ - b * ‖x‖ ^ 2) +
        RCLike.re ⟪x, B x⟫_ℂ := by
  rw [add_apply, add_apply, inner_add_right, inner_add_right, map_add, map_add,
    re_inner_real_smul_apply, re_inner_real_smul_apply, sub_apply, inner_sub_right, map_sub,
    re_inner_real_smul_one_apply]

/-- Off one mark the form of the selector assembly is at least `μ = A₂ (n⁻² - b) - ‖B‖`, so the
assembly commutes with the projection onto the one-mark sector `V` and its form is at least `μ`
on the orthogonal complement of `V`. -/
theorem commute_and_le_off_one (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e)
    (β : ∀ e, F e.tgt →L[ℂ] M e) (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1) (hn : 2 ≤ n)
    (κ : ∀ w, F w →L[ℂ] F w) (A₁ A₂ b : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (V : Submodule ℂ (PiLp 2 F)) (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1) :
    Commute (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + blockDiag κ)
        V.starProjection ∧
      ∀ x ∈ Vᗮ, (A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - ‖blockDiag κ‖) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪x, (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) +
          blockDiag κ) x⟫_ℂ := by
  obtain ⟨V₀, hV₀⟩ := exists_markSector (F := F) (· ≠ 1)
  let W : Bool → Submodule ℂ (PiLp 2 F) := fun i ↦ cond i V V₀
  have hW : OrthogonalFamily ℂ (fun i ↦ W i) fun i ↦ (W i).subtypeₗᵢ := by
    have key (x y : PiLp 2 F) (hx : x ∈ V) (hy : y ∈ V₀) : ⟪x, y⟫_ℂ = 0 :=
      PiLp.inner_eq_zero_of_disjoint fun w ↦ by
        by_cases hw : markCount w = 1
        · exact Or.inr (not_imp_comm.mp ((hV₀ y).mp hy w) (not_not.mpr hw))
        · exact Or.inl (not_imp_comm.mp ((hV x).mp hx w) hw)
    rintro (_ | _) (_ | _) hij ⟨x, hx⟩ ⟨y, hy⟩
    · exact absurd rfl hij
    · rw [← inner_conj_symm]
      simp [key y x hy hx]
    · exact key x y hx hy
    · exact absurd rfl hij
  have hsum : ⨆ i, W i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    let x₁ : PiLp 2 F := WithLp.toLp 2 fun w ↦ if markCount w = 1 then x w else 0
    have h₁ : x₁ ∈ W true := (hV x₁).mpr fun w hw ↦ by by_contra h; simp [x₁, h] at hw
    have h₀ : x - x₁ ∈ W false := (hV₀ _).mpr fun w hw h ↦ by simp [x₁, h] at hw
    rw [← add_sub_cancel x₁ x]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem true h₁)
      (Submodule.mem_iSup_of_mem false h₀)
  have hT (i : Bool) : ∀ x ∈ W i, (A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) +
      blockDiag κ) x ∈ W i := by
    cases i
    · exact fun x hx ↦ (hV₀ _).mpr
        (selector_apply_ne_zero δ α β p h κ A₁ A₂ b (· ≠ 1) x ((hV₀ x).mp hx))
    · exact fun x hx ↦ (hV _).mpr
        (selector_apply_ne_zero δ α β p h κ A₁ A₂ b (· = 1) x ((hV x).mp hx))
  refine Sector.commute_and_le_re_inner W hW hsum _ hT true _ fun i hi x hx ↦ ?_
  obtain rfl : i = false := by simpa using hi
  have hx' := (hV₀ x).mp hx
  rw [re_inner_selector]
  have hC := (nonneg_iff_isPositive.mp (clockSelector_nonneg δ α β)).re_inner_nonneg_right x
  have hG := le_markHopping_of_ne_one p hp h hh hn x hx'
  have hB : |RCLike.re ⟪x, blockDiag κ x⟫_ℂ| ≤ ‖blockDiag κ‖ * ‖x‖ ^ 2 :=
    (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      nlinarith [(blockDiag κ).le_opNorm x, norm_nonneg x]
  nlinarith [mul_nonneg hA₁ hC, mul_le_mul_of_nonneg_left hG hA₂, neg_abs_le
    (RCLike.re ⟪x, blockDiag κ x⟫_ℂ)]

/-- On one mark the form of mark hopping is nonnegative. Changing the phases `p` into `-p` changes
the sign of the hops, and both hoppings have form at most `4` there by
`module: selector-hopping.one_mark`, while their sum is `4`. -/
theorem re_inner_markHopping_nonneg_of_one (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1) : 0 ≤ RCLike.re ⟪x, markHopping p h x⟫_ℂ := by
  let D : PiLp 2 F →L[ℂ] PiLp 2 F := blockDiag fun w ↦
    ((2 * (markCount w : ℝ) - ((markCount w : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) • 1
  have hsum : markHopping p h + markHopping (-p) h = (2 : ℝ) • D := by
    have hneg : ∀ e : HopEdge Q n, (-p) e.1.2.2 • blockOp e.src e.tgt (h e) +
        ((-p) e.1.2.2 • blockOp e.src e.tgt (h e))† =
          -(p e.1.2.2 • blockOp e.src e.tgt (h e) + (p e.1.2.2 • blockOp e.src e.tgt (h e))†) :=
      fun e ↦ by
        have h1 : -(p e.1.2.2) • blockOp e.src e.tgt (h e) =
            -(p e.1.2.2 • blockOp e.src e.tgt (h e)) :=
          neg_smul (p e.1.2.2) (blockOp e.src e.tgt (h e))
        rw [Pi.neg_apply, h1, map_neg, neg_add]
    have h2 : (2 : ℝ) • D = D + D := two_smul ℝ D
    simp only [markHopping, hneg, Finset.sum_neg_distrib, sub_neg_eq_add, h2, D]
    abel
  have hD : RCLike.re ⟪x, D x⟫_ℂ = 2 * ‖x‖ ^ 2 := by
    rw [re_inner_blockDiag_real, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : x w = 0
    · simp [hw]
    · rw [hx w hw]
      norm_num
  have h4 := markHopping_le_of_one (-p) (fun q ↦ by simp [hp]) h hh x hx
  have hs := congrArg (fun T ↦ RCLike.re ⟪x, T x⟫_ℂ) hsum
  simp only [add_apply, inner_add_right, map_add, re_inner_real_smul_apply, hD] at hs
  linarith

/-- On the one-mark sector `V`, the shifted hopping `A₂ (G - b)` has norm at most `4 A₂` when
`0 ≤ b ≤ 2`, because its form lies between `-b` and `4 - b`. -/
theorem norm_compression_markHopping_le (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1)
    (V : Submodule ℂ (PiLp 2 F)) (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb₂ : b ≤ 2) (A₂ : ℝ) (hA₂ : 0 ≤ A₂) :
    ‖V.subtypeL† ∘L (A₂ • (markHopping p h - b • 1)) ∘L V.subtypeL‖ ≤ 4 * A₂ := by
  let L := V.subtypeL
  let T := L† ∘L (A₂ • (markHopping p h - b • 1)) ∘L L
  have hTsa : IsSelfAdjoint T :=
    ((IsSelfAdjoint.all A₂).smul ((isSelfAdjoint_markHopping p h).sub ((IsSelfAdjoint.all b).smul
      (IsSelfAdjoint.one _)))).adjoint_conj L
  have hform (y : V) : RCLike.re ⟪y, T y⟫_ℂ =
      A₂ * (RCLike.re ⟪(y : PiLp 2 F), markHopping p h y⟫_ℂ - b * ‖y‖ ^ 2) := by
    change RCLike.re ⟪y, (L†) ((A₂ • (markHopping p h - b • 1)) (L y))⟫_ℂ = _
    rw [adjoint_inner_right, re_inner_real_smul_apply, sub_apply, inner_sub_right, map_sub,
      re_inner_real_smul_one_apply]
    rfl
  have hsupp (y : V) : ∀ w, (y : PiLp 2 F) w ≠ 0 → markCount w = 1 := (hV y).mp y.2
  refine norm_le_of_abs_re_inner_le hTsa.isSymmetric (by positivity) fun y ↦ ?_
  rw [hform]
  have h0 := re_inner_markHopping_nonneg_of_one p hp h hh y (hsupp y)
  have h4 := markHopping_le_of_one p hp h hh y (hsupp y)
  have hy : ‖(y : PiLp 2 F)‖ = ‖y‖ := rfl
  rw [hy] at h4
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖y‖, mul_nonneg hA₂ (sq_nonneg ‖y‖), mul_nonneg hA₂ h0]

/-- The perturbation of the first stage: the compression of `A₂ (G - b) + B` to the one-mark
sector is self-adjoint with norm at most `4 A₂ + ‖B‖`. -/
theorem isSelfAdjoint_and_norm_compression_le (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (hh : ∀ e, ‖h e‖ ≤ 1)
    (V : Submodule ℂ (PiLp 2 F)) (hV : ∀ x, x ∈ V ↔ ∀ w, x w ≠ 0 → markCount w = 1)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb₂ : b ≤ 2) (A₂ : ℝ) (hA₂ : 0 ≤ A₂) (κ : ∀ w, F w →L[ℂ] F w)
    (hκ : ∀ w, IsSelfAdjoint (κ w)) :
    IsSelfAdjoint (V.subtypeL† ∘L (A₂ • (markHopping p h - b • 1)) ∘L V.subtypeL +
        V.subtypeL† ∘L blockDiag κ ∘L V.subtypeL) ∧
      ‖V.subtypeL† ∘L (A₂ • (markHopping p h - b • 1)) ∘L V.subtypeL +
        V.subtypeL† ∘L blockDiag κ ∘L V.subtypeL‖ ≤ 4 * A₂ + ‖blockDiag κ‖ := by
  have hLL : V.subtypeL† ∘L V.subtypeL = 1 := by
    ext x : 1
    simp [Submodule.adjoint_subtypeL]
  have hGsa : IsSelfAdjoint (A₂ • (markHopping p h - b • 1)) := by
    have h1 : IsSelfAdjoint (1 : PiLp 2 F →L[ℂ] PiLp 2 F) := IsSelfAdjoint.one _
    exact isSelfAdjoint_real_smul A₂ ((isSelfAdjoint_markHopping p h).sub
      (isSelfAdjoint_real_smul b h1))
  refine ⟨?_, (norm_add_le (V.subtypeL† ∘L (A₂ • (markHopping p h - b • 1)) ∘L V.subtypeL)
    (V.subtypeL† ∘L blockDiag κ ∘L V.subtypeL)).trans (add_le_add
    (norm_compression_markHopping_le p hp h hh V hV b hb₀ hb₂ A₂ hA₂)
    (norm_adjoint_comp_comp_le hLL _))⟩
  have h2 := (hGsa.add (isSelfAdjoint_blockDiag hκ)).adjoint_conj V.subtypeL
  rwa [add_comp, comp_add] at h2

end CftAnyons.Selector
