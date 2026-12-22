/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ClockGapSpin
public import CftAnyons.Results.Carrier.SelectorHopping
public import CftAnyons.Results.Carrier.SelectorSectors

/-!
# The one-mark kernel of the clock selector, its gap, and the hopping on it

Every candidate `q` has a path chart for isometries `i₀ q` and `j₀ q`, and nothing is assumed on
the dimension of `{f | i₀ q f ∈ ran (j₀ q)}`. On words with one mark the clock selector splits into
its illegal part, where it is at least `1`, and the clock forms of the blocks `(q, j)`. This gives
its kernel in coordinates and its gap. In the kernel only the idle components meet a hop, which
bounds the mark hopping from below there.

This is a part of `module: kernel-multiplicity-bound`, steps ⟨1⟩1 to ⟨1⟩13, with the outputs
`kernel`, `gap` and `hopping`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.Selector

noncomputable section

section Blocks

variable {Q : Type*} [Fintype Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  [∀ e, CompleteSpace (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}
  {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
  [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ (M₀ q)]
  [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q} {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q}
  {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)

/-- The clock form of the block `(q, j)` at the coordinates of `x`. -/
private def blockForm (q : Q) (j : Fin n) (x : PiLp 2 F) : ℝ :=
  clockForm ((i₀ q).rTensor S) ((j₀ q).rTensor S) δ
    ((c q).idle j (x (clockPathWord q j .idle)))
    (fun y ↦ (c q).sweep j y (x (clockPathWord q j (.sweep y))))
    ((c q).done j (x (clockPathWord q j .done)))
    (fun k ↦ ((c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : F₀ q ⊗[ℂ] S))

omit [Fintype Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_congr (q : Q) (j : Fin n) {x y : PiLp 2 F}
    (h : ∀ s, x (clockPathWord q j s) = y (clockPathWord q j s)) :
    blockForm c q j x = blockForm c q j y := by
  simp only [blockForm, h]

omit [Fintype Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_zero (hδ : 0 < δ) (q : Q) (j : Fin n) :
    blockForm c q j (0 : PiLp 2 F) = 0 := by
  refine (ClockGap.clockForm_eq_zero_iff ((i₀ q).rTensor S) ((j₀ q).rTensor S) hδ _ _ _
    fun k ↦ (c q).branch j k _).mpr ?_
  simp only [PiLp.zero_apply, map_zero, Submodule.zero_mem, implies_true, true_and]
  exact ⟨(smul_zero δ).symm, fun _ ↦ (smul_zero δ).symm, fun _ ↦ (smul_zero δ).symm⟩

omit [Fintype Q] in
private theorem path_legal (hn : 2 ≤ n) (q : Q) (j : Fin n) (s : ClockStep n) :
    IsClockWord (clockPathWord q j s) :=
  (isClockWord_iff_path hn (markCount_clockPathWord q j s)).mpr ⟨j, q, s, rfl⟩

variable [∀ w, FiniteDimensional ℂ (F w)] [∀ e, FiniteDimensional ℂ (M e)]

private theorem eq_zero_iff_blocks (hn : 2 ≤ n) (x : PiLp 2 F)
    (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    clockSelector δ α β x = 0 ↔
      (∀ w, x w ≠ 0 → IsClockWord w) ∧ ∀ q j, blockForm c q j x = 0 := by
  have hnn (j : Fin n) (q : Q) (x : PiLp 2 F) : 0 ≤ blockForm c q j x :=
    clockForm_nonneg _ _ _ _ _ _ _
  rw [selector_eq_zero_iff_form]
  constructor
  · intro h
    obtain ⟨b, -, -, hb, hd, -, hsplit⟩ := split_one_mark (δ := δ) (α := α) (β := β) hn x hx
    have hs : 0 ≤ ∑ j : Fin n, ∑ q : Q, blockForm c q j b :=
      Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun q _ ↦ hnn j q b
    rw [hsplit, re_inner_clockSelector_of_legal c hn b hb] at h
    change ∑ j : Fin n, ∑ q : Q, blockForm c q j b + _ = 0 at h
    have hxb : x = b := by
      have h0 : ‖x - b‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
    subst hxb
    refine ⟨fun w hw ↦ (hb w hw).2, fun q j ↦ ?_⟩
    have h0 : ∑ j : Fin n, ∑ q : Q, blockForm c q j x = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖x - x‖]) hs
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Finset.sum_nonneg fun q _ ↦ hnn j q x).mp h0 j (Finset.mem_univ j)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ hnn j q x).mp h1 q (Finset.mem_univ q)
  · rintro ⟨hl, h⟩
    rw [re_inner_clockSelector_of_legal c hn x fun w hw ↦ ⟨hx w hw, hl w hw⟩]
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun q _ ↦ h q j

private theorem inner_symm_apply_left {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (U : A ≃ₗᵢ[ℂ] B) (a : B) (b : A) :
    ⟪U.symm a, b⟫_ℂ = ⟪a, U b⟫_ℂ := by rw [← U.inner_map_map, U.apply_symm_apply]

/-- A zero of the form of one block, extended by zero, lies in the kernel of the selector. So the
coordinates of a vector orthogonal to that kernel are orthogonal to the zeros of every block. -/
private theorem inner_block_eq_zero (hδ : 0 < δ) (hn : 2 ≤ n) (x : PiLp 2 F)
    (hxo : ∀ y : PiLp 2 F, (∀ w, y w ≠ 0 → markCount w = 1) → clockSelector δ α β y = 0 →
      ⟪y, x⟫_ℂ = 0) (q : Q) (j : Fin n) (f : F₀ q ⊗[ℂ] S) (u : Fin (n - 1) → M₀ q ⊗[ℂ] S)
    (g : G₀ q ⊗[ℂ] S) (b : ∀ k, ((Y k).subtype.lTensor (F₀ q)).range)
    (h : clockForm ((i₀ q).rTensor S) ((j₀ q).rTensor S) δ f u g
      (fun k ↦ (b k : F₀ q ⊗[ℂ] S)) = 0) :
    ⟪f, (c q).idle j (x (clockPathWord q j .idle))⟫_ℂ +
      ∑ y, ⟪u y, (c q).sweep j y (x (clockPathWord q j (.sweep y)))⟫_ℂ +
      ⟪g, (c q).done j (x (clockPathWord q j .done))⟫_ℂ +
      ∑ k, ⟪(b k : F₀ q ⊗[ℂ] S),
        (c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))⟫_ℂ = 0 := by
  obtain ⟨y, ⟨hf, hu, hg, hb⟩, hy, hyx⟩ := exists_blockVector (F := F) hm q j
    (((c q).idle j).symm f) (fun t ↦ ((c q).sweep j t).symm (u t)) (((c q).done j).symm g)
    (fun k ↦ ((c q).branch j k).symm (b k))
  have hsupp (w) (hw : y w ≠ 0) : ∃ s, w = clockPathWord q j s := by
    by_contra! hs
    exact hw (hy w hs)
  have hy1 (w) (hw : y w ≠ 0) : markCount w = 1 := by
    obtain ⟨s, rfl⟩ := hsupp w hw
    exact markCount_clockPathWord q j s
  have hy0 : clockSelector δ α β y = 0 := by
    refine (eq_zero_iff_blocks c hn y hy1).mpr ⟨fun w hw ↦ ?_, fun q' j' ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := hsupp w hw
      exact path_legal hn q j s
    · by_cases he : j' = j ∧ q' = q
      · obtain ⟨rfl, rfl⟩ := he
        simpa only [blockForm, hf, hu, hg, hb, LinearIsometryEquiv.apply_symm_apply] using h
      · rw [← blockForm_zero c hδ q' j']
        exact blockForm_congr c q' j' fun s ↦ hy _ fun s' hs ↦
          he ⟨(path_inj hs).1, (path_inj hs).2.1⟩
  have h0 := hxo y hy1 hy0
  rw [hyx] at h0
  have hI := inner_symm_apply_left ((c q).idle j) f (x _)
  have hS (t : Fin (n - 1)) := inner_symm_apply_left ((c q).sweep j t) (u t) (x _)
  have hD := inner_symm_apply_left ((c q).done j) g (x _)
  have hB (k : Fin m) : ⟪((c q).branch j k).symm (b k),
      x (clockPathWord q j (.branch (Fin.castLE hm k)))⟫_ℂ = ⟪(b k : F₀ q ⊗[ℂ] S),
        (c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))⟫_ℂ := by
    nth_rw 1 [← ((c q).branch j k).symm_apply_apply
      (x (clockPathWord q j (.branch (Fin.castLE hm k))))]
    rw [ClockPathChart.inner_branch_symm_apply_apply]
    rfl
  simpa only [hI, hS, hD, hB] using h0

end Blocks

-- The selector interfaces require decidable equality on labels uniformly with mark hopping.
set_option linter.unusedDecidableInType false in
/-- On words with one mark the kernel of the clock selector is given by the idle coordinates of the
blocks, which lie in `{f | i₀ q f ∈ ran (j₀ q)} ⊗ ⨅ k, Y k`, a space of any dimension.
`module: kernel-multiplicity-bound.kernel` -/
theorem clockSelector_eq_zero_iff_idle
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ
    (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ
    (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ
    (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) :
    (clockSelector δ α β x = 0 ↔ (∀ w, x w ≠ 0 → IsClockWord w) ∧ ∀ (q : Q) (j : Fin n),
      let t := (c q).idle j (x (clockPathWord q j .idle))
      t ∈ (TensorProduct.mapIncl ((j₀ q).toLinearMap.range.comap (i₀ q).toLinearMap)
        (⨅ k, Y k)).range ∧
      (∀ y, (c q).sweep j y (x (clockPathWord q j (.sweep y))) = (δ : ℂ) • (i₀ q).rTensor S t) ∧
      (j₀ q).rTensor S ((c q).done j (x (clockPathWord q j .done))) = (δ : ℂ) • (i₀ q).rTensor S t ∧
      ∀ k, ((c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : F₀ q ⊗[ℂ] S) =
        (δ : ℂ) • t) ∧
    (clockSelector δ α β x = 0 →
      ‖x‖ ^ 2 = (1 + ((n : ℝ) + m) * δ ^ 2) * ∑ q, ∑ j, ‖x (clockPathWord q j .idle)‖ ^ 2) := by
  have hblock (q : Q) (j : Fin n) := ClockGapSpin.clockForm_eq_zero_iff (i₀ q) (j₀ q) hδ
    (by omega : 1 ≤ n - 1) Y (c q).antitone ((c q).idle j (x (clockPathWord q j .idle)))
    (fun y ↦ (c q).sweep j y (x (clockPathWord q j (.sweep y))))
    ((c q).done j (x (clockPathWord q j .done)))
    (fun k ↦ (c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))))
  have hiff := eq_zero_iff_blocks c hn x hx
  constructor
  · rw [hiff]
    refine and_congr_right fun _ ↦ forall₂_congr fun q j ↦ (hblock q j).trans ?_
    simp only [Complex.coe_smul]
    tauto
  · intro h
    obtain ⟨hl, h0⟩ := hiff.mp h
    rw [norm_sq_legal c hn x fun w hw ↦ ⟨hx w hw, hl w hw⟩, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hN := (ClockGap.norms_of_clockForm_eq_zero _ _ hδ _ _ _
      (fun k ↦ (c q).branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))) (h0 q j)).1
    simp only [LinearIsometryEquiv.norm_map] at hN
    rw [hN, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring

set_option linter.unusedDecidableInType false in
/-- The clock selector has a gap above its one-mark kernel, whatever the dimension of the kernel.
`module: kernel-multiplicity-bound.gap` -/
theorem le_clockSelector_of_orthogonal_ker
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ
    (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ
    (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ
    (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
    (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (σ : ℝ) (hσ : 0 < σ)
    (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
    (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1)
    (hxo : ∀ y : PiLp 2 F, (∀ w, y w ≠ 0 → markCount w = 1) → clockSelector δ α β y = 0 →
      ⟪y, x⟫_ℂ = 0) :
    min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2)) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ := by
  set γ := δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2)
  obtain ⟨b, hbx, -, hb, hd, hnorm, hsplit⟩ :=
    split_one_mark (δ := δ) (α := α) (β := β) hn x hx
  rw [hnorm, hsplit, mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_right (min_le_right 1 γ) (sq_nonneg ‖b‖)).trans ?_)
    ((mul_le_mul_of_nonneg_right (min_le_left 1 γ) (sq_nonneg ‖x - b‖)).trans
      (by rwa [one_mul]))
  rw [norm_sq_legal c hn b hb, re_inner_clockSelector_of_legal c hn b hb]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  simp only [fun s ↦ hbx _ (path_legal hn q j s)]
  have h := ClockGapSpin.le_clockForm_of_orthogonal (i₀ q) (j₀ q) hδ hδ' (by omega : 1 ≤ n - 1)
    Y (c q).antitone hσ (hi q) _ _ _ _ (inner_block_eq_zero c hδ hn x hxo q j)
  have hcast : ((↑(n - 1) : ℝ) + m + 1) = (n : ℝ) + m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hcast] at h
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- The hop edge that takes the idle word of `q` at `j` to that at the next site. -/
private def idleHop {Q : Type*} {n : ℕ} (hn : 2 ≤ n) (a : Q × Fin n) : HopEdge Q n :=
  ⟨(clockPathWord a.1 a.2 .idle, a.2, a.1), by
    exact ⟨(clockPathWord_idle_apply _ _ _).trans (ite_eq_left rfl),
      (clockPathWord_idle_apply _ _ _).trans (ite_eq_right (finRotate_ne_self hn a.2))⟩⟩

/-- On the one-mark kernel of the clock selector only the idle components meet a hop, so the hopping
form is at least `2 (1 - Z⁻¹) ‖x‖²`. `module: kernel-multiplicity-bound.hopping` -/
theorem le_markHopping_of_clockSelector_eq_zero
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ
    (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ
    (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ
    (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1)
    (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1) (hx0 : clockSelector δ α β x = 0) :
    2 * (1 - (1 + ((n : ℝ) + m) * δ ^ 2)⁻¹) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, markHopping p h x⟫_ℂ := by
  have hker := clockSelector_eq_zero_iff_idle δ α β hn hδ i₀ j₀ m hm Y c x hx
  have hl := (hker.1.mp hx0).1
  have hnorm := hker.2 hx0
  set N := ∑ q, ∑ j, ‖x (clockPathWord q j .idle)‖ ^ 2
  set Z := 1 + ((n : ℝ) + m) * δ ^ 2
  have hZ : 0 < Z := by positivity
  have htgt (a : Q × Fin n) :
      (idleHop hn a).tgt = clockPathWord a.1 (finRotate n a.2) .idle :=
    replacePair_clockPathWord_idle hn a.1 a.2
  have hinj : Function.Injective (idleHop (Q := Q) hn) := fun a b h ↦
    Prod.ext (congrArg (fun e : HopEdge Q n ↦ e.1.2.2) h)
      (congrArg (fun e : HopEdge Q n ↦ e.1.2.1) h)
  have hsum : ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ =
      ∑ a : Q × Fin n, RCLike.re ⟪x (idleHop hn a).tgt,
        p a.1 • h (idleHop hn a) (x (idleHop hn a).src)⟫_ℂ := by
    refine (Fintype.sum_of_injective _ hinj _ _ (fun e he ↦ ?_) fun _ ↦ rfl).symm
    have h0 : x e.src = 0 := by
      by_contra hne
      obtain ⟨j, q, s, hs⟩ := (isClockWord_iff_path hn (hx _ hne)).mp (hl _ hne)
      have hB : clockPathWord q j s e.1.2.1 = .B0 e.1.2.2 := hs ▸ e.2.1
      obtain ⟨rfl, hj, hq⟩ := clockPathWord_eq_B0_iff.mp hB
      exact he ⟨(q, j), Subtype.ext (Prod.ext hs.symm (Prod.ext hj.symm hq))⟩
    simp [h0]
  have hle : 2 * ∑ e : HopEdge Q n, RCLike.re ⟪x e.tgt, p e.1.2.2 • h e (x e.src)⟫_ℂ ≤ 2 * N := by
    have hx' {w w' : Fin n → ClockLetter Q n} (hw : w = w') : ‖x w‖ ^ 2 = ‖x w'‖ ^ 2 := by rw [hw]
    have hrot : ∑ a : Q × Fin n, ‖x (idleHop hn a).tgt‖ ^ 2 = N := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun q _ ↦
        (Finset.sum_congr rfl fun j _ ↦ hx' (htgt (q, j))).trans
          (Equiv.sum_comp (finRotate n) fun j ↦ ‖x (clockPathWord q j .idle)‖ ^ 2)
    have hid : ∑ a : Q × Fin n, ‖x (idleHop hn a).src‖ ^ 2 = N :=
      Fintype.sum_prod_type fun a : Q × Fin n ↦ ‖x (clockPathWord a.1 a.2 .idle)‖ ^ 2
    rw [hsum, two_mul N]
    nth_rw 1 [← hrot]
    rw [← hid, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hb := hop_inner_bound (fun q ↦ -p q) (fun q ↦ by rw [norm_neg, hp]) h hh x (idleHop hn a)
    simp only [neg_smul, inner_neg_right, map_neg, neg_mul_neg] at hb
    exact hb
  rw [re_inner_markHopping_of_one p h x hx]
  have hN : Z⁻¹ * ‖x‖ ^ 2 = N := by rw [hnorm, inv_mul_cancel_left₀ hZ.ne']
  nlinarith

end

end CftAnyons.Selector
