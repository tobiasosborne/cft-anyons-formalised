/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.MarkWave

/-!
# The uniform mark refines to the uniform mark

A parent has the children `2p` and `2p + 1`. The mark isometry sends no mark to no marks, and the
mark `r` of the parent to the normalised sum of the marks `x` of the two concatenated children with
`x / q = r`, where `q = 2R'/R`. The product over the parents carries the uniform mark wave of the
parents to that of the children.
-/

@[expose] public section

namespace CftAnyons

section Matrix

variable {R R' q : ℕ}

/-- The position of the only mark of a pair of children on the concatenation, `none` if the pair
has no mark or two. -/
private def markPos : Option (Fin R') × Option (Fin R') → Option (Fin (R' + R'))
  | (some i, none) => some (Fin.castAdd R' i)
  | (none, some i) => some (Fin.natAdd R' i)
  | _ => none

/-- The mark isometry of a parent with `q` positions per mark. -/
private noncomputable def markMatrix (q : ℕ) (a : Option (Fin R))
    (y : Option (Fin R') × Option (Fin R')) : ℂ :=
  match a with
  | none => if y = (none, none) then 1 else 0
  | some r => if (markPos y).map (fun x ↦ x.val / q) = some r.val then
      (((Real.sqrt q)⁻¹ : ℝ) : ℂ) else 0

/-- The number of marks of a pair. -/
private def marks (y : Option (Fin R') × Option (Fin R')) : ℕ :=
  (if y.1.isSome then 1 else 0) + if y.2.isSome then 1 else 0

private theorem sum_pairs {M : Type*} [AddCommMonoid M]
    (f : Option (Fin R') × Option (Fin R') → M) (h : ∀ y, markPos y = none → f y = 0) (g : ℕ → M)
    (hg : ∀ y x, markPos y = some x → f y = g x) :
    ∑ y, f y = ∑ x : Fin (R' + R'), g x := by
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_option, h (none, none) rfl, zero_add,
    Fin.sum_univ_add, add_comm]
  simp only [Fintype.sum_option]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ h (some i, some j) rfl, add_zero, hg _ _ rfl]
  · exact Finset.sum_congr rfl fun i _ ↦ hg _ _ rfl

private theorem card_div_eq {N r : ℕ} (hq : 0 < q) (h : (r + 1) * q ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val / q = r).card = q := by
  have : (Finset.univ.filter fun x : Fin N ↦ x.val / q = r).map Fin.valEmbedding =
      Finset.Ico (r * q) ((r + 1) * q) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hq⟩
    · exact fun hx ↦ ⟨⟨x, by omega⟩, Nat.div_eq_of_lt_le hx.1 hx.2, rfl⟩
  rw [← Finset.card_map, this, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

private theorem inv_sqrt_mul_self (N : ℕ) :
    (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N)⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

private theorem markMatrix_orthonormal (hq : 0 < q) (h : R * q = R' + R') (a a' : Option (Fin R)) :
    ∑ y : Option (Fin R') × Option (Fin R'), starRingEnd ℂ (markMatrix q a y) * markMatrix q a' y =
      if a = a' then 1 else 0 := by
  have h0 (y : Option (Fin R') × Option (Fin R')) (hy : y = (none, none)) (r : Fin R) :
      markMatrix q (some r) y = 0 := by subst hy; simp [markMatrix, markPos]
  cases a with
  | none =>
    rw [Finset.sum_eq_single (none, none) (fun y _ hy ↦ by simp [markMatrix, hy]) (by simp)]
    cases a' <;> simp [markMatrix, markPos]
  | some r =>
    cases a' with
    | none =>
      rw [Finset.sum_eq_single (none, none) (fun y _ hy ↦ by simp [markMatrix, hy]) (by simp)]
      simp [h0]
    | some r' =>
      rw [sum_pairs _ (fun y hy ↦ by simp [markMatrix, hy])
        (fun x ↦ if x / q = r.val ∧ r = r' then (q : ℂ)⁻¹ else 0)]
      · by_cases hr : r = r'
        · subst hr
          have hr' : (r.val + 1) * q ≤ R' + R' := h ▸ Nat.mul_le_mul_right q r.isLt
          simp [Finset.sum_ite, card_div_eq hq hr', hq.ne']
        · simp [hr]
      · intro y x hy
        simp only [markMatrix, hy, Option.map_some, Option.some.injEq, apply_ite (starRingEnd ℂ),
          map_zero, Complex.conj_ofReal, ite_mul, mul_ite, mul_zero, zero_mul]
        by_cases h1 : x.val / q = r.val
        · by_cases h2 : r = r'
          · subst h2; simp only [h1, ite_true, and_self, inv_sqrt_mul_self]
          · simp [h1, h2, Fin.val_ne_of_ne h2]
        · simp [h1]

private theorem marks_eq {a : Option (Fin R)} {y : Option (Fin R') × Option (Fin R')}
    (h : markMatrix q a y ≠ 0) : marks y = if a.isSome then 1 else 0 := by
  rcases y with ⟨_ | i, _ | j⟩ <;> cases a <;> simp_all [markMatrix, marks, markPos]

private theorem exists_mark (h : R * q = R' + R') {y : Option (Fin R') × Option (Fin R')}
    (hy : marks y = 1) : ∃ r : Fin R, ∀ a : Option (Fin R),
      markMatrix q a y = if a = some r then (((Real.sqrt q)⁻¹ : ℝ) : ℂ) else 0 := by
  obtain ⟨x, hx⟩ : ∃ x, markPos y = some x := by
    rcases y with ⟨_ | i, _ | j⟩ <;> simp_all [marks, markPos]
  have hne : y ≠ (none, none) := by rintro rfl; simp [markPos] at hx
  refine ⟨⟨x.val / q, Nat.div_lt_of_lt_mul (by rw [mul_comm, h]; exact x.isLt)⟩, fun a ↦ ?_⟩
  cases a with
  | none => simp [markMatrix, hne]
  | some r => simp [markMatrix, hx, Fin.ext_iff, eq_comm]

end Matrix

private theorem card_marks_children {n R' : ℕ} [NeZero n] [NeZero (2 * n)]
    (l' : ZMod (2 * n) → Option (Fin R')) :
    (Finset.univ.filter fun j ↦ (l' j).isSome).card = ∑ p : ZMod n,
      marks (l' (2 * (p.val : ZMod (2 * n))), l' (2 * (p.val : ZMod (2 * n)) + 1)) := by
  rw [Finset.card_filter, ← (binChildren_bijective n).sum_comp, Fintype.sum_prod_type]
  simp only [marks, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    add_zero]

/-- The mark isometry of a parent: it is orthonormal and carries the uniform wave to the uniform
wave. The matrix sends no mark to no marks and the mark `r` to `q^(-1/2)` times the sum of the marks
`x` of the concatenated children with `x / q = r`, `q = 2R'/R`. `module: mark-wave.split` -/
theorem exists_markSplit {n m R R' : ℕ} [NeZero n] [NeZero m]
    (hm : m = 2 * n) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R') :
    ∃ μ : Option (Fin R) → Option (Fin R') × Option (Fin R') → ℂ,
      (∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0) ∧
      ∀ l' : ZMod m → Option (Fin R'), ∑ l : ZMod n → Option (Fin R), markWave n R l *
        ∏ p, μ (l p) (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) =
          markWave m R' l' := by
  classical
  subst hm
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * R' / R := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Nat.div_pos (Nat.le_of_dvd (by omega) hRR) hR
  have h : R * q = R' + R' := by rw [hq, Nat.mul_div_cancel' hRR, two_mul]
  refine ⟨markMatrix q, markMatrix_orthonormal hq0 h, fun l' ↦ ?_⟩
  set y : ZMod n → Option (Fin R') × Option (Fin R') := fun p ↦
    (l' (2 * (p.val : ZMod (2 * n))), l' (2 * (p.val : ZMod (2 * n)) + 1)) with hy
  change ∑ l : ZMod n → Option (Fin R), markWave n R l * ∏ p, markMatrix q (l p) (y p) = _
  have hc : (Finset.univ.filter fun j ↦ (l' j).isSome).card = ∑ p, marks (y p) :=
    card_marks_children l'
  by_cases h1 : ∑ p, marks (y p) = 1
  · -- one mark, in the pair `p₀`: only the parent configuration with the mark `r` at `p₀` counts
    obtain ⟨p₀, hp₀⟩ : ∃ p₀, marks (y p₀) ≠ 0 := by
      by_contra hne
      push Not at hne
      simp [hne] at h1
    have hsum := Finset.add_sum_erase Finset.univ (fun p ↦ marks (y p)) (Finset.mem_univ p₀)
    have hp₁ : marks (y p₀) = 1 := by omega
    have hrest (p) (hp : p ≠ p₀) : y p = (none, none) := by
      have h0 : ∑ p ∈ Finset.univ.erase p₀, marks (y p) = 0 := by omega
      have := Finset.sum_eq_zero_iff.1 h0 p (Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩)
      generalize y p = z at this
      rcases z with ⟨_ | i, _ | j⟩ <;> simp_all [marks]
    obtain ⟨r, hr⟩ := exists_mark h hp₁
    have hfac (a : Option (Fin R)) (p) (hp : p ≠ p₀) :
        markMatrix q a (y p) = if a = none then 1 else 0 := by
      rw [hrest p hp]
      cases a <;> simp [markMatrix, markPos]
    rw [Finset.sum_eq_single (Function.update (fun _ ↦ none) p₀ (some r))]
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p₀), Finset.prod_eq_one, mul_one, hr]
      · rw [markWave, ite_eq_left (card_marks_eq_one_iff.2 ⟨_, _, rfl⟩), markWave,
          ite_eq_left (hc.trans h1)]
        rw [Function.update_self, ite_eq_left rfl, ← Complex.ofReal_mul, ← mul_inv,
          ← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
        congr 4
        rw [mul_assoc, h]; ring
      · intro p hp
        have hp := (Finset.mem_erase.1 hp).1
        rw [hfac _ p hp, Function.update_of_ne hp, ite_eq_left rfl]
    · intro l _ hl
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hl
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ p) ?_)
      by_cases hpp : p = p₀
      · subst hpp
        rw [hr, ite_eq_right (by simpa using hp)]
      · rw [hfac _ p hpp, ite_eq_right (by simpa [Function.update_of_ne hpp] using hp)]
    · simp
  · -- no mark or at least two: a nonzero product preserves the number of marks
    rw [markWave, ite_eq_right (hc ▸ h1)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : (Finset.univ.filter fun p ↦ (l p).isSome).card = 1
    · refine mul_eq_zero_of_right _ ?_
      by_contra hne
      refine h1 ?_
      rw [← hl, Finset.card_filter]
      exact Finset.sum_congr rfl fun p hp ↦ marks_eq (Finset.prod_ne_zero_iff.1 hne p hp)
    · rw [markWave, ite_eq_right hl, zero_mul]

/-- The wave is a unit vector. `module: mark-wave.norm` -/
theorem markWave_norm {n R : ℕ} [NeZero n] (hR : 0 < R) :
    ∑ l : ZMod n → Option (Fin R), ‖markWave n R l‖ ^ 2 = 1 := by
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.mul_pos (Nat.pos_of_neZero n) hR).ne'
  have h := sum_markWave_smul fun l : ZMod n → Option (Fin R) ↦ starRingEnd ℂ (markWave n R l)
  have hw (a : ZMod n) (i : Fin R) : markWave n R (Function.update (fun _ ↦ none) a (some i)) =
      (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) := ite_eq_left (card_marks_eq_one_iff.2 ⟨a, i, rfl⟩)
  simp only [hw, Complex.conj_ofReal, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, Complex.mul_conj'] at h
  have h2 := inv_sqrt_mul_self (n * R)
  have h3 : ∑ l : ZMod n → Option (Fin R), (‖markWave n R l‖ : ℂ) ^ 2 = 1 := by
    rw [h, ← mul_inv_cancel₀ hN, ← h2]
    push_cast
    ring
  exact_mod_cast h3

end CftAnyons
