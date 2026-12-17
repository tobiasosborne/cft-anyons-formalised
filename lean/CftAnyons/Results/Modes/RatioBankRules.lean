/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RatioBank
public import CftAnyons.Results.Modes.PlaneWaves

/-! # The rules of the ratio bank

This file is the API of `db: ratio-bank`. The definition `RatioBank.map` is a closed formula, and
the database entry characterises the bank by three rules on plane waves. They are proved here, for
every real twist `α`, in particular for `0 < α ≤ 1`:

* (B1) is `RatioBank.map_coarse_planeWave`, for labels `-a < j ≤ a`;
* (B2) is `RatioBank.map_detail_planeWave`, for labels `-D + h ≤ q ≤ D - h`;
* (B3) is `RatioBank.map_detail_planeWave_of_mixing`, for labels `D - h < q < D + h`.

`RatioBank.exists_inputBasis` shows that the plane waves on the left of the rules form an
orthonormal basis of the input space, so that the rules determine the bank. Later modules use these
theorems and do not unfold the definition.

The first section has the two facts on plane waves that the rules rest on. Waves whose labels differ
by a multiple of `n` agree, and waves of other labels in the same coset of `ℤ` are orthogonal.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

namespace Modes

variable (n : ℕ) [NeZero n]

/-- The plane wave vector has period `n` in its label. Auxiliary to `db: ratio-bank`. -/
theorem planeWaveVec_add_int_mul (j : ℝ) (k : ℤ) :
    planeWaveVec n (j + k * n) = planeWaveVec n j := by
  have hp (x : ℝ) : planeWaveVec n (x + n) = planeWaveVec n x :=
    PiLp.ext fun y ↦ (planeWave_add_period n x y).2
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [← ih, ← hp (j + (k : ℤ) * n)]; congr 1; push_cast; ring
  | pred k ih => rw [← ih, ← hp]; congr 1; push_cast; ring

/-- Plane waves of two labels in the same coset of `ℤ` are orthogonal unless the labels are
congruent modulo `n`. Auxiliary to `db: ratio-bank`. -/
theorem inner_planeWaveVec_eq_zero (j : ℝ) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    ⟪planeWaveVec n j, planeWaveVec n (j + m)⟫_ℂ = 0 := by
  obtain ⟨e, he⟩ := (orthonormal_planeWave n j).1
  have hn : (0 : ℤ) < n := mod_cast NeZero.pos n
  have hr := Int.emod_nonneg m hn.ne'
  let r : Fin n := ⟨(m % n).toNat, by have := Int.emod_lt_of_pos m hn; omega⟩
  have hr' : ((r : ℕ) : ℝ) = (m % n : ℤ) := by
    rw [← Int.toNat_of_nonneg hr, Int.cast_natCast]
  have h₀ : planeWaveVec n j = e 0 := by simp [he]
  have h₁ : planeWaveVec n (j + m) = e r := by
    rw [he, hr', ← planeWaveVec_add_int_mul n (j + (m % n : ℤ)) (m / n), add_assoc]
    congr 2
    exact_mod_cast (Int.emod_add_ediv_mul m n).symm
  rw [h₀, h₁]
  refine e.orthonormal.inner_eq_zero fun h ↦ hm (Int.dvd_of_emod_eq_zero ?_)
  have := congrArg Fin.val h
  simp only [Fin.val_zero, r] at this
  omega

/-- A nonzero inner product of two plane waves with labels in `ℤ + α` forces the labels to be
congruent modulo `n`. Auxiliary to `db: ratio-bank`. -/
theorem exists_eq_add_int_mul_of_inner_ne_zero {α j q : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hq : ∃ k : ℤ, q = k + α) (h : ⟪planeWaveVec n q, planeWaveVec n j⟫_ℂ ≠ 0) :
    ∃ k : ℤ, q = j + k * n := by
  obtain ⟨k, rfl⟩ := hj
  obtain ⟨l, rfl⟩ := hq
  by_contra! hne
  refine h ?_
  rw [show (k : ℝ) + α = l + α + (k - l : ℤ) by push_cast; ring]
  refine inner_planeWaveVec_eq_zero n _ fun ⟨c, hc⟩ ↦ hne (-c) ?_
  have : (k : ℝ) - l = n * c := mod_cast hc
  push_cast
  linarith

/-- Plane waves of two labels in `ℤ + α` at distance less than `n` are orthonormal.
Auxiliary to `db: ratio-bank`. -/
theorem inner_planeWaveVec_of_abs_sub_lt {α j q : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hq : ∃ k : ℤ, q = k + α) (h : |j - q| < n) :
    ⟪planeWaveVec n j, planeWaveVec n q⟫_ℂ = if j = q then 1 else 0 := by
  split_ifs with hjq
  · obtain ⟨e, he⟩ := (orthonormal_planeWave n j).1
    have h₀ : planeWaveVec n j = e 0 := by simp [he]
    rw [← hjq, h₀, e.inner_eq_one]
  · by_contra h₀
    obtain ⟨k, hk⟩ := exists_eq_add_int_mul_of_inner_ne_zero n hq hj h₀
    have hn : (0 : ℝ) < n := mod_cast NeZero.pos n
    rw [hk, add_sub_cancel_left, abs_mul, Nat.abs_cast, mul_lt_iff_lt_one_left hn] at h
    have hk₀ : k = 0 := Int.abs_lt_one_iff.mp (mod_cast h)
    exact hjq (by simpa [hk₀] using hk)

end Modes

/-- Consecutive labels run once through the labels of a half-open window of length `n`. -/
private theorem exists_label_Ioc_iff {n : ℕ} {c α x : ℝ} :
    (∃ i : Fin n, ((⌊c - α⌋ + 1 + (i : ℕ) : ℤ) : ℝ) + α = x) ↔
      (∃ k : ℤ, x = k + α) ∧ c < x ∧ x ≤ c + n := by
  have h₁ := Int.floor_le (c - α)
  have h₂ := Int.lt_floor_add_one (c - α)
  constructor
  · rintro ⟨i, rfl⟩
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := mod_cast i.isLt
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · rintro ⟨⟨k, rfl⟩, h₃, h₄⟩
    have h₅ : ⌊c - α⌋ < k := Int.floor_lt.mpr (by linarith)
    have h₆ : k < ⌊c - α⌋ + 1 + n := by
      rw [← @Int.cast_lt ℝ]; push_cast; linarith
    refine ⟨⟨(k - ⌊c - α⌋ - 1).toNat, by omega⟩, ?_⟩
    congr 2
    dsimp only
    omega

/-- Consecutive labels run once through the labels of a window closed on the left. -/
private theorem exists_label_Ico_iff {n : ℕ} {c α x : ℝ} :
    (∃ i : Fin n, ((⌈c - α⌉ + (i : ℕ) : ℤ) : ℝ) + α = x) ↔
      (∃ k : ℤ, x = k + α) ∧ c ≤ x ∧ x < c + n := by
  have h₁ := Int.le_ceil (c - α)
  have h₂ := Int.ceil_lt_add_one (c - α)
  constructor
  · rintro ⟨i, rfl⟩
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := mod_cast i.isLt
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
  · rintro ⟨⟨k, rfl⟩, h₃, h₄⟩
    have h₅ : ⌈c - α⌉ ≤ k := Int.ceil_le.mpr (by linarith)
    have h₆ : k < ⌈c - α⌉ + n := by
      rw [← @Int.cast_lt ℝ]; push_cast; linarith
    refine ⟨⟨(k - ⌈c - α⌉).toNat, by omega⟩, ?_⟩
    congr 2
    dsimp only
    omega

namespace RatioBank

variable (d : RatioBank) {α : ℝ}

/-- The coarse waves on the left of (B1) are orthonormal. `db: ratio-bank` -/
theorem inner_coarse_planeWave {δ ε : Fin 2} {j k : ℝ} (hj : ∃ m : ℤ, j = m + α)
    (hj₁ : -d.a < j) (hj₂ : j ≤ d.a) (hk : ∃ m : ℤ, k = m + α) (hk₁ : -d.a < k) (hk₂ : k ≤ d.a) :
    ⟪d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a)),
        d.coarse (planeWaveVec (4 * d.a) (k + 2 * (ε : ℕ) * d.a))⟫_ℂ =
      if δ = ε ∧ j = k then 1 else 0 := by
  have ha : (0 : ℝ) < d.a := mod_cast NeZero.pos d.a
  have label {x : ℝ} (hx : ∃ m : ℤ, x = m + α) (ζ : Fin 2) :
      ∃ m : ℤ, x + 2 * (ζ : ℕ) * d.a = m + α := by
    obtain ⟨m, rfl⟩ := hx
    exact ⟨m + 2 * (ζ : ℕ) * d.a, by push_cast; ring⟩
  rw [LinearIsometry.inner_map_map, Modes.inner_planeWaveVec_of_abs_sub_lt _ (label hj δ)
    (label hk ε)]
  · refine if_congr ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩ rfl rfl
    fin_cases δ <;> fin_cases ε <;> simp at h ⊢ <;> linarith
  · rw [abs_lt]
    fin_cases δ <;> fin_cases ε <;> constructor <;> push_cast <;> simp <;> linarith

/-- The detail waves on the left of (B2) and (B3) are orthonormal. `db: ratio-bank` -/
theorem inner_detail_planeWave {δ ε : Fin 2} {q r : ℝ} (hq : ∃ m : ℤ, q = m + α)
    (hq₁ : -d.shift + d.width ≤ q) (hq₂ : q < d.shift + d.width) (hr : ∃ m : ℤ, r = m + α)
    (hr₁ : -d.shift + d.width ≤ r) (hr₂ : r < d.shift + d.width) :
    ⟪d.detail δ (planeWaveVec (2 * d.shift) q), d.detail ε (planeWaveVec (2 * d.shift) r)⟫_ℂ =
      if δ = ε ∧ q = r then 1 else 0 := by
  by_cases h : δ = ε
  · subst h
    rw [LinearIsometry.inner_map_map, Modes.inner_planeWaveVec_of_abs_sub_lt _ hq hr]
    · simp
    · rw [abs_lt]; push_cast; constructor <;> linarith
  · rw [d.inner_detail_detail h]; simp [h]

/-- The plane waves on the left of the rules (B1)–(B3) form an orthonormal basis of the input space.
The functions `j` and `q` enumerate, without repetition, the labels of the coarse window `(-a, a]`
and of the detail window `[-D + h, D + h)`. `db: ratio-bank` -/
theorem exists_inputBasis (α : ℝ) :
    ∃ (j : Fin (2 * d.a) → ℝ) (q : Fin (2 * d.shift) → ℝ),
      (Function.Injective j ∧ Set.range j = {x | (∃ m : ℤ, x = m + α) ∧ -d.a < x ∧ x ≤ d.a}) ∧
      (Function.Injective q ∧ Set.range q =
        {x | (∃ m : ℤ, x = m + α) ∧ -d.shift + d.width ≤ x ∧ x < d.shift + d.width}) ∧
      ∃ e : OrthonormalBasis (Fin 2 × Fin (2 * d.a) ⊕ Fin 2 × Fin (2 * d.shift)) ℂ
          (EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift))),
        (∀ δ i, e (.inl (δ, i)) =
          d.coarse (planeWaveVec (4 * d.a) (j i + 2 * (δ : ℕ) * d.a))) ∧
        ∀ δ i, e (.inr (δ, i)) = d.detail δ (planeWaveVec (2 * d.shift) (q i)) := by
  let j (i : Fin (2 * d.a)) : ℝ := (⌊-d.a - α⌋ + 1 + (i : ℕ) : ℤ) + α
  let q (i : Fin (2 * d.shift)) : ℝ := (⌈-d.shift + d.width - α⌉ + (i : ℕ) : ℤ) + α
  have hj (x : ℝ) : (∃ i, j i = x) ↔ (∃ m : ℤ, x = m + α) ∧ -d.a < x ∧ x ≤ d.a := by
    rw [exists_label_Ioc_iff]
    push_cast
    rw [show -(d.a : ℝ) + 2 * d.a = d.a by ring]
  have hq (x : ℝ) : (∃ i, q i = x) ↔
      (∃ m : ℤ, x = m + α) ∧ -d.shift + d.width ≤ x ∧ x < d.shift + d.width := by
    rw [exists_label_Ico_iff]
    push_cast
    rw [show -(d.shift : ℝ) + d.width + 2 * d.shift = d.shift + d.width by ring]
  have hj' : Function.Injective j := fun i k h ↦ Fin.ext (by simpa [j] using h)
  have hq' : Function.Injective q := fun i k h ↦ Fin.ext (by simpa [q] using h)
  let v : Fin 2 × Fin (2 * d.a) ⊕ Fin 2 × Fin (2 * d.shift) →
      EuclideanSpace ℂ (Fin (4 * d.a) ⊕ Fin (2 * d.shift) ⊕ Fin (2 * d.shift)) :=
    Sum.elim (fun p ↦ d.coarse (planeWaveVec (4 * d.a) (j p.2 + 2 * (p.1 : ℕ) * d.a)))
      (fun p ↦ d.detail p.1 (planeWaveVec (2 * d.shift) (q p.2)))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (⟨δ, i⟩ | ⟨δ, i⟩) (⟨ε, k⟩ | ⟨ε, k⟩)
    · obtain ⟨h₁, h₂, h₃⟩ := (hj _).mp ⟨i, rfl⟩
      obtain ⟨h₄, h₅, h₆⟩ := (hj _).mp ⟨k, rfl⟩
      simp only [v, Sum.elim_inl, d.inner_coarse_planeWave h₁ h₂ h₃ h₄ h₅ h₆, hj'.eq_iff,
        Sum.inl.injEq, Prod.mk.injEq]
    · simp [v, d.inner_coarse_detail]
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false]
      exact inner_eq_zero_symm.mp (d.inner_coarse_detail _ _ _)
    · obtain ⟨h₁, h₂, h₃⟩ := (hq _).mp ⟨i, rfl⟩
      obtain ⟨h₄, h₅, h₆⟩ := (hq _).mp ⟨k, rfl⟩
      simp only [v, Sum.elim_inr, d.inner_detail_planeWave h₁ h₂ h₃ h₄ h₅ h₆, hq'.eq_iff,
        Sum.inr.injEq, Prod.mk.injEq]
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (v := v)
    (s := Set.univ) (by simp; ring) (hv.comp Subtype.val Subtype.val_injective)
  exact ⟨j, q, ⟨hj', Set.ext hj⟩, ⟨hq', Set.ext hq⟩, e, fun δ i ↦ he _ (Set.mem_univ _),
    fun δ i ↦ he _ (Set.mem_univ _)⟩

/-- The value of the bank on a coarse vector. -/
private theorem map_coarse (α : ℝ) (v : EuclideanSpace ℂ (Fin (4 * d.a))) :
    d.map α (d.coarse v) = ∑ δ : Fin 2, ∑ i : Fin (2 * d.a),
      let j : ℝ := (⌊-d.a - α⌋ + 1 + (i : ℕ) : ℤ) + α
      ⟪d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a)), d.coarse v⟫_ℂ •
        ((Real.cos (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
          (Real.sin (d.angle j) : ℂ) •
            planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b)) := by
  simp only [map, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, inner_eq_zero_symm.mp (d.inner_coarse_detail _ _ _), zero_smul,
    Finset.sum_const_zero, add_zero]

/-- Rule (B1) of the ratio bank. For a label `j ∈ ℤ + α` with `-a < j ≤ a`, the coarse wave of label
`j + 2 δ a` goes to the combination of the two fine waves of labels `j ∓ D + 2 δ b` with
coefficients `cos t(j)` and `sin t(j)`. `db: ratio-bank` -/
theorem map_coarse_planeWave (δ : Fin 2) {j : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hj₁ : -d.a < j) (hj₂ : j ≤ d.a) :
    d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
      (Real.cos (d.angle j) : ℂ) • planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) +
        (Real.sin (d.angle j) : ℂ) •
          planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b) := by
  have hw (i : Fin (2 * d.a)) := (exists_label_Ioc_iff (c := -d.a) (α := α)).mp ⟨i, rfl⟩
  have he : -(d.a : ℝ) + (2 * d.a : ℕ) = d.a := by push_cast; ring
  obtain ⟨i, rfl⟩ := (exists_label_Ioc_iff (n := 2 * d.a)).mpr ⟨hj, hj₁, hj₂.trans_eq he.symm⟩
  rw [map_coarse]
  simp only [d.inner_coarse_planeWave (hw _).1 (hw _).2.1 ((hw _).2.2.trans_eq he) hj hj₁ hj₂]
  rw [Finset.sum_eq_single δ, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun h ↦ hk (Fin.ext h)
    simp [this]
  · simp
  · intro ε _ hε
    simp [hε]
  · simp

/-- Rule (B1) at and below the mixing window. For a label `j ∈ ℤ + α` with `-a < j ≤ -h`, only the
fine wave of label `j - D + 2 δ b` remains. `db: ratio-bank` -/
theorem map_coarse_planeWave_of_le (δ : Fin 2) {j : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hj₁ : -d.a < j) (hj₂ : j ≤ -d.width) :
    d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
      planeWaveVec (4 * d.b) (j - d.shift + 2 * (δ : ℕ) * d.b) := by
  rw [d.map_coarse_planeWave δ hj hj₁ (by linarith [d.width_pos, d.a.cast_nonneg (α := ℝ)]),
    d.angle_of_le hj₂]
  simp

/-- Rule (B1) at and above the mixing window. For a label `j ∈ ℤ + α` with `h ≤ j ≤ a`, only the
fine wave of label `j + D + 2 δ b` remains. `db: ratio-bank` -/
theorem map_coarse_planeWave_of_ge (δ : Fin 2) {j : ℝ} (hj : ∃ k : ℤ, j = k + α)
    (hj₁ : d.width ≤ j) (hj₂ : j ≤ d.a) :
    d.map α (d.coarse (planeWaveVec (4 * d.a) (j + 2 * (δ : ℕ) * d.a))) =
      planeWaveVec (4 * d.b) (j + d.shift + 2 * (δ : ℕ) * d.b) := by
  rw [d.map_coarse_planeWave δ hj (by linarith [d.width_pos, d.a.cast_nonneg (α := ℝ)]) hj₂,
    d.angle_of_ge hj₁]
  simp

/-- The common form of (B2) and (B3) on the whole detail window. -/
private theorem map_detail (δ : Fin 2) {q : ℝ} (hq : ∃ k : ℤ, q = k + α)
    (hq₁ : -d.shift + d.width ≤ q) (hq₂ : q < d.shift + d.width) :
    d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)) =
      Complex.exp (d.detailPhase (q - d.shift) * Complex.I) •
        (-(Real.sin (d.angle (q - d.shift)) : ℂ) •
            planeWaveVec (4 * d.b) (q - 2 * d.shift + 2 * (δ : ℕ) * d.b) +
          (Real.cos (d.angle (q - d.shift)) : ℂ) •
            planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)) := by
  have hw (i : Fin (2 * d.shift)) :=
    (exists_label_Ico_iff (c := -d.shift + d.width) (α := α)).mp ⟨i, rfl⟩
  have he : -(d.shift : ℝ) + d.width + (2 * d.shift : ℕ) = d.shift + d.width := by
    push_cast; ring
  obtain ⟨i, rfl⟩ := (exists_label_Ico_iff (n := 2 * d.shift)).mpr ⟨hq, hq₁, hq₂.trans_eq he.symm⟩
  simp only [map, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, d.inner_coarse_detail, zero_smul, Finset.sum_const_zero, zero_add,
    d.inner_detail_planeWave (hw _).1 (hw _).2.1 ((hw _).2.2.trans_eq he) hq hq₁ hq₂]
  rw [Finset.sum_eq_single δ, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    have : (k : ℕ) ≠ i := fun h ↦ hk (Fin.ext h)
    simp [this]
  · simp
  · intro ε _ hε
    simp [hε]
  · simp

/-- Rule (B2) of the ratio bank. For a label `q ∈ ℤ + α` with `-D + h ≤ q ≤ D - h`, the wave of
label `q` on detail ring `δ` goes to the fine wave of label `q + 2 δ b`. `db: ratio-bank` -/
theorem map_detail_planeWave (δ : Fin 2) {q : ℝ} (hq : ∃ k : ℤ, q = k + α)
    (hq₁ : -d.shift + d.width ≤ q) (hq₂ : q ≤ d.shift - d.width) :
    d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)) =
      planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b) := by
  rw [d.map_detail δ hq hq₁ (by linarith [d.width_pos]), d.angle_of_le (by linarith),
    d.detailPhase_of_le (by linarith)]
  simp

/-- Rule (B3) of the ratio bank. For a label `q ∈ ℤ + α` with `D - h < q < D + h`, the wave of label
`q` on detail ring `δ` goes to the phase `exp (i φ(q - D))` times the combination of the two fine
waves of labels `q - 2 D + 2 δ b` and `q + 2 δ b` with coefficients `-sin t(q - D)` and
`cos t(q - D)`. `db: ratio-bank` -/
theorem map_detail_planeWave_of_mixing (δ : Fin 2) {q : ℝ} (hq : ∃ k : ℤ, q = k + α)
    (hq₁ : d.shift - d.width < q) (hq₂ : q < d.shift + d.width) :
    d.map α (d.detail δ (planeWaveVec (2 * d.shift) q)) =
      Complex.exp (d.detailPhase (q - d.shift) * Complex.I) •
        (-(Real.sin (d.angle (q - d.shift)) : ℂ) •
            planeWaveVec (4 * d.b) (q - 2 * d.shift + 2 * (δ : ℕ) * d.b) +
          (Real.cos (d.angle (q - d.shift)) : ℂ) •
            planeWaveVec (4 * d.b) (q + 2 * (δ : ℕ) * d.b)) :=
  d.map_detail δ hq (by linarith [d.width_lt_shift, d.width_pos]) hq₂

/-- The label at the excluded upper end of (B3). If `D + h ∈ ℤ + α`, its wave on detail ring `δ` is
that of the label `-D + h` of (B2), and goes to the fine wave of label `-D + h + 2 δ b`.
`db: ratio-bank` -/
theorem map_detail_planeWave_shift_add_width (δ : Fin 2)
    (hq : ∃ k : ℤ, (d.shift + d.width : ℝ) = k + α) :
    d.map α (d.detail δ (planeWaveVec (2 * d.shift) (d.shift + d.width))) =
      planeWaveVec (4 * d.b) (-d.shift + d.width + 2 * (δ : ℕ) * d.b) := by
  have h : (d.shift + d.width : ℝ) = -d.shift + d.width + (1 : ℤ) * (2 * d.shift : ℕ) := by
    push_cast; ring
  obtain ⟨k, hk⟩ := hq
  rw [h, Modes.planeWaveVec_add_int_mul, d.map_detail_planeWave δ
    ⟨k - 2 * d.shift, by push_cast; linarith⟩ le_rfl (by linarith [d.width_lt_shift, d.width_pos])]

end RatioBank

end CftAnyons
