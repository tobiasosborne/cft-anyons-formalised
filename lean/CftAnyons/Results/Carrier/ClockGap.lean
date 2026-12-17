/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockForm
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Kernel and gap of a clock

Module `clock-gap`. The clock form `CftAnyons.clockForm` belongs to a path between two insertions
`i : F → M` and `j : G → M` with a branch of `m` heads in shrinking subspaces `X k` of `F`.

## Main results

* `CftAnyons.ClockGap.clockForm_eq_zero_iff`: the zeros of the clock form.
* `CftAnyons.ClockGap.norms_of_clockForm_eq_zero`: the norm of a zero and of its entries.
* `CftAnyons.ClockGap.exists_zero_with_dist_bound`: the form bounds the squared distance to a zero
  with the constant
  `δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2)`.
* `CftAnyons.ClockGap.le_clockForm_of_orthogonal`: the bound on vectors orthogonal to all zeros.
* `CftAnyons.ClockGap.comparison`: a linear map whose nonzero squared singular values are at least
  `σ ^ 2` bounds the distance to its kernel.
* `CftAnyons.ClockGap.comparison_sub`: how `comparison` supplies the insertion comparison
  hypothesis of the gap bound.

The clock form results include `n = 0`, when the main path has just the edge between the
insertions. The gap bound applies whenever the intersection of the `X k` has an orthogonal
projection, including in finite dimension.
-/

public section

open scoped InnerProductSpace

namespace CftAnyons.ClockGap

section Path

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The vertices of a path are at most the sum of the edge lengths away from its start. -/
private theorem norm_sub_le_sum {n : ℕ} (a : E) (u : Fin n → E) (y : Fin n) :
    ‖u y - a‖ ≤ ∑ z : Fin n, ‖u z - (Fin.cons a u : Fin (n + 1) → E) z.castSucc‖ := by
  induction n generalizing a with
  | zero => exact y.elim0
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Fin.cons a u : Fin (n + 2) → E) (Fin.castSucc 0) = a := rfl
    have hs (z : Fin n) : (Fin.cons a u : Fin (n + 2) → E) z.succ.castSucc =
        (Fin.cons (u 0) (Fin.tail u) : Fin (n + 1) → E) z.castSucc := by
      rw [Fin.cons_self_tail]
      rfl
    simp only [h0, hs]
    cases y using Fin.cases with
    | zero => exact le_add_of_nonneg_right (by positivity)
    | succ y =>
      have := ih (u 0) (Fin.tail u) y
      have h1 : ‖u y.succ - a‖ ≤ ‖u 0 - a‖ + ‖u y.succ - u 0‖ := by
        simpa [add_comm] using norm_sub_le_norm_sub_add_norm_sub (u y.succ) (u 0) a
      exact h1.trans (by gcongr; exact this)

/-- The squared distance of a vertex from the start of a path, by the sum of the squared edges. -/
private theorem norm_sub_sq_le {n : ℕ} (a : E) (u : Fin n → E) (y : Fin n) :
    ‖u y - a‖ ^ 2 ≤
      n * ∑ z : Fin n, ‖u z - (Fin.cons a u : Fin (n + 1) → E) z.castSucc‖ ^ 2 := by
  calc ‖u y - a‖ ^ 2
      ≤ (∑ z : Fin n, ‖u z - (Fin.cons a u : Fin (n + 1) → E) z.castSucc‖) ^ 2 := by
        gcongr
        exact norm_sub_le_sum a u y
    _ ≤ _ := by
      simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun z ↦ ‖u z - (Fin.cons a u : Fin (n + 1) → E) z.castSucc‖)

omit [SeminormedAddCommGroup E] in
/-- A constant path has constant starting points of edges. -/
private theorem cons_const {n : ℕ} (a : E) (y : Fin (n + 1)) :
    (Fin.cons a (fun _ ↦ a) : Fin (n + 1) → E) y = a := by
  cases y using Fin.cases <;> simp

end Path

variable {F M G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {i : F →ₗᵢ[ℂ] M} {j : G →ₗᵢ[ℂ] M} {δ : ℝ} {n m : ℕ} {f : F} {u : Fin n → M} {g : G}

/-- Every entry of a clock vector is close to the entry that `f` prescribes. -/
private theorem dist_sq_le (w : Fin m → F) :
    (∀ y, ‖u y - δ • i f‖ ^ 2 ≤ (n + m + 1) * clockForm i j δ f u g w) ∧
    ‖j g - δ • i f‖ ^ 2 ≤ (n + m + 1) * clockForm i j δ f u g w ∧
    ∀ k, ‖w k - δ • f‖ ^ 2 ≤ (n + m + 1) * clockForm i j δ f u g w := by
  have key (y : Fin (n + 1)) : ‖(Fin.snoc u (j g) : Fin (n + 1) → M) y - δ • i f‖ ^ 2 ≤
      (n + m + 1) * clockForm i j δ f u g w := by
    refine (norm_sub_sq_le (δ • i f) (Fin.snoc u (j g) : Fin (n + 1) → M) y).trans ?_
    simp only [Fin.cons_snoc_eq_snoc_cons, Fin.snoc_castSucc, clockForm]
    push_cast
    gcongr
    · linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    · exact le_add_of_nonneg_right (by positivity)
  refine ⟨fun y ↦ by simpa using key y.castSucc, by simpa using key (Fin.last n), fun k ↦ ?_⟩
  refine (norm_sub_sq_le (δ • f) w k).trans ?_
  unfold clockForm
  gcongr
  · linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · exact le_add_of_nonneg_left (by positivity)

/-- The zeros of the clock form, without the subspaces. -/
private theorem clockForm_eq_zero_iff_entries {w : Fin m → F} :
    clockForm i j δ f u g w = 0 ↔
      j g = δ • i f ∧ (∀ y, u y = δ • i f) ∧ ∀ k, w k = δ • f := by
  constructor
  · intro h
    obtain ⟨hu, hg, hw⟩ := dist_sq_le (i := i) (j := j) (δ := δ) (f := f) (u := u) (g := g) w
    simp only [h, mul_zero, sq_nonpos_iff, norm_eq_zero, sub_eq_zero] at hu hg hw
    exact ⟨hg, hu, hw⟩
  · rintro ⟨hg, hu, hw⟩
    obtain rfl : u = fun _ ↦ δ • i f := funext hu
    obtain rfl : w = fun _ ↦ δ • f := funext hw
    have h1 (y : Fin (n + 1)) : (Fin.snoc (fun _ ↦ δ • i f) (j g) : Fin (n + 1) → M) y =
        δ • i f := by cases y using Fin.lastCases <;> simp [hg]
    simp [clockForm, h1, cons_const]

variable {X : Fin m → Submodule ℂ F}

/-- The clock form vanishes exactly when `f` lies in every `X k`, the insertion `j g` is
`δ • i f`, and all other entries are constant along the main path and along the branch.
`module: clock-gap.kernel` -/
theorem clockForm_eq_zero_iff (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (hδ : 0 < δ)
    (f : F) (u : Fin n → M) (g : G) (w : ∀ k, X k) :
    clockForm i j δ f u g (fun k ↦ (w k : F)) = 0 ↔
      (∀ k, f ∈ X k) ∧ j g = δ • i f ∧ (∀ y, u y = δ • i f) ∧ ∀ k, (w k : F) = δ • f := by
  rw [clockForm_eq_zero_iff_entries]
  refine ⟨fun h ↦ ⟨fun k ↦ ?_, h⟩, And.right⟩
  have h1 : (δ : ℂ) • f ∈ X k := by
    rw [Complex.coe_smul, ← h.2.2 k]
    exact (w k).2
  exact ((X k).smul_mem_iff (Complex.ofReal_ne_zero.2 hδ.ne')).1 h1

/-- The norm of a zero of the clock form and of each of its entries. `module: clock-gap.norm` -/
theorem norms_of_clockForm_eq_zero (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M) (hδ : 0 < δ)
    (f : F) (u : Fin n → M) (g : G) (w : ∀ k, X k)
    (h : clockForm i j δ f u g (fun k ↦ (w k : F)) = 0) :
    ‖f‖ ^ 2 + ∑ y, ‖u y‖ ^ 2 + ‖g‖ ^ 2 + ∑ k, ‖w k‖ ^ 2 =
        (1 + ((n : ℝ) + (m : ℝ) + 1) * δ ^ 2) * ‖f‖ ^ 2 ∧
      (∀ y, ‖u y‖ = δ * ‖f‖) ∧ ‖g‖ = δ * ‖f‖ ∧ ∀ k, ‖w k‖ = δ * ‖f‖ := by
  obtain ⟨hg, hu, hw⟩ := clockForm_eq_zero_iff_entries.1 h
  have hi : ‖δ • i f‖ = δ * ‖f‖ := by rw [norm_smul, i.norm_map, Real.norm_of_nonneg hδ.le]
  have hu' (y) : ‖u y‖ = δ * ‖f‖ := by rw [hu, hi]
  have hg' : ‖g‖ = δ * ‖f‖ := by rw [← j.norm_map, hg, hi]
  have hw' (k) : ‖w k‖ = δ * ‖f‖ := by
    rw [← Submodule.norm_coe, hw, norm_smul, Real.norm_of_nonneg hδ.le]
  refine ⟨?_, hu', hg', hw'⟩
  simp only [hu', hg', hw', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The branch comes close to the intersection of the spaces `X k`: if `h` is close to `δ • f`,
it is close to its projection. -/
private theorem norm_sub_starProjection_le [(⨅ k, X k).HasOrthogonalProjection]
    (hX : Antitone X) (w : ∀ k, X k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {h x : F}
    (hh : ‖x - h‖ ≤ b) (hw : ∀ k, ‖(w k : F) - x‖ ≤ a) :
    ‖h - (⨅ k, X k).starProjection h‖ ≤ b + a := by
  obtain _ | m := m
  · rw [Submodule.starProjection_eq_self_iff.2 (by simp), sub_self, norm_zero]
    positivity
  · have hmem : (w (Fin.last m) : F) ∈ ⨅ k, X k :=
      Submodule.mem_iInf _ |>.2 fun k ↦ hX (Fin.le_last k) (w _).2
    rw [Submodule.starProjection_minimal]
    refine (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; positivity⟩
      (⟨w (Fin.last m), hmem⟩ : ↥(⨅ k, X k))).trans ?_
    calc ‖h - w (Fin.last m)‖ ≤ ‖h - x‖ + ‖x - w (Fin.last m)‖ :=
          norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ b + a := by
        rw [norm_sub_rev h, norm_sub_rev x (w _)]
        exact add_le_add hh (hw _)

/-- The gap of the clock form: its value at any vector bounds the squared distance to one of its
zeros. The constant depends on no dimension. `module: clock-gap.gap` -/
theorem exists_zero_with_dist_bound (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hX : Antitone X)
    [(⨅ k, X k).HasOrthogonalProjection] {σ : ℝ} (hσ : 0 < σ)
    (hi : ∀ f g, ∃ f' g', i f' = j g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2)
    (hD : ∀ f g, i f = j g → ∃ g', i ((⨅ k, X k).starProjection f) = j g')
    (f : F) (u : Fin n → M) (g : G) (w : ∀ k, X k) :
    ∃ (f₀ : F) (u₀ : Fin n → M) (g₀ : G) (w₀ : ∀ k, X k),
      clockForm i j δ f₀ u₀ g₀ (fun k ↦ (w₀ k : F)) = 0 ∧
      δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2) *
        (‖f - f₀‖ ^ 2 + ∑ y, ‖u y - u₀ y‖ ^ 2 + ‖g - g₀‖ ^ 2 + ∑ k, ‖w k - w₀ k‖ ^ 2) ≤
      clockForm i j δ f u g (fun k ↦ (w k : F)) := by
  set e := clockForm i j δ f u g (fun k ↦ (w k : F)) with he
  have he0 : 0 ≤ e := clockForm_nonneg ..
  have hL : (1 : ℝ) ≤ n + m + 1 := by
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨a, ha0, ha⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ^ 2 = (n + m + 1) * e :=
    ⟨√((n + m + 1) * e), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  obtain ⟨hu, hg, hw⟩ := dist_sq_le (i := i) (j := j) (δ := δ) (f := f) (u := u) (g := g)
    (fun k ↦ (w k : F))
  simp only [← he, ← ha, sq_le_sq₀ (norm_nonneg _) ha0] at hu hg hw
  -- the nearby solution of `i h = j h'`
  obtain ⟨h, h', hh, hle⟩ := hi (δ • f) g
  rw [map_real_smul i i.continuous, norm_sub_rev (δ • i f)] at hle
  replace hle := hle.trans (pow_le_pow_left₀ (norm_nonneg _) hg 2)
  have hh1 : ‖δ • f - h‖ ≤ a / σ := by
    rw [le_div_iff₀' hσ, ← sq_le_sq₀ (by positivity) ha0, mul_pow]
    exact le_trans (by gcongr; exact le_add_of_nonneg_right (by positivity)) hle
  have hh2 : ‖g - h'‖ ≤ a / σ := by
    rw [le_div_iff₀' hσ, ← sq_le_sq₀ (by positivity) ha0, mul_pow]
    exact le_trans (by gcongr; exact le_add_of_nonneg_left (by positivity)) hle
  -- its projection onto the intersection of the `X k`
  have hh3 := norm_sub_starProjection_le hX w ha0 (by positivity) hh1 hw
  obtain ⟨g₀, hg₀⟩ := hD h h' hh
  have hmem := (⨅ k, X k).starProjection_apply_mem h
  set h₁ := (⨅ k, X k).starProjection h
  have hh4 : ‖h' - g₀‖ ≤ a / σ + a := by
    rwa [← j.norm_map, map_sub, ← hh, ← hg₀, ← map_sub, i.norm_map]
  have hf₁ : ‖δ • f - h₁‖ ≤ 2 * (a / σ) + a := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (δ • f) h h₁]
  have hg₁ : ‖g - g₀‖ ≤ 2 * (a / σ) + a := by
    linarith [norm_sub_le_norm_sub_add_norm_sub g h' g₀]
  have hif : ‖δ • i f - i h₁‖ = ‖δ • f - h₁‖ := by
    rw [← i.norm_map, map_sub, map_real_smul i i.continuous]
  -- all entries of the difference are at most `b`
  set b := δ⁻¹ * (2 * (a / σ) + 2 * a) with hb
  have hcb : 2 * (a / σ) + 2 * a ≤ b :=
    le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hδ).2 hδ')
  have hb1 : ‖f - δ⁻¹ • h₁‖ ≤ b := by
    rw [show f - δ⁻¹ • h₁ = δ⁻¹ • (δ • f - h₁) by rw [smul_sub, inv_smul_smul₀ hδ.ne'], norm_smul,
      Real.norm_of_nonneg (by positivity), hb]
    gcongr
    linarith
  have hb2 (y) : ‖u y - i h₁‖ ≤ b := by
    linarith [norm_sub_le_norm_sub_add_norm_sub (u y) (δ • i f) (i h₁), hu y]
  have hb3 : ‖g - g₀‖ ≤ b := by linarith
  have hb4 (k) : ‖w k - ⟨h₁, (Submodule.mem_iInf _).1 hmem k⟩‖ ≤ b := by
    rw [← Submodule.norm_coe, Submodule.coe_sub]
    linarith [norm_sub_le_norm_sub_add_norm_sub (w k : F) (δ • f) h₁, hw k]
  refine ⟨δ⁻¹ • h₁, fun _ ↦ i h₁, g₀, fun k ↦ ⟨h₁, (Submodule.mem_iInf _).1 hmem k⟩, ?_, ?_⟩
  · have : δ • i (δ⁻¹ • h₁) = i h₁ := by
      rw [← map_real_smul i i.continuous, smul_inv_smul₀ hδ.ne']
    exact clockForm_eq_zero_iff_entries.2
      ⟨by rw [this, hg₀], fun _ ↦ this.symm, fun _ ↦ (smul_inv_smul₀ hδ.ne' _).symm⟩
  calc _ ≤ δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2) *
        (b ^ 2 + ∑ _y : Fin n, b ^ 2 + b ^ 2 + ∑ _k : Fin m, b ^ 2) := by
        gcongr with y _ k _
        exacts [hb2 y, hb4 k]
    _ ≤ δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2) *
        (2 * (n + m + 1) * b ^ 2) := by
        gcongr
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [sq_nonneg b]
    _ = a ^ 2 / (n + m + 1) := by
        rw [hb]
        field_simp
        ring
    _ = e := by
        rw [ha]
        field_simp

/-- Expanding the square, without the square of the second vector. -/
private theorem norm_sq_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) : ‖x‖ ^ 2 - 2 * (⟪y, x⟫_ℂ).re ≤ ‖x - y‖ ^ 2 := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ) y x, RCLike.re_eq_complex_re]
  linarith [sq_nonneg ‖y‖]

/-- On vectors orthogonal to all zeros of the clock form, the form is bounded below by the gap
constant times the squared norm. `module: clock-gap.complement` -/
theorem le_clockForm_of_orthogonal (i : F →ₗᵢ[ℂ] M) (j : G →ₗᵢ[ℂ] M)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hX : Antitone X)
    [(⨅ k, X k).HasOrthogonalProjection] {σ : ℝ} (hσ : 0 < σ)
    (hi : ∀ f g, ∃ f' g', i f' = j g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2)
    (hD : ∀ f g, i f = j g → ∃ g', i ((⨅ k, X k).starProjection f) = j g')
    (f : F) (u : Fin n → M) (g : G) (w : ∀ k, X k)
    (hx : ∀ (f₀ : F) (u₀ : Fin n → M) (g₀ : G) (w₀ : ∀ k, X k),
      clockForm i j δ f₀ u₀ g₀ (fun k ↦ (w₀ k : F)) = 0 →
      ⟪f₀, f⟫_ℂ + ∑ y, ⟪u₀ y, u y⟫_ℂ + ⟪g₀, g⟫_ℂ + ∑ k, ⟪(w₀ k : F), w k⟫_ℂ = 0) :
    δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + (m : ℝ) + 1) ^ 2) *
        (‖f‖ ^ 2 + ∑ y, ‖u y‖ ^ 2 + ‖g‖ ^ 2 + ∑ k, ‖w k‖ ^ 2) ≤
      clockForm i j δ f u g (fun k ↦ (w k : F)) := by
  obtain ⟨f₀, u₀, g₀, w₀, h0, hle⟩ :=
    exists_zero_with_dist_bound i j hδ hδ' hX hσ hi hD f u g w
  refine le_trans ?_ hle
  gcongr ?_ * ?_
  have h1 := congrArg Complex.re (hx f₀ u₀ g₀ w₀ h0)
  simp only [Complex.add_re, Complex.re_sum, Complex.zero_re] at h1
  have h2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ norm_sq_sub_le (u y) (u₀ y)
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ norm_sq_sub_le (w k) (w₀ k)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Submodule.coe_inner] at h2 h3
  linarith [norm_sq_sub_le f f₀, norm_sq_sub_le g g₀]

section Comparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ M]

/-- If every nonzero eigenvalue of `T† T` is at least `σ ^ 2`, then `‖T v‖ ^ 2` bounds `σ ^ 2`
times the squared distance of `v` to the kernel of `T`. `module: clock-gap.comparison` -/
theorem comparison (T : V →ₗ[ℂ] M) (σ : ℝ)
    (hT : ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (T.adjoint ∘ₗ T) (μ : ℂ) → σ ^ 2 ≤ μ) (v : V) :
    ∃ v' ∈ T.ker, σ ^ 2 * ‖v - v'‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
  have hS : (T.adjoint ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  set μ := hS.eigenvalues rfl
  refine ⟨T.ker.starProjection v, T.ker.starProjection_apply_mem v, ?_⟩
  have hx : v - T.ker.starProjection v ∈ T.kerᗮ := T.ker.sub_starProjection_mem_orthogonal v
  have hTx : T v = T (v - T.ker.starProjection v) := by
    rw [map_sub, LinearMap.mem_ker.1 (T.ker.starProjection_apply_mem v), sub_zero]
  rw [hTx]
  set x := v - T.ker.starProjection v
  have h1 : ‖T x‖ ^ 2 = ∑ l, μ l * ‖⟪b l, x⟫_ℂ‖ ^ 2 := by
    have key (l) : ⟪b l, T.adjoint (T x)⟫_ℂ = μ l * ⟪b l, x⟫_ℂ := by
      have := hS (b l) x
      rw [hS.apply_eigenvectorBasis, inner_smul_left] at this
      simpa using this.symm
    apply Complex.ofReal_injective
    push_cast
    rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      ← LinearMap.adjoint_inner_right, ← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [key, ← inner_conj_symm x (b l), mul_left_comm, Complex.conj_mul']
    rfl
  rw [h1, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  by_cases hl : μ l = 0
  · have hker : b l ∈ T.ker := by
      rw [← T.ker_adjoint_comp_self, LinearMap.mem_ker, hS.apply_eigenvectorBasis]
      simp [μ] at hl
      simp [hl]
    rw [Submodule.inner_right_of_mem_orthogonal hker hx]
    simp
  · gcongr
    exact hT _ hl (hS.hasEigenvalue_eigenvalues rfl l)

/-- The insertion comparison in `exists_zero_with_dist_bound` holds if every nonzero eigenvalue
of `T† T` is at least `σ ^ 2`, for `T (f, g) = i f - j g` on the orthogonal direct sum of
`F` and `G`.
`module: clock-gap.comparison` -/
theorem comparison_sub [FiniteDimensional ℂ F] [FiniteDimensional ℂ G] (i : F →ₗᵢ[ℂ] M)
    (j : G →ₗᵢ[ℂ] M) (σ : ℝ) (T : WithLp 2 (F × G) →ₗ[ℂ] M) (hT : ∀ x, T x = i x.fst - j x.snd)
    (hσ : ∀ μ : ℝ, μ ≠ 0 → Module.End.HasEigenvalue (T.adjoint ∘ₗ T) (μ : ℂ) → σ ^ 2 ≤ μ)
    (f : F) (g : G) :
    ∃ f' g', i f' = j g' ∧ σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2 := by
  obtain ⟨v, hv, hle⟩ := comparison T σ hσ (WithLp.toLp 2 (f, g))
  rw [LinearMap.mem_ker, hT, sub_eq_zero] at hv
  exact ⟨v.fst, v.snd, hv, by simpa [WithLp.prod_norm_sq_eq_of_L2, hT] using hle⟩

end Comparison

end CftAnyons.ClockGap
