/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertBasisSum
public import CftAnyons.ForMathlib.HilbertSchmidtSum

/-!
# Real isometries with a Hilbert–Schmidt antilinear part, and the absorption of a second copy

For a bounded real-linear map `R` between complex Hilbert spaces, `R x + I • R (I • x)` is twice the
antilinear part of `R` at `x`. The sum of the squares of its norms over a Hilbert basis is, up to a
constant, the squared Hilbert–Schmidt norm of the antilinear part.

## Main results

* `CftAnyons.tsum_enorm_antilinear_eq`: the sum does not depend on the basis.
* `CftAnyons.tsum_enorm_antilinear_symm`: it is the same for the inverse of a real orthogonal map.
* `CftAnyons.summable_antilinear_comp`: maps with a finite sum are closed under composition.
* `CftAnyons.exists_absorption`: a sequence of nearly complex pairs absorbs a second copy of the
  space.

## Implementation notes

The proofs use the real inner product of `ClosedSubmodule` and real Hilbert bases. In
`exists_absorption` the isometry is a Hilbert hotel on the pairs. On the complement of the pairs its
antilinear part factors through one corner of the multiplication by `I`. The Hilbert–Schmidt sum of
that corner is the sum of its adjoint, the other corner, which the pairs control.
-/

@[expose] public section

open scoped ENNReal

namespace CftAnyons

section Antilinear

open scoped ClosedSubmodule

variable {ι κ h h₂ h₃ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [NormedAddCommGroup h₃] [InnerProductSpace ℂ h₃]

/-- Multiplication by `I` keeps the norm. -/
private theorem eNorm_I_smul (x : h) : ‖Complex.I • x‖ₑ = ‖x‖ₑ := by
  simp [eNorm_eq_nnNorm, nnNorm_smul]

/-- Multiplication by `I` is antisymmetric for the real inner product. -/
private theorem inner_I_smul_left (x y : h) :
    inner ℝ (Complex.I • x) y = -inner ℝ x (Complex.I • y) := by
  simp [ClosedSubmodule.inner_real_eq_re_inner]

/-- `‖a - b‖² ≤ 2 (‖a‖² + ‖b‖²)` in `[0, ∞]`. -/
private theorem eNorm_sub_sq_le {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a - b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have : ‖a - b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left' (nnNorm_sub_le a b) 2).trans add_sq_le
  simpa [eNorm_eq_nnNorm] using ENNReal.coe_le_coe.mpr this

/-- Twice the antilinear part of a real-linear map, `x ↦ R x + I • R (I • x)`. -/
private noncomputable def antiPart (R : h →L[ℝ] h₂) : h →L[ℝ] h₂ :=
  R + Complex.I • R ∘L (Complex.I • ContinuousLinearMap.id ℝ h)

private theorem antiPart_apply (R : h →L[ℝ] h₂) (x : h) :
    antiPart R x = R x + Complex.I • R (Complex.I • x) := rfl

private theorem antiPart_I_smul (R : h →L[ℝ] h₂) (x : h) :
    antiPart R (Complex.I • x) = -(Complex.I • antiPart R x) := by
  simp [antiPart_apply, smul_smul]

/-- Over a real Hilbert basis the sum is twice the sum over a complex one. -/
private theorem tsum_antiPart_real [CompleteSpace h₂] (e : HilbertBasis ι ℂ h)
    (b : HilbertBasis κ ℝ h) (R : h →L[ℝ] h₂) :
    ∑' k, ‖antiPart R (b k)‖ₑ ^ 2 = 2 * ∑' i, ‖antiPart R (e i)‖ₑ ^ 2 := by
  obtain ⟨c, hc, hc'⟩ := e.exists_real
  rw [(antiPart R).tsum_eNorm_apply_sq_eq b c, Summable.tsum_sum CompleteLattice.summable
    CompleteLattice.summable]
  simp [hc, hc', antiPart_I_smul, eNorm_I_smul, two_mul]

/-- The sum over a Hilbert basis is finite if the sum over some real Hilbert basis is. -/
private theorem summable_antiPart_iff [CompleteSpace h₂] (e : HilbertBasis ι ℂ h)
    (b : HilbertBasis κ ℝ h) (R : h →L[ℝ] h₂) :
    (Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2) ↔
      ∑' k, ‖antiPart R (b k)‖ₑ ^ 2 ≠ ∞ := by
  rw [summable_norm_sq_iff_tsum_eNorm_sq_ne_top, tsum_antiPart_real e b]
  simp [antiPart_apply, ENNReal.mul_eq_top]

/-- The antilinear part of the inverse of a real orthogonal map is the adjoint of its antilinear
part. -/
private theorem inner_antiPart_symm (R : h ≃ₗᵢ[ℝ] h₂) (x : h) (y : h₂) :
    inner ℝ (antiPart (R : h →L[ℝ] h₂) x) y = inner ℝ x (antiPart (R.symm : h₂ →L[ℝ] h) y) := by
  have hR (u : h) (v : h₂) : inner ℝ (R u) v = inner ℝ u (R.symm v) := by
    rw [← R.inner_map_map u, R.apply_symm_apply]
  simp [antiPart_apply, inner_add_left, inner_add_right, inner_I_smul_left, hR]

/-- Over real Hilbert bases the sums for a real orthogonal map and for its inverse agree. -/
private theorem tsum_antiPart_symm (b : HilbertBasis ι ℝ h) (c : HilbertBasis κ ℝ h₂)
    (R : h ≃ₗᵢ[ℝ] h₂) : ∑' k, ‖antiPart (R.symm : h₂ →L[ℝ] h) (c k)‖ₑ ^ 2 =
      ∑' i, ‖antiPart (R : h →L[ℝ] h₂) (b i)‖ₑ ^ 2 :=
  (b.tsum_eNorm_apply_sq_eq_of_inner_eq c (inner_antiPart_symm R)).symm

/-- The antilinear part of a product. -/
private theorem antiPart_comp_apply (R : h →L[ℝ] h₂) (S : h₂ →L[ℝ] h₃) (x : h) :
    antiPart (S ∘L R) x = antiPart S (R x) - Complex.I • S (Complex.I • antiPart R x) := by
  simp [antiPart_apply, smul_smul, sub_eq_add_neg]
  abel

/-- A bound for the antilinear part of `R` at `x'` by the one at `x`, if `I • x` is near `x'`. -/
private theorem eNorm_antiPart_sq_le (R : h →L[ℝ] h₂) (x x' : h) :
    ‖antiPart R x'‖ₑ ^ 2 ≤ 2 * (‖antiPart R x‖ₑ ^ 2 +
      ‖antiPart R‖ₑ ^ 2 * ‖Complex.I • x - x'‖ₑ ^ 2) := by
  have h₁ : antiPart R x' = antiPart R (Complex.I • x) - antiPart R (Complex.I • x - x') := by
    rw [map_sub, sub_sub_cancel]
  rw [h₁, antiPart_I_smul]
  refine (eNorm_sub_sq_le _ _).trans ?_
  rw [eNorm_neg, eNorm_I_smul, ← mul_pow]
  gcongr
  exact (antiPart R).le_opENorm _

/-- A bound for the antilinear part of `R` at `x`, if `I • x` is near `x'`. -/
private theorem eNorm_antiPart_sq_le' (R : h →L[ℝ] h₂) (x x' : h) :
    ‖antiPart R x‖ₑ ^ 2 ≤ 2 * (‖R x + Complex.I • R x'‖ₑ ^ 2 +
      ‖R‖ₑ ^ 2 * ‖Complex.I • x - x'‖ₑ ^ 2) := by
  have h₁ : antiPart R x =
      (R x + Complex.I • R x') - Complex.I • -(R (Complex.I • x - x')) := by
    simp [antiPart_apply, smul_sub]
    abel
  rw [h₁]
  refine (eNorm_sub_sq_le _ _).trans ?_
  rw [eNorm_I_smul, eNorm_neg, ← mul_pow]
  gcongr
  exact R.le_opENorm _

/-- If `T x = (x, 0)` for all `x` orthogonal to nearly complex pairs `v i`, `v' i` that are
orthonormal for the real inner product, then the antilinear part of `T` has a finite sum over the
rest of a real Hilbert basis. -/
private theorem tsum_antiPart_compl_ne_top [CompleteSpace h] {v v' : ι → h}
    (b : HilbertBasis ((ι ⊕ ι) ⊕ κ) ℝ h) (hv : ∀ i, b (.inl (.inl i)) = v i)
    (hv' : ∀ i, b (.inl (.inr i)) = v' i)
    (hδ : ∑' i, ‖Complex.I • v i - v' i‖ₑ ^ 2 ≠ ∞) {T : h →L[ℝ] WithLp 2 (h × h)}
    (hT : ∀ x, (∀ i, inner ℝ (v i) x = 0 ∧ inner ℝ (v' i) x = 0) → T x = .toLp 2 (x, 0)) :
    ∑' k, ‖antiPart T (b (.inr k))‖ₑ ^ 2 ≠ ∞ := by
  classical
  have hb := orthonormal_iff_ite.mp b.orthonormal
  let K : Submodule ℝ h := Submodule.span ℝ (Set.range (b ∘ .inl))
  let Q := Kᗮ.starProjection
  -- `Q` is the projection onto the complement of the pairs.
  have hQr (k : κ) : Q (b (.inr k)) = b (.inr k) := by
    refine Submodule.starProjection_eq_self_iff.mpr <|
      (Submodule.mem_orthogonal' _ _).mpr fun u hu ↦ ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; simp [hb]
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hQl (i) : Q (b (.inl i)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.le_orthogonal_orthogonal K (Submodule.subset_span ⟨i, rfl⟩))
  have hQ (x : h) : ‖Q x‖ₑ ≤ ‖x‖ₑ := by
    rw [eNorm_le_iff_norm_le]
    exact Kᗮ.norm_starProjection_apply_le x
  -- `L` vanishes on that complement.
  let L := T - (WithLp.prodContinuousLinearEquiv 2 ℝ h h).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.inl ℝ h h
  have hLQ (x : h) : L (Q x) = 0 := by
    have hx (i) : inner ℝ (b (.inl i)) (Q x) = 0 :=
      Kᗮ.starProjection_apply_mem x _ (Submodule.subset_span ⟨i, rfl⟩)
    have : T (Q x) = .toLp 2 (Q x, 0) := hT _ fun i ↦ by
      rw [← hv, ← hv']
      exact ⟨hx _, hx _⟩
    simp [L, this]
  -- `A` and `A'` are the two corners of the multiplication by `I`.
  let A (x : h) : h := Complex.I • Q x - Q (Complex.I • Q x)
  let A' (x : h) : h := -Q (Complex.I • (x - Q x))
  have hA : ∑' k, ‖A (b k)‖ₑ ^ 2 = ∑' k, ‖A' (b k)‖ₑ ^ 2 := by
    refine b.tsum_eNorm_apply_sq_eq_of_inner_eq b fun x y ↦ ?_
    simp only [A, A', Q, inner_sub_left, inner_neg_right, inner_I_smul_left, smul_sub, map_sub,
      inner_sub_right, Submodule.inner_starProjection_left_eq_right]
    ring
  have hA' : ∑' k, ‖A' (b k)‖ₑ ^ 2 ≤ 2 * ∑' i, ‖Complex.I • v i - v' i‖ₑ ^ 2 := by
    rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable, two_mul]
    have h₀ (k : κ) : A' (b (.inr k)) = 0 := by simp [A', hQr]
    simp only [h₀, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, tsum_zero,
      add_zero]
    refine add_le_add (tsum_le_tsum fun i ↦ ?_) (tsum_le_tsum fun i ↦ ?_)
    · have : A' (b (.inl (.inl i))) = -Q (Complex.I • v i - v' i) := by
        simp [A', hQl, ← hv, ← hv']
      rw [this, eNorm_neg]
      gcongr
      exact hQ _
    · have : A' (b (.inl (.inr i))) = Q (Complex.I • (Complex.I • v i - v' i)) := by
        simp [A', hQl, ← hv, ← hv', smul_sub, smul_smul]
      rw [this, ← eNorm_I_smul (Complex.I • v i - v' i)]
      gcongr
      exact hQ _
  have hT' (k : κ) : antiPart T (b (.inr k)) = Complex.I • L (A (b (.inr k))) := by
    have h₁ : T (b (.inr k)) = .toLp 2 (b (.inr k), 0) := by
      have := hLQ (b (.inr k))
      rw [hQr] at this
      simpa [L, sub_eq_zero] using this
    have h₂ : L (A (b (.inr k))) = L (Complex.I • b (.inr k)) := by
      simp only [A, map_sub, hLQ, hQr, sub_zero]
    have h₃ : Complex.I • WithLp.toLp 2 (Complex.I • b (.inr k), (0 : h)) =
        -WithLp.toLp 2 (b (.inr k), (0 : h)) := by
      rw [← WithLp.toLp_smul, ← WithLp.toLp_neg]
      simp [smul_smul]
    rw [h₂, antiPart_apply, h₁]
    simp [L, smul_sub, h₃, add_comm]
  refine ne_top_of_le_ne_top (b := ‖L‖ₑ ^ 2 * (2 * ∑' i, ‖Complex.I • v i - v' i‖ₑ ^ 2))
    (by finiteness) ?_
  calc ∑' k, ‖antiPart T (b (.inr k))‖ₑ ^ 2
      ≤ ∑' k, ‖L‖ₑ ^ 2 * ‖A (b (.inr k))‖ₑ ^ 2 := tsum_le_tsum fun k ↦ by
        rw [hT', eNorm_I_smul, ← mul_pow]
        gcongr
        exact L.le_opENorm _
    _ = ‖L‖ₑ ^ 2 * ∑' k, ‖A (b (.inr k))‖ₑ ^ 2 := ENNReal.tsum_mul_left
    _ ≤ ‖L‖ₑ ^ 2 * ∑' k, ‖A (b k)‖ₑ ^ 2 := by
        gcongr
        rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
        exact le_add_self
    _ ≤ _ := by
        rw [hA]
        gcongr

/-- The antilinear part of a product has a finite sum if both factors do. -/
private theorem tsum_antiPart_comp_ne_top [CompleteSpace h₃] (b : HilbertBasis ι ℝ h)
    (c : HilbertBasis κ ℝ h₂) {R : h →L[ℝ] h₂} {S : h₂ →L[ℝ] h₃}
    (hR : ∑' i, ‖antiPart R (b i)‖ₑ ^ 2 ≠ ∞) (hS : ∑' k, ‖antiPart S (c k)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ‖antiPart (S ∘L R) (b i)‖ₑ ^ 2 ≠ ∞ := by
  have hSR := ne_top_of_le_ne_top (by finiteness)
    ((antiPart S).tsum_eNorm_comp_apply_sq_le_right R b c)
  refine ne_top_of_le_ne_top (b := ∑' i, 2 * (‖(antiPart S ∘L R) (b i)‖ₑ ^ 2 +
    ‖S‖ₑ ^ 2 * ‖antiPart R (b i)‖ₑ ^ 2)) ?_ (tsum_le_tsum fun i ↦ ?_)
  · rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
    finiteness
  · rw [antiPart_comp_apply, ← mul_pow]
    refine (eNorm_sub_sq_le _ _).trans ?_
    gcongr
    · rfl
    · rw [eNorm_I_smul, ← eNorm_I_smul (antiPart R (b i))]
      exact S.le_opENorm _

/-- `exists_absorption` in terms of the real inner product. -/
private theorem exists_absorption_real (e : HilbertBasis ℕ ℂ h) {g g' : ℕ → h}
    (hg : Orthonormal ℝ (Sum.elim g g')) (hδ : ∑' n, ‖Complex.I • g n - g' n‖ₑ ^ 2 ≠ ∞) :
    ∃ T : h ≃ₗᵢ[ℝ] WithLp 2 (h × h),
      (∀ x, (∀ n, inner ℝ (g n) x = 0 ∧ inner ℝ (g' n) x = 0) → T x = .toLp 2 (x, 0)) ∧
      Summable fun n ↦ ‖T (e n) + Complex.I • T (Complex.I • e n)‖ ^ 2 := by
  have := e.completeSpace
  obtain ⟨f, hf, hf'⟩ := e.exists_real
  obtain ⟨w, b, hb⟩ := hg.exists_hilbertBasis_sum
  -- The even pairs go to the pairs in the first copy, the odd ones to `e n`, `I • e n`.
  let ρ := Equiv.natSumNatEquivNat.symm
  let σ : ℕ ⊕ ℕ ≃ (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ) := (ρ.sumCongr ρ).trans (.sumSumSumComm ℕ ℕ ℕ ℕ)
  have hσ (n) : σ (.inl n) = (ρ n).map .inl .inl := by
    change Equiv.sumSumSumComm ℕ ℕ ℕ ℕ (.inl (ρ n)) = _
    cases ρ n <;> rfl
  have hσ' (n) : σ (.inr n) = (ρ n).map .inr .inr := by
    change Equiv.sumSumSumComm ℕ ℕ ℕ ℕ (.inr (ρ n)) = _
    cases ρ n <;> rfl
  obtain ⟨T, hT, hT₀⟩ := hg.exists_isometryEquiv_prod f σ
  have hT₀ (x : h) (hx : ∀ n, inner ℝ (g n) x = 0 ∧ inner ℝ (g' n) x = 0) :
      T x = .toLp 2 (x, 0) :=
    hT₀ x <| Sum.forall.mpr ⟨fun n ↦ (hx n).1, fun n ↦ (hx n).2⟩
  have hpair (n) : ‖T (g n) + Complex.I • T (g' n)‖ₑ ^ 2 =
      Sum.elim (fun m ↦ ‖Complex.I • g m - g' m‖ₑ ^ 2) (fun _ ↦ 0) (ρ n) := by
    have h₁ := hT (.inl n)
    have h₂ := hT (.inr n)
    simp only [Sum.elim_inl, Sum.elim_inr, hσ, hσ'] at h₁ h₂
    rw [h₁, h₂]
    rcases ρ n with m | m
    · have : WithLp.toLp 2 (g m, (0 : h)) + Complex.I • WithLp.toLp 2 (g' m, (0 : h)) =
          .toLp 2 (-Complex.I • (Complex.I • g m - g' m), 0) := by
        rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
        simp [smul_sub, smul_smul]
      simp only [Sum.map_inl, Sum.elim_inl, Sum.elim_inr, this, eNorm_eq_nnNorm]
      simp [nnNorm_smul]
    · have : WithLp.toLp 2 ((0 : h), f (.inl m)) + Complex.I • WithLp.toLp 2 ((0 : h), f (.inr m)) =
          0 := by
        rw [← WithLp.toLp_smul, ← WithLp.toLp_add]
        simp [hf, hf', smul_smul]
      simp [this]
  have hsum : ∑' n, ‖T (g n) + Complex.I • T (g' n)‖ₑ ^ 2 ≠ ∞ := by
    simp only [hpair]
    rw [ρ.tsum_eq, Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    simpa using hδ
  have h₁ : ∑' n, ‖antiPart (T : h →L[ℝ] WithLp 2 (h × h)) (g n)‖ₑ ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ eNorm_antiPart_sq_le' _ (g n) (g' n))
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.mpr ⟨hsum, by finiteness⟩)
  have h₂ : ∑' n, ‖antiPart (T : h →L[ℝ] WithLp 2 (h × h)) (g' n)‖ₑ ^ 2 ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ eNorm_antiPart_sq_le _ (g n) (g' n))
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
    finiteness
  refine ⟨T, hT₀, (summable_antiPart_iff e b (T : h →L[ℝ] WithLp 2 (h × h))).mpr ?_⟩
  rw [Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa only [hb, Sum.elim_inl] using h₁
  · simpa only [hb, Sum.elim_inr] using h₂
  · exact tsum_antiPart_compl_ne_top b (fun n ↦ hb (.inl n)) (fun n ↦ hb (.inr n)) hδ hT₀

/-- The hypotheses of `exists_absorption` say that the vectors `g n` and `g' n` together are
orthonormal for the real inner product. -/
private theorem orthonormal_sumElim {g g' : ℕ → h}
    (hg : ∀ m n, (inner ℂ (g m) (g n)).re = if m = n then 1 else 0)
    (hg' : ∀ m n, (inner ℂ (g' m) (g' n)).re = if m = n then 1 else 0)
    (hgg' : ∀ m n, (inner ℂ (g m) (g' n)).re = 0) : Orthonormal ℝ (Sum.elim g g') := by
  rw [orthonormal_iff_ite]
  rintro (m | m) (n | n)
  · simpa [ClosedSubmodule.inner_real_eq_re_inner] using hg m n
  · simpa [ClosedSubmodule.inner_real_eq_re_inner] using hgg' m n
  · rw [real_inner_comm]
    simpa [ClosedSubmodule.inner_real_eq_re_inner] using hgg' n m
  · simpa [ClosedSubmodule.inner_real_eq_re_inner] using hg' m n

end Antilinear

/-- The Hilbert–Schmidt sum of the antilinear part of a bounded real-linear map does not depend on
the Hilbert basis. `module: hilbert-schmidt-absorption.basis` -/
theorem tsum_enorm_antilinear_eq {ι κ h h₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    (e : HilbertBasis ι ℂ h) (e' : HilbertBasis κ ℂ h) (R : h →L[ℝ] h₂) :
    ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 =
      ∑' k, ‖R (e' k) + Complex.I • R (Complex.I • e' k)‖ₑ ^ 2 := by
  obtain ⟨b, -, -⟩ := e.exists_real
  have := (tsum_antiPart_real e b R).symm.trans (tsum_antiPart_real e' b R)
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp this

/-- The Hilbert–Schmidt sums of the antilinear parts of a real orthogonal map and of its inverse
agree. `module: hilbert-schmidt-absorption.symm` -/
theorem tsum_enorm_antilinear_symm {ι κ h h₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂) (R : h ≃ₗᵢ[ℝ] h₂) :
    ∑' k, ‖R.symm (e₂ k) + Complex.I • R.symm (Complex.I • e₂ k)‖ₑ ^ 2 =
      ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 := by
  have := e.completeSpace
  have := e₂.completeSpace
  obtain ⟨b, -, -⟩ := e.exists_real
  obtain ⟨c, -, -⟩ := e₂.exists_real
  have := tsum_antiPart_symm b c R
  rw [tsum_antiPart_real e b, tsum_antiPart_real e₂ c] at this
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp this

/-- The bounded real-linear maps with a Hilbert–Schmidt antilinear part are closed under
composition. `module: hilbert-schmidt-absorption.comp` -/
theorem summable_antilinear_comp {ι κ h h₂ h₃ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup h₃] [InnerProductSpace ℂ h₃] [CompleteSpace h₃]
    (e : HilbertBasis ι ℂ h) (e₂ : HilbertBasis κ ℂ h₂) (R : h →L[ℝ] h₂) (S : h₂ →L[ℝ] h₃)
    (hR : Summable fun i ↦ ‖R (e i) + Complex.I • R (Complex.I • e i)‖ ^ 2)
    (hS : Summable fun k ↦ ‖S (e₂ k) + Complex.I • S (Complex.I • e₂ k)‖ ^ 2) :
    Summable fun i ↦ ‖S (R (e i)) + Complex.I • S (R (Complex.I • e i))‖ ^ 2 := by
  have := e₂.completeSpace
  obtain ⟨b, -, -⟩ := e.exists_real
  obtain ⟨c, -, -⟩ := e₂.exists_real
  exact (summable_antiPart_iff e b (S ∘L R)).mpr <| tsum_antiPart_comp_ne_top b c
    ((summable_antiPart_iff e b R).mp hR) ((summable_antiPart_iff e₂ c S).mp hS)

/-- Let `g n`, `g' n` be pairs that are together orthonormal for the real inner product and nearly
complex, `I • g n ≈ g' n` with square summable errors. Then there is a real orthogonal map of `h`
onto `h ⊕ h` that is `x ↦ (x, 0)` on the complement of all pairs and has a Hilbert–Schmidt
antilinear part. `module: hilbert-schmidt-absorption.absorption` -/
theorem exists_absorption {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (e : HilbertBasis ℕ ℂ h) (g g' : ℕ → h)
    (hg : ∀ m n, (inner ℂ (g m) (g n)).re = if m = n then 1 else 0)
    (hg' : ∀ m n, (inner ℂ (g' m) (g' n)).re = if m = n then 1 else 0)
    (hgg' : ∀ m n, (inner ℂ (g m) (g' n)).re = 0)
    (hJ : Summable fun n ↦ ‖Complex.I • g n - g' n‖ ^ 2) :
    ∃ T : h ≃ₗᵢ[ℝ] WithLp 2 (h × h),
      (∀ x, (∀ n, (inner ℂ (g n) x).re = 0 ∧ (inner ℂ (g' n) x).re = 0) →
        T x = WithLp.toLp 2 (x, 0)) ∧
      Summable fun n ↦ ‖T (e n) + Complex.I • T (Complex.I • e n)‖ ^ 2 :=
  exists_absorption_real e (orthonormal_sumElim hg hg' hgg')
    (summable_norm_sq_iff_tsum_eNorm_sq_ne_top.mp hJ)

end CftAnyons
