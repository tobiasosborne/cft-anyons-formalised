/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisWeightedShift
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.SetTheory.Cardinal.Order

/-!
# Every Hilbert space has a Fock representation

Let `e` be a Hilbert basis of `h`, indexed by a linearly ordered type `ι`. On a Hilbert space with a
basis `b` indexed by the finite subsets of `ι`, the field of `z • e i` maps `b S` to a multiple of
`b (S ∆ {i})`. The factor is `z` if `i` is created and `conj z` if it is annihilated, times a sign
for each member of `S` below `i`. The field on finite combinations of the `e i` satisfies
`c z ^ 2 = ‖z‖ ^ 2`, hence it extends to `h` by continuity.
-/

@[expose] public section

open Set
open scoped InnerProductSpace symmDiff ComplexConjugate

namespace CftAnyons

section Weight

variable {ι : Type*} [LinearOrder ι]

/-- The product of the signs `-1` over the members of `S` below `i`. -/
private noncomputable def sgn (i : ι) (S : Finset ι) : ℂ := ∏ k ∈ S, if k < i then -1 else 1

/-- The coefficient of the field of `z • e i` at the basis vector of `S`. -/
private noncomputable def weight (i : ι) (z : ℂ) (S : Finset ι) : ℂ :=
  sgn i S * if i ∈ S then conj z else z

private theorem sgn_toggle (i j : ι) (S : Finset ι) :
    sgn i (S ∆ {j}) = (if j < i then -1 else 1) * sgn i S := by
  have hs : (if j < i then (-1 : ℂ) else 1) * (if j < i then -1 else 1) = 1 := by split_ifs <;> simp
  by_cases hj : j ∈ S
  · have : S ∆ {j} = S.erase j := by
      ext k; by_cases hk : k = j <;> simp [Finset.mem_symmDiff, hk, hj]
    rw [this, sgn, sgn, ← Finset.mul_prod_erase S _ hj, ← mul_assoc, hs, one_mul]
  · have : S ∆ {j} = insert j S := by
      ext k; by_cases hk : k = j <;> simp [Finset.mem_symmDiff, hk, hj]
    rw [this, sgn, sgn, Finset.prod_insert hj]

private theorem sgn_mul_self (i : ι) (S : Finset ι) : sgn i S * sgn i S = 1 := by
  rw [sgn, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ ↦ by split_ifs <;> simp

private theorem conj_sgn (i : ι) (S : Finset ι) : conj (sgn i S) = sgn i S := by
  rw [sgn, map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> simp

private theorem norm_weight (i : ι) (z : ℂ) (S : Finset ι) : ‖weight i z S‖ = ‖z‖ := by
  have h : ‖sgn i S‖ = 1 := by
    rw [sgn, norm_prod]
    exact Finset.prod_eq_one fun k _ ↦ by split_ifs <;> simp
  rw [weight, norm_mul, h, one_mul]
  split_ifs <;> simp

private theorem weight_toggle_self (i : ι) (z : ℂ) (S : Finset ι) :
    weight i z (S ∆ {i}) = conj (weight i z S) := by
  rw [weight, weight, sgn_toggle, map_mul, conj_sgn]
  by_cases hi : i ∈ S <;> simp [Finset.mem_symmDiff, hi]

private theorem weight_mul_self (i : ι) (z w : ℂ) (S : Finset ι) :
    weight i w S * weight i z (S ∆ {i}) + weight i z S * weight i w (S ∆ {i}) =
      ((2 * (conj z * w).re : ℝ) : ℂ) := by
  have h : ((2 * (conj z * w).re : ℝ) : ℂ) = conj z * w + z * conj w := by
    rw [← Complex.add_conj, map_mul, Complex.conj_conj]
  rw [h, weight_toggle_self, weight_toggle_self, weight, weight, map_mul, map_mul, conj_sgn]
  split_ifs
  · rw [Complex.conj_conj, Complex.conj_conj]
    linear_combination (conj z * w + z * conj w) * sgn_mul_self i S
  · linear_combination (conj z * w + z * conj w) * sgn_mul_self i S

private theorem weight_anticomm {i j : ι} (hij : i ≠ j) (z w : ℂ) (S : Finset ι) :
    weight j w S * weight i z (S ∆ {j}) + weight i z S * weight j w (S ∆ {i}) = 0 := by
  have hi : i ∈ S ∆ {j} ↔ i ∈ S := by simp [Finset.mem_symmDiff, hij]
  have hj : j ∈ S ∆ {i} ↔ j ∈ S := by simp [Finset.mem_symmDiff, hij.symm]
  simp only [weight, sgn_toggle, hi, hj]
  rcases hij.lt_or_gt with h | h <;> simp only [h, h.not_gt, ite_true, ite_false] <;> ring

end Weight

section Field

variable {ι F : Type*} [LinearOrder ι] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The fields `V i z` of the vectors `z • e i` act on the basis `b` by the weights. -/
private def IsModes (b : HilbertBasis (Finset ι) ℂ F) (V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F)) : Prop :=
  ∀ i z S, V i z (b S) = weight i z S • b (S ∆ {i})

/-- The fields of the multiples of the basis vectors. -/
private theorem exists_modes (b : HilbertBasis (Finset ι) ℂ F) :
    ∃ V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F), IsModes b V := by
  choose V hV using fun (i : ι) (z : ℂ) ↦ b.exists_apply_eq_smul_perm
    (symmDiff_left_involutive {i}).toPerm (norm_nonneg z) fun S ↦ (norm_weight i z S).le
  replace hV (i z S) : V i z (b S) = weight i z S • b (S ∆ {i}) := hV i z S
  refine ⟨fun i ↦ ⟨⟨V i, fun z w ↦ b.ext_clm fun S ↦ ?_⟩, fun r z ↦ b.ext_clm fun S ↦ ?_⟩, hV⟩
  · rw [add_apply, hV, hV, hV, ← add_smul]
    congr 1
    simp only [weight]
    split_ifs <;> simp [mul_add]
  · rw [RingHom.id_apply, smul_apply, hV, hV, ← Complex.coe_smul r (_ • _), smul_smul]
    congr 1
    simp only [weight]
    split_ifs <;> simp <;> ring

private theorem isSelfAdjoint_mode {b : HilbertBasis (Finset ι) ℂ F} {V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F)}
    (hV : IsModes b V) (i : ι) (z : ℂ) : IsSelfAdjoint (V i z) := by
  refine HilbertBasis.isSelfAdjoint_of_inner_eq b fun S R ↦ ?_
  rw [hV i z S, hV i z R, inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal,
    orthonormal_iff_ite.1 b.orthonormal]
  by_cases h : S ∆ {i} = R
  · subst h
    simp [weight_toggle_self]
  · have h' : S ≠ R ∆ {i} := by
      rintro rfl
      simp at h
    simp [h, h']

omit [CompleteSpace F] in
private theorem mode_anticomm {b : HilbertBasis (Finset ι) ℂ F} {V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F)}
    (hV : IsModes b V) (i j : ι) (z w : ℂ) : V i z * V j w + V j w * V i z =
      ((2 * (if i = j then conj z * w else 0).re : ℝ) : ℂ) • 1 := by
  refine HilbertBasis.ext_clm b fun S ↦ ?_
  simp only [add_apply, mul_apply_eq_comp, hV _ _ _, map_smul, smul_smul, smul_apply,
    one_apply_eq_self]
  rw [symmDiff_right_comm S {i} {j}, ← add_smul]
  split_ifs with h
  · subst h
    rw [weight_mul_self, symmDiff_symmDiff_cancel_right]
  · rw [weight_anticomm h]
    simp

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

omit [CompleteSpace F] in
/-- The canonical anticommutation relations on finite combinations of the basis vectors. -/
private theorem sum_anticomm (e : HilbertBasis ι ℂ h)
    {b : HilbertBasis (Finset ι) ℂ F} {V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F)}
    (hV : IsModes b V) (x y : ι →₀ ℂ) :
    Finsupp.lsum ℝ V x * Finsupp.lsum ℝ V y + Finsupp.lsum ℝ V y * Finsupp.lsum ℝ V x =
      ((2 * (⟪Finsupp.linearCombination ℂ e x, Finsupp.linearCombination ℂ e y⟫_ℂ).re : ℝ) : ℂ) •
        1 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, inner_add_left, Complex.add_re, mul_add, Complex.ofReal_add, add_smul,
      ← hx, ← hx', add_mul]
    abel
  | single i z =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      simp only [map_add, inner_add_right, Complex.add_re, mul_add, Complex.ofReal_add, add_smul,
        ← hy, ← hy', add_mul]
      abel
    | single j w =>
      simp only [Finsupp.lsum_single, mode_anticomm hV, Finsupp.linearCombination_single,
        inner_smul_left, inner_smul_right, orthonormal_iff_ite.1 e.orthonormal]
      split_ifs <;> simp [mul_comm]

private theorem isSelfAdjoint_sum {b : HilbertBasis (Finset ι) ℂ F} {V : ι → ℂ →ₗ[ℝ] (F →L[ℂ] F)}
    (hV : IsModes b V) (x : ι →₀ ℂ) : IsSelfAdjoint (Finsupp.lsum ℝ V x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact hx.add hy
  | single i z => simpa using isSelfAdjoint_mode hV i z

/-- A self-adjoint operator with square `r ^ 2` has norm at most `r`. -/
private theorem norm_le_of_mul_self {A : F →L[ℂ] F} (hA : IsSelfAdjoint A) {r : ℝ} (hr : 0 ≤ r)
    (h : A * A = ((r ^ 2 : ℝ) : ℂ) • 1) : ‖A‖ ≤ r := by
  refine abs_le_of_sq_le_sq' ?_ hr |>.2
  rw [← hA.norm_mul_self, h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r)]
  exact mul_le_of_le_one_right (sq_nonneg r) ContinuousLinearMap.norm_id_le

/-- The field on `h`: the continuous extension from the finite combinations. -/
private theorem exists_field (e : HilbertBasis ι ℂ h) (b : HilbertBasis (Finset ι) ℂ F) :
    ∃ c : h →L[ℝ] (F →L[ℂ] F), (∀ f, IsSelfAdjoint (c f)) ∧
      (∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) ∧
      ∀ i z S, c (z • e i) (b S) = weight i z S • b (S ∆ {i}) := by
  obtain ⟨V, hV⟩ := exists_modes b
  let θ : (ι →₀ ℂ) →ₗ[ℝ] h := (Finsupp.linearCombination ℂ e).restrictScalars ℝ
  have hθ : DenseRange θ := by
    have : range θ = Submodule.span ℂ (range e) := by
      rw [← Finsupp.range_linearCombination]; rfl
    rw [DenseRange, this, Submodule.dense_iff_topologicalClosure_eq_top, e.dense_span]
  have hsq (x) : Finsupp.lsum ℝ V x * Finsupp.lsum ℝ V x = ((‖θ x‖ ^ 2 : ℝ) : ℂ) • 1 := by
    have h2 := sum_anticomm e hV x x
    have h3 : (⟪θ x, θ x⟫_ℂ).re = ‖θ x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    change _ = ((2 * (⟪θ x, θ x⟫_ℂ).re : ℝ) : ℂ) • 1 at h2
    rw [h3, ← two_smul ℂ, Complex.ofReal_mul, mul_smul] at h2
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) h2
  have hn (x) : ‖Finsupp.lsum ℝ V x‖ ≤ 1 * ‖θ x‖ := by
    rw [one_mul]
    exact norm_le_of_mul_self (isSelfAdjoint_sum hV x) (norm_nonneg _) (hsq x)
  let c := (Finsupp.lsum ℝ V).extendOfNorm θ
  have hc (x) : c (θ x) = Finsupp.lsum ℝ V x := LinearMap.extendOfNorm_eq hθ ⟨1, hn⟩ x
  refine ⟨c, fun f ↦ ?_, fun f ↦ ?_, fun i z S ↦ ?_⟩
  · refine hθ.induction_on (p := fun f ↦ IsSelfAdjoint (c f)) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    rw [hc]
    exact isSelfAdjoint_sum hV x
  · refine hθ.induction_on (p := fun f ↦ c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
    rw [hc, hsq]
  · have : z • e i = θ (Finsupp.single i z) := by simp [θ]
    rw [this, hc, Finsupp.lsum_single, hV i z S]

/-- A field that acts on the basis by the weights is a Fock representation with vacuum `b ∅`. -/
private theorem isFockRep_of_basis (e : HilbertBasis ι ℂ h) (b : HilbertBasis (Finset ι) ℂ F)
    {c : h →L[ℝ] (F →L[ℂ] F)} (hs : ∀ f, IsSelfAdjoint (c f))
    (hm : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1)
    (hc : ∀ i z S, c (z • e i) (b S) = weight i z S • b (S ∆ {i})) :
    IsFockRep (c : h →ₗ[ℝ] (F →L[ℂ] F)) (b ∅) where
  isSelfAdjoint := hs
  mul_self := hm
  annihilate f := by
    have hd : Dense (Submodule.span ℂ (range e) : Set h) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span
    refine hd.induction (P := fun f ↦ c f (b ∅) + Complex.I • c (Complex.I • f) (b ∅) = 0)
      (fun f hf ↦ ?_) (isClosed_eq (by fun_prop) (by fun_prop)) f
    induction hf using Submodule.closure_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      have := congr($hx + $hy)
      rw [add_zero] at this
      rw [← this]
      simp only [smul_add, map_add, add_apply]
      abel
    | smul_mem z x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [smul_smul, hc, hc, smul_smul, ← add_smul]
      simp [weight, sgn, ← mul_assoc]
  norm_vacuum := b.orthonormal.1 ∅
  cyclic := by
    let A := Algebra.adjoin ℂ (range c)
    let K : Submodule ℂ F := (Subalgebra.toSubmodule A).map
      (ContinuousLinearMap.apply ℂ F (b ∅) : (F →L[ℂ] F) →ₗ[ℂ] F)
    have hK (S : Finset ι) : b S ∈ K := by
      induction S using Finset.induction_on with
      | empty => exact ⟨1, A.one_mem, rfl⟩
      | insert i S hi hS =>
        obtain ⟨T, hT, hTS⟩ := hS
        refine ⟨sgn i S • (c (e i) * T), A.smul_mem (A.mul_mem
          (Algebra.subset_adjoin ⟨_, rfl⟩) hT) _, ?_⟩
        change T (b ∅) = b S at hTS
        change sgn i S • c (e i) (T (b ∅)) = _
        have h1 := hc i 1 S
        rw [one_smul] at h1
        have h2 : S ∆ {i} = insert i S := by
          rw [Finset.symmDiff_eq_union (Finset.disjoint_singleton_right.2 hi), Finset.union_comm]
          rfl
        rw [hTS, h1, h2, smul_smul]
        simp [weight, hi, sgn_mul_self]
    have hd : Dense (Submodule.span ℂ (range b) : Set F) :=
      Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
    exact hd.mono (Submodule.span_le.2 (range_subset_iff.2 hK))

end Field

universe u

/-- Every complex Hilbert space has a Fock representation, in its own universe.
`module: fock-representation-exists.exists` -/
theorem exists_isFockRep (h : Type u) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] : ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
      (_ : CompleteSpace F) (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℂ h
  obtain ⟨_, -⟩ := exists_wellFoundedLT w
  let b := ell2Basis (Finset w)
  obtain ⟨c, hs, hm, hc⟩ := exists_field e b
  exact ⟨_, _, _, inferInstance, c, b ∅, isFockRep_of_basis e b hs hm hc⟩

end CftAnyons
