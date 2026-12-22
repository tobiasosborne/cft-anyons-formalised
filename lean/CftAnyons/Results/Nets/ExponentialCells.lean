/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExponentialMap
public import CftAnyons.Defs.HilbertTensorPow
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.ForMathlib.MultilinearDenseSpan
import CftAnyons.ForMathlib.SpanClosureDense

/-!
# The exponential law for unitarily equivalent orthogonal projections

Let `e : K → H` be an exponential map and let `1 = ∑ i, Q i` be a decomposition into `n` orthogonal
projections `Q i = u i * P * star (u i)` that are unitarily equivalent to one projection `P`. Then
`H` is the `n`-fold Hilbert tensor power of the closed span `E` of the exponential vectors of the
range of `P`, by `e (f 0) ⊗ ⋯ ⊗ e (f (n - 1)) ↦ e (∑ i, u i (f i))`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace CftAnyons

/-- The product vectors with factors in a set of dense span have dense span. -/
private theorem HilbertTensorPow.dense_span_ptmul_of_dense_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {s : Set E} (hs : Dense (Submodule.span ℂ s : Set E)) (n : ℕ) :
    Dense (Submodule.span ℂ (ptmul '' {x : Fin n → E | ∀ i, x i ∈ s}) :
      Set (HilbertTensorPow E n)) := by
  let f : ContinuousMultilinearMap ℂ (fun _ : Fin n ↦ E) (HilbertTensorPow E n) :=
    { toFun := ptmul
      map_update_add' := fun x i y z ↦ by convert ptmul_update_add x i y z
      map_update_smul' := fun x i c y ↦ by convert ptmul_update_smul x i c y
      cont := continuous_ptmul }
  let D := Submodule.span ℂ (ptmul '' {x : Fin n → E | ∀ i, x i ∈ s})
  have h : Submodule.span ℂ (range (ptmul : (Fin n → E) → HilbertTensorPow E n)) ≤
      D.topologicalClosure := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    exact f.mem_of_dense_span (fun _ ↦ hs) D.isClosed_topologicalClosure
      (fun y hy ↦ D.le_topologicalClosure (Submodule.subset_span ⟨y, hy, rfl⟩)) x
  exact fun z ↦ closure_minimal h D.isClosed_topologicalClosure (dense_span_ptmul z)

/-- Vectors of the range of `P`, moved by the unitaries to orthogonal ranges and added up, have the
sum of the inner products as inner product. -/
private theorem inner_sum_unitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {n : ℕ} {Q : Fin n → K →L[ℂ] K} {u : Fin n → unitary (K →L[ℂ] K)}
    {P : K →L[ℂ] K} (hP : IsStarProjection P)
    (hu : ∀ i, Q i = (u i : K →L[ℂ] K) * P * star (u i : K →L[ℂ] K))
    (hQ : Pairwise fun i j ↦ Q i * Q j = 0) {f g : Fin n → K} (hf : ∀ i, P (f i) = f i)
    (hg : ∀ i, P (g i) = g i) :
    ⟪∑ i, (u i : K →L[ℂ] K) (f i), ∑ i, (u i : K →L[ℂ] K) (g i)⟫_ℂ = ∑ i, ⟪f i, g i⟫_ℂ := by
  have hfix (i : Fin n) {k : K} (hk : P k = k) :
      Q i ((u i : K →L[ℂ] K) k) = (u i : K →L[ℂ] K) k := by
    have h : Q i * (u i : K →L[ℂ] K) = (u i : K →L[ℂ] K) * P := by
      rw [hu, mul_assoc, Unitary.coe_star_mul_self, mul_one]
    simpa [hk] using DFunLike.congr_fun h k
  have hadj (i : Fin n) : ContinuousLinearMap.adjoint (Q i) = Q i := by
    rw [← ContinuousLinearMap.star_eq_adjoint, hu]
    simp [mul_assoc, hP.isSelfAdjoint.star_eq]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i _ (by simp), Unitary.inner_map_map]
  intro j _ hj
  rw [← hfix i (hf i), ← hfix j (hg j), ← ContinuousLinearMap.adjoint_inner_right, hadj]
  have h := DFunLike.congr_fun (hQ hj.symm) ((u j : K →L[ℂ] K) (g j))
  rw [mul_apply_eq_comp] at h
  rw [h, zero_apply, inner_zero_right]

/-- If `1` is the sum of `n` orthogonal projections `Q i = u i * P * star (u i)` that are unitarily
equivalent to `P`, the target of an exponential map is the `n`-fold Hilbert tensor power of the
closed span of the exponential vectors of the range of `P`.
`module: exponential-cells.exists` -/
theorem IsExponential.exists_cells {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H}
    (he : IsExponential e) {n : ℕ} {Q : Fin n → K →L[ℂ] K} {u : Fin n → unitary (K →L[ℂ] K)}
    {P : K →L[ℂ] K} (hP : IsStarProjection P)
    (hu : ∀ i, Q i = (u i : K →L[ℂ] K) * P * star (u i : K →L[ℂ] K))
    (hQ : Pairwise fun i j ↦ Q i * Q j = 0) (hsum : ∑ i, Q i = 1) :
    ∃ V : HilbertTensorPow (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure n ≃ₗᵢ[ℂ] H,
      ∀ (x : Fin n → (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure) (f : Fin n → K),
        (∀ i, P (f i) = f i) → (∀ i, (x i : H) = e (f i)) →
        V (HilbertTensorPow.ptmul x) = e (∑ i, (u i : K →L[ℂ] K) (f i)) := by
  let S := Submodule.span ℂ (e '' {f | P f = f})
  let ε (f : {f | P f = f}) : S.topologicalClosure :=
    ⟨e f, S.le_topologicalClosure (Submodule.subset_span ⟨f, f.2, rfl⟩)⟩
  let v (f : Fin n → {f | P f = f}) : HilbertTensorPow S.topologicalClosure n :=
    HilbertTensorPow.ptmul fun i ↦ ε (f i)
  have hv : Dense (Submodule.span ℂ (range v) : Set (HilbertTensorPow S.topologicalClosure n)) := by
    refine (HilbertTensorPow.dense_span_ptmul_of_dense_span
      (Submodule.dense_span_preimage_topologicalClosure (R := ℂ) (e '' {f | P f = f})) n).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    choose f hf hxf using hx
    exact ⟨fun i ↦ ⟨f i, hf i⟩,
      congrArg HilbertTensorPow.ptmul (funext fun i ↦ Subtype.ext (hxf i))⟩
  obtain ⟨V, hV⟩ := exists_linearIsometry_of_inner_eq v
    (fun f ↦ e (∑ i, (u i : K →L[ℂ] K) (f i))) hv fun f g ↦ by
      rw [he.inner_apply, inner_sum_unitary hP hu hQ (fun i ↦ (f i).2) fun i ↦ (g i).2,
        Complex.exp_sum, HilbertTensorPow.inner_ptmul]
      exact Finset.prod_congr rfl fun i _ ↦ (he.inner_apply _ _).symm
  have hsurj : Function.Surjective V := by
    have hR : IsClosed (LinearMap.range V.toLinearMap : Set H) :=
      V.isometry.isClosedEmbedding.isClosed_range
    refine fun z ↦ closure_minimal (Submodule.span_le.2 ?_) hR (he.dense_span z)
    rintro _ ⟨h, rfl⟩
    refine ⟨v fun i ↦ ⟨P (star (u i : K →L[ℂ] K) h), ?_⟩, (hV _).trans (congrArg e ?_)⟩
    · exact DFunLike.congr_fun hP.isIdempotentElem.eq _
    · simpa [hu] using DFunLike.congr_fun hsum h
  refine ⟨LinearIsometryEquiv.ofSurjective V hsurj, fun x f hf hx ↦ ?_⟩
  have hxv : HilbertTensorPow.ptmul x = v fun i ↦ ⟨f i, hf i⟩ :=
    congrArg HilbertTensorPow.ptmul (funext fun i ↦ Subtype.ext (hx i))
  rw [hxv]
  exact hV _

end CftAnyons
