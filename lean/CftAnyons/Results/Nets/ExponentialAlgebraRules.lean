/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExponentialMap
public import CftAnyons.Defs.HilbertTensor
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.ForMathlib.InnerProductFamily
import CftAnyons.ForMathlib.ScalarOfCommute
import CftAnyons.ForMathlib.SpanClosureDense
import CftAnyons.Results.Nets.ExponentialAlgebraRules.TensorCommutant
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Rules for the exponential algebras

Let `e : K → H` be an exponential map and `P` a projection on `K`. The space `H` is the tensor
product of the closed spans of the exponential vectors of the range and of the kernel of `P`, and
the exponential algebra of `P` consists of the operators on the first factor. So the commutant of
the exponential algebra of `P` is that of `1 - P`. The exponential algebras are monotone and
additive in the projection, and they are covariant under unitaries.
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace Pointwise

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

/-! ### The generators of the exponential algebra -/

section Generators

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `T` is the generator of the exponential algebra of `P` for the vectors `f` and `g`. -/
private def IsGen (e : K → H) (P : K →L[ℂ] K) (f g : K) (T : H →L[ℂ] H) : Prop :=
  ∀ h, T (e h) = Complex.exp ⟪g, h⟫_ℂ • e (f + (h - P h))

/-- The generators of the exponential algebra of `P`. -/
private def gens (e : K → H) (P : K →L[ℂ] K) : Set (H →L[ℂ] H) :=
  {T | ∃ f g, P f = f ∧ P g = g ∧ IsGen e P f g T}

private theorem coe_expAlgebra [CompleteSpace H] (e : K → H) (P : K →L[ℂ] K) :
    (expAlgebra e P : Set (H →L[ℂ] H)) =
      (gens e P ∪ star (gens e P)).centralizer.centralizer :=
  StarSubalgebra.coe_centralizer_centralizer ℂ (gens e P)

private theorem star_apply_of_intertwines [CompleteSpace K] [CompleteSpace H] {e : K → H}
    {u : unitary (K →L[ℂ] K)} {V : unitary (H →L[ℂ] H)}
    (hV : ∀ f, (V : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f)) (f : K) :
    star (V : H →L[ℂ] H) (e f) = e (star (u : K →L[ℂ] K) f) := by
  have hu : (u : K →L[ℂ] K) (star (u : K →L[ℂ] K) f) = f := congr($(Unitary.mul_star_self u).val f)
  have h : star (V : H →L[ℂ] H) ((V : H →L[ℂ] H) (e (star (u : K →L[ℂ] K) f))) = _ :=
    congr($(Unitary.star_mul_self V).val (e (star (u : K →L[ℂ] K) f)))
  rwa [hV, hu] at h

/-- If `V (e f) = e (u f)`, conjugation by `V` maps the generators for `P` to those for `u P u*`. -/
private theorem conj_mem_gens [CompleteSpace K] [CompleteSpace H] {e : K → H} (P : K →L[ℂ] K)
    (u : unitary (K →L[ℂ] K)) (V : unitary (H →L[ℂ] H))
    (hV : ∀ f, (V : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f)) {T : H →L[ℂ] H}
    (hT : T ∈ gens e P) :
    Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) V T ∈
      gens e ((u : K →L[ℂ] K) * P * star (u : K →L[ℂ] K)) := by
  obtain ⟨f, g, hf, hg, hT⟩ := hT
  have hu (x : K) : star (u : K →L[ℂ] K) ((u : K →L[ℂ] K) x) = x :=
    congr($(Unitary.star_mul_self u).val x)
  have hu' (x : K) : (u : K →L[ℂ] K) (star (u : K →L[ℂ] K) x) = x :=
    congr($(Unitary.mul_star_self u).val x)
  refine ⟨(u : K →L[ℂ] K) f, (u : K →L[ℂ] K) g, by simp [hu, hf], by simp [hu, hg], fun h ↦ ?_⟩
  have hin : ⟪g, star (u : K →L[ℂ] K) h⟫_ℂ = ⟪(u : K →L[ℂ] K) g, h⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp [Unitary.conjStarAlgAut_apply, star_apply_of_intertwines hV, hT _, hV, hin, hu']

end Generators

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H}

/-- Unitaries with `V (e f) = e (u f)` carry the exponential algebra of `P` to that of `u P u*`,
for any map `e` and any operator `P`. `module: exponential-algebra-rules.conj` -/
theorem image_expAlgebra (P : K →L[ℂ] K) (u : unitary (K →L[ℂ] K)) (V : unitary (H →L[ℂ] H))
    (hV : ∀ f, (V : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f)) :
    (fun T : H →L[ℂ] H ↦ (V : H →L[ℂ] H) * T * star (V : H →L[ℂ] H)) ''
      (expAlgebra e P : Set (H →L[ℂ] H)) =
      expAlgebra e ((u : K →L[ℂ] K) * P * star (u : K →L[ℂ] K)) := by
  let φ := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) V
  let c : (H →L[ℂ] H) ≃* (H →L[ℂ] H) := MulEquivClass.toMulEquiv φ
  let P' := (u : K →L[ℂ] K) * P * star (u : K →L[ℂ] K)
  have hback : ∀ T ∈ gens e P', φ.symm T ∈ gens e P := by
    intro T hT
    have h := conj_mem_gens P' (star u) (star V) (star_apply_of_intertwines hV) hT
    have hP : ((star u : unitary (K →L[ℂ] K)) : K →L[ℂ] K) * P' *
        star ((star u : unitary (K →L[ℂ] K)) : K →L[ℂ] K) = P := by
      have hu := Unitary.coe_star_mul_self u
      simp only [P', Unitary.coe_star, star_star]
      calc _ = (star (u : K →L[ℂ] K) * u) * P * (star (u : K →L[ℂ] K) * u) := by
            simp only [mul_assoc]
        _ = P := by rw [hu, one_mul, mul_one]
    rw [hP] at h
    simpa [φ, Unitary.conjStarAlgAut_symm] using h
  have himage : c '' (gens e P ∪ star (gens e P)) = gens e P' ∪ star (gens e P') := by
    refine Subset.antisymm ?_ fun T hT ↦ ⟨φ.symm T, ?_, φ.apply_symm_apply T⟩
    · rintro _ ⟨T, hT | hT, rfl⟩
      · exact Or.inl (conj_mem_gens P u V hV hT)
      · refine Or.inr ?_
        change star (φ T) ∈ gens e P'
        rw [← map_star]
        exact conj_mem_gens P u V hV hT
    · rcases hT with hT | hT
      · exact Or.inl (hback T hT)
      · refine Or.inr ?_
        change star (φ.symm T) ∈ gens e P
        rw [← map_star]
        exact hback _ hT
  change c '' _ = _
  rw [coe_expAlgebra, coe_expAlgebra, image_centralizer, image_centralizer, himage]

namespace IsExponential

omit [CompleteSpace K] [CompleteSpace H] in
private theorem ext_clm (he : IsExponential e) {S T : H →L[ℂ] H} (h : ∀ f, S (e f) = T (e f)) :
    S = T :=
  ContinuousLinearMap.ext_on he.dense_span (by rintro _ ⟨f, rfl⟩; exact h f)

private theorem inner_apply_right {P : K →L[ℂ] K} (hP : IsStarProjection P) (f g : K) :
    ⟪f, P g⟫_ℂ = ⟪P f, g⟫_ℂ :=
  ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint) f g).symm

private theorem apply_apply {P : K →L[ℂ] K} (hP : IsStarProjection P) (h : K) : P (P h) = P h :=
  congr($(hP.isIdempotentElem.eq) h)

/-- The adjoint of a generator is the generator with the two vectors interchanged. -/
private theorem star_mem_gens (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P)
    {T : H →L[ℂ] H} (hT : T ∈ gens e P) : star T ∈ gens e P := by
  obtain ⟨f, g, hf, hg, hT⟩ := hT
  refine ⟨g, f, hg, hf, fun h ↦ he.dense_span.eq_of_inner_right ℂ fun v hv ↦ ?_⟩
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left, inner_add_left, hx, hy]
  | smul c x _ hx => rw [inner_smul_left, inner_smul_left, hx]
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hT,
      inner_smul_left, inner_smul_right, he.inner_apply, he.inner_apply, ← Complex.exp_conj,
      inner_conj_symm, ← Complex.exp_add, ← Complex.exp_add]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_apply_right hP]
    ring_nf

private theorem coe_expAlgebra (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    (expAlgebra e P : Set (H →L[ℂ] H)) = (gens e P).centralizer.centralizer := by
  rw [CftAnyons.coe_expAlgebra, union_eq_self_of_subset_right]
  exact fun T hT ↦ star_star T ▸ he.star_mem_gens hP hT

private theorem gens_subset (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    gens e P ⊆ expAlgebra e P :=
  (he.coe_expAlgebra hP).symm ▸ subset_centralizer_centralizer

/-! ### The tensor factorisation -/

section Factor

/-- The closed span of the exponential vectors of the range of `P`. -/
private abbrev rangePart (e : K → H) (P : K →L[ℂ] K) : Submodule ℂ H :=
  (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure

/-- The closed span of the exponential vectors of the kernel of `P`. -/
private abbrev kerPart (e : K → H) (P : K →L[ℂ] K) : Submodule ℂ H :=
  (Submodule.span ℂ (e '' {f | P f = 0})).topologicalClosure

omit [CompleteSpace K] [CompleteSpace H] in
private theorem mem_rangePart {P : K →L[ℂ] K} {f : K} (hf : P f = f) : e f ∈ rangePart e P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, rfl⟩)

omit [CompleteSpace K] [CompleteSpace H] in
private theorem mem_kerPart {P : K →L[ℂ] K} {f : K} (hf : P f = 0) : e f ∈ kerPart e P :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, rfl⟩)

variable {P : K →L[ℂ] K}

omit [CompleteSpace K] [CompleteSpace H] in
private theorem dense_rangePart (e : K → H) (P : K →L[ℂ] K) : Dense (Submodule.span ℂ
    (Subtype.val ⁻¹' (e '' {f | P f = f}) : Set (rangePart e P)) : Set (rangePart e P)) :=
  Submodule.dense_span_preimage_topologicalClosure _

omit [CompleteSpace K] [CompleteSpace H] in
private theorem dense_kerPart (e : K → H) (P : K →L[ℂ] K) : Dense (Submodule.span ℂ
    (Subtype.val ⁻¹' (e '' {f | P f = 0}) : Set (kerPart e P)) : Set (kerPart e P)) :=
  Submodule.dense_span_preimage_topologicalClosure _

/-- `U` sends `e f ⊗ e g` to `e (f + g)` for `f` in the range and `g` in the kernel of `P`. -/
private def IsFactorisation (e : K → H) (P : K →L[ℂ] K)
    (U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (x : rangePart e P) (y : kerPart e P) (f g : K), P f = f → P g = 0 → (x : H) = e f →
    (y : H) = e g → U (tmul x y) = e (f + g)

/-- The exponential law for the range and the kernel of a projection. -/
private theorem exists_tensor (he : IsExponential e) (hP : IsStarProjection P) :
    ∃ U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H, IsFactorisation e P U := by
  let v : {f // P f = f} × {g // P g = 0} → rangePart e P ⊗̂ kerPart e P := fun p ↦
    tmul ⟨e p.1, mem_rangePart p.1.2⟩ ⟨e p.2, mem_kerPart p.2.2⟩
  have hv : Dense (Submodule.span ℂ (range v) : Set (rangePart e P ⊗̂ kerPart e P)) := by
    let S := Submodule.span ℂ (range v)
    have h (x : rangePart e P) (y : kerPart e P) : tmul x y ∈ S.topologicalClosure := by
      refine tmul.bilinear_mem_of_dense_span (dense_rangePart e P) (dense_kerPart e P)
        S.isClosed_topologicalClosure ?_ x y
      rintro ⟨_, _⟩ ⟨f, hf, rfl⟩ ⟨_, _⟩ ⟨g, hg, rfl⟩
      exact S.le_topologicalClosure (Submodule.subset_span ⟨(⟨f, hf⟩, ⟨g, hg⟩), rfl⟩)
    intro z
    refine closure_minimal (Submodule.span_le.2 ?_) S.isClosed_topologicalClosure
      (HilbertTensor.dense_span_tmul z)
    rintro _ ⟨x, y, rfl⟩
    exact h x y
  obtain ⟨U, hU⟩ := exists_linearIsometry_of_inner_eq v (fun p ↦ e (p.1 + p.2)) hv (by
    rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ ⟨⟨f', hf'⟩, ⟨g', hg'⟩⟩
    have h1 : ⟪f, g'⟫_ℂ = 0 := by rw [← hf, ← inner_apply_right hP, hg', inner_zero_right]
    have h2 : ⟪g, f'⟫_ℂ = 0 := by rw [← hf', inner_apply_right hP, hg, inner_zero_left]
    simp [v, he.inner_apply, inner_add_left, inner_add_right, h1, h2, Complex.exp_add])
  have hsurj : Function.Surjective U := by
    let R : Submodule ℂ H := LinearMap.range U.toLinearMap
    have hR : IsClosed (R : Set H) := U.isometry.isClosedEmbedding.isClosed_range
    intro z
    refine closure_minimal (Submodule.span_le.2 ?_) hR (he.dense_span z)
    rintro _ ⟨h, rfl⟩
    exact ⟨v (⟨P h, apply_apply hP h⟩, ⟨h - P h, by simp [apply_apply hP]⟩),
      (hU _).trans (by simp)⟩
  refine ⟨.ofSurjective U hsurj, ?_⟩
  rintro ⟨_, _⟩ ⟨_, _⟩ f g hf hg rfl rfl
  exact hU (⟨f, hf⟩, ⟨g, hg⟩)

omit [CompleteSpace H] in
private theorem symm_apply {U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H} (hU : IsFactorisation e P U)
    (hP : IsStarProjection P) (h : K) :
    U.symm (e h) = tmul (⟨e (P h), mem_rangePart (apply_apply hP h)⟩ : rangePart e P)
      (⟨e (h - P h), mem_kerPart (by simp [apply_apply hP])⟩ : kerPart e P) := by
  rw [LinearIsometryEquiv.symm_apply_eq, hU _ _ (P h) (h - P h) (apply_apply hP h)
    (by simp [apply_apply hP]) rfl rfl, add_sub_cancel]

private theorem isGen_left {U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H} (hU : IsFactorisation e P U)
    (he : IsExponential e) (hP : IsStarProjection P) {f g : K} (hf : P f = f) (hg : P g = g) :
    IsGen e P f g (U.conjStarAlgEquiv (HilbertTensor.map
      (rankOne ℂ (⟨e f, mem_rangePart hf⟩ : rangePart e P) ⟨e g, mem_rangePart hg⟩) 1)) := by
  intro h
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, symm_apply hU hP, HilbertTensor.map_tmul,
    rankOne_apply, map_smul, smul_apply, map_smul, one_apply_eq_self,
    hU _ _ f (h - P h) hf (by simp [apply_apply hP]) rfl rfl, Submodule.coe_inner,
    he.inner_apply, inner_apply_right hP, hg]

private theorem isGen_right {U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H} (hU : IsFactorisation e P U)
    (he : IsExponential e) (hP : IsStarProjection P) {f g : K} (hf : P f = 0) (hg : P g = 0) :
    IsGen e (1 - P) f g (U.conjStarAlgEquiv (HilbertTensor.map 1
      (rankOne ℂ (⟨e f, mem_kerPart hf⟩ : kerPart e P) ⟨e g, mem_kerPart hg⟩))) := by
  intro h
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, symm_apply hU hP, HilbertTensor.map_tmul,
    rankOne_apply, map_smul, map_smul, one_apply_eq_self,
    hU _ _ (P h) f (apply_apply hP h) hf rfl rfl, Submodule.coe_inner,
    he.inner_apply, inner_sub_right, inner_apply_right hP, hg, inner_zero_left, sub_zero]
  simp [add_comm]

/-- The exponential algebra of `P` consists of the operators on the first factor. -/
private theorem coe_expAlgebra_eq_range
    {U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H} (hU : IsFactorisation e P U)
    (he : IsExponential e) (hP : IsStarProjection P) :
    (expAlgebra e P : Set (H →L[ℂ] H)) =
      range (fun a ↦ U.conjStarAlgEquiv (HilbertTensor.map a 1)) := by
  let c : (rangePart e P ⊗̂ kerPart e P →L[ℂ] rangePart e P ⊗̂ kerPart e P) ≃* (H →L[ℂ] H) :=
    MulEquivClass.toMulEquiv U.conjStarAlgEquiv
  have hω : ‖(⟨e 0, mem_rangePart (map_zero P)⟩ : rangePart e P)‖ = 1 := he.norm_zero
  have hω' : ‖(⟨e 0, mem_kerPart (map_zero P)⟩ : kerPart e P)‖ = 1 := he.norm_zero
  have h : (c ⁻¹' gens e P).centralizer = range fun b ↦ HilbertTensor.map 1 b := by
    refine centralizer_eq_range_right (dense_rangePart e P) hω ?_ ?_
    · rintro T ⟨f, g, hf, hg, hT⟩
      have hS := isGen_left hU he hP hf hg
      exact ⟨_, c.injective (he.ext_clm fun h ↦ (hS h).trans (hT h).symm)⟩
    · rintro ⟨_, _⟩ ⟨f, hf, rfl⟩
      exact ⟨f, 0, hf, map_zero P, isGen_left hU he hP hf (map_zero P)⟩
  rw [he.coe_expAlgebra hP, ← image_preimage_eq (gens e P) c.surjective, ← image_centralizer,
    ← image_centralizer, h,
    centralizer_eq_range_left (dense_kerPart e P) hω' Subset.rfl fun y _ ↦ ⟨_, rfl⟩, ← range_comp]
  rfl

/-- The exponential algebra of `1 - P` consists of the operators on the second factor. -/
private theorem coe_expAlgebra_one_sub_eq_range
    {U : rangePart e P ⊗̂ kerPart e P ≃ₗᵢ[ℂ] H} (hU : IsFactorisation e P U)
    (he : IsExponential e) (hP : IsStarProjection P) :
    (expAlgebra e (1 - P) : Set (H →L[ℂ] H)) =
      range (fun b ↦ U.conjStarAlgEquiv (HilbertTensor.map 1 b)) := by
  let c : (rangePart e P ⊗̂ kerPart e P →L[ℂ] rangePart e P ⊗̂ kerPart e P) ≃* (H →L[ℂ] H) :=
    MulEquivClass.toMulEquiv U.conjStarAlgEquiv
  have hω : ‖(⟨e 0, mem_rangePart (map_zero P)⟩ : rangePart e P)‖ = 1 := he.norm_zero
  have hω' : ‖(⟨e 0, mem_kerPart (map_zero P)⟩ : kerPart e P)‖ = 1 := he.norm_zero
  have h : (c ⁻¹' gens e (1 - P)).centralizer = range fun a ↦ HilbertTensor.map a 1 := by
    refine centralizer_eq_range_left (dense_kerPart e P) hω' ?_ ?_
    · rintro T ⟨f, g, hf, hg, hT⟩
      have hS := isGen_right hU he hP (f := f) (g := g) (by simpa using hf) (by simpa using hg)
      exact ⟨_, c.injective (he.ext_clm fun h ↦ (hS h).trans (hT h).symm)⟩
    · rintro ⟨_, _⟩ ⟨f, hf, rfl⟩
      have hf : P f = 0 := hf
      exact ⟨f, 0, by simp [hf], map_zero _, isGen_right hU he hP hf (map_zero P)⟩
  rw [he.coe_expAlgebra hP.one_sub, ← image_preimage_eq (gens e (1 - P)) c.surjective,
    ← image_centralizer, ← image_centralizer, h,
    centralizer_eq_range_right (dense_rangePart e P) hω Subset.rfl fun x _ ↦ ⟨_, rfl⟩, ← range_comp]
  rfl

/-- The exponential law: `H` is the Hilbert tensor product of the closed spans of the exponential
vectors of the range and of the kernel of a projection `P`. The exponential algebra of `P` consists
of all operators on the first factor, that of `1 - P` of all operators on the second factor.
`module: exponential-algebra-rules.factor` -/
theorem exists_factor (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    ∃ U : (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure ⊗̂
        (Submodule.span ℂ (e '' {f | P f = 0})).topologicalClosure ≃ₗᵢ[ℂ] H,
      (∀ (x : (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure)
          (y : (Submodule.span ℂ (e '' {f | P f = 0})).topologicalClosure) (f g : K),
        P f = f → P g = 0 → (x : H) = e f → (y : H) = e g →
          U (HilbertTensor.tmul x y) = e (f + g)) ∧
      (expAlgebra e P : Set (H →L[ℂ] H)) =
        range (fun a ↦ U.conjStarAlgEquiv (HilbertTensor.map a 1)) ∧
      (expAlgebra e (1 - P) : Set (H →L[ℂ] H)) =
        range (fun b ↦ U.conjStarAlgEquiv (HilbertTensor.map 1 b)) := by
  obtain ⟨U, hU⟩ := he.exists_tensor hP
  exact ⟨U, hU, coe_expAlgebra_eq_range hU he hP, coe_expAlgebra_one_sub_eq_range hU he hP⟩

private theorem exists_isGen (he : IsExponential e) (hP : IsStarProjection P) {f g : K}
    (hf : P f = f) (hg : P g = g) : ∃ T, IsGen e P f g T := by
  obtain ⟨U, hU⟩ := he.exists_tensor hP
  exact ⟨_, isGen_left hU he hP hf hg⟩

end Factor

/-! ### Duality, monotonicity and additivity -/

variable {P Q : K →L[ℂ] K}

/-- The commutant of the exponential algebra of a projection is that of the complement.
`module: exponential-algebra-rules.commutant` -/
theorem commutant_expAlgebra (he : IsExponential e) (hP : IsStarProjection P) :
    (expAlgebra e P).commutant = expAlgebra e (1 - P) := by
  obtain ⟨U, -, h, h'⟩ := he.exists_factor hP
  let c := MulEquivClass.toMulEquiv U.conjStarAlgEquiv
  have hω : ‖(⟨e 0, mem_rangePart (map_zero P)⟩ : rangePart e P)‖ = 1 := he.norm_zero
  refine SetLike.coe_injective ?_
  rw [VonNeumannAlgebra.coe_commutant, h, h']
  change (range (c ∘ _)).centralizer = range (c ∘ _)
  rw [range_comp, range_comp, ← image_centralizer,
    centralizer_eq_range_right (dense_rangePart e P) hω Subset.rfl fun x _ ↦ ⟨_, rfl⟩]

omit [CompleteSpace H] in
/-- The product of generators for two orthogonal projections. -/
private theorem isGen_mul_apply (hP : IsStarProjection P) (hPQ : P * Q = 0) {f g f' g' : K}
    (hg : P g = g) (hf' : Q f' = f') {T T' : H →L[ℂ] H} (hT : IsGen e P f g T)
    (hT' : IsGen e Q f' g' T') (h : K) :
    T (T' (e h)) = Complex.exp (⟪g, h⟫_ℂ + ⟪g', h⟫_ℂ) • e (f + f' + (h - P h - Q h)) := by
  have h0 (x : K) : P (Q x) = 0 := congr($hPQ x)
  have hk : P (f' + (h - Q h)) = P h := by
    rw [map_add, map_sub, h0, sub_zero, ← hf', h0, zero_add]
  have hin : ⟪g, f' + (h - Q h)⟫_ℂ = ⟪g, h⟫_ℂ := by
    rw [← hg, ← inner_apply_right hP, hk, inner_apply_right hP]
  rw [hT', map_smul, hT, hk, hin, smul_smul, ← Complex.exp_add, add_comm ⟪g', h⟫_ℂ]
  congr 2
  abel

private theorem mul_eq_zero_symm (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) : Q * P = 0 := by
  simpa [hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congr(star $hPQ)

omit [CompleteSpace H] in
private theorem gens_subset_centralizer (he : IsExponential e) (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = 0) : gens e P ⊆ (gens e Q).centralizer := by
  rintro T ⟨f, g, hf, hg, hT⟩ T' ⟨f', g', hf', hg', hT'⟩
  refine he.ext_clm fun h ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, isGen_mul_apply hP hPQ hg hf' hT hT',
    isGen_mul_apply hQ (mul_eq_zero_symm hP hQ hPQ) hg' hf hT' hT]
  congr 2
  · rw [add_comm]
  · abel

private theorem centralizer_centralizer_subset {M : Type*} [Mul M] {S T : Set M}
    (h : S ⊆ T.centralizer.centralizer) :
    S.centralizer.centralizer ⊆ T.centralizer.centralizer := by
  have := centralizer_subset (centralizer_subset h)
  rwa [centralizer_centralizer_centralizer] at this

/-- The exponential algebra is monotone in the projection.
`module: exponential-algebra-rules.mono` -/
theorem expAlgebra_mono (he : IsExponential e) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (h : Q * P = P) : expAlgebra e P ≤ expAlgebra e Q := by
  have hPQ : P * Q = P := by
    simpa [hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] using congr(star $h)
  have hc : (expAlgebra e Q : Set (H →L[ℂ] H)) = (gens e (1 - Q)).centralizer := by
    have := he.commutant_expAlgebra hQ.one_sub
    rw [sub_sub_cancel] at this
    rw [← this, VonNeumannAlgebra.coe_commutant, he.coe_expAlgebra hQ.one_sub,
      centralizer_centralizer_centralizer]
  rw [← SetLike.coe_subset_coe, hc, he.coe_expAlgebra hP,
    ← centralizer_centralizer_centralizer (gens e (1 - Q))]
  refine centralizer_centralizer_subset ?_
  rw [centralizer_centralizer_centralizer]
  exact he.gens_subset_centralizer hP hQ.one_sub (by rw [mul_sub, mul_one, hPQ, sub_self])

/-- The exponential algebra of a sum of orthogonal projections is generated by those of the
summands. `module: exponential-algebra-rules.add` -/
theorem expAlgebra_add (he : IsExponential e) (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPQ : P * Q = 0) :
    (expAlgebra e (P + Q) : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
      ((expAlgebra e P : Set (H →L[ℂ] H)) ∪ expAlgebra e Q)) := by
  have hQP := mul_eq_zero_symm hP hQ hPQ
  have hS := hP.add hQ hPQ
  rw [he.coe_expAlgebra hS]
  refine Subset.antisymm (centralizer_centralizer_subset ?_) (centralizer_centralizer_subset ?_)
  · rintro S ⟨f, g, hf, hg, hS⟩
    obtain ⟨T, hT⟩ := he.exists_isGen hP (apply_apply hP f) (apply_apply hP g)
    obtain ⟨T', hT'⟩ := he.exists_isGen hQ (apply_apply hQ f) (apply_apply hQ g)
    have hST : S = T * T' := he.ext_clm fun h ↦ by
      rw [mul_apply_eq_comp, isGen_mul_apply hP hPQ (apply_apply hP g) (apply_apply hQ f) hT hT',
        hS h, ← inner_add_left, ← add_apply, ← add_apply, hf, hg, add_apply, sub_sub]
    rw [hST]
    exact mul_mem_centralizer
      (subset_centralizer_centralizer (Or.inl (he.gens_subset hP
        ⟨_, _, apply_apply hP f, apply_apply hP g, hT⟩)))
      (subset_centralizer_centralizer (Or.inr (he.gens_subset hQ
        ⟨_, _, apply_apply hQ f, apply_apply hQ g, hT'⟩)))
  · rw [← he.coe_expAlgebra hS]
    refine union_subset ?_ ?_
    · exact he.expAlgebra_mono hP hS (by rw [add_mul, hP.isIdempotentElem.eq, hQP, add_zero])
    · exact he.expAlgebra_mono hQ hS (by rw [add_mul, hQ.isIdempotentElem.eq, hPQ, zero_add])

/-- Only the scalars commute with the exponential algebras of `P` and of `1 - P`.
`module: exponential-algebra-rules.centre` -/
theorem centralizer_union (he : IsExponential e) (hP : IsStarProjection P) :
    Set.centralizer ((expAlgebra e P : Set (H →L[ℂ] H)) ∪ expAlgebra e (1 - P)) =
      range fun z : ℂ ↦ z • (1 : H →L[ℂ] H) := by
  refine Subset.antisymm (fun A hA ↦ ?_) ?_
  · have hone := he.commutant_expAlgebra (.one (K →L[ℂ] K))
    rw [← centralizer_centralizer_centralizer, ← he.expAlgebra_add hP hP.one_sub
      hP.mul_one_sub_self, add_sub_cancel, ← VonNeumannAlgebra.coe_commutant, hone, sub_self,
      he.coe_expAlgebra (.zero _)] at hA
    have hgens : ∀ T ∈ gens e (0 : K →L[ℂ] K), T = 1 := by
      rintro T ⟨f, g, hf, hg, hT⟩
      obtain rfl : 0 = f := hf
      obtain rfl : 0 = g := hg
      exact he.ext_clm fun h ↦ by simp [hT h]
    refine ⟨_, (ContinuousLinearMap.eq_inner_smul_one_of_forall_commute (fun B ↦ hA B ?_)
      he.norm_zero).symm⟩
    intro T hT
    rw [hgens T hT, one_mul, mul_one]
  · rintro _ ⟨z, rfl⟩ T -
    simp

/-- The exponential algebra of a nonzero projection is not commutative.
`module: exponential-algebra-rules.noncommutative` -/
theorem exists_not_commute (he : IsExponential e) (hP : IsStarProjection P) (h0 : P ≠ 0) :
    ∃ a ∈ expAlgebra e P, ∃ b ∈ expAlgebra e P, ¬ Commute a b := by
  obtain ⟨k, hk⟩ : ∃ k, P k ≠ 0 := by
    by_contra! h
    exact h0 (ContinuousLinearMap.ext h)
  have hf := apply_apply hP k
  obtain ⟨a, ha⟩ := he.exists_isGen hP hf (map_zero P)
  obtain ⟨b, hb⟩ := he.exists_isGen hP (map_zero P) (map_zero P)
  refine ⟨a, he.gens_subset hP ⟨_, _, hf, map_zero P, ha⟩, b,
    he.gens_subset hP ⟨_, _, map_zero P, map_zero P, hb⟩, fun h ↦ ?_⟩
  have h1 : e (P k) = e 0 := by
    simpa [ha _, hb _, hf] using congr($(h.eq) (e 0))
  have h2 := he.inner_apply (P k) (P k)
  rw [h1, he.inner_apply, inner_zero_left, inner_self_eq_norm_sq_to_K, eq_comm] at h2
  have h3 : Real.exp (‖P k‖ ^ 2) = 1 := by
    have h3 : Complex.exp ((‖P k‖ ^ 2 : ℝ) : ℂ) = 1 := by simpa using h2
    exact_mod_cast h3
  rw [Real.exp_eq_one_iff] at h3
  exact hk (by simpa using h3)

end IsExponential

end CftAnyons
