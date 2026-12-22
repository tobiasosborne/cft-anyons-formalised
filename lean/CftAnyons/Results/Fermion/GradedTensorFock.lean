/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.HilbertTensor
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import CftAnyons.Defs.TypeIFactor
import CftAnyons.ForMathlib.InvariantAdjoin

/-!
# The graded tensor product of two Fock representations

Let `(c, Ω)` and `(c₂, Ω₂)` be Fock representations of `h` on `F` and of `h₂` on `F₂`, and let `P`
be the parity of the first one: a self-adjoint involution that fixes `Ω` and anticommutes with every
`c f`. Then `c f ⊗ 1 + P ⊗ c₂ g` is the field of a Fock representation of the Hilbert sum `h ⊕ h₂`
on `F ⊗̂ F₂`, with the vacuum `Ω ⊗ Ω₂`.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

variable {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]

/-- The field of the graded tensor product. -/
private noncomputable def gradedField (c : h →ₗ[ℝ] (F →L[ℂ] F)) (c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂))
    (P : F →L[ℂ] F) : WithLp 2 (h × h₂) →ₗ[ℝ] (F ⊗̂ F₂ →L[ℂ] F ⊗̂ F₂) where
  toFun v := HilbertTensor.map (c v.fst) 1 + HilbertTensor.map P (c₂ v.snd)
  map_add' v w := HilbertTensor.ext_tmul fun x y ↦ by
    simp only [WithLp.add_fst, WithLp.add_snd, map_add, add_apply, HilbertTensor.map_tmul]
    abel
  map_smul' r v := HilbertTensor.ext_tmul fun x y ↦ by
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, add_apply, HilbertTensor.map_tmul,
      smul_apply, RingHom.id_apply]
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ) r, map_smul, smul_apply, smul_add]

private theorem gradedField_apply_tmul (c : h →ₗ[ℝ] (F →L[ℂ] F)) (c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂))
    (P : F →L[ℂ] F) (v : WithLp 2 (h × h₂)) (x : F) (y : F₂) :
    gradedField c c₂ P v (tmul x y) = tmul (c v.fst x) y + tmul (P x) (c₂ v.snd y) := by
  simp [gradedField]

variable [CompleteSpace F] [CompleteSpace F₂] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
  {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} {P : F →L[ℂ] F}

/-- A closed subspace that contains the vacuum and is invariant under the graded field is the whole
space. -/
private theorem eq_top_of_gradedField (hc : IsFockRep c Ω) (hc₂ : IsFockRep c₂ Ω₂)
    (hP₂ : P * P = 1) {K : Submodule ℂ (F ⊗̂ F₂)} (hK : IsClosed (K : Set (F ⊗̂ F₂)))
    (hΩ : tmul Ω Ω₂ ∈ K) (hcK : ∀ v, ∀ x ∈ K, gradedField c c₂ P v x ∈ K) : K = ⊤ := by
  have hleft (f : h) : ∀ x ∈ K, HilbertTensor.map (c f) 1 x ∈ K := fun x hx ↦ by
    have h0 : HilbertTensor.map P (0 : F₂ →L[ℂ] F₂) = 0 :=
      HilbertTensor.map_eq_zero_iff.mpr (.inr rfl)
    simpa [gradedField, h0] using hcK (WithLp.toLp 2 (f, 0)) x hx
  have hright (g : h₂) : ∀ x ∈ K, HilbertTensor.map P (c₂ g) x ∈ K := fun x hx ↦ by
    have h0 : HilbertTensor.map (0 : F →L[ℂ] F) (1 : F₂ →L[ℂ] F₂) = 0 :=
      HilbertTensor.map_eq_zero_iff.mpr (.inl rfl)
    simpa [gradedField, h0] using hcK (WithLp.toLp 2 (0, g)) x hx
  -- the first leg reaches all `x ⊗ Ω₂`
  have h₁ (x : F) : tmul x Ω₂ ∈ K := by
    let L : Submodule ℂ F := K.comap (tmul.flip Ω₂ : F →L[ℂ] F ⊗̂ F₂).toLinearMap
    have hL : IsClosed (L : Set F) := hK.preimage (tmul.flip Ω₂ : F →L[ℂ] F ⊗̂ F₂).continuous
    refine closure_minimal (s := _) (t := (L : Set F)) ?_ hL (hc.cyclic x)
    rintro _ ⟨T, hT, rfl⟩
    refine Submodule.apply_mem_of_mem_adjoin (K := L) ?_ hT Ω hΩ
    rintro _ ⟨f, rfl⟩ x (hx : tmul x Ω₂ ∈ K)
    change tmul (c f x) Ω₂ ∈ K
    simpa using hleft f _ hx
  -- the second leg reaches the rest, since `P` is invertible
  have h₂ (y : F₂) : ∀ x : F, tmul x y ∈ K := by
    let D : Submodule ℂ F₂ := ⨅ x : F, K.comap (tmul x : F₂ →L[ℂ] F ⊗̂ F₂).toLinearMap
    have hmem (y : F₂) : y ∈ D ↔ ∀ x : F, tmul x y ∈ K := by simp [D]
    have hD : IsClosed (D : Set F₂) := by
      have : (D : Set F₂) = ⋂ x : F, (tmul x : F₂ →L[ℂ] F ⊗̂ F₂) ⁻¹' K := by ext; simp [hmem]
      rw [this]
      exact isClosed_iInter fun x ↦ hK.preimage (tmul x : F₂ →L[ℂ] F ⊗̂ F₂).continuous
    refine (hmem y).mp (closure_minimal (t := (D : Set F₂)) ?_ hD (hc₂.cyclic y))
    rintro _ ⟨T, hT, rfl⟩
    refine Submodule.apply_mem_of_mem_adjoin (K := D) ?_ hT Ω₂ ((hmem _).mpr h₁)
    rintro _ ⟨g, rfl⟩ y hy
    refine (hmem _).mpr fun x ↦ ?_
    have hPP : P (P x) = x := congr($hP₂ x)
    simpa [hPP] using hright g _ ((hmem y).mp hy (P x))
  refine eq_top_iff.mpr fun z _ ↦ closure_minimal ?_ hK (HilbertTensor.dense_span_tmul z)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, y, rfl⟩
  exact h₂ y x

/-- The graded tensor product of two Fock representations: `c f ⊗ 1 + P ⊗ c₂ g` is the field of a
Fock representation of the Hilbert sum on `F ⊗̂ F₂`, where `P` is the parity of the first one.
`module: graded-tensor-fock.tensor` -/
theorem IsFockRep.exists_tensor (hc : IsFockRep c Ω) (hc₂ : IsFockRep c₂ Ω₂)
    (hPs : IsSelfAdjoint P) (hP₂ : P * P = 1) (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) :
    ∃ c' : WithLp 2 (h × h₂) →ₗ[ℝ] (F ⊗̂ F₂ →L[ℂ] F ⊗̂ F₂),
      IsFockRep c' (HilbertTensor.tmul Ω Ω₂) ∧
      ∀ f g, c' (WithLp.toLp 2 (f, g)) =
        HilbertTensor.map (c f) 1 + HilbertTensor.map P (c₂ g) := by
  refine ⟨gradedField c c₂ P, ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, ?_, ?_⟩, fun f g ↦ rfl⟩
  · change star (HilbertTensor.map (c v.fst) 1 + HilbertTensor.map P (c₂ v.snd)) = _
    rw [star_add, HilbertTensor.star_map, HilbertTensor.star_map, star_one,
      (hc.isSelfAdjoint _).star_eq, hPs.star_eq, (hc₂.isSelfAdjoint _).star_eq]
    rfl
  · refine HilbertTensor.ext_tmul fun x y ↦ ?_
    have h₁ : c v.fst (c v.fst x) = ((‖v.fst‖ ^ 2 : ℝ) : ℂ) • x := congr($(hc.mul_self v.fst) x)
    have h₂ : c₂ v.snd (c₂ v.snd y) = ((‖v.snd‖ ^ 2 : ℝ) : ℂ) • y :=
      congr($(hc₂.mul_self v.snd) y)
    have h₃ : P (P x) = x := congr($hP₂ x)
    have h₄ : P (c v.fst x) = -c v.fst (P x) := congr($(hPc v.fst) x)
    rw [mul_apply_eq_comp, gradedField_apply_tmul, map_add, gradedField_apply_tmul,
      gradedField_apply_tmul, h₁, h₂, h₃, h₄, WithLp.prod_norm_sq_eq_of_L2]
    simp only [map_smul, map_neg, smul_apply, neg_apply,
      one_apply_eq_self, Complex.ofReal_add, add_smul, add_apply]
    abel
  · have h₁ := congr(tmul $(hc.annihilate v.fst) Ω₂)
    have h₂ := congr(tmul Ω $(hc₂.annihilate v.snd))
    simp only [map_add, map_smul, map_zero, add_apply,
      smul_apply, zero_apply] at h₁ h₂
    rw [gradedField_apply_tmul, gradedField_apply_tmul, hP, WithLp.smul_fst, WithLp.smul_snd,
      smul_add, add_add_add_comm, h₁, h₂, add_zero]
  · rw [HilbertTensor.norm_tmul, hc.norm_vacuum, hc₂.norm_vacuum, one_mul]
  · let A := Algebra.adjoin ℂ (range (gradedField c c₂ P))
    let W : Submodule ℂ (F ⊗̂ F₂) :=
      A.toSubmodule.map (ContinuousLinearMap.apply ℂ (F ⊗̂ F₂) (tmul Ω Ω₂)).toLinearMap
    have hW : W.topologicalClosure = ⊤ := by
      refine eq_top_of_gradedField hc hc₂ hP₂ W.isClosed_topologicalClosure
        (W.le_topologicalClosure ⟨1, A.one_mem, rfl⟩) fun v x hx ↦
          map_mem_closure (gradedField c c₂ P v).continuous hx ?_
      rintro _ ⟨T, hT, rfl⟩
      exact ⟨gradedField c c₂ P v * T, A.mul_mem (Algebra.subset_adjoin ⟨v, rfl⟩) hT, rfl⟩
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hW

end CftAnyons
