/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-! # Charts for finite sub-alphabets -/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons

/-- `module: alphabet-chart.chart` -/
theorem alphabet_chart {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n d : ℕ} [NeZero n] (b : HilbertBasis (ZMod n → β) ℂ E)
    (σ : Fin d ↪ β) :
    ∃ e : SpinWords n d →L[ℂ] E, e† ∘L e = 1 ∧
      e ∘L e† = alphabetProjection b (Set.range σ) ∧ ∀ v, e (spinWordBasis n d v) = b (σ ∘ v) := by
  classical
  let f (v : ZMod n → Fin d) : ZMod n → β := σ ∘ v
  have hf : Function.Injective f := fun _ _ h ↦
    funext fun i ↦ σ.injective (congrFun h i)
  obtain ⟨e, he, ha⟩ := (spinWordBasis n d).exists_isometry_of_embedding b ⟨f, hf⟩
  refine ⟨e.toContinuousLinearMap, e.adjoint_comp_self, wordBasis_ext (b := b) ?_, he⟩
  intro w
  rw [alphabetProjection_apply_basis]
  by_cases hw : ∀ i, w i ∈ Set.range σ
  · rw [ite_eq_left hw]
    choose v hv using hw
    have h : f v = w := funext hv
    have hew : e (spinWordBasis n d v) = b w := (he v).trans (congrArg b h)
    change e ((e.toContinuousLinearMap†) (b w)) = b w
    have hfix := DFunLike.congr_fun e.adjoint_comp_self (spinWordBasis n d v)
    change (e.toContinuousLinearMap†) (e (spinWordBasis n d v)) =
      spinWordBasis n d v at hfix
    rw [← hew, hfix]
  · have hn : w ∉ Set.range f := by
      rintro ⟨v, rfl⟩
      exact hw (fun i ↦ ⟨v i, rfl⟩)
    rw [ite_eq_right hw, comp_apply, ha w hn, map_zero]

/-- `module: alphabet-chart.shift` -/
theorem exists_spin_shift (n d : ℕ) [NeZero n] :
    ∃ S : SpinWords n d →L[ℂ] SpinWords n d, IsBinShift (spinWordBasis n d) S := by
  classical
  let B := EuclideanSpace.basisFun (ZMod n → Fin d) ℂ
  let L : SpinWords n d →ₗ[ℂ] SpinWords n d :=
    B.toBasis.constr ℂ (fun v : ZMod n → Fin d ↦ B (fun i ↦ v (i - 1)))
  refine ⟨L.toContinuousLinearMap, fun v ↦ ?_⟩
  simp only [spinWordBasis, OrthonormalBasis.coe_toHilbertBasis]
  exact B.toBasis.constr_basis ℂ _ v

/-- `module: alphabet-chart.shift_comp` -/
theorem shift_comp_chart {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {n d : ℕ} [NeZero n] (b : HilbertBasis (ZMod n → β) ℂ E)
    (σ : Fin d ↪ β) (e : SpinWords n d →L[ℂ] E)
    (he : ∀ v, e (spinWordBasis n d v) = b (σ ∘ v))
    (S : E →L[ℂ] E) (hS : IsBinShift b S)
    (S' : SpinWords n d →L[ℂ] SpinWords n d) (hS' : IsBinShift (spinWordBasis n d) S') :
    S ∘L e = e ∘L S' := by
  refine wordBasis_ext (b := spinWordBasis n d) fun v ↦ ?_
  rw [comp_apply, comp_apply, he, hS (σ ∘ v), hS' v, he]
  rfl

/-- `module: alphabet-chart.compress` -/
theorem isBinSupportedOn_chart_compression {β E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {n d : ℕ} [NeZero n]
    (b : HilbertBasis (ZMod n → β) ℂ E)
    (σ : Fin d ↪ β) (e : SpinWords n d →L[ℂ] E)
    (he : ∀ v, e (spinWordBasis n d v) = b (σ ∘ v))
    (A : Set (ZMod n)) (O : E →L[ℂ] E)
    (hO : IsBinSupportedOn b A O) :
    IsBinSupportedOn (spinWordBasis n d) A (e† ∘L O ∘L e) := by
  classical
  obtain ⟨f, hf⟩ := hO
  refine ⟨fun v t ↦ f (σ ∘ v) (σ ∘ t), fun v t ↦ ?_⟩
  simp only [comp_apply, adjoint_inner_right, he, hf, Function.comp_apply]
  have h : (∀ i ∉ A, σ (v i) = σ (t i)) ↔ ∀ i ∉ A, v i = t i :=
    ⟨fun h i hi ↦ σ.injective (h i hi), fun h i hi ↦ congrArg σ (h i hi)⟩
  simp only [h, Function.comp_def]

end CftAnyons
