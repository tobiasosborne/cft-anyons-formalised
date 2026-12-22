/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Type I factors

A von Neumann algebra on `H` is a type I factor if a unitary `H ≃ K₁ ⊗̂ K₂` carries it onto the
operators `c ⊗ 1`. The file has the rules for the operators `c ⊗ 1` that the proofs use: an operator
that commutes with all of them is `1 ⊗ d`, and a nonzero element of a type I factor times a nonzero
element of its commutant is nonzero.
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

universe u

/-- A type I factor in the spatial form: a unitary `W : H ≃ K₁ ⊗̂ K₂` carries the algebra onto the
operators `c ⊗ 1`. `db: type-i-factor` -/
def IsTypeIFactor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : VonNeumannAlgebra H) : Prop :=
  ∃ (K₁ K₂ : Type u) (_ : NormedAddCommGroup K₁) (_ : InnerProductSpace ℂ K₁)
    (_ : CompleteSpace K₁) (_ : NormedAddCommGroup K₂) (_ : InnerProductSpace ℂ K₂)
    (_ : CompleteSpace K₂) (W : H ≃ₗᵢ[ℂ] K₁ ⊗̂ K₂),
    ∀ T : H →L[ℂ] H, T ∈ F ↔ ∃ c : K₁ →L[ℂ] K₁, W.conjStarAlgEquiv T = HilbertTensor.map c 1

/-! ### Operators on one factor of a tensor product -/

namespace HilbertTensor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Tensor products of operators multiply factorwise. `db: operator-tensor` -/
theorem map_mul_map (a a' : E →L[ℂ] E) (b b' : F →L[ℂ] F) :
    map a b * map a' b' = map (a * a') (b * b') :=
  (map_comp a' b' a b).symm

/-- The tensor product of operators is homogeneous in the first factor. `db: operator-tensor` -/
theorem map_smul_left (z : ℂ) (a : E →L[ℂ] E) (b : F →L[ℂ] F) : map (z • a) b = z • map a b :=
  ext_tmul fun x y ↦ by simp

/-- A tensor product of operators vanishes only if one of them does. `db: operator-tensor` -/
theorem map_eq_zero_iff {a : E →L[ℂ] E} {b : F →L[ℂ] F} : map a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hab
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hab.1
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hab.2
    have := congrArg norm (DFunLike.congr_fun h (tmul x y))
    rw [map_tmul, norm_tmul, zero_apply, norm_zero, mul_eq_zero, norm_eq_zero, norm_eq_zero] at this
    exact this.elim hx hy
  · rintro (rfl | rfl) <;> exact ext_tmul fun x y ↦ by simp

variable [CompleteSpace F]

/-- The operator `|x⟩⟨u| ⊗ 1` is contraction with `u` followed by the tensor with `x`.
`db: operator-tensor` -/
theorem map_rankOne_one_apply (x u : E) (ζ : E ⊗̂ F) :
    map (rankOne ℂ x u) 1 ζ = tmul x (adjoint (tmul u) ζ) := by
  refine DFunLike.congr_fun (f := map (rankOne ℂ x u) (1 : F →L[ℂ] F))
    (g := tmul x ∘L adjoint (tmul u)) (ext_tmul fun x' y ↦ ?_) ζ
  have h : adjoint (tmul u) (tmul x' y) = inner ℂ u x' • y :=
    _root_.ext_inner_left ℂ fun v ↦ by
      rw [adjoint_inner_right, inner_tmul, inner_smul_right]
  simp [h]

/-- An operator that commutes with every `c ⊗ 1` is `1 ⊗ d`. `db: operator-tensor` -/
theorem exists_eq_map_one_left {T : E ⊗̂ F →L[ℂ] E ⊗̂ F}
    (hT : ∀ c : E →L[ℂ] E, Commute (map c 1) T) : ∃ d : F →L[ℂ] F, T = map 1 d := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, ext_tmul fun x y ↦ by simp [Subsingleton.elim x 0]⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  refine ⟨adjoint (tmul u) ∘L T ∘L tmul u, ext_tmul fun x y ↦ ?_⟩
  have h := DFunLike.congr_fun (hT (rankOne ℂ x u)).eq (tmul u y)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, map_rankOne_one_apply] at h
  simpa [inner_self_eq_norm_sq_to_K, hu] using h.symm

end HilbertTensor

/-! ### Rules for type I factors -/

namespace IsTypeIFactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : VonNeumannAlgebra H}

/-- A nonzero element of a type I factor times a nonzero operator in the commutant is nonzero.
`db: type-i-factor` -/
theorem mul_ne_zero (hF : IsTypeIFactor F) {c d : H →L[ℂ] H} (hc : c ∈ F) (hc₀ : c ≠ 0)
    (hd : ∀ a ∈ F, Commute a d) (hd₀ : d ≠ 0) : c * d ≠ 0 := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩ := hF
  obtain ⟨c', hc'⟩ := (hW c).mp hc
  obtain ⟨d', hd'⟩ := HilbertTensor.exists_eq_map_one_left (T := W.conjStarAlgEquiv d) fun e ↦ by
    have he := (hd (W.conjStarAlgEquiv.symm (HilbertTensor.map e 1))
      ((hW _).mpr ⟨e, W.conjStarAlgEquiv.apply_symm_apply _⟩)).map W.conjStarAlgEquiv
    rwa [W.conjStarAlgEquiv.apply_symm_apply] at he
  intro h
  have h' := congrArg W.conjStarAlgEquiv h
  rw [map_mul, map_zero, hc', hd', HilbertTensor.map_mul_map, mul_one, one_mul,
    HilbertTensor.map_eq_zero_iff] at h'
  rcases h' with rfl | rfl
  · rw [HilbertTensor.map_eq_zero_iff.mpr (.inl rfl), map_eq_zero_iff _ (EquivLike.injective _)]
      at hc'
    exact hc₀ hc'
  · rw [HilbertTensor.map_eq_zero_iff.mpr (.inr rfl), map_eq_zero_iff _ (EquivLike.injective _)]
      at hd'
    exact hd₀ hd'

/-- A type I factor that has a non-scalar element contains a projection other than `0` and `1`.
`db: type-i-factor` -/
theorem exists_isStarProjection (hF : IsTypeIFactor F) {a : H →L[ℂ] H} (ha : a ∈ F)
    (ha' : ∀ z : ℂ, a ≠ z • 1) : ∃ p ∈ F, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩ := hF
  let φ := W.conjStarAlgEquiv
  obtain ⟨c, hc⟩ := (hW a).mp ha
  have hc' (z : ℂ) : HilbertTensor.map c (1 : K₂ →L[ℂ] K₂) ≠ z • 1 := fun h ↦
    ha' z (EquivLike.injective φ (by rw [map_smul, map_one]; exact hc.trans h))
  have hc₀ := mt HilbertTensor.map_eq_zero_iff.mpr (by simpa using hc' 0)
  rw [not_or] at hc₀
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hc₀.1
  have : Nontrivial K₁ := ⟨_, _, hx⟩
  obtain ⟨u, hu⟩ := exists_norm_eq K₁ zero_le_one
  let θ := rankOne ℂ u u
  have hθ : IsStarProjection θ := isStarProjection_rankOne_self hu
  have hθ₀ : θ ≠ 0 := norm_ne_zero_iff.mp (by simp [θ, hu])
  have hp : IsStarProjection (HilbertTensor.map θ (1 : K₂ →L[ℂ] K₂)) :=
    ⟨by rw [IsIdempotentElem, HilbertTensor.map_mul_map, hθ.isIdempotentElem.eq, one_mul],
      by rw [IsSelfAdjoint, HilbertTensor.star_map, hθ.isSelfAdjoint.star_eq, star_one]⟩
  refine ⟨φ.symm (HilbertTensor.map θ 1), (hW _).mpr ⟨θ, φ.apply_symm_apply _⟩, hp.map φ.symm,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [map_eq_zero_iff _ (EquivLike.injective _), HilbertTensor.map_eq_zero_iff] at h
    exact h.elim hθ₀ hc₀.2
  · -- `θ ⊗ 1 = 1` makes `c ⊗ 1` a scalar
    rw [map_eq_one_iff _ (EquivLike.injective _)] at h
    have hθc : θ * c * θ = inner ℂ u (c u) • θ := by
      ext y
      simp [θ, smul_smul, mul_comm]
    refine hc' (inner ℂ u (c u)) ?_
    calc HilbertTensor.map c (1 : K₂ →L[ℂ] K₂)
        = HilbertTensor.map θ 1 * HilbertTensor.map c 1 * HilbertTensor.map θ 1 := by
          rw [h, one_mul, mul_one]
      _ = HilbertTensor.map (θ * c * θ) 1 := by
          rw [HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul, one_mul]
      _ = inner ℂ u (c u) • 1 := by rw [hθc, HilbertTensor.map_smul_left, h]

end IsTypeIFactor

/-! ### Examples: all operators and the scalars -/

section examples

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : VonNeumannAlgebra H}

/-- Tensoring with the unit vector of a line is unitary. -/
private theorem exists_equiv_tmul {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
    {e : P} (he : ‖e‖ = 1) (hP : ∀ y : P, ∃ z : ℂ, y = z • e) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ P, ∀ x, W x = tmul x e := by
  let f : H →ₗᵢ[ℂ] H ⊗̂ P := ⟨(tmul.flip e).toLinearMap, fun x ↦ by simp [he]⟩
  have hf : Function.Surjective f := by
    have hc : IsClosed (LinearMap.range f.toLinearMap : Set (H ⊗̂ P)) :=
      f.isometry.isClosedEmbedding.isClosed_range
    have hle : Submodule.span ℂ {z : H ⊗̂ P | ∃ x y, tmul x y = z} ≤
        LinearMap.range f.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨z, rfl⟩ := hP y
      exact ⟨z • x, by simp [f]⟩
    exact fun ζ ↦ closure_minimal hle hc (HilbertTensor.dense_span_tmul ζ)
  exact ⟨.ofSurjective f hf, fun _ ↦ rfl⟩

private abbrev Line : Type u := EuclideanSpace ℂ PUnit.{u + 1}

private theorem exists_line_vector :
    ∃ e : Line.{u}, ‖e‖ = 1 ∧ ∀ y : Line.{u}, ∃ z : ℂ, y = z • e :=
  ⟨EuclideanSpace.single PUnit.unit 1, by simp, fun y ↦ ⟨y PUnit.unit, by ext; simp⟩⟩

/-- The algebra of all bounded operators is a type I factor. `db: type-i-factor` -/
theorem isTypeIFactor_of_forall_mem (hF : ∀ T, T ∈ F) : IsTypeIFactor F := by
  obtain ⟨e, he, hP⟩ := exists_line_vector.{u}
  obtain ⟨W, hW⟩ := exists_equiv_tmul (H := H) he hP
  refine ⟨H, Line, _, _, inferInstance, _, _, inferInstance, W, fun T ↦
    ⟨fun _ ↦ ⟨T, ContinuousLinearMap.ext fun ζ ↦ ?_⟩, fun _ ↦ hF T⟩⟩
  obtain ⟨x, rfl⟩ := W.surjective ζ
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply, hW, hW,
    HilbertTensor.map_tmul, one_apply_eq_self]

/-- The algebra of the scalars is a type I factor. `db: type-i-factor` -/
theorem isTypeIFactor_of_forall_scalar (hF : ∀ T ∈ F, ∃ z : ℂ, T = z • 1) : IsTypeIFactor F := by
  obtain ⟨e, he, hP⟩ := exists_line_vector.{u}
  obtain ⟨W, -⟩ := exists_equiv_tmul (H := H) he hP
  let W' := W.trans HilbertTensor.comm
  refine ⟨Line, H, _, _, inferInstance, _, _, inferInstance, W', fun T ↦ ⟨fun hT ↦ ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hF T hT
    exact ⟨z • 1, by rw [HilbertTensor.map_smul_left, HilbertTensor.map_one, map_smul, map_one]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := hP (c e)
    have hcz : c = z • 1 := ContinuousLinearMap.ext fun y ↦ by
      obtain ⟨t, rfl⟩ := hP y
      simp [hz, smul_comm t z]
    have hT : T = z • 1 := EquivLike.injective W'.conjStarAlgEquiv (by
      rw [hc, hcz, HilbertTensor.map_smul_left, HilbertTensor.map_one, map_smul, map_one])
    exact hT ▸ F.toStarSubalgebra.smul_mem (one_mem F) z

end examples

end CftAnyons
