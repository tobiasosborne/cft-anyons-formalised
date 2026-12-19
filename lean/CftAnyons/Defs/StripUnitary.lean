/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The unitary group of a strip generator -/

@[expose] public section

open scoped InnerProductSpace Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- The bounded solution of `U ∘L X = gₜ(X)` chosen by classical choice, where `gₜ` is the
continuous function `z ↦ z * exp (-t * log ‖z‖ * I)`. For an injective positive contraction it
is the unitary at time `t`. A bounded solution always exists, so the `else 0` branch is never
taken. For nonnormal `X` the complex calculus gives `0` on the right, and the defining
equation is `U ∘L X = 0`. The choice is unspecified exactly in the nonunique cases.
`db: strip-unitary` -/
noncomputable def stripUnitary (X : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  if h : ∃ U : H →L[ℂ] H, U ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X then
    h.choose
  else 0

/-- When a solution exists, the chosen operator solves the defining equation.
`db: strip-unitary` -/
theorem stripUnitary_comp (X : H →L[ℂ] H) (t : ℝ)
    (h : ∃ U : H →L[ℂ] H, U ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X) :
    stripUnitary X t ∘L X =
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X := by
  rw [stripUnitary, dite_eq_left h]
  exact h.choose_spec

/-- The complex symbol in the defining equation is continuous, including at zero.
`db: strip-unitary` -/
theorem continuous_stripUnitary_symbol (t : ℝ) :
    Continuous (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
    have e (z : ℂ) : ‖z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)‖ = ‖z‖ := by
      have := Complex.norm_exp_ofReal_mul_I (-(t * Real.log ‖z‖))
      push_cast at this
      rw [norm_mul, this, mul_one]
    simp_rw [e]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have : ContinuousAt (fun z : ℂ ↦ ((Real.log ‖z‖ : ℝ) : ℂ)) z :=
      Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.log hn)
    fun_prop

/-- The symbol of a strip unitary preserves the adjoint square of a normal operator.
`db: strip-unitary` -/
theorem star_mul_stripUnitary_symbol {X : H →L[ℂ] H} (hX : IsStarNormal X) (t : ℝ) :
    let Y : H →L[ℂ] H :=
      cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X
    star Y * Y = star X * X := by
  set g := fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I) with hg
  have hgc : ContinuousOn g (spectrum ℂ X) := (continuous_stripUnitary_symbol t).continuousOn
  change star (cfc g X) * cfc g X = star X * X
  rw [← cfc_star, ← cfc_mul _ _ X (by fun_prop) hgc]
  conv_rhs => rw [← cfc_id ℂ X, ← cfc_star, ← cfc_mul _ _ X (by fun_prop) (by fun_prop)]
  congr 1
  ext z
  have := Complex.norm_exp_ofReal_mul_I (-(t * Real.log ‖z‖))
  push_cast at this
  simp only [hg, id, star_mul', RCLike.star_def]
  rw [mul_mul_mul_comm, Complex.conj_mul' (Complex.exp _), this]
  simp

/-- The equation defining the strip unitary always has a bounded solution.
`db: strip-unitary` -/
theorem exists_stripUnitary (X : H →L[ℂ] H) (t : ℝ) : ∃ U : H →L[ℂ] H, U ∘L X =
    cfc (fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I)) X := by
  by_cases hX : ¬ IsStarNormal X
  · exact ⟨0, by rw [cfc_apply_of_not_predicate _ hX]; simp⟩
  have hX' : IsStarNormal X := not_not.mp hX
  set g := fun z : ℂ ↦ z * Complex.exp (-(t * Real.log ‖z‖) * Complex.I) with hg
  set Y := cfc g X
  have e1 : star Y * Y = star X * X := star_mul_stripUnitary_symbol hX' t
  have hn (v : H) : ‖Y v‖ = ‖X v‖ := by
    have h2 (Z : H →L[ℂ] H) : ‖Z v‖ ^ 2 = (⟪v, (star Z * Z) v⟫_ℂ).re :=
      Z.apply_norm_sq_eq_inner_adjoint_right v
    have : ‖Y v‖ ^ 2 = ‖X v‖ ^ 2 := by rw [h2, h2, e1]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  let K := (LinearMap.range X.toLinearMap).topologicalClosure
  have hmem (v : H) : X v ∈ K := Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  let e : H →ₗ[ℂ] K := X.toLinearMap.codRestrict K hmem
  have hd : DenseRange e := by
    rw [DenseRange, Subtype.dense_iff]
    intro x hx
    have hx' : x ∈ closure (Set.range X) := hx
    convert hx' using 2
    ext y
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨_, ⟨v, rfl⟩, rfl⟩
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨(Y.toLinearMap.extendOfNorm e) ∘L K.orthogonalProjectionOnto, ?_⟩
  ext v
  have hp : K.orthogonalProjectionOnto (X v) = e v :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (e v)
  change (Y.toLinearMap.extendOfNorm e) (K.orthogonalProjectionOnto (X v)) = Y v
  rw [hp]
  exact LinearMap.extendOfNorm_eq hd ⟨1, fun x ↦ by rw [one_mul]; exact (hn x).le⟩ v

end CftAnyons
