/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.ForMathlib.AnticommutingKernels
import CftAnyons.ForMathlib.InvariantClosureProjection
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Fock representation of an irreducible family of Majorana operators

Let `v x`, `x < N`, be vectors of a complex inner product space of dimension `N / 2` that are
orthonormal for the real part of the inner product. They are a real basis. So every irreducible
family of `N` self-adjoint anticommuting unitaries is the family of the fields of the `v x` in a
Fock representation. The vacuum is a common kernel vector of the annihilation operators, and it is
cyclic because the family is irreducible.
-/

public section

open Complex ContinuousLinearMap Finset
open scoped InnerProductSpace

namespace CftAnyons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {N : ℕ} {v : ℕ → E}

/-- Real orthonormal vectors in the right number as a real basis. -/
private theorem exists_basis (hN : N = 2 * Module.finrank ℂ E)
    (hv : ∀ x < N, ∀ y < N, (⟪v x, v y⟫_ℂ).re = if x = y then 1 else 0) :
    ∃ b : Module.Basis (Fin N) ℝ E, ∀ x, b x = v x := by
  have hli : LinearIndependent ℝ fun x : Fin N ↦ v x := by
    rw [Fintype.linearIndependent_iff]
    intro t ht y
    have h := congrArg (fun f ↦ (⟪v y, f⟫_ℂ).re) ht
    simp only [inner_sum, inner_smul_right_eq_smul, re_sum, smul_re, inner_zero_right, zero_re,
      hv _ y.2 _ (Fin.is_lt _), ← Fin.ext_iff] at h
    simpa using h
  have hcard : Fintype.card (Fin N) = Module.finrank ℝ E := by
    rw [finrank_real_of_complex, Fintype.card_fin, hN]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli hcard, fun x ↦ by simp⟩

/-- Real orthonormal vectors in the right number span the space over the real numbers.
`db: fock-representation` -/
theorem span_eq_top_of_re_inner (hN : N = 2 * Module.finrank ℂ E)
    (hv : ∀ x < N, ∀ y < N, (⟪v x, v y⟫_ℂ).re = if x = y then 1 else 0) :
    Submodule.span ℝ (v '' Set.Iio N) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis hN hv
  rw [← b.span_eq]
  congr 1
  ext f
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, (hb _).trans h⟩, fun ⟨x, h⟩ ↦ ⟨x, x.2, (hb x).symm.trans h⟩⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The real-linear extension of the operators satisfies the relations of a field. -/
private theorem exists_field (hN : N = 2 * Module.finrank ℂ E)
    (hv : ∀ x < N, ∀ y < N, (⟪v x, v y⟫_ℂ).re = if x = y then 1 else 0) {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < N, IsSelfAdjoint (γ x))
    (hγ : ∀ x < N, ∀ y < N, γ x * γ y + γ y * γ x = if x = y then 2 else 0) :
    ∃ c : E →ₗ[ℝ] (F →L[ℂ] F), (∀ x < N, c (v x) = γ x) ∧
      (∀ f, IsSelfAdjoint (c f)) ∧ ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨b, hb⟩ := exists_basis hN hv
  let c : E →ₗ[ℝ] (F →L[ℂ] F) := b.constr ℝ fun x ↦ γ x
  have hc (f : E) : c f = ∑ x, b.repr f x • γ x := b.constr_apply_fintype ..
  refine ⟨c, fun x hx ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [← hb ⟨x, hx⟩]
    exact b.constr_basis ..
  · rw [hc]
    exact isSelfAdjoint_sum _ fun x _ ↦ (IsSelfAdjoint.all _).smul (hsa x x.2)
  · let t : Fin N → ℝ := b.repr f
    have hn : ‖f‖ ^ 2 = ∑ x, t x * t x := by
      have h : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
      rw [h]
      nth_rw 1 2 [← b.sum_repr f]
      simp only [inner_sum, sum_inner, inner_smul_right_eq_smul, inner_smul_left_eq_smul, re_sum,
        smul_re, hb, hv _ (Fin.is_lt _) _ (Fin.is_lt _), ← Fin.ext_iff]
      simp [t]
    have h₁ : c f * c f = ∑ x, ∑ y, (t x * t y) • (γ x * γ y) := by
      rw [hc, Finset.sum_mul_sum]
      simp_rw [smul_mul_smul_comm, t]
    have h₂ : c f * c f = ∑ x, ∑ y, (t x * t y) • (γ y * γ x) := by
      rw [h₁, sum_comm]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [mul_comm (t y)]
    have h₃ : (2 : ℂ) • (c f * c f) = (2 : ℂ) • ((‖f‖ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F) := by
      rw [two_smul]
      nth_rw 1 [h₁]
      rw [h₂]
      simp_rw [← sum_add_distrib, ← smul_add, hγ _ (Fin.is_lt _) _ (Fin.is_lt _), ← Fin.ext_iff,
        smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [← sum_smul, ← hn, smul_comm, Complex.coe_smul, two_smul, one_add_one_eq_two]
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) h₃

/-- The annihilation operators of a space of finite dimension have a common kernel vector. -/
private theorem exists_vacuum [Nontrivial F]
    {c : E →ₗ[ℝ] (F →L[ℂ] F)} (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) :
    ∃ Ω : F, ‖Ω‖ = 1 ∧ ∀ f, fieldAnnihilation c f Ω = 0 := by
  let e := stdOrthonormalBasis ℂ E
  have hb : IsAnnihilatorFamily fun p ↦ fieldAnnihilation c (e p) := by
    refine ⟨fun p q ↦ fieldAnnihilation_anticomm hsq _ _, fun p ↦ ?_, fun p q hpq ↦ ?_⟩ <;>
      rw [adjoint_fieldAnnihilation hsa, fieldAnnihilation_mul_fieldCreation_add hsq]
    · simp
    · simp [e.inner_eq_ite, hpq]
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  obtain ⟨ξ, hξ, h⟩ := hb.exists_ne_zero univ hy fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, ?_, fun f ↦ ?_⟩
  · simp [norm_smul, hξ]
  · have hf := e.sum_repr f
    have hsum (g : Fin (Module.finrank ℂ E) → E) :
        fieldAnnihilation c (∑ p, g p) = ∑ p, fieldAnnihilation c (g p) :=
      map_sum (AddMonoidHom.mk' (fieldAnnihilation c) (fieldAnnihilation_add c)) g univ
    rw [map_smul, ← hf, hsum]
    simp [h]

/-- Let the real orthonormal vectors `v x`, `x < N`, be as many as the real dimension of `E`. Then
every irreducible family of `N` self-adjoint anticommuting unitaries is the family of the fields of
the `v x` in a Fock representation of `E`. The space `F` is not assumed to be of finite dimension.
`db: fock-representation` -/
theorem exists_isFockRep_of_re_inner [Nontrivial F] (hN : N = 2 * Module.finrank ℂ E)
    (hv : ∀ x < N, ∀ y < N, (⟪v x, v y⟫_ℂ).re = if x = y then 1 else 0) {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < N, IsSelfAdjoint (γ x))
    (hγ : ∀ x < N, ∀ y < N, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < N, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : E →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧ ∀ x < N, c (v x) = γ x := by
  obtain ⟨c, hcγ, hcsa, hcsq⟩ := exists_field hN hv hsa hγ
  obtain ⟨Ω, hΩ, ha⟩ := exists_vacuum hcsa hcsq
  refine ⟨c, Ω, ⟨hcsa, hcsq, fun f ↦ ?_, hΩ, ?_⟩, hcγ⟩
  · have h := ha f
    rwa [fieldAnnihilation, smul_apply, smul_eq_zero_iff_right (by norm_num), add_apply,
      smul_apply] at h
  let A := Algebra.adjoin ℂ (Set.range c)
  let U : Submodule ℂ F := A.toSubmodule.map (ContinuousLinearMap.apply ℂ F Ω).toLinearMap
  have hU (f : E) : ∀ v ∈ U, c f v ∈ U := by
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨c f * T, A.mul_mem (Algebra.subset_adjoin ⟨f, rfl⟩) hT, rfl⟩
  obtain ⟨z, hz⟩ := hirr U.topologicalClosure.starProjection fun x hx ↦ by
    ext v
    rw [← hcγ x hx]
    exact U.starProjection_topologicalClosure_apply_comm (hU _)
      (by rw [(hcsa _).adjoint_eq]; exact hU _) v
  have hΩU : Ω ∈ U.topologicalClosure := U.le_topologicalClosure ⟨1, one_mem A, rfl⟩
  have hz₁ : z = 1 := by
    have h : U.topologicalClosure.starProjection Ω = Ω :=
      Submodule.starProjection_eq_self_iff.2 hΩU
    rw [hz, smul_apply, one_apply_eq_self] at h
    refine smul_left_injective ℂ (norm_ne_zero_iff.1 (hΩ ▸ one_ne_zero)) (h.trans ?_)
    exact (one_smul ℂ Ω).symm
  change Dense (U : Set F)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro v _
  rw [← Submodule.starProjection_eq_self_iff, hz, hz₁, one_smul, one_apply_eq_self]

end CftAnyons
