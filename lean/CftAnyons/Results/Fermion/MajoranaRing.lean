/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.ForMathlib.AnticommutingKernels
import CftAnyons.ForMathlib.AntiperiodicRoots
import CftAnyons.ForMathlib.InvariantClosureProjection
import CftAnyons.ForMathlib.OrthonormalDiagonal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Majorana operators of the critical Majorana ring and their modes

The one-particle vectors of the `4 r` sites are a real orthonormal basis of the space of the modes,
they change sign after one turn, and a diagonal unitary moves each site to the next one. So every
irreducible family of `4 r` self-adjoint anticommuting unitaries is the family of the fields of the
sites in a Fock representation of the modes. The vacuum is a common kernel vector of the
annihilation operators, and it is cyclic because the family is irreducible.
-/

public section

open Complex ContinuousLinearMap Finset
open scoped ComplexConjugate InnerProductSpace

namespace CftAnyons

private theorem majoranaSite_apply (r x : ℕ) (p : Fin 2 × Fin r) :
    majoranaSite r x p = (√(2 / (4 * r)) : ℂ) * antiperiodicRoot r p ^ x := by
  rw [antiperiodicRoot_pow_eq, majoranaSite]

/-- The one-particle vector of a site changes its sign after one turn around the ring.
`module: majorana-ring.seam` -/
theorem majoranaSite_add {r : ℕ} (_hr : 0 < r) (x : ℕ) :
    majoranaSite r (x + 4 * r) = -majoranaSite r x := by
  ext p
  rw [PiLp.neg_apply, majoranaSite_apply, majoranaSite_apply, pow_add, antiperiodicRoot_pow]
  ring

/-- The one-particle vectors of the sites are orthonormal for the real part of the inner product.
`module: majorana-ring.orthonormal` -/
theorem re_inner_majoranaSite {r x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (⟪majoranaSite r x, majoranaSite r y⟫_ℂ).re = if x = y then 1 else 0 := by
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h : ⟪majoranaSite r x, majoranaSite r y⟫_ℂ = ((2 / (4 * r) : ℝ) : ℂ) *
      ∑ p, conj (antiperiodicRoot r p ^ x) * antiperiodicRoot r p ^ y := by
    have hs : ((2 / (4 * r) : ℝ) : ℂ) = (√(2 / (4 * r)) : ℂ) * (√(2 / (4 * r)) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]
    rw [PiLp.inner_apply, mul_sum, hs]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [RCLike.inner_apply, majoranaSite_apply, majoranaSite_apply, map_mul, conj_ofReal]
    ring
  rw [h, re_ofReal_mul, re_sum_conj_antiperiodicRoot_pow_mul hx hy]
  split_ifs
  · field_simp
    norm_num
  · simp

/-- The vectors of the sites as a real basis of the space of the modes. -/
private theorem exists_basis (r : ℕ) :
    ∃ b : Module.Basis (Fin (4 * r)) ℝ (MajoranaRingModes r), ∀ x, b x = majoranaSite r x := by
  have hli : LinearIndependent ℝ fun x : Fin (4 * r) ↦ majoranaSite r x := by
    rw [Fintype.linearIndependent_iff]
    intro t ht y
    have h := congrArg (fun f ↦ (⟪majoranaSite r y, f⟫_ℂ).re) ht
    simp only [inner_sum, inner_smul_right_eq_smul, re_sum, smul_re, inner_zero_right, zero_re,
      re_inner_majoranaSite y.2 (Fin.is_lt _), ← Fin.ext_iff] at h
    simpa using h
  have hcard : Fintype.card (Fin (4 * r)) = Module.finrank ℝ (MajoranaRingModes r) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' _ hli hcard, fun x ↦ by simp⟩

/-- The one-particle vectors of the sites span the space of the modes over the real numbers.
`module: majorana-ring.span` -/
theorem span_majoranaSite (r : ℕ) :
    Submodule.span ℝ (majoranaSite r '' Set.Iio (4 * r)) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis r
  rw [← b.span_eq]
  congr 1
  ext f
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, (hb _).trans h⟩, fun ⟨x, h⟩ ↦ ⟨x, x.2, (hb x).symm.trans h⟩⟩

/-- A diagonal unitary moves the vector of each site to the next site. Its eigenvalue at the mode of
momentum `k` is `exp (-i k)`. `module: majorana-ring.rotation` -/
theorem exists_majoranaRingRotation (r : ℕ) :
    ∃ ρ : unitary (MajoranaRingModes r →L[ℂ] MajoranaRingModes r),
      (∀ x, (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (majoranaSite r x) =
        majoranaSite r (x + 1)) ∧
      ∀ m : Fin r,
        (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (EuclideanSpace.single (0, m) 1) =
          Complex.exp (-(2 * Real.pi * (m + 1 / 2) / (4 * r)) * Complex.I) •
            EuclideanSpace.single (0, m) 1 ∧
        (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (EuclideanSpace.single (1, m) 1) =
          -Complex.exp (2 * Real.pi * (m + 1 / 2) / (4 * r) * Complex.I) •
            EuclideanSpace.single (1, m) 1 := by
  let e := EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ
  let D := e.diagonalCLM (antiperiodicRoot r)
  let ρ : MajoranaRingModes r ≃ₗᵢ[ℂ] MajoranaRingModes r :=
    LinearIsometry.toLinearIsometryEquiv
      ⟨D.toLinearMap, e.norm_diagonalCLM _ norm_antiperiodicRoot⟩ rfl
  have hρ (p : Fin 2 × Fin r) : D (EuclideanSpace.single p 1) =
      antiperiodicRoot r p • EuclideanSpace.single p 1 := by
    simpa [e] using e.diagonalCLM_apply_basis (antiperiodicRoot r) p
  refine ⟨Unitary.linearIsometryEquiv.symm ρ, fun x ↦ ?_, fun m ↦ ⟨hρ (0, m), ?_⟩⟩
  · change D (majoranaSite r x) = _
    ext p
    refine (e.repr_diagonalCLM (antiperiodicRoot r) (majoranaSite r x) p).trans ?_
    change antiperiodicRoot r p * majoranaSite r x p = _
    rw [majoranaSite_apply, majoranaSite_apply, pow_succ]
    ring
  · exact hρ (1, m)

section fock

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The real-linear extension of the operators of the sites satisfies the relations of a field. -/
private theorem exists_field {r : ℕ} [CompleteSpace F] {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0) :
    ∃ c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F), (∀ x < 4 * r, c (majoranaSite r x) = γ x) ∧
      (∀ f, IsSelfAdjoint (c f)) ∧ ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨b, hb⟩ := exists_basis r
  let c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F) := b.constr ℝ fun x ↦ γ x
  have hc (f : MajoranaRingModes r) : c f = ∑ x, b.repr f x • γ x := b.constr_apply_fintype ..
  refine ⟨c, fun x hx ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [← hb ⟨x, hx⟩]
    exact b.constr_basis ..
  · rw [hc]
    exact isSelfAdjoint_sum _ fun x _ ↦ (IsSelfAdjoint.all _).smul (hsa x x.2)
  · let t : Fin (4 * r) → ℝ := b.repr f
    have hn : ‖f‖ ^ 2 = ∑ x, t x * t x := by
      have h : ‖f‖ ^ 2 = (⟪f, f⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
      rw [h]
      nth_rw 1 2 [← b.sum_repr f]
      simp only [inner_sum, sum_inner, inner_smul_right_eq_smul, inner_smul_left_eq_smul, re_sum,
        smul_re, hb, re_inner_majoranaSite (Fin.is_lt _) (Fin.is_lt _), ← Fin.ext_iff]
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

/-- The annihilation operators of finitely many modes have a common kernel vector. -/
private theorem exists_vacuum [CompleteSpace F] [Nontrivial F] {r : ℕ}
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} (hsa : ∀ f, IsSelfAdjoint (c f))
    (hsq : ∀ f, c f * c f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) :
    ∃ Ω : F, ‖Ω‖ = 1 ∧ ∀ f, fieldAnnihilation c f Ω = 0 := by
  have hb : IsAnnihilatorFamily fun p : Fin 2 × Fin r ↦
      fieldAnnihilation c (EuclideanSpace.single p 1) := by
    refine ⟨fun p q ↦ fieldAnnihilation_anticomm hsq _ _, fun p ↦ ?_, fun p q hpq ↦ ?_⟩ <;>
      rw [adjoint_fieldAnnihilation hsa, fieldAnnihilation_mul_fieldCreation_add hsq]
    · simp
    · simp [EuclideanSpace.inner_single_left, hpq]
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  obtain ⟨ξ, hξ, h⟩ := hb.exists_ne_zero univ hy fun p hp ↦ absurd (mem_univ p) hp
  refine ⟨((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ, ?_, fun f ↦ ?_⟩
  · simp [norm_smul, hξ]
  · have hf := (EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).sum_repr f
    have hsum (g : Fin 2 × Fin r → MajoranaRingModes r) :
        fieldAnnihilation c (∑ p, g p) = ∑ p, fieldAnnihilation c (g p) :=
      map_sum (AddMonoidHom.mk' (fieldAnnihilation c) (fieldAnnihilation_add c)) g univ
    rw [map_smul, ← hf, hsum]
    simp [h]

end fock

/-- Every irreducible family of `4 r` self-adjoint anticommuting unitaries is the family of the
fields of the sites in a Fock representation of the modes. The space is not assumed to be of finite
dimension. `module: majorana-ring.fock` -/
theorem exists_isFockRep_majoranaSite {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] {r : ℕ} {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < 4 * r, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧
      ∀ x < 4 * r, c (majoranaSite r x) = γ x := by
  obtain ⟨c, hcγ, hcsa, hcsq⟩ := exists_field hsa hγ
  obtain ⟨Ω, hΩ, ha⟩ := exists_vacuum hcsa hcsq
  refine ⟨c, Ω, ⟨hcsa, hcsq, fun f ↦ ?_, hΩ, ?_⟩, hcγ⟩
  · have h := ha f
    rwa [fieldAnnihilation, smul_apply, smul_eq_zero_iff_right (by norm_num), add_apply,
      smul_apply] at h
  let A := Algebra.adjoin ℂ (Set.range c)
  let U : Submodule ℂ F := A.toSubmodule.map (ContinuousLinearMap.apply ℂ F Ω).toLinearMap
  have hU (f : MajoranaRingModes r) : ∀ v ∈ U, c f v ∈ U := by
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
