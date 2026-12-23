/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
import CftAnyons.Defs.FockRepresentationOfBasis
import CftAnyons.ForMathlib.AntiperiodicRoots
import CftAnyons.ForMathlib.OrthonormalDiagonal

/-!
# The Majorana operators of the critical Majorana ring and their modes

The one-particle vectors of the `4 r` sites are a real orthonormal basis of the space of the modes,
they change sign after one turn, and a diagonal unitary moves each site to the next one. So every
irreducible family of `4 r` self-adjoint anticommuting unitaries is the family of the fields of the
sites in a Fock representation of the modes.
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

private theorem four_mul_eq (r : ℕ) : 4 * r = 2 * Module.finrank ℂ (MajoranaRingModes r) := by
  simp only [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The one-particle vectors of the sites span the space of the modes over the real numbers.
`module: majorana-ring.span` -/
theorem span_majoranaSite (r : ℕ) :
    Submodule.span ℝ (majoranaSite r '' Set.Iio (4 * r)) = ⊤ :=
  span_eq_top_of_re_inner (four_mul_eq r) fun _ hx _ hy ↦ re_inner_majoranaSite hx hy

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

/-- Every irreducible family of `4 r` self-adjoint anticommuting unitaries is the family of the
fields of the sites in a Fock representation of the modes. The space is not assumed to be of finite
dimension. `module: majorana-ring.fock` -/
theorem exists_isFockRep_majoranaSite {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] {r : ℕ} {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < 4 * r, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧
      ∀ x < 4 * r, c (majoranaSite r x) = γ x :=
  exists_isFockRep_of_re_inner (four_mul_eq r) (fun _ hx _ hy ↦ re_inner_majoranaSite hx hy)
    hsa hγ hirr

end CftAnyons
