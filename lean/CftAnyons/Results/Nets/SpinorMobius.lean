/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.IsometryRestrictHom
import CftAnyons.ForMathlib.UnitaryOfRealIsometry
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SpinorMobius.TurnRepresentation

/-!
# `SL(2, ℝ)` acts by unitaries on the one-particle space of the real fermion

The representation of `SL(2, ℝ)` with weight one half on the functions of the turn preserves the
functions of the one-particle vectors. So it gives a real-linear isometric action on `ℓ²(ℕ)`. It
also preserves the functions without negative frequencies. A function `ι x + i ι y` has no negative
frequencies if and only if `y = i x`, so the action on `ℓ²(ℕ)` is complex-linear.
-/

@[expose] public section

open AddCircle MeasureTheory

namespace CftAnyons

/-- An operator on the one-particle vectors commutes with the imaginary unit if it comes from an
operator on the functions of the turn that preserves the functions without negative frequencies. -/
private theorem apply_I_smul {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (V : TurnL2 →ₗᵢ[ℂ] TurnL2)
    (hV : ∀ f : TurnL2, (∀ k < 0, fourierCoeff f k = 0) → ∀ k < 0, fourierCoeff (V f) k = 0)
    {T : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2} (hT : ∀ x, ι (T x) = V (ι x))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : T (Complex.I • x) = Complex.I • T x := by
  obtain ⟨b, hb⟩ := exists_hilbertBasis_repr_eq_fourierCoeff
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hcoeff (y y' : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
      fourierCoeff (ι y + Complex.I • ι y' : TurnL2) (-n - 1 : ℤ) =
        (y n + Complex.I * y' n) / √2 := by
    have h (y) := ((hι _ y).mpr rfl).fourierCoeff_neg_sub_one n
    rw [← hb, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hb, hb, h, h]
    ring
  have h₀ := hV (ι x + Complex.I • ι (Complex.I • x)) fun k hk ↦ by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -n - 1 := ⟨(-k - 1).toNat, by omega⟩
    rw [hcoeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
    simp
  ext n
  have h₁ := h₀ (-n - 1) (by omega)
  rw [map_add, map_smul, ← hT, ← hT, hcoeff, div_eq_zero_iff, or_iff_left h2] at h₁
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination (-Complex.I) * h₁ + (T (Complex.I • x) n) * Complex.I_mul_I

/-- `SL(2, ℝ)` acts by unitaries on the one-particle space of the real fermion. The representation
is strongly continuous, `-1` acts by `-1`, the space of a set `S` of points of the circle is mapped
onto the space of `g S`, and the rotations have the eigenvalues `exp (i (n + 1/2) θ)`.
`module: spinor-mobius.exists` -/
theorem exists_spinor_mobius : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    ∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ n : ℕ, (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1 := by
  obtain ⟨ι, hι, hsurj⟩ := exists_isMajoranaVector_iff
  obtain ⟨U, hneg, hcont, hreal, hnonneg, hsupp, hrot⟩ := exists_monoidHom_turnL2
  obtain ⟨R, hR⟩ := ι.exists_monoidHom_apply_eq U fun g x ↦
    hsurj _ (hreal g _ ((hι _ x).mpr rfl).1)
  obtain ⟨u, hu⟩ := exists_monoidHom_unitary_apply_eq R fun g ↦
    apply_I_smul hι (U g).toLinearIsometry (hnonneg g) (hR g)
  have hιu (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
      ι ((u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) = U g (ι x) :=
    (congrArg ι (hu g x)).trans (hR g x)
  have hloc (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {S : Set (OnePoint ℝ)}
      {x y : lp (fun _ : ℕ ↦ ℂ) 2} (hy : ι y = U g (ι x)) (hx : x ∈ majoranaSpace S) :
      y ∈ majoranaSpace
        ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) := by
    rw [mem_majoranaSpace_iff_ae hι] at hx ⊢
    rw [hy]
    exact hsupp g S _ hx
  refine ⟨u, ?_, fun x ↦ ?_, fun g S x ↦ ⟨fun h ↦ ?_, hloc g (hιu g x)⟩, fun θ g hg n ↦ ?_⟩
  · ext1 x
    apply ι.injective
    rw [hιu, hneg]
    exact (map_neg ι x).symm
  · rw [ι.isometry.isEmbedding.continuous_iff]
    exact (hcont (ι x)).congr fun g ↦ (hιu g x).symm
  · have h₁ := hloc g⁻¹ (y := x) (by
      rw [hιu, map_inv]
      exact ((U g).symm_apply_apply _).symm) h
    have h₂ (p : OnePoint ℝ) : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) •
          (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p = p :=
      inv_smul_smul (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) p
    simpa only [Set.image_image, h₂, Set.image_id'] using h₁
  · -- The coefficients of the functions at `-m - 1` are the coordinates at `m`, up to a factor.
    have hcoeff (x) (m : ℕ) := ((hι _ x).mpr rfl).fourierCoeff_neg_sub_one m
    ext m
    have h := hrot θ g hg (ι (lp.single 2 n 1)) (-m - 1)
    rw [← hιu, hcoeff, hcoeff, ← mul_div_assoc, div_left_inj₀ (by simp)] at h
    rw [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    obtain rfl | hmn := eq_or_ne m n
    · congr 2
      push_cast
      ring
    · rw [lp.single_apply_ne _ _ _ hmn, mul_zero, mul_zero]

end CftAnyons
