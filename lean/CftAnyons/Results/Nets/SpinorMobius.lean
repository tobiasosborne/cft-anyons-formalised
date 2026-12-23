/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.ForMathlib.FourierHilbertBasisVolume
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
frequencies if and only if `y = i x`, so the action on `ℓ²(ℕ)` is complex-linear. The function of
the unit vector at `n` is `(z ^ n + z ^ (-n - 1)) / √2`, so its image is explicit.
-/

@[expose] public section

open AddCircle MeasureTheory
open scoped ComplexConjugate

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

/-- The function of the unit vector at `n` is `(z ^ n + z ^ (-n - 1)) / √2`, with
`z = exp (2 π i t)`. -/
private theorem exists_apply_single {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2}
    (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f) (n : ℕ) : ∃ e₁ e₂ : TurnL2,
      (∀ᵐ t, e₁ t = fourier (n : ℤ) t) ∧ (∀ᵐ t, e₂ t = fourier (-n - 1 : ℤ) t) ∧
        ι (lp.single 2 n 1) = (√2 : ℂ)⁻¹ • (e₁ + e₂) := by
  obtain ⟨b, hb, hbe⟩ := exists_hilbertBasis_ae_eq_fourier
  refine ⟨b n, b (-n - 1), hbe _, hbe _, b.repr.injective ?_⟩
  have h := (hι _ (lp.single 2 n 1)).mpr rfl
  have hs (m : ℕ) : (lp.single 2 n 1 : lp (fun _ : ℕ ↦ ℂ) 2) m = if m = n then 1 else 0 := by
    rw [lp.single_apply, Pi.single_apply]
  ext k
  rw [hb, map_smul, map_add, b.repr_self, b.repr_self, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply, smul_eq_mul]
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, k = m ∨ k = -m - 1 := by
    obtain hk | hk := le_or_gt 0 k
    · exact ⟨k.toNat, .inl (by omega)⟩
    · exact ⟨(-k - 1).toNat, .inr (by omega)⟩
  · rw [h.fourierCoeff_natCast, hs, ite_eq_right (show ¬(m : ℤ) = -n - 1 by omega)]
    by_cases hm : m = n <;> simp [hm]
  · rw [h.fourierCoeff_neg_sub_one, hs, ite_eq_right (show ¬(-m - 1 : ℤ) = n by omega)]
    by_cases hm : m = n <;> simp [hm]

/-- One representation has the properties of `exists_spinor_mobius` and of
`exists_spinor_mobius_single`. -/
private theorem exists_spinor_mobius_aux : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    (∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ), (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ n : ℕ, (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * θ * Complex.I) • lp.single 2 n 1) ∧
    ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (α β : ℂ),
      α = ⟨(g⁻¹ 0 0 + g⁻¹ 1 1) / 2, (g⁻¹ 0 1 - g⁻¹ 1 0) / 2⟩ →
      β = ⟨(g⁻¹ 1 1 - g⁻¹ 0 0) / 2, (g⁻¹ 0 1 + g⁻¹ 1 0) / 2⟩ → ∀ (n : ℕ) (f : TurnL2),
      IsMajoranaVector f
        ((u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1)) →
      ∀ᵐ t : AddCircle (1 : ℝ), f t = (√2 * (conj β * fourier 1 t + conj α))⁻¹ *
        (((α * fourier 1 t + β) / (conj β * fourier 1 t + conj α)) ^ n +
          (((α * fourier 1 t + β) / (conj β * fourier 1 t + conj α)) ^ (n + 1))⁻¹) := by
  obtain ⟨ι, hι, hsurj⟩ := exists_isMajoranaVector_iff
  obtain ⟨U, hneg, hcont, hreal, hnonneg, hsupp, hrot, hfourier⟩ := exists_monoidHom_turnL2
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
  refine ⟨u, ?_, fun x ↦ ?_, fun g S x ↦ ⟨fun h ↦ ?_, hloc g (hιu g x)⟩,
    fun θ g hg n ↦ ?_, fun g α β hα hβ n f hf ↦ ?_⟩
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
  · obtain ⟨e₁, e₂, he₁, he₂, he⟩ := exists_apply_single hι n
    rw [hι, hιu, he, map_smul, map_add] at hf
    subst hf
    filter_upwards [hfourier g α β hα hβ _ e₁ he₁, hfourier g α β hα hβ _ e₂ he₂,
      Lp.coeFn_smul (√2 : ℂ)⁻¹ (U g e₁ + U g e₂), Lp.coeFn_add (U g e₁) (U g e₂)] with t h₁ h₂ h₃ h₄
    rw [h₃, Pi.smul_apply, h₄, Pi.add_apply, h₁, h₂, zpow_natCast, smul_eq_mul,
      show (-n - 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, mul_inv,
      ← mul_add, mul_assoc]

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
  obtain ⟨u, hneg, hcont, hloc, hrot, _⟩ := exists_spinor_mobius_aux
  exact ⟨u, hneg, hcont, hloc, hrot⟩

/-- The representation of `exists_spinor_mobius` on the unit vectors. Let `a, b, c, d` be the
entries of `g⁻¹`, `α = (a + d + i (b - c)) / 2`, `β = (d - a + i (b + c)) / 2` and
`z = exp (2 π i t)`. The function of the image of the unit vector at `n` is
`(w ^ n + w ^ (-n - 1)) / (√2 (conj β z + conj α))`, where `w = (α z + β) / (conj β z + conj α)`.
`module: spinor-mobius.unit_vectors` -/
theorem exists_spinor_mobius_single : ∃ u : Matrix.SpecialLinearGroup (Fin 2) ℝ →*
      unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
    (u (-1) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) = -1 ∧
    (∀ x, Continuous fun g ↦ (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x) ∧
    (∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
      (u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x ∈
        majoranaSpace ((fun p ↦ (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • p) '' S) ↔
          x ∈ majoranaSpace S) ∧
    ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (α β : ℂ),
      α = ⟨(g⁻¹ 0 0 + g⁻¹ 1 1) / 2, (g⁻¹ 0 1 - g⁻¹ 1 0) / 2⟩ →
      β = ⟨(g⁻¹ 1 1 - g⁻¹ 0 0) / 2, (g⁻¹ 0 1 + g⁻¹ 1 0) / 2⟩ → ∀ (n : ℕ) (f : TurnL2),
      IsMajoranaVector f
        ((u g : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (lp.single 2 n 1)) →
      ∀ᵐ t : AddCircle (1 : ℝ), f t = (√2 * (conj β * fourier 1 t + conj α))⁻¹ *
        (((α * fourier 1 t + β) / (conj β * fourier 1 t + conj α)) ^ n +
          (((α * fourier 1 t + β) / (conj β * fourier 1 t + conj α)) ^ (n + 1))⁻¹) := by
  obtain ⟨u, hneg, hcont, hloc, _, hsingle⟩ := exists_spinor_mobius_aux
  exact ⟨u, hneg, hcont, hloc, hsingle⟩

end CftAnyons
