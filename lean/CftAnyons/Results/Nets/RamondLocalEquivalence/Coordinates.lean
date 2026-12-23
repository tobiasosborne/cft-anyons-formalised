/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RamondVector
public import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.FourierCoeffDecay
import CftAnyons.ForMathlib.FourierHilbertBasisVolume
import CftAnyons.ForMathlib.FourierRealCoeff
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.OscillatoryFourier
import CftAnyons.Results.Nets.RamondOneParticle

/-!
# Coordinates of one-particle vectors of antiperiodic and of periodic functions

The function of the turn of a one-particle vector depends on it by a real-linear map, both for the
antiperiodic and for the periodic functions, and there are real-linear maps back.

For a real-linear map `R` the vector `R x + I • R (I • x)` is twice the antilinear part at `x`. The
antilinear parts of both maps from vectors to functions send the basis vectors to characters with a
negative frequency. The maps back see only the frequencies `≥ 0`. So multiplication by a function
`m` between the two kinds of vectors has an antilinear part whose matrix elements are Fourier
coefficients of `m` at positive frequencies `n + j + 1`, and it is Hilbert–Schmidt if `m` is twice
continuously differentiable.
-/

@[expose] public section

open MeasureTheory
open scoped ComplexConjugate

namespace CftAnyons

/-! ### Vectors and functions -/

/-- The function `ι x` of the turn of a one-particle vector `x`, and a real-linear map `p` back.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem exists_majorana_maps :
    ∃ (ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] TurnL2) (p : TurnL2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ x, IsMajoranaVector (ι x) x) ∧ (∀ f x, IsMajoranaVector f x → ι x = f ∧ p f = x) ∧
      (∀ x, ‖ι x‖ = ‖x‖) ∧
      ∀ f : TurnL2, (∀ᵐ t, conj (f t) = fourier (1 : ℤ) t * f t) → IsMajoranaVector f (p f) := by
  obtain ⟨ι, hι, hr⟩ := exists_isMajoranaVector_iff
  obtain ⟨p, hp⟩ := ι.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  replace hp (x) : p (ι x) = x := DFunLike.congr_fun hp x
  refine ⟨ι.toLinearMap, p, fun x ↦ (hι _ x).mpr rfl, fun f x h ↦ ?_, ι.norm_map, fun f hf ↦ ?_⟩
  · obtain rfl := (hι f x).mp h
    exact ⟨rfl, hp x⟩
  · obtain ⟨x, rfl⟩ := hr f hf
    exact (hι _ _).mpr (congrArg ι (hp x))

private theorem IsRamondVector.ext {k k' : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k' y) : k = k' := by
  obtain ⟨h₁, -⟩ := exists_isRamondVector.2.2.2 _ _ _ _ h h'
  have h₂ := (exists_isRamondVector.2.2.2 _ _ _ _ (h₁ 1 (-1)) (h₁ 1 (-1))).2
  have h₃ : ((1 : ℝ) : ℂ) • k + ((-1 : ℝ) : ℂ) • k' = k - k' := by simp [sub_eq_add_neg]
  rw [show (1 : ℝ) • y + (-1 : ℝ) • y = 0 by module, h₃, inner_zero_left, Complex.zero_re,
    inner_self_eq_norm_sq_to_K] at h₂
  refine sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp ?_))
  exact_mod_cast h₂.symm

private theorem IsRamondVector.unique {k : TurnL2} {y y' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k y') : y = y' := by
  ext n
  obtain _ | n := n
  · rw [h.2.1, h'.2.1]
  · rw [h.2.2 _ (Nat.le_add_left 1 n), h'.2.2 _ (Nat.le_add_left 1 n)]

/-- The function `ρ y` of the turn of the part of a one-particle vector `y` with real `y 0`, and a
real-linear map `q` back. The map `φ` is the imaginary part of `y 0`.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem exists_ramond_maps :
    ∃ (φ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] ℝ) (ρ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] TurnL2)
      (q : TurnL2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℂ) 2), (∀ y, φ y = (y 0).im) ∧
      (∀ y, IsRamondVector (ρ y) (y - φ y • Complex.I • ell2Basis ℕ 0)) ∧
      (∀ k y, IsRamondVector k y → ρ y = k ∧ q k = y) ∧
      (∀ y, ‖y‖ ^ 2 = ‖ρ y‖ ^ 2 + φ y ^ 2) ∧
      ∀ k : TurnL2, (∀ᵐ t, conj (k t) = k t) → IsRamondVector k (q k) := by
  let φ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] ℝ :=
    { toFun y := (y 0).im
      map_add' _ _ := rfl
      map_smul' r y := by simp }
  have hφ (y) : φ y = (y 0).im := rfl
  have h₀ (y : lp (fun _ : ℕ ↦ ℂ) 2) :
      ((y - φ y • Complex.I • ell2Basis ℕ 0) 0).im = 0 := by
    change φ (y - _) = 0
    rw [map_sub, map_smul, hφ (Complex.I • _), ell2Basis_apply]
    simp
  choose r hr using fun y ↦ exists_isRamondVector.2.1 _ (h₀ y)
  let ρ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] TurnL2 :=
    { toFun := r
      map_add' y y' := by
        have h := (exists_isRamondVector.2.2.2 _ _ _ _ (hr y) (hr y')).1 1 1
        have h' := hr (y + y')
        rw [show y + y' - φ (y + y') • Complex.I • ell2Basis ℕ 0 =
          (1 : ℝ) • (y - φ y • Complex.I • ell2Basis ℕ 0) +
            (1 : ℝ) • (y' - φ y' • Complex.I • ell2Basis ℕ 0) by rw [map_add]; module] at h'
        simpa using h'.ext h
      map_smul' s y := by
        have h := (exists_isRamondVector.2.2.2 _ _ _ _ (hr y) (hr y)).1 s 0
        have h' := hr (s • y)
        rw [show s • y - φ (s • y) • Complex.I • ell2Basis ℕ 0 =
          s • (y - φ y • Complex.I • ell2Basis ℕ 0) +
            (0 : ℝ) • (y - φ y • Complex.I • ell2Basis ℕ 0) by
              rw [map_smul, smul_eq_mul]; module] at h'
        rw [h'.ext h, Complex.ofReal_zero, zero_smul, add_zero]
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_smul (s : ℂ) (r y), Lp.coeFn_smul s (r y)] with t h₁ h₂
        rw [h₁, RingHom.id_apply, h₂, Pi.smul_apply, Pi.smul_apply, Complex.coe_smul] }
  have hρ (k : TurnL2) (y) (h : IsRamondVector k y) : ρ y = k := by
    have h' := hr y
    rw [hφ, exists_isRamondVector.2.2.1 k y h, zero_smul, sub_zero] at h'
    exact h'.ext h
  have hinj : (ρ ∘ₗ (LinearMap.ker φ).subtype).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun y hy ↦ Subtype.ext ?_
    have h₁ : φ y = 0 := y.2
    have h₂ := hr y
    rw [h₁, zero_smul, sub_zero, show r y = 0 from hy] at h₂
    have h₃ := (exists_isRamondVector.2.2.2 _ _ _ _ h₂ h₂).1 0 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at h₃
    exact h₂.unique h₃
  obtain ⟨q, hq⟩ := (ρ ∘ₗ (LinearMap.ker φ).subtype).exists_leftInverse_of_injective hinj
  have hq' (k : TurnL2) (y) (h : IsRamondVector k y) : (q k : lp (fun _ : ℕ ↦ ℂ) 2) = y := by
    have := DFunLike.congr_fun hq ⟨y, exists_isRamondVector.2.2.1 k y h⟩
    rw [← hρ k y h]
    exact congrArg Subtype.val this
  refine ⟨φ, ρ, (LinearMap.ker φ).subtype ∘ₗ q, hφ, hr, fun k y h ↦ ⟨hρ k y h, hq' k y h⟩,
    fun y ↦ ?_, fun k hk ↦ ?_⟩
  · have h := (exists_isRamondVector.2.2.2 _ _ _ _ (hr y) (hr y)).2
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' : ‖y - φ y • Complex.I • ell2Basis ℕ 0‖ ^ 2 = ‖ρ y‖ ^ 2 := by exact_mod_cast h
    have hz : inner ℂ (ell2Basis ℕ 0) (y - φ y • Complex.I • ell2Basis ℕ 0) =
        (y - φ y • Complex.I • ell2Basis ℕ 0) 0 := by
      rw [ell2Basis_apply, lp.inner_single_left]
      simp
    have hn := norm_add_sq (𝕜 := ℂ) ((φ y : ℂ) • Complex.I • ell2Basis ℕ 0)
      (y - φ y • Complex.I • ell2Basis ℕ 0)
    have ha : (φ y : ℂ) • Complex.I • ell2Basis ℕ 0 + (y - φ y • Complex.I • ell2Basis ℕ 0) = y :=
      add_sub_cancel (φ y • Complex.I • ell2Basis ℕ 0) y
    rw [inner_smul_left, inner_smul_left, hz, ha, h'] at hn
    have hz₀ := h₀ y
    generalize (y - φ y • Complex.I • ell2Basis ℕ 0) 0 = z at hn hz₀
    rw [hn, norm_smul, norm_smul, (ell2Basis ℕ).orthonormal.1]
    simp [hz₀, add_comm]
  · obtain ⟨y, hy⟩ := exists_isRamondVector.1 k hk
    change IsRamondVector k (q k : lp (fun _ : ℕ ↦ ℂ) 2)
    rwa [hq' k y hy]

/-! ### Coordinates -/

private theorem fourierCoeff_congr_volume {f g : AddCircle (1 : ℝ) → ℂ} (h : f =ᵐ[volume] g)
    (k : ℤ) : fourierCoeff f k = fourierCoeff g k := by
  rw [AddCircle.volume_eq_haarAddCircle_one] at h
  rw [fourierCoeff_congr_ae h]

private theorem fourierCoeff_sub_I_mul (F F' : TurnL2) (k : ℤ) :
    fourierCoeff (fun t ↦ F t - Complex.I * F' t) k =
      fourierCoeff F k - Complex.I * fourierCoeff F' k := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  have h : (F - Complex.I • F' : TurnL2) =ᵐ[volume] fun t ↦ F t - Complex.I * F' t := by
    filter_upwards [Lp.coeFn_sub F (Complex.I • F'), Lp.coeFn_smul Complex.I F'] with t h₁ h₂
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul]
  rw [← fourierCoeff_congr_volume h, ← hb, ← hb, ← hb, map_sub, map_smul]
  rfl

/-- A square integrable function with a single frequency is a multiple of a character. -/
private theorem ae_eq_of_fourierCoeff_eq {F F' : TurnL2} {n : ℕ}
    (h : ∀ k : ℤ, fourierCoeff F k - Complex.I * fourierCoeff F' k =
      if k = -n - 1 then (√2 : ℂ) else 0) :
    ∀ᵐ t, F t - Complex.I * F' t = √2 * fourier (-n - 1 : ℤ) t := by
  classical
  obtain ⟨b, hb, hb'⟩ := AddCircle.exists_hilbertBasis_ae_eq_fourier
  have h₀ : F - Complex.I • F' = (√2 : ℂ) • b (-n - 1) := by
    apply b.repr.injective
    ext k
    simp only [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hb,
      smul_eq_mul, b.repr_self, h]
    split_ifs with hk
    · rw [hk, lp.single_apply_self, mul_one]
    · rw [lp.single_apply_ne _ _ _ hk, mul_zero]
  filter_upwards [Lp.coeFn_sub F (Complex.I • F'), Lp.coeFn_smul Complex.I F',
    Lp.coeFn_smul (√2 : ℂ) (b (-n - 1)), hb' (-n - 1)] with t h₁ h₂ h₃ h₄
  rw [h₀, h₃, Pi.smul_apply, h₄, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at h₁
  exact h₁.symm

private theorem sqrt_two_mul_self : (√2 : ℂ) * √2 = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

private theorem ell2Basis_apply_eq (n j : ℕ) : ell2Basis ℕ n j = if j = n then 1 else 0 := by
  rw [ell2Basis_apply]
  split_ifs with h
  · rw [h, lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h]

/-- The antilinear part at a basis vector of the map from the vectors to the antiperiodic
functions.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem IsMajoranaVector.ae_sub_I_mul {F F' : TurnL2} {n : ℕ}
    (h : IsMajoranaVector F (ell2Basis ℕ n))
    (h' : IsMajoranaVector F' (Complex.I • ell2Basis ℕ n)) :
    ∀ᵐ t, F t - Complex.I * F' t = √2 * fourier (-n - 1 : ℤ) t := by
  have h2 := sqrt_two_mul_self
  have h2' : (√2 : ℂ) ≠ 0 := fun h ↦ by simp [h] at h2
  refine ae_eq_of_fourierCoeff_eq fun k ↦ ?_
  obtain ⟨j, rfl | rfl⟩ : ∃ j : ℕ, k = j ∨ k = -j - 1 := by
    obtain j | j := k
    · exact ⟨j, .inl rfl⟩
    · exact ⟨j, .inr (by rw [Int.negSucc_eq]; ring)⟩
  · rw [h.fourierCoeff_natCast, h'.fourierCoeff_natCast, ite_eq_right (by omega)]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
    linear_combination (conj (ell2Basis ℕ n j) / √2) * Complex.I_mul_I
  · rw [h.fourierCoeff_neg_sub_one, h'.fourierCoeff_neg_sub_one]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply_eq,
      show (-(j : ℤ) - 1 = -n - 1) ↔ j = n by omega]
    split_ifs
    · field_simp
      linear_combination -h2 - Complex.I_mul_I
    · simp

/-- The antilinear part at a basis vector of the map from the vectors to the periodic functions.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem IsRamondVector.ae_sub_I_mul {F F' : TurnL2} {n : ℕ}
    (h : IsRamondVector F (ell2Basis ℕ (n + 1)))
    (h' : IsRamondVector F' (Complex.I • ell2Basis ℕ (n + 1))) :
    ∀ᵐ t, F t - Complex.I * F' t = √2 * fourier (-n - 1 : ℤ) t := by
  have h2 := sqrt_two_mul_self
  have h2' : (√2 : ℂ) ≠ 0 := fun h ↦ by simp [h] at h2
  have hreal {k : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2} (hk : IsRamondVector k y) (j : ℕ) :
      conj (fourierCoeff k ((j + 1 : ℕ) : ℤ)) = y (j + 1) / √2 ∧
        fourierCoeff k (-((j + 1 : ℕ) : ℤ)) = y (j + 1) / √2 := by
    have h₁ : conj (fourierCoeff k ((j + 1 : ℕ) : ℤ)) = y (j + 1) / √2 := by
      rw [hk.2.2 _ (Nat.le_add_left 1 j), mul_div_cancel_left₀ _ h2']
    have h₂ := (Lp.memLp k).haarAddCircle.conj_ae_eq_self_iff
    rw [← AddCircle.volume_eq_haarAddCircle_one] at h₂
    exact ⟨h₁, (h₂.mp hk.1 _).trans h₁⟩
  refine ae_eq_of_fourierCoeff_eq fun k ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [ite_eq_right (by omega)]
    obtain _ | j := j
    · rw [Nat.cast_zero, ← h.2.1, ← h'.2.1]
      simp [ell2Basis_apply_eq]
    · apply (starRingEnd ℂ).injective
      rw [map_sub, map_mul, (hreal h j).1, (hreal h' j).1, map_zero, Complex.conj_I]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      linear_combination (ell2Basis ℕ (n + 1) (j + 1) / √2) * Complex.I_mul_I
  · obtain _ | j := j
    · rw [Nat.cast_zero, neg_zero, ← h.2.1, ← h'.2.1, ite_eq_right (by omega)]
      simp [ell2Basis_apply_eq]
    · rw [(hreal h j).2, (hreal h' j).2]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ell2Basis_apply_eq,
        show (-((j + 1 : ℕ) : ℤ) = -n - 1) ↔ j + 1 = n + 1 by omega]
      split_ifs
      · field_simp
        linear_combination -h2 - Complex.I_mul_I
      · simp

/-- The coordinates of a complex combination of vectors of antiperiodic functions.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem IsMajoranaVector.norm_add_I_smul_apply_le {F F' : TurnL2} {u u' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsMajoranaVector F u) (h' : IsMajoranaVector F' u') (j : ℕ) :
    ‖(u + Complex.I • u') j‖ ≤ √2 * ‖fourierCoeff (fun t ↦ F t - Complex.I * F' t) (j : ℤ)‖ := by
  have h₁ : (u + Complex.I • u') j =
      √2 * conj (fourierCoeff (fun t ↦ F t - Complex.I * F' t) (j : ℤ)) := by
    rw [fourierCoeff_sub_I_mul, map_sub, map_mul, Complex.conj_I]
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.2 j, h'.2 j]
    ring
  rw [h₁, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The coordinates of a complex combination of vectors of periodic functions.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem IsRamondVector.norm_add_I_smul_apply_le {F F' : TurnL2} {u u' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector F u) (h' : IsRamondVector F' u') (j : ℕ) :
    ‖(u + Complex.I • u') j‖ ≤ √2 * ‖fourierCoeff (fun t ↦ F t - Complex.I * F' t) (j : ℤ)‖ := by
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain _ | j := j
  · have h₁ : u 0 + Complex.I * u' 0 =
        conj (fourierCoeff (fun t ↦ F t - Complex.I * F' t) ((0 : ℕ) : ℤ)) := by
      rw [fourierCoeff_sub_I_mul, Nat.cast_zero, ← h.2.1, ← h'.2.1, map_sub, map_mul,
        Complex.conj_I, Complex.conj_eq_iff_im.mpr (exists_isRamondVector.2.2.1 _ _ h),
        Complex.conj_eq_iff_im.mpr (exists_isRamondVector.2.2.1 _ _ h')]
      ring
    rw [h₁, RCLike.norm_conj]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr one_le_two)
  · have h₁ : u (j + 1) + Complex.I * u' (j + 1) =
        √2 * conj (fourierCoeff (fun t ↦ F t - Complex.I * F' t) ((j + 1 : ℕ) : ℤ)) := by
      rw [fourierCoeff_sub_I_mul, map_sub, map_mul, Complex.conj_I,
        h.2.2 _ (Nat.le_add_left 1 j), h'.2.2 _ (Nat.le_add_left 1 j)]
      ring
    rw [h₁, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Multiplication by a twice continuously differentiable function between two kinds of vectors has
a Hilbert–Schmidt antilinear part. Here `f n` and `f' n` are the functions of the `n`-th basis
vector and of its multiple by `I`, and `u n` and `u' n` are the vectors of their products with `m`.
Auxiliary to `module: ramond-local-equivalence.one_particle` -/
theorem summable_antilinear_of_mul {m : C(AddCircle (1 : ℝ), ℂ)}
    (hm : ContDiff ℝ 2 fun t : ℝ ↦ m t) {f f' F F' : ℕ → TurnL2}
    {u u' : ℕ → lp (fun _ : ℕ ↦ ℂ) 2}
    (hf : ∀ n : ℕ, ∀ᵐ t, f n t - Complex.I * f' n t = √2 * fourier (-n - 1 : ℤ) t)
    (hF : ∀ n, F n =ᵐ[volume] fun t ↦ m t * f n t)
    (hF' : ∀ n, F' n =ᵐ[volume] fun t ↦ m t * f' n t)
    (hu : ∀ n j : ℕ, ‖(u n + Complex.I • u' n) j‖ ≤
      √2 * ‖fourierCoeff (fun t ↦ F n t - Complex.I * F' n t) (j : ℤ)‖) :
    Summable fun n ↦ ‖u n + Complex.I • u' n‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_norm_fourierCoeff_le_div_sq hm
  have hcoeff (n j : ℕ) : fourierCoeff (fun t ↦ F n t - Complex.I * F' n t) (j : ℤ) =
      √2 * fourierCoeff m ((n + j + 1 : ℕ) : ℤ) := by
    have h : (fun t ↦ F n t - Complex.I * F' n t) =ᵐ[volume]
        fun t ↦ (√2 : ℂ) * (fourier (-n - 1 : ℤ) t * m t) := by
      filter_upwards [hf n, hF n, hF' n] with t h₁ h₂ h₃
      rw [h₂, h₃]
      linear_combination m t * h₁
    rw [fourierCoeff_congr_volume h, fourierCoeff.const_mul, fourierCoeff_fourier_mul]
    congr 2
    push_cast
    ring
  have hle (n j : ℕ) : ‖(u n + Complex.I • u' n) j‖ ≤ 2 * (C / ((n + j + 1 : ℕ) : ℝ) ^ 2) := by
    refine (hu n j).trans ?_
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc,
      Real.mul_self_sqrt zero_le_two]
    gcongr
    exact hC _ (Nat.succ_pos _)
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖(u p.1 + Complex.I • u' p.1) p.2‖ ^ 2 := by
    refine (summable_one_div_add_add_one_pow_four.mul_left (4 * C ^ 2)).of_nonneg_of_le
      (fun p ↦ sq_nonneg _) fun p ↦ ?_
    refine (pow_le_pow_left₀ (norm_nonneg _) (hle p.1 p.2) 2).trans_eq ?_
    rw [mul_pow, div_pow, ← pow_mul]
    ring
  have hnorm (x : lp (fun _ : ℕ ↦ ℂ) 2) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by simp) x
  simp only [hnorm]
  exact hsum.prod

end CftAnyons
