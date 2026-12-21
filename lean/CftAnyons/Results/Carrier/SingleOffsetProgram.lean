/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.ForMathlib.OperatorExponential
public import CftAnyons.Results.Carrier.BottomEnergies
public import CftAnyons.Results.Carrier.ReducingSector
public import CftAnyons.Results.Carrier.TraceNorm

/-!
# The program on the sparse code with a single offset
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

/-- The single-offset program is self-adjoint, respects the shift period, and satisfies norm and
order bounds.
`module: single-offset-program.energy` -/
theorem singleOffset_energy {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    (S : H ≃ₗᵢ[ℂ] H) (T : D ≃ₗᵢ[ℂ] D) (R : ℕ) (E₀ : H →ₗᵢ[ℂ] D)
    (hE : ∀ x, (T ^ R) (E₀ x) = E₀ (S x)) (K : H →L[ℂ] H) (hK : IsSelfAdjoint K)
    (hKS : ∀ x, K (S x) = S (K x)) (lam : ℝ) :
    let V := E₀.toContinuousLinearMap
    let L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
    IsSelfAdjoint L ∧ (∀ v, (T ^ R) (L v) = L ((T ^ R) v)) ∧
      (∀ (j : ℕ) v, (T ^ j)⁻¹ (L ((T ^ j) v)) = (T ^ (j % R))⁻¹ (L ((T ^ (j % R)) v))) ∧
      ‖L‖ ≤ max ‖K‖ |lam| ∧ ∀ κ : ℝ, -κ • 1 ≤ K → -κ ≤ lam → -κ • 1 ≤ L := by
  intro V L
  have hV : V† ∘L V = 1 := E₀.adjoint_comp_self
  have hTV (x : H) : (T ^ R) (V x) = V (S x) := hE x
  have hVT (v : D) : (V†) ((T ^ R) v) = S ((V†) v) := by
    apply ext_inner_left ℂ
    intro y
    obtain ⟨x, rfl⟩ := S.surjective y
    calc
      ⟪S x, (V†) ((T ^ R) v)⟫_ℂ = ⟪V (S x), (T ^ R) v⟫_ℂ := adjoint_inner_right _ _ _
      _ = ⟪V x, v⟫_ℂ := by rw [← hTV, LinearIsometryEquiv.inner_map_map]
      _ = ⟪S x, S ((V†) v)⟫_ℂ := by
        rw [LinearIsometryEquiv.inner_map_map, adjoint_inner_right]
  have hc (v : D) : (T ^ R) (L v) = L ((T ^ R) v) := by
    simp only [L, add_apply, comp_apply, smul_apply, sub_apply, one_apply_eq_self,
      ← Complex.coe_smul, map_add, map_smul, map_sub, hTV, hVT, hKS]
  refine ⟨isSelfAdjoint_isometryExtension hK lam, hc, ?_, norm_isometryExtension_le hV K lam,
    fun κ ↦ le_isometryExtension hV lam κ⟩
  intro j v
  have hpow (q : ℕ) (w : D) : ((T ^ R) ^ q) (L w) = L (((T ^ R) ^ q) w) := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
        Function.comp_apply, ih, hc]
  have hj : T ^ j = (T ^ R) ^ (j / R) * T ^ (j % R) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hcomm : (T ^ j) ((T ^ (j % R))⁻¹ (L ((T ^ (j % R)) v))) = L ((T ^ j) v) := by
    rw [hj, LinearIsometryEquiv.coe_mul]
    simp only [Function.comp_apply, LinearIsometryEquiv.coe_inv,
      LinearIsometryEquiv.apply_symm_apply, hpow]
  apply (T ^ j).injective
  simpa only [LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply] using hcomm.symm

/-- The heat operator of `L = V K V† + λ (1 - V V†)` is `V e^{-tK} V†` plus `e^{-tλ}` times the
projection onto the orthogonal complement of the range of `V`. -/
private theorem exp_isometryExtension {H D : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {V : H →L[ℂ] D} (hV : V† ∘L V = 1)
    (K : H →L[ℂ] H) (lam t : ℝ) :
    exp (-t • (V ∘L K ∘L V† + lam • (1 - V ∘L V†))) - V ∘L exp (-t • K) ∘L V† =
      (Real.exp (-t * lam) : ℂ) • (1 - V ∘L V†) := by
  set L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
  have h1 : exp (-t • L) ∘L V = V ∘L exp (-t • K) := by
    have h := Sector.exp_comp_isometry V hV L (commute_isometryExtension hV K lam) ((-t : ℝ) : ℂ)
    rwa [adjoint_comp_isometryExtension_comp hV K lam, Complex.coe_smul, Complex.coe_smul] at h
  have h2 (w : D) : exp (-t • L) (w - V (adjoint V w)) =
      (Real.exp (-t * lam) : ℂ) • (w - V (adjoint V w)) := by
    have h := exp_apply_of_apply_eq_smul (((-t : ℝ) : ℂ) • L) (w - V (adjoint V w))
      ((-t * lam : ℝ) : ℂ) (by
        rw [smul_apply, isometryExtension_apply_sub hV K lam w, ← Complex.coe_smul, smul_smul]
        push_cast; ring_nf)
    rwa [Complex.coe_smul, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h
  ext v
  have hv : exp (-t • L) v =
      exp (-t • L) (V (adjoint V v)) + exp (-t • L) (v - V (adjoint V v)) := by
    rw [← map_add, add_sub_cancel]
  rw [sub_apply, hv, h2, ← comp_apply (exp (-t • L)), h1]
  simp

/-- The single-offset program has an exact heat trace and heat trace-norm formula.
The identities hold for arbitrary `K`, so the interface hypothesis `hK` is redundant.
The identities hold for arbitrary `K`, so `hK` is redundant.
`module: single-offset-program.heat` -/
theorem singleOffset_heat {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    (E₀ : H →ₗᵢ[ℂ] D) (K : H →L[ℂ] H) (hK : IsSelfAdjoint K) (lam t : ℝ) :
    let V := E₀.toContinuousLinearMap
    let L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
    traceNorm (exp (-t • L) - V ∘L exp (-t • K) ∘L V†) =
        ((finrank ℂ D : ℝ) - finrank ℂ H) * Real.exp (-t * lam) ∧
      (LinearMap.trace ℂ D (exp (-t • L) : D →L[ℂ] D)).re =
        (LinearMap.trace ℂ H (exp (-t • K) : H →L[ℂ] H)).re +
          ((finrank ℂ D : ℝ) - finrank ℂ H) * Real.exp (-t * lam) := by
  intro V L
  have hV : V† ∘L V = 1 := E₀.adjoint_comp_self
  have hX := exp_isometryExtension hV K lam t
  have htr : LinearMap.trace ℂ D (exp (-t • L) - V ∘L exp (-t • K) ∘L V† : D →L[ℂ] D) =
      (((finrank ℂ D : ℝ) - finrank ℂ H) * Real.exp (-t * lam) : ℝ) := by
    rw [hX, toLinearMap_smul, map_smul, trace_one_sub_comp_adjoint hV, smul_eq_mul]
    push_cast
    ring
  constructor
  · have hpos : 0 ≤ exp (-t • L) - V ∘L exp (-t • K) ∘L V† := by
      rw [hX, nonneg_iff_isPositive]
      exact (isPositive_one_sub_comp_adjoint hV).smul_of_nonneg
        (by exact_mod_cast (Real.exp_pos _).le)
    exact_mod_cast (traceNorm_of_nonneg _ hpos).trans htr
  · rw [toLinearMap_sub, map_sub, trace_comp_comp_adjoint hV, sub_eq_iff_eq_add] at htr
    rw [htr, Complex.add_re, Complex.ofReal_re, add_comm]

/-- The single-offset program preserves the bottom energies below the complementary energy.
`module: single-offset-program.bottom` -/
theorem singleOffset_bottomEnergy {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D]
    (E₀ : H →ₗᵢ[ℂ] D) (K : H →L[ℂ] H) (hK : IsSelfAdjoint K) (lam : ℝ) (hlam : ‖K‖ < lam) :
    let V := E₀.toContinuousLinearMap
    let L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
    ∀ j < finrank ℂ H, bottomEnergy L j = bottomEnergy K j := by
  intro V L j hj
  have hV : V† ∘L V = 1 := E₀.adjoint_comp_self
  have hoff (x : D) (hx : x ∈ V.rangeᗮ) : lam * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, L x⟫_ℂ := by
    rw [orthogonal_range] at hx
    change (V†) x = 0 at hx
    have hLx := isometryExtension_apply_sub hV K lam x
    change L (x - V ((V†) x)) = lam • (x - V ((V†) x)) at hLx
    simp only [hx, map_zero, sub_zero] at hLx
    rw [hLx, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change lam * ‖x‖ ^ 2 ≤ ((lam : ℂ) * (‖x‖ : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsmall : bottomEnergy K j + 0 < lam := by
    let i := (⟨j, hj⟩ : Fin (finrank ℂ H)).rev
    let b := hK.isSymmetric.eigenvectorBasis rfl
    have heig : K (b i) = (hK.isSymmetric.eigenvalues rfl i : ℂ) • b i :=
      hK.isSymmetric.apply_eigenvectorBasis rfl i
    have hbound := K.le_opNorm (b i)
    rw [heig, norm_smul, b.norm_eq_one, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      at hbound
    rw [add_zero, (bottomEnergy_spec K hK ⟨j, hj⟩).2]
    exact (le_abs_self _).trans_lt (hbound.trans_lt hlam)
  have hc : ‖V† ∘L L ∘L V - K‖ ≤ 0 := by
    change ‖V† ∘L (V ∘L K ∘L V† + lam • (1 - V ∘L V†)) ∘L V - K‖ ≤ 0
    rw [adjoint_comp_isometryExtension_comp hV, sub_self, norm_zero]
  have h := abs_bottomEnergy_sub_le_of_band L (isSelfAdjoint_isometryExtension hK lam)
    V hV (commute_isometryExtension hV K lam) lam hoff K hK 0 hc j hj hsmall
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- A full cycle of the sparse shift intertwines the initial offset with the data shift.
`module: single-offset-program.sparse` -/
theorem sparseOffset_pow {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    {R : ℕ} (hR : 1 ≤ R) (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D) (T : D ≃ₗᵢ[ℂ] D)
    (hT : ∀ (s : Fin R) (x), T (E s x) =
      if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (S x)) :
    ∀ x, (T ^ R) (E ⟨0, hR⟩ x) = E ⟨0, hR⟩ (S x) := by
  intro x
  have hoffset (s : ℕ) (hs : s < R) : (T ^ s) (E ⟨0, hR⟩ x) = E ⟨s, hs⟩ x := by
    induction s with
    | zero => simp
    | succ s ih =>
        rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
          ih (Nat.lt_of_succ_lt hs), hT, dite_eq_left hs]
  have hlast : R - 1 < R := by omega
  have hwrap : R - 1 + 1 = R := by omega
  calc
    (T ^ R) (E ⟨0, hR⟩ x) = (T ^ (R - 1 + 1)) (E ⟨0, hR⟩ x) :=
      congrArg (fun s : ℕ ↦ (T ^ s) (E ⟨0, hR⟩ x)) hwrap.symm
    _ = E ⟨0, hR⟩ (S x) := by
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
        hoffset (R - 1) hlast, hT, dite_eq_right (by simpa only [hwrap] using lt_irrefl R)]

end CftAnyons
