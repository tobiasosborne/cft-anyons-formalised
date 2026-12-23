/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
import CftAnyons.ForMathlib.OperatorExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The code of an encoded evolution inside a larger space

Let `T : H → S` be a partial isometry and `K` a self-adjoint operator on `S` whose heat is some
family on the range of `T` and `exp (-t c)` off it. Let `I` embed `S` isometrically into the range
of an isometry `ι : 𝒳 → 𝒟`, and let `K'` be `I K I†` plus the energy `N ≥ c` on the rest of the
range of `ι`. Then `K'` restricts to a self-adjoint operator on `𝒳`, it evolves the code `I T` as
`K` evolves `T`, and off the code it is at least `c`.
-/

public section

open Filter Topology
open NormedSpace (exp)
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {H S 𝒳 𝒟 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳] [CompleteSpace 𝒳]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]

/-- If `exp (-t K) y = exp (-t c) y` for all `t ≥ 0`, then `K y = c y`. -/
theorem apply_eq_smul_of_exp_neg_apply {K : S →L[ℂ] S} {c : ℝ} {y : S}
    (h : ∀ t : ℝ, 0 ≤ t → exp (-(t : ℂ) • K) y = (Real.exp (-(t * c)) : ℂ) • y) :
    K y = (c : ℂ) • y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ exp (t • -K) y) ((-K) y) 0 := by
    have h2 := ((apply ℂ S y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) 0)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h2
    exact h2
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * c)) • y) ((-c) • y) 0 := by
    have h4 := (((hasDerivAt_id (0 : ℝ)).mul_const c).neg.exp).smul_const y
    simpa using h4
  have h5 := h1.hasDerivWithinAt (s := Set.Ici 0)
  have h6 := (h3.hasDerivWithinAt (s := Set.Ici 0)).congr (f₁ := fun t : ℝ ↦ exp (t • -K) y)
    (fun t ht ↦ by
      have e : t • -K = -(t : ℂ) • K := by rw [smul_neg, neg_smul, Complex.coe_smul]
      rw [e, h t ht, Complex.coe_smul]) (by simp)
  have h7 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h5 h6
  rw [neg_apply, neg_smul, neg_inj] at h7
  rw [h7, Complex.coe_smul]

/-- An encoding `T` with the energy `K` inside a larger space. The operator `K'` is `I K I†` plus
the energy `N` on the rest of the range of `ι`. Its restriction `Q` to `𝒳` evolves the code
`E = I T` as `K` evolves `T`, and off the code it is at least `c`. The families `A` and `W` are
arbitrary. -/
theorem compressed_code (ι : 𝒳 →ₗᵢ[ℂ] 𝒟) {I : S →L[ℂ] 𝒟} (hI : adjoint I ∘L I = 1)
    (hIι : ∀ s, ∃ x, ι x = I s) {K : S →L[ℂ] S} (hK : IsSelfAdjoint K) {N c : ℝ} (hc : c ≤ N)
    {K' : 𝒟 →L[ℂ] 𝒟} (hK' : K' = I ∘L K ∘L adjoint I +
      N • (ι.toContinuousLinearMap ∘L adjoint ι.toContinuousLinearMap - I ∘L adjoint I))
    {T : H →L[ℂ] S} (hT : IsStarProjection (adjoint T ∘L T)) {A W : ℝ → H →L[ℂ] H}
    (hA : ∀ t : ℝ, 0 ≤ t → exp (-(t : ℂ) • K) =
      T ∘L A t ∘L adjoint T + (Real.exp (-(t * c)) : ℂ) • (1 - T ∘L adjoint T))
    (hW : ∀ t : ℝ, exp (((t : ℂ) * Complex.I) • K) ∘L T = T ∘L W t) :
    let E : H →L[ℂ] 𝒳 := adjoint ι.toContinuousLinearMap ∘L I ∘L T
    let Q : 𝒳 →L[ℂ] 𝒳 := adjoint ι.toContinuousLinearMap ∘L K' ∘L ι.toContinuousLinearMap
    IsStarProjection (adjoint E ∘L E) ∧ IsSelfAdjoint Q ∧ (∀ x, ι (Q x) = K' (ι x)) ∧
      (∀ t : ℝ, exp (((t : ℂ) * Complex.I) • Q) ∘L E = E ∘L W t) ∧
      ∀ x, adjoint E x = 0 → c * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re := by
  intro E Q
  set J := ι.toContinuousLinearMap with hJ
  have hJJ (x) : adjoint J (J x) = x := DFunLike.congr_fun ι.adjoint_comp_self x
  let V : S →L[ℂ] 𝒳 := adjoint J ∘L I
  have hJV (s) : J (V s) = I s := by
    obtain ⟨x, hx⟩ := hIι s
    change J (adjoint J (I s)) = I s
    rw [← hx]
    exact congrArg J (hJJ x)
  have hVadj (x) : adjoint V x = adjoint I (J x) := by
    simp only [V, adjoint_comp, adjoint_adjoint, comp_apply]
  have hVV (s) : adjoint V (V s) = s := by
    rw [hVadj, hJV]
    exact DFunLike.congr_fun hI s
  have hVn (s) : ‖V s‖ = ‖s‖ :=
    (norm_map_iff_adjoint_comp_self V).2 (ContinuousLinearMap.ext hVV) s
  have hK'J (x) : K' (J x) = J (V (K (adjoint V x)) + N • (x - V (adjoint V x))) := by
    rw [map_add, map_smul_of_tower, map_sub, hJV, hJV, hK', hVadj]
    simp only [add_apply, smul_apply, sub_apply, comp_apply, hJJ]
  have hQx (x) : Q x = V (K (adjoint V x)) + N • (x - V (adjoint V x)) := by
    change adjoint J (K' (J x)) = _
    rw [hK'J, hJJ]
  have hQ : Q = V ∘L K ∘L adjoint V + N • (1 - V ∘L adjoint V) := ContinuousLinearMap.ext hQx
  have hE : E = V ∘L T := rfl
  have hEE : adjoint E ∘L E = adjoint T ∘L T := by
    ext ξ
    rw [hE, adjoint_comp]
    exact congrArg (adjoint T) (hVV (T ξ))
  refine ⟨hEE ▸ hT, ?_, fun x ↦ ?_, fun t ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 : IsSelfAdjoint (V ∘L adjoint V) := (isPositive_self_comp_adjoint V).isSelfAdjoint
    rw [hQ]
    exact (hK.conj_adjoint V).add ((IsSelfAdjoint.all N).smul ((IsSelfAdjoint.one _).sub h1))
  · exact (congrArg J (hQx x)).trans (hK'J x).symm
  · have h1 : Q ∘L V = V ∘L K := by
      ext s
      change Q (V s) = V (K s)
      rw [hQx, hVV, sub_self, smul_zero, add_zero]
    have h2 := exp_comp_eq_comp_exp (A := ((t : ℂ) * Complex.I) • Q)
      (B := ((t : ℂ) * Complex.I) • K) (W := V) (by rw [smul_comp, h1, comp_smul])
    rw [hE, ← comp_assoc, h2, comp_assoc, hW]
    rfl
  · set y := adjoint V x with hy
    have h0 : adjoint T y = 0 := by rw [← hx, hE, adjoint_comp]; rfl
    have hKy : K y = (c : ℂ) • y := apply_eq_smul_of_exp_neg_apply fun t ht ↦ by
      rw [hA t ht]
      simp [h0]
    have hxy : ⟪x, V y⟫_ℂ = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
      rw [← adjoint_inner_left]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) y).trans (by norm_cast)
    have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).trans (by norm_cast)
    have hyx : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 := (re_inner_le_norm (𝕜 := ℂ) x (V y))
      rw [hxy, hVn] at h1
      have h2 : ‖y‖ ^ 2 ≤ ‖x‖ * ‖y‖ := h1
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    have e : (⟪x, Q x⟫_ℂ).re = c * ‖y‖ ^ 2 + N * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
      rw [hQx, ← hy, hKy, map_smul, inner_add_right, inner_smul_right, ← Complex.coe_smul,
        inner_smul_right, inner_sub_right, hxy, hxx]
      norm_cast
    rw [e]
    nlinarith

end ContinuousLinearMap
