/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CoherentOffset
public import CftAnyons.ForMathlib.IsometryExtension
public import CftAnyons.Results.Carrier.PrincipalRoot
public import CftAnyons.Results.Carrier.ReducingSector
public import CftAnyons.Results.Carrier.TraceNorm

/-!
# Removing the multiplicity of the offsets

Let `E s : H → D`, `s < R`, be isometries with orthogonal ranges, `S` a unitary on `H`, `Z` its
principal `R`-th root and `V = R^{-1/2} ∑ s, E s (Z†) ^ s` the coherent offset embedding. Then `V`
is an isometry, and a unitary `T` on `D` with `T E s = E (s + 1)` for `s + 1 < R` and
`T E (R - 1) = E 0 S` satisfies `T V = V Z`. For a self-adjoint `K` on `H` and real `λ`, the
operator `L = V K V† + λ (1 - V V†)` is self-adjoint, commutes with `T` if `K` commutes with `S`,
satisfies `‖L‖ ≤ max ‖K‖ |λ|` and inherits lower bounds, and its heat operator differs from
`V e^{-tK} V†` by `e^{-tλ}` times a projection of rank `dim D - dim H`.

## Main results

* `CftAnyons.coherentOffset_spec`: `module: offset-code.isometry`.
* `CftAnyons.coherentOffset_energy`: `module: offset-code.energy`.
* `CftAnyons.coherentOffset_heat`: `module: offset-code.heat`.
* `CftAnyons.coherentOffset_rotation`: `module: offset-code.rotation`.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ D] {R : ℕ}

omit [FiniteDimensional ℂ D] in
private theorem coherentOffset_apply (E : Fin R → H →ₗᵢ[ℂ] D) (S : H →L[ℂ] H) (x : H) :
    coherentOffset E S x =
      ((√(R : ℝ))⁻¹ : ℝ) • ∑ s, E s ((star (principalRoot R S) ^ (s : ℕ)) x) := by
  simp [coherentOffset, sum_apply]

private theorem mem_unitary (S : H ≃ₗᵢ[ℂ] H) :
    (S.toContinuousLinearEquiv : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) :=
  (Unitary.linearIsometryEquiv.symm S).property

omit [FiniteDimensional ℂ D] in
private theorem inner_coherentOffset (hR : 1 ≤ R) {S : H →L[ℂ] H}
    (hS : S ∈ unitary (H →L[ℂ] H)) (E : Fin R → H →ₗᵢ[ℂ] D)
    (hE : ∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0) (x y : H) :
    ⟪coherentOffset E S x, coherentOffset E S y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hZ := (principalRoot_spec R hR S hS).1
  have hZi (n : ℕ) (a b : H) :
      ⟪(star (principalRoot R S) ^ n) a, (star (principalRoot R S) ^ n) b⟫_ℂ = ⟪a, b⟫_ℂ :=
    inner_map_map_of_mem_unitary (pow_mem (Unitary.star_mem hZ) n) a b
  have hsum (r : Fin R) : ∑ i : Fin R, ⟪E i ((star (principalRoot R S) ^ (i : ℕ)) x),
      E r ((star (principalRoot R S) ^ (r : ℕ)) y)⟫_ℂ = ⟪x, y⟫_ℂ := by
    rw [Finset.sum_eq_single r (fun i _ hir ↦ hE i r hir _ _) (by simp),
      LinearIsometry.inner_map_map, hZi]
  simp only [coherentOffset_apply, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, Complex.conj_ofReal, hsum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : ((√(R : ℝ))⁻¹ * (√(R : ℝ))⁻¹ * R : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ (by positivity)]
  have hc' : (((√(R : ℝ))⁻¹ * (√(R : ℝ))⁻¹ * R : ℝ) : ℂ) = 1 := by rw [hc, Complex.ofReal_one]
  push_cast at hc' ⊢
  linear_combination ⟪x, y⟫_ℂ * hc'

private theorem adjoint_comp_coherentOffset (hR : 1 ≤ R) {S : H →L[ℂ] H}
    (hS : S ∈ unitary (H →L[ℂ] H)) (E : Fin R → H →ₗᵢ[ℂ] D)
    (hE : ∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0) :
    (coherentOffset E S)† ∘L coherentOffset E S = 1 := by
  ext x
  refine ext_inner_left ℂ fun y ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_coherentOffset hR hS E hE, one_apply_eq_self]

omit [FiniteDimensional ℂ D] in
private theorem apply_coherentOffset (hR : 1 ≤ R) (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D)
    (T : D ≃ₗᵢ[ℂ] D)
    (hT : ∀ (s : Fin R) (x), T (E s x) =
      if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (S x)) (x : H) :
    T (coherentOffset E (S.toContinuousLinearEquiv : H →L[ℂ] H) x) =
      coherentOffset E (S.toContinuousLinearEquiv : H →L[ℂ] H)
        (principalRoot R (S.toContinuousLinearEquiv : H →L[ℂ] H) x) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  simp only [coherentOffset_apply, ← Complex.coe_smul, map_smul, map_sum]
  obtain ⟨hZ, hZR, -⟩ := principalRoot_spec (n + 1) hR _ (mem_unitary S)
  set Z := principalRoot (n + 1) (S.toContinuousLinearEquiv : H →L[ℂ] H)
  have h1 (i : ℕ) (y : H) : (star Z ^ (i + 1)) (Z y) = (star Z ^ i) y := by
    rw [pow_succ, mul_apply_eq_comp, ← mul_apply_eq_comp (star Z), Unitary.star_mul_self_of_mem hZ,
      one_apply_eq_self]
  have h2 (y : H) : S ((star Z ^ n) y) = Z y := by
    have : S ((star Z ^ n) y) = (Z ^ (n + 1) * star (Z ^ n)) y := by
      rw [hZR, ← star_pow]; rfl
    rw [this, pow_succ', mul_assoc, Unitary.mul_star_self_of_mem (pow_mem hZ n), mul_one]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, add_comm]
  congr 1
  · rw [hT]
    split_ifs with h
    · simp at h
    · simp [h2]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hT]
    split_ifs with h
    · simp only [Fin.val_castSucc, Fin.val_succ, h1]
      rfl
    · simp at h

/-- The coherent offset embedding is an isometry, and it intertwines the shift `T` of the offsets
with the principal root `Z` of `S`: `T V = V Z`. `module: offset-code.isometry` -/
theorem coherentOffset_spec (hR : 1 ≤ R) (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D)
    (hE : ∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0) (T : D ≃ₗᵢ[ℂ] D)
    (hT : ∀ (s : Fin R) (x), T (E s x) =
      if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (S x)) :
    let S' : H →L[ℂ] H := S.toContinuousLinearEquiv
    let V := coherentOffset E S'
    V† ∘L V = 1 ∧ ∀ x, T (V x) = V (principalRoot R S' x) :=
  ⟨adjoint_comp_coherentOffset hR (mem_unitary S) E hE, apply_coherentOffset hR S E T hT⟩

/-- Let `L = V K V† + λ (1 - V V†)` for the coherent offset embedding `V` and a self-adjoint `K`
commuting with `S`. Then `L` is self-adjoint, commutes with the shift `T` of the offsets, satisfies
`‖L‖ ≤ max ‖K‖ |λ|`, and `L ≥ -κ` whenever `K ≥ -κ` and `λ ≥ -κ`.
`module: offset-code.energy` -/
theorem coherentOffset_energy (hR : 1 ≤ R) (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D)
    (hE : ∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0) (T : D ≃ₗᵢ[ℂ] D)
    (hT : ∀ (s : Fin R) (x), T (E s x) =
      if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (S x))
    (K : H →L[ℂ] H) (hK : IsSelfAdjoint K) (hKS : ∀ x, K (S x) = S (K x)) (lam : ℝ) :
    let V := coherentOffset E (S.toContinuousLinearEquiv : H →L[ℂ] H)
    let L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
    IsSelfAdjoint L ∧ (∀ v, T (L v) = L (T v)) ∧ ‖L‖ ≤ max ‖K‖ |lam| ∧
      ∀ κ : ℝ, -κ • 1 ≤ K → -κ ≤ lam → -κ • 1 ≤ L := by
  intro V L
  have hV : V† ∘L V = 1 := adjoint_comp_coherentOffset hR (mem_unitary S) E hE
  refine ⟨isSelfAdjoint_isometryExtension hK lam, ?_, norm_isometryExtension_le hV K lam,
    fun κ hκ hl ↦ le_isometryExtension hV lam κ hκ hl⟩
  obtain ⟨hZ, -, hcomm⟩ := principalRoot_spec R hR _ (mem_unitary S)
  set Z := principalRoot R (S.toContinuousLinearEquiv : H →L[ℂ] H)
  have hTV (x : H) : T (V x) = V (Z x) := apply_coherentOffset hR S E T hT x
  have hVT (v : D) : adjoint V (T v) = Z (adjoint V v) := by
    refine ext_inner_left ℂ fun y ↦ ?_
    have hy : V y = T (V (star Z y)) := by
      rw [hTV, ← mul_apply_eq_comp Z, Unitary.mul_star_self_of_mem hZ, one_apply_eq_self]
    rw [adjoint_inner_right, ← adjoint_inner_left, adjoint_inner_right, hy,
      LinearIsometryEquiv.inner_map_map, star_eq_adjoint]
  have hZK (y : H) : Z (K y) = K (Z y) := by
    have h := hcomm K (by ext x; exact hKS x)
    exact (DFunLike.congr_fun h.eq y).symm
  intro v
  simp only [L, add_apply, comp_apply, smul_apply, sub_apply, one_apply_eq_self,
    ← Complex.coe_smul, map_add, map_smul, map_sub, hTV, hVT, hZK]

/-- The heat operator of `L = V K V† + λ (1 - V V†)` is `V e^{-tK} V†` plus `e^{-tλ}` times the
projection onto the orthogonal complement of the range of `V`. -/
private theorem exp_isometryExtension {V : H →L[ℂ] D} (hV : V† ∘L V = 1) (K : H →L[ℂ] H)
    (lam t : ℝ) :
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

/-- Let `L = V K V† + λ (1 - V V†)` for the coherent offset embedding `V` and any `K`. The trace
norm of `e^{-tL} - V e^{-tK} V†` is `(dim D - dim H) e^{-tλ}`, and the trace of `e^{-tL}` exceeds
that of `e^{-tK}` by the same amount. The interface also assumes `K` self-adjoint, which is not
needed. `module: offset-code.heat` -/
theorem coherentOffset_heat (hR : 1 ≤ R) (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D)
    (hE : ∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0)
    (K : H →L[ℂ] H) (lam t : ℝ) :
    let V := coherentOffset E (S.toContinuousLinearEquiv : H →L[ℂ] H)
    let L := V ∘L K ∘L V† + lam • (1 - V ∘L V†)
    traceNorm (exp (-t • L) - V ∘L exp (-t • K) ∘L V†) =
        ((finrank ℂ D : ℝ) - finrank ℂ H) * Real.exp (-t * lam) ∧
      (LinearMap.trace ℂ D (exp (-t • L) : D →L[ℂ] D)).re =
        (LinearMap.trace ℂ H (exp (-t • K) : H →L[ℂ] H)).re +
          ((finrank ℂ D : ℝ) - finrank ℂ H) * Real.exp (-t * lam) := by
  intro V L
  have hV : V† ∘L V = 1 := adjoint_comp_coherentOffset hR (mem_unitary S) E hE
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

omit [FiniteDimensional ℂ D] in
/-- The shift `T` of the offsets acts on the image under the coherent offset embedding of an
eigenvector of `S` with eigenvalue `e^{iφ}`, `φ ∈ (-π, π]`, as multiplication by `e^{iφ/R}`. At
`R = 0` the embedding is zero. `module: offset-code.rotation` -/
theorem coherentOffset_rotation (S : H ≃ₗᵢ[ℂ] H) (E : Fin R → H →ₗᵢ[ℂ] D) (T : D ≃ₗᵢ[ℂ] D)
    (hT : ∀ (s : Fin R) (x), T (E s x) =
      if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (S x))
    (φ : ℝ) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) (ξ : H)
    (hξ : S ξ = Complex.exp (φ * Complex.I) • ξ) :
    let V := coherentOffset E (S.toContinuousLinearEquiv : H →L[ℂ] H)
    T (V ξ) = Complex.exp ((φ / R : ℝ) * Complex.I) • V ξ := by
  intro V
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [V, coherentOffset]
  rw [apply_coherentOffset hR S E T hT,
    principalRoot_apply_of_eigenvector R _ (mem_unitary S) φ hφ ξ hξ, map_smul]

end CftAnyons
