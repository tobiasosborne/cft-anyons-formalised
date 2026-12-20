/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HeatTraceEigenbasis
public import CftAnyons.ForMathlib.OperatorTraceEigenbasis

/-!
# A number operator with bounded multiplicities

Module `detail-number-operator`. A self-adjoint operator `N` on a finite-dimensional space whose
eigenvalues are natural numbers is positive. If its kernel is one-dimensional, its form is at least
`‖y‖²` on the orthogonal complement of the kernel. If the eigenvalue `l` has multiplicity at most
`M.choose l * C ^ l`, the heat trace is at most `(1 + C exp (-τ)) ^ M` by the binomial theorem.

## Main results

* `CftAnyons.number_operator_gap`: positivity and the gap above a simple zero.
* `CftAnyons.number_operator_heat_trace_le`: the bound of the heat trace.
-/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A self-adjoint operator with natural eigenvalues has an orthonormal eigenbasis labelled by
natural numbers. -/
private theorem exists_orthonormalBasis_natCast (N : F →L[ℂ] F) (hN : IsSelfAdjoint N)
    (hspec : ∀ μ : ℂ, Module.End.HasEigenvalue (N : F →ₗ[ℂ] F) μ → ∃ l : ℕ, μ = l) :
    ∃ (ι : Type) (_ : Fintype ι) (b : OrthonormalBasis ι ℂ F) (l : ι → ℕ),
      ∀ i, N (b i) = (l i : ℂ) • b i := by
  have hS := hN.isSymmetric
  choose l hl using fun i ↦ hspec _ (hS.hasEigenvalue_eigenvalues rfl i)
  exact ⟨_, inferInstance, hS.eigenvectorBasis rfl, l, fun i ↦
    hl i ▸ hS.apply_eigenvectorBasis rfl i⟩

/-- A self-adjoint operator with natural eigenvalues and a one-dimensional kernel is positive, and
its form is at least `‖y‖²` on the vectors orthogonal to a unit zero vector.
`module: detail-number-operator.gap` -/
theorem number_operator_gap (N : F →L[ℂ] F) (hN : IsSelfAdjoint N)
    (hspec : ∀ μ : ℂ, Module.End.HasEigenvalue (N : F →ₗ[ℂ] F) μ → ∃ l : ℕ, μ = l)
    (hker : Module.finrank ℂ (LinearMap.ker (N : F →ₗ[ℂ] F)) = 1) (ω : F) (hω : ‖ω‖ = 1)
    (hNω : N ω = 0) :
    0 ≤ N ∧ ∀ y, ⟪ω, y⟫_ℂ = 0 → ‖y‖ ^ 2 ≤ RCLike.re ⟪y, N y⟫_ℂ := by
  obtain ⟨ι, _, b, l, hb⟩ := exists_orthonormalBasis_natCast N hN hspec
  have hb' (i : ι) : N (b i) = ((l i : ℝ) : ℂ) • b i := by simpa using hb i
  refine ⟨b.nonneg_of_apply_eq_smul (fun i ↦ (l i).cast_nonneg) hb', fun y hy ↦ ?_⟩
  have h0 (i : ι) (hi : l i = 0) : ⟪y, b i⟫_ℂ = 0 := by
    have hω0 : (⟨ω, hNω⟩ : LinearMap.ker (N : F →ₗ[ℂ] F)) ≠ 0 := fun h ↦ by
      simp [show ω = 0 from congrArg Subtype.val h] at hω
    obtain ⟨α, hα⟩ := exists_smul_eq_of_finrank_eq_one hker hω0
      ⟨b i, by simp [LinearMap.mem_ker, hb, hi]⟩
    rw [← show α • ω = b i from congrArg Subtype.val hα, inner_smul_right,
      inner_eq_zero_symm.1 hy, mul_zero]
  rw [b.inner_apply_of_eigenbasis hb', ← b.sum_sq_norm_inner_left y]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Complex.ofReal_re _).symm
  rcases Nat.eq_zero_or_pos (l i) with hi | hi
  · simp [h0 i hi]
  · exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hi)

-- The interface assumes `0 ≤ C`. The proof does not use it.
set_option linter.unusedVariables false in
/-- A self-adjoint operator with natural eigenvalues, the eigenvalue `l` of multiplicity at most
`M.choose l * C ^ l`, has heat trace at most `(1 + C exp (-τ)) ^ M` at every real time `τ`.
`module: detail-number-operator.heat` -/
theorem number_operator_heat_trace_le (N : F →L[ℂ] F) (hN : IsSelfAdjoint N)
    (hspec : ∀ μ : ℂ, Module.End.HasEigenvalue (N : F →ₗ[ℂ] F) μ → ∃ l : ℕ, μ = l)
    (M : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hmult : ∀ l : ℕ,
      (Module.finrank ℂ (Module.End.eigenspace (N : F →ₗ[ℂ] F) (l : ℂ)) : ℝ) ≤
        M.choose l * C ^ l) (τ : ℝ) :
    (LinearMap.trace ℂ F (NormedSpace.exp (-τ • N) : F →L[ℂ] F)).re ≤
      (1 + C * Real.exp (-τ)) ^ M := by
  classical
  obtain ⟨ι, _, b, l, hb⟩ := exists_orthonormalBasis_natCast N hN hspec
  -- the number of basis vectors of eigenvalue `k` is at most the multiplicity of `k`
  have hcard (k : ℕ) : (({i | l i = k} : Finset ι).card : ℝ) ≤ M.choose k * C ^ k := by
    refine le_trans ?_ (hmult k)
    have hli : LinearIndependent ℂ fun i : {i // l i = k} ↦
        (⟨b i, Module.End.mem_eigenspace_iff.2 (by simpa [i.2] using hb i)⟩ :
          Module.End.eigenspace (N : F →ₗ[ℂ] F) (k : ℂ)) :=
      .of_comp (Submodule.subtype _)
        (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)
    rw [← Fintype.card_subtype]
    exact_mod_cast hli.fintype_card_le_finrank
  have hle (i : ι) : l i ∈ Finset.range (M + 1) := by
    by_contra hi
    have h := hcard (l i)
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), Nat.cast_zero, zero_mul] at h
    have hpos : 0 < ({j | l j = l i} : Finset ι).card := Finset.card_pos.2 ⟨i, by simp⟩
    exact hpos.not_ge (by exact_mod_cast h)
  rw [ContinuousLinearMap.trace_exp_neg_smul_eq_sum N τ b (fun i ↦ l i) (by simpa using hb),
    Complex.ofReal_re, ← Finset.sum_fiberwise_of_maps_to (fun i _ ↦ hle i),
    add_comm 1, add_pow]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    nsmul_eq_mul, one_pow, mul_one, mul_pow, ← Real.exp_nat_mul]
  have h := mul_le_mul_of_nonneg_right (hcard k) (Real.exp_nonneg (-(τ * k)))
  rw [show (k : ℝ) * -τ = -(τ * k) by ring]
  linarith

end CftAnyons
