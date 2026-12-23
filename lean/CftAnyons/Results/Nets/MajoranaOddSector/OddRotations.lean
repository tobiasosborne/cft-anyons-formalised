/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusAction
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.IsometryStrongContinuity
import CftAnyons.Results.Nets.LocalisedOddSector
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The rotations on the odd part of the real free fermion

The rotations of the circle act on the one-particle space of the real fermion by the spinor
representation. Their second quantisation commutes with the parity, so it restricts to the odd part.
There it is diagonal in the occupation basis, with the energies `∑ n ∈ S, (n + 1/2)` of the finite
sets `S` with an odd number of elements.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

/-- Unitaries that are diagonal in a Hilbert basis with the eigenvalues `exp (2 π i x E)` are a
strongly continuous representation of `ℝ`. -/
private theorem map_add_and_continuous {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (b : HilbertBasis ι ℂ K) {E : ι → ℝ} {U : ℝ → unitary (K →L[ℂ] K)}
    (hU : ∀ x i, (U x : K →L[ℂ] K) (b i) =
      Complex.exp ((2 * Real.pi * x : ℝ) * E i * Complex.I) • b i) :
    (∀ x y, U (x + y) = U x * U y) ∧ ∀ ξ, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ := by
  refine ⟨fun x y ↦ Subtype.ext (b.ext_clm fun i ↦ ?_), fun ξ ↦ ?_⟩
  · rw [Submonoid.coe_mul, mul_apply_eq_comp, hU, hU, map_smul, hU, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · refine LinearIsometryEquiv.continuous_apply_of_dense
      (U := fun x ↦ Unitary.linearIsometryEquiv (U x))
      (dense_iff_topologicalClosure_eq_top.mpr b.dense_span) (fun y hy ↦ ?_) ξ
    induction hy using span_induction with
    | zero => simpa using continuous_const
    | add x y _ _ hx hy => exact (hx.add hy).congr fun _ ↦ (map_add _ x y).symm
    | smul z x _ hx => exact (hx.const_smul z).congr fun _ ↦ (map_smul _ z x).symm
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Continuous.congr ?_ fun x ↦ (hU x i).symm
      fun_prop

variable {F H K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

/-- The rotations `r x` by `x` turns of the one-particle space, their second quantisations `W x` and
the restrictions `U x` of these to the odd part. The latter are a strongly continuous representation
of `ℝ`, diagonal in a Hilbert basis indexed by the finite sets with an odd number of elements, and
the full turn is `-1`. This is the operator part of `module: majorana-odd-sector.sector`. -/
theorem IsEvenPart.exists_odd_rotations (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ (r : ℝ → unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (W : ℝ → unitary (F →L[ℂ] F)) (U : ℝ → unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset ℕ // ¬ Even S.card} ℂ K),
      (∀ (x : ℝ) (n : ℕ), (r x : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (lp.single 2 n 1) =
          Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1) ∧
      (∀ (x : ℝ) (I : ProperArc), (r x : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ''
        majoranaSpace (I : Set (OnePoint ℝ)) =
          majoranaSpace ((mobiusRot (2 * Real.pi * x) • I : ProperArc) : Set (OnePoint ℝ))) ∧
      (∀ x, (W x : F →L[ℂ] F) Ω = Ω) ∧
      (∀ x f, (W x : F →L[ℂ] F) * c f =
        c ((r x : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) f) * (W x : F →L[ℂ] F)) ∧
      (∀ x ξ, j₁ ((U x : K →L[ℂ] K) ξ) = (W x : F →L[ℂ] F) (j₁ ξ)) ∧
      (∀ x y, U (x + y) = U x * U y) ∧ (∀ ξ, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ) ∧
      (U 1 : K →L[ℂ] K) = -1 ∧
      ∀ x S, (U x : K →L[ℂ] K) (b S) = Complex.exp
        ((2 * Real.pi * x : ℝ) * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S := by
  obtain ⟨u, hneg, hu, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨W, T, b, hWΩ, hWc, hT, -, hTb⟩ :=
    hj.exists_odd_secondQuantisation hc hj₁ (ell2Basis ℕ) u hu hneg Commute.neg_one_left
  choose g hg hgx using fun x : ℝ ↦ mobiusRot_matrix (2 * Real.pi * x)
  have hr (x : ℝ) (n : ℕ) : (u (g x) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1 := by
    simpa using hrot (2 * Real.pi * x) (g x) (hgx x) n
  have hprod (x : ℝ) (S : {S : Finset ℕ // ¬ Even S.card}) : (T (g x) : K →L[ℂ] K) (b S) =
      (∏ n ∈ S.1, Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I)) • b S :=
    hTb (g x) _ (fun n ↦ by rw [ell2Basis_apply]; exact hr x n) S
  have hUb (x : ℝ) (S : {S : Finset ℕ // ¬ Even S.card}) : (T (g x) : K →L[ℂ] K) (b S) =
      Complex.exp
        ((2 * Real.pi * x : ℝ) * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S := by
    rw [hprod, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  obtain ⟨hadd, hcont⟩ := map_add_and_continuous b hUb
  refine ⟨fun x ↦ u (g x), fun x ↦ W (g x), fun x ↦ T (g x), b, hr, fun x I ↦ ?_, fun x ↦ hWΩ _,
    fun x ↦ hWc _, fun x ↦ hT _, hadd, hcont, b.ext_clm fun S ↦ ?_, hUb⟩
  · rw [coe_mobius_smul_arc, ← hg]
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun y hy ↦ (hsupp _ _ y).mpr hy)
      fun y hy ↦ ?_
    obtain ⟨y, rfl⟩ := (Unitary.linearIsometryEquiv (u (g x))).surjective y
    exact ⟨y, (hsupp _ _ y).mp hy, rfl⟩
  · -- each of the odd number of modes contributes the factor `-1`
    have h (n : ℕ) : Complex.exp ((n + 1 / 2) * (2 * Real.pi * (1 : ℝ)) * Complex.I) = -1 := by
      rw [show ((n : ℂ) + 1 / 2) * (2 * Real.pi * (1 : ℝ)) * Complex.I =
        n * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_pi_mul_I]
    rw [hprod, Finset.prod_congr rfl fun n _ ↦ h n, Finset.prod_const,
      (Nat.not_even_iff_odd.mp S.2).neg_one_pow]
    simp

end CftAnyons
