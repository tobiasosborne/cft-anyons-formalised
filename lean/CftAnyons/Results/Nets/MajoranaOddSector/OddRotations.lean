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
import CftAnyons.ForMathlib.LinearIsometryRestrict
import CftAnyons.Results.Fermion.FockRepresentationRules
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

section general

variable {h F H K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {j : H →ₗᵢ[ℂ] F} {j₁ : K →ₗᵢ[ℂ] F}

/-- The vectors of the occupation basis with an odd number of elements are a Hilbert basis of the
odd part. -/
private theorem exists_odd_basis {ι : Type*} (b : HilbertBasis (Finset ι) ℂ F)
    (hb : ∀ S : Finset ι, (Even S.card → b S ∈ Set.range j) ∧
      (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ))
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) :
    ∃ b' : HilbertBasis {S : Finset ι // ¬ Even S.card} ℂ K, ∀ S, j₁ (b' S) = b S := by
  have hv (S : {S : Finset ι // ¬ Even S.card}) : ∃ v, j₁ v = b S := by
    have h := (hb S).2 S.2
    rwa [← hj₁] at h
  choose v hv using hv
  have ho : Orthonormal ℂ v := by
    rw [← j₁.orthonormal_comp_iff]
    exact (funext hv : j₁ ∘ v = _) ▸ b.orthonormal.comp _ Subtype.val_injective
  obtain ⟨b', hb'⟩ := ho.exists_hilbertBasis fun x hx ↦ by
    refine j₁.injective ((b.eq_zero_of_inner_eq_zero fun S ↦ ?_).trans (map_zero j₁).symm)
    by_cases hS : Even S.card
    · have hx' : j₁ x ∈ (LinearMap.range j.toLinearMap)ᗮ := hj₁ ▸ ⟨x, rfl⟩
      exact inner_right_of_mem_orthogonal ((hb S).1 hS) hx'
    · rw [← hv ⟨S, hS⟩, j₁.inner_map_map, hx]
  exact ⟨b', fun S ↦ hb' ▸ hv S⟩

variable [CompleteSpace F] [CompleteSpace H] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- A unitary that fixes the vacuum and maps fields to fields restricts to the odd part. -/
private theorem exists_restrict_odd (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ) {u : h →L[ℂ] h}
    {W : unitary (F →L[ℂ] F)} (hW : (W : F →L[ℂ] F) Ω = Ω)
    (hWc : ∀ f, (W : F →L[ℂ] F) * c f = c (u f) * (W : F →L[ℂ] F)) :
    ∃ U : unitary (K →L[ℂ] K), ∀ ξ, j₁ ((U : K →L[ℂ] K) ξ) = (W : F →L[ℂ] F) (j₁ ξ) := by
  obtain ⟨P, -, -, hP, hPc⟩ := hc.exists_parity
  have hodd (y : F) : y ∈ Set.range j₁ ↔ P y = -y := by
    rw [← (hc.mem_range_iff hj hP hPc y).2, ← hj₁]
    rfl
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hWc' (f x) : (W : F →L[ℂ] F) (c f x) = c (u f) ((W : F →L[ℂ] F) x) :=
    DFunLike.congr_fun (hWc f) x
  have hPW : P * (W : F →L[ℂ] F) = (W : F →L[ℂ] F) * P :=
    hc.ext_of_intertwine (by simp [hP, hW]) (fun f x ↦ -c (u f) x)
      (fun f x ↦ by simp [hWc', hPc']) fun f x ↦ by simp [hWc', hPc']
  have hPW' (y : F) : P ((W : F →L[ℂ] F) y) = (W : F →L[ℂ] F) (P y) := DFunLike.congr_fun hPW y
  obtain ⟨V, hV⟩ := (Unitary.linearIsometryEquiv W).exists_restrict (j := j₁) (j₂ := j₁)
    fun y ↦ by
      change (W : F →L[ℂ] F) y ∈ _ ↔ _
      rw [hodd, hodd, hPW', ← map_neg]
      exact (Unitary.linearIsometryEquiv W).injective.eq_iff
  exact ⟨Unitary.linearIsometryEquiv.symm V, hV⟩

end general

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
  obtain ⟨u, -, -, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{0, _, 0} hc
  choose g hg hgx using fun x : ℝ ↦ mobiusRot_matrix (2 * Real.pi * x)
  choose U hU using fun x ↦ exists_restrict_odd hc hj hj₁ (hΓ (u (g x))).1 (hΓ (u (g x))).2
  obtain ⟨B, -, hBj, hBu⟩ := hc.exists_occupation_basis (ell2Basis ℕ)
  obtain ⟨b, hb⟩ := exists_odd_basis B (hBj j hj) hj₁
  have hr (x : ℝ) (n : ℕ) : (u (g x) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (lp.single 2 n 1) =
        Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I) • lp.single 2 n 1 := by
    simpa using hrot (2 * Real.pi * x) (g x) (hgx x) n
  have hprod (x : ℝ) (S : {S : Finset ℕ // ¬ Even S.card}) : (U x : K →L[ℂ] K) (b S) =
      (∏ n ∈ S.1, Complex.exp ((n + 1 / 2) * (2 * Real.pi * x) * Complex.I)) • b S := by
    refine j₁.injective ?_
    rw [hU, hb, map_smul, hb]
    exact hBu (u (g x) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).toLinearMap _ _
      (fun n ↦ by rw [ell2Basis_apply]; exact hr x n) (hΓ _).1 (hΓ _).2 S
  have hUb (x : ℝ) (S : {S : Finset ℕ // ¬ Even S.card}) : (U x : K →L[ℂ] K) (b S) = Complex.exp
      ((2 * Real.pi * x : ℝ) * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S := by
    rw [hprod, ← Complex.exp_sum]
    congr 2
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  obtain ⟨hadd, hcont⟩ := map_add_and_continuous b hUb
  refine ⟨fun x ↦ u (g x), fun x ↦ Γ (u (g x)), U, b, hr, fun x I ↦ ?_, fun x ↦ (hΓ _).1,
    fun x ↦ (hΓ _).2, hU, hadd, hcont, b.ext_clm fun S ↦ ?_, hUb⟩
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
