/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.OperatorAmplification
public import CftAnyons.ForMathlib.PiLpBlocks

/-! # The blocks of an operator on a finite Hilbert sum of copies of one space -/

@[expose] public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The block of `T` that takes the summand `n` to the summand `m`. -/
noncomputable def piLpBlock (T : PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : ι ↦ K)) (m n : ι) :
    K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ T (PiLp.single 2 n v) m
      map_add' := fun v w ↦ by simp [PiLp.single_add]
      map_smul' := fun c v ↦ by simp [PiLp.single_smul] } ‖T‖ fun v ↦
    ((PiLp.norm_apply_le _ m).trans (T.le_opNorm _)).trans_eq (by rw [PiLp.norm_single])

variable (T : PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : ι ↦ K))

/-- A block reads one component of the image of a vector supported on one summand. -/
theorem piLpBlock_apply (m n : ι) (v : K) : T.piLpBlock m n v = T (PiLp.single 2 n v) m := rfl

/-- A block is not larger than the operator. -/
theorem norm_piLpBlock_le (m n : ι) : ‖T.piLpBlock m n‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- An operator on a finite Hilbert sum acts by its matrix of blocks. -/
theorem apply_eq_sum_piLpBlock (v : PiLp 2 (fun _ : ι ↦ K)) (m : ι) :
    T v m = ∑ n, T.piLpBlock m n (v n) := by
  have hv : v = ∑ n, PiLp.single 2 n (v n) := by
    ext j
    rw [PiLp.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun n _ hn ↦
      PiLp.single_eq_of_ne _ hn.symm _, PiLp.single_eq_same]
  conv_lhs => rw [hv, map_sum, PiLp.sum_apply]
  rfl

/-- The matrix elements of an operator on a finite Hilbert sum are sums over its blocks. -/
theorem inner_apply_eq_sum_piLpBlock (u v : PiLp 2 (fun _ : ι ↦ K)) :
    ⟪u, T v⟫_ℂ = ∑ m, ∑ n, ⟪u m, T.piLpBlock m n (v n)⟫_ℂ := by
  simp only [PiLp.inner_apply, apply_eq_sum_piLpBlock, inner_sum]

/-- The blocks of a symmetric operator are adjoint to each other. -/
theorem inner_piLpBlock_left (hT : ∀ u v, ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ) (m n : ι) (v w : K) :
    ⟪T.piLpBlock m n v, w⟫_ℂ = ⟪v, T.piLpBlock n m w⟫_ℂ := by
  rw [piLpBlock_apply, piLpBlock_apply, ← PiLp.inner_single_right, hT, PiLp.inner_single_left]

/-- The blocks of an operator that commutes with the diagonal action of `a` commute with `a`. -/
theorem piLpBlock_mul_comm [FiniteDimensional ℂ K] {a : K →L[ℂ] K}
    (h : piLpDiagonal (K := K) ι a * T = T * piLpDiagonal (K := K) ι a) (m n : ι) :
    a * T.piLpBlock m n = T.piLpBlock m n * a := by
  ext v
  have hs : piLpDiagonal (K := K) ι a (PiLp.single 2 n v) = PiLp.single 2 n (a v) := by
    ext j
    by_cases hj : j = n
    · subst hj
      simp
    · rw [piLpDiagonal_apply, PiLp.single_eq_of_ne _ hj, PiLp.single_eq_of_ne _ hj, map_zero]
  have := congr($h (PiLp.single 2 n v) m)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hs] at this
  exact this

end ContinuousLinearMap
