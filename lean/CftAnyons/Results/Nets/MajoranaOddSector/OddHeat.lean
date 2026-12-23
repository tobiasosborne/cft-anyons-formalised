/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.NetDynamics
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.Results.Nets.MajoranaHeat

/-!
# The heat of the odd part of the real free fermion

The energies `∑ n ∈ S, (n + 1/2)` of the finite sets `S` with an odd number of elements are at least
`1/2`, and only the set `{0}` has this energy. So the energies minus `1/2` have a heat with the
basis vector of `{0}` as its vacuum.
-/

@[expose] public section

namespace CftAnyons

/-- The energy of a finite set with an odd number of elements is at least `1 / 2`, with equality
only for the set `{0}`. -/
private theorem half_le_energy {S : Finset ℕ} (hS : ¬ Even S.card) :
    1 / 2 ≤ ∑ n ∈ S, ((n : ℝ) + 1 / 2) ∧ (∑ n ∈ S, ((n : ℝ) + 1 / 2) = 1 / 2 ↔ S = {0}) := by
  have hle {n : ℕ} (hn : n ∈ S) : (n : ℝ) + 1 / 2 ≤ ∑ n ∈ S, ((n : ℝ) + 1 / 2) :=
    Finset.single_le_sum (f := fun n : ℕ ↦ (n : ℝ) + 1 / 2) (fun n _ ↦ by positivity) hn
  obtain ⟨n, hn⟩ : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hS (by simp [h])
  refine ⟨by linarith [hle hn, n.cast_nonneg (α := ℝ)], fun h ↦ ?_, fun h ↦ by simp [h]⟩
  refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨n, hn⟩, fun m hm ↦ ?_⟩
  have := hle hm
  exact Nat.cast_eq_zero.mp (le_antisymm (by linarith) m.cast_nonneg : (m : ℝ) = 0)

private theorem exists_smul_unitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U : unitary (K →L[ℂ] K)) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ U' : unitary (K →L[ℂ] K), (U' : K →L[ℂ] K) = z • (U : K →L[ℂ] K) := by
  have h : star z * z = 1 := by simp [Complex.conj_mul', hz]
  refine ⟨⟨z • (U : K →L[ℂ] K), ?_⟩, rfl⟩
  constructor <;> rw [star_smul, smul_mul_smul_comm]
  · rw [h, one_smul, Unitary.star_mul_self_of_mem U.2]
  · rw [mul_comm, h, one_smul, Unitary.mul_star_self_of_mem U.2]

/-- Rotations with the energies of the odd part are, up to the character of weight `1 / 2`, the
rotations of a dynamics with the energies lowered by `1 / 2`. This is the heat of
`module: majorana-odd-sector.sector` before the shift. -/
theorem exists_odd_heat {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (b : HilbertBasis {S : Finset ℕ // ¬ Even S.card} ℂ K) {U : ℝ → unitary (K →L[ℂ] K)}
    (hU : ∀ x S, (U x : K →L[ℂ] K) (b S) = Complex.exp
      ((2 * Real.pi * x : ℝ) * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) : ℝ) * Complex.I) • b S) :
    ∃ (U' : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K),
      (∀ x, (U x : K →L[ℂ] K) =
        Complex.exp (2 * Real.pi * ((1 / 2 : ℝ) * x) * Complex.I) • (U' x : K →L[ℂ] K)) ∧
      NetDynamics (b ⟨{0}, by simp⟩) U' X ∧
      ∀ S, X (b S) = (Real.exp (-(∑ n ∈ S.1, ((n : ℝ) + 1 / 2) - 1 / 2)) : ℂ) • b S := by
  choose R hR using fun t : ℝ ↦ exists_smul_unitary (U (t / (2 * Real.pi)))
    (z := Complex.exp ((-(t / 2) : ℝ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I _)
  have hs (t : ℝ) (ht : 0 < t) : Summable fun S : {S : Finset ℕ // ¬ Even S.card} ↦
      Real.exp (-(t * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) - 1 / 2))) := by
    refine (((summable_exp_neg_sum_half_integer ht).comp_injective
      Subtype.val_injective).mul_left (Real.exp (t / 2))).congr fun S ↦ ?_
    rw [Function.comp_apply, ← Real.exp_add]
    ring_nf
  have hRb (t : ℝ) (S : {S : Finset ℕ // ¬ Even S.card}) : (R t : K →L[ℂ] K) (b S) =
      Complex.exp (t * (∑ n ∈ S.1, ((n : ℝ) + 1 / 2) - 1 / 2 : ℝ) * Complex.I) • b S := by
    rw [hR, smul_apply, hU, smul_smul, ← Complex.exp_add,
      mul_div_cancel₀ t (by positivity)]
    congr 2
    push_cast
    ring
  obtain ⟨X, hX, hdyn, -⟩ := exists_heat_of_hilbertBasis b ⟨{0}, by simp⟩
    (fun S ↦ ∑ n ∈ S.1, ((n : ℝ) + 1 / 2) - 1 / 2) (fun S ↦ sub_nonneg.mpr (half_le_energy S.2).1)
    (fun S ↦ by rw [sub_eq_zero, (half_le_energy S.2).2, Subtype.ext_iff]) hs R hRb
  refine ⟨fun x ↦ R (2 * Real.pi * x), X, fun x ↦ ?_, hdyn, hX⟩
  rw [hR, smul_smul, ← Complex.exp_add, mul_div_cancel_left₀ x (by positivity),
    show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) * x) * Complex.I +
      ((-(2 * Real.pi * x / 2) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring, Complex.exp_zero,
    one_smul]

end CftAnyons
