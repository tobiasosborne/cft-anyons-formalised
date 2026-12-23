/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.ForMathlib.CommutingAlgebrasDensity

/-!
# Sums of the conjugates of an operator by a finite group of unitaries

For a finite group `G` of unitaries on a Hilbert space the sum `∑ u : G, u * x * star u` commutes
with `G`, and it is a multiple of `x` if `x` commutes with `G`. If an operator commutes with these
sums for all products of members of two commuting von Neumann algebras, then it commutes with them
for all operators of the von Neumann algebra that the two generate.
-/

@[expose] public section

open scoped Pointwise

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Subgroup (unitary (H →L[ℂ] H))} [Fintype G]

/-- The sum of the conjugates of an operator by a finite group of unitaries commutes with the group.
Auxiliary to `module: fixed-point-additive.main`. -/
theorem commute_sum_conj (x : H →L[ℂ] H) (v : G) :
    Commute (∑ u : G, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) (v : H →L[ℂ] H) := by
  rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_).symm
  have h : ((v * u : G) : H →L[ℂ] H) = (v : H →L[ℂ] H) * (u : H →L[ℂ] H) := rfl
  have hv : star (v : H →L[ℂ] H) * (v : H →L[ℂ] H) = 1 := Unitary.coe_star_mul_self v.1
  simp only [Equiv.coe_mulLeft, h, star_mul, mul_assoc, hv, mul_one]

/-- The sum of the conjugates of an operator that commutes with the group is a multiple of it.
Auxiliary to `module: fixed-point-additive.main`. -/
theorem sum_conj_of_commute {x : H →L[ℂ] H} (hx : ∀ u ∈ G, Commute x (u : H →L[ℂ] H)) :
    ∑ u : G, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) = Fintype.card G • x := by
  have h (u : G) : (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) = x := by
    have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.coe_mul_star_self u.1
    rw [← (hx u u.2).eq, mul_assoc, hu, mul_one]
  simp only [h, Finset.sum_const, Finset.card_univ]

/-- An operator that commutes with the sums of the conjugates of all products of members of two
commuting von Neumann algebras commutes with those of all operators of the generated algebra.
Auxiliary to `module: fixed-point-additive.main`. -/
theorem commute_sum_conj_of_forall_mul {M N : VonNeumannAlgebra H}
    (hMN : ∀ a ∈ M, ∀ b ∈ N, Commute a b) {Z x : H →L[ℂ] H}
    (hZ : ∀ a ∈ M, ∀ b ∈ N,
      Commute Z (∑ u : G, (u : H →L[ℂ] H) * (a * b) * star (u : H →L[ℂ] H)))
    (hx : x ∈ Set.centralizer (Set.centralizer ((M : Set (H →L[ℂ] H)) ∪ N))) :
    Commute Z (∑ u : G, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) := by
  let S : (H →L[ℂ] H) →ₗ[ℂ] H →L[ℂ] H := ∑ u : G,
    (LinearMap.mulRight ℂ (star (u : H →L[ℂ] H))).comp (LinearMap.mulLeft ℂ (u : H →L[ℂ] H))
  have hS (y : H →L[ℂ] H) : S y = ∑ u : G, (u : H →L[ℂ] H) * y * star (u : H →L[ℂ] H) := by
    simp [S]
  have hspan {y : H →L[ℂ] H}
      (hy : y ∈ Submodule.span ℂ ((M : Set (H →L[ℂ] H)) * (N : Set (H →L[ℂ] H)))) :
      Commute Z (S y) := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact hS (a * b) ▸ hZ a ha b hb
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact hy.add_right hz
    | smul c y _ hy => rw [map_smul]; exact hy.smul_right c
  have hnorm {y : H →L[ℂ] H} {ξ : H} {ε : ℝ}
      (h : ∀ u : G, ‖y (star (u : H →L[ℂ] H) ξ)‖ ≤ ε) : ‖S y ξ‖ ≤ Fintype.card G * ε := by
    rw [hS, sum_apply]
    refine (norm_sum_le_of_le (n := fun _ ↦ ε) _ fun u _ ↦ ?_).trans (by simp)
    rw [mul_assoc, mul_apply_eq_comp, norm_map_of_mem_unitary (u : unitary (H →L[ℂ] H)).2]
    exact h u
  rw [← hS]
  refine ContinuousLinearMap.ext fun ξ ↦ sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  let C : ℝ := (‖Z‖ + 1) * Fintype.card G
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hC : 0 < C := by positivity
  -- Approximate `x` at the vectors `star u ξ` and `star u (Z ξ)`.
  obtain ⟨y, hy, hxy⟩ := VonNeumannAlgebra.exists_mem_span_mul_forall_norm_sub_lt hMN hx
    (fun i : G × Bool ↦ star (i.1 : H →L[ℂ] H) (if i.2 then ξ else Z ξ)) (div_pos hε hC)
  have h₁ : ‖S (x - y) ξ‖ ≤ Fintype.card G * (ε / C) := hnorm fun u ↦ by
    simpa using (hxy (u, true)).le
  have h₂ : ‖S (x - y) (Z ξ)‖ ≤ Fintype.card G * (ε / C) := hnorm fun u ↦ by
    simpa using (hxy (u, false)).le
  have h : (Z * S x) ξ - (S x * Z) ξ = Z (S (x - y) ξ) - S (x - y) (Z ξ) := by
    have := DFunLike.congr_fun (hspan hy).eq ξ
    simp only [mul_apply_eq_comp, map_sub, sub_apply] at this ⊢
    rw [this]
    abel
  rw [h, zero_add]
  calc _ ≤ ‖Z‖ * (Fintype.card G * (ε / C)) + Fintype.card G * (ε / C) :=
        (norm_sub_le _ _).trans (add_le_add ((Z.le_opNorm _).trans (by gcongr)) h₂)
    _ = C * (ε / C) := by ring
    _ = ε := mul_div_cancel₀ ε hC.ne'

end ContinuousLinearMap
