/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import CftAnyons.ForMathlib.AddCircleInvariantAverage
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.WordFibres
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Matrix elements between the code of the cuts and the code of a sector

The fibres of different configurations are orthogonal. So the matrix elements of an operator that
acts fibre by fibre are averages for the law of the cuts of a function of the position of the cut
`0`. The law is invariant under the grid, so the averages tend to the integral over the circle. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace CftAnyons

/-! ### The position of the cut `0` is uniform in the limit -/

section law

variable {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) {q : ℕ} (k : ℕ) {n g : ℕ} [NeZero n]

/-- The squares of the weights of the configurations on a grid that resolves the hats add up to
one. -/
private theorem sum_weight_sq (hq : 0 < q) (hg : 0 < g) (hL : 64 * q * 4 ^ k ∣ n * g) :
    ∑ x : Fin (cutCount m k) → ZMod n × Fin g, ((√(n * g) ^ cutCount m k)⁻¹ *
      cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i))) ^ 2 = 1 := by
  have hng : (0 : ℝ) < n * g := mul_pos (by exact_mod_cast NeZero.pos n) (by exact_mod_cast hg)
  simp only [mul_pow, ← Finset.mul_sum]
  rw [sum_cutLaw_sq ξ hq hg k hL, inv_pow, ← pow_mul, mul_comm (cutCount m k), pow_mul,
    Real.sq_sqrt hng.le]
  push_cast
  exact inv_mul_cancel₀ (by positivity)

omit [NeZero m] in
/-- Moving a place by `i` bins moves its point by `i / n`. -/
private theorem gridPoint_add (p : ZMod n × Fin g) (i : ZMod n) :
    gridPoint (p.1 + i, p.2) = gridPoint p + ZMod.toAddCircle i := by
  simp only [gridPoint, map_add]
  abel

/-- Moving all places by `i` bins does not change the law. -/
private theorem cutLaw_shift (ε : ℕ → ℝ) (x : Fin (cutCount m k) → ZMod n × Fin g) (i : ZMod n) :
    cutLaw ξ ε k (fun l ↦ gridPoint ((x l).1 + i, (x l).2)) =
      cutLaw ξ ε k (fun l ↦ gridPoint (x l)) := by
  simp only [gridPoint_add]
  exact cutLaw_add ξ ε _ k _

end law

/-- The averages of a continuous function of the position of the cut `0` for the law of the cuts on
finer and finer grids tend to the integral over the circle.
Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem tendsto_sum_cutLaw_sq_smul {m : ℕ} [NeZero m] (ξ : Fin m → ℝ) {q : ℕ} (hq : 0 < q)
    {n g : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop)
    (hg : ∀ k, 0 < g k ∧ 64 * q * 4 ^ k ∣ n k * g k) {ψ : UnitAddCircle → ℂ} (hψ : Continuous ψ) :
    Tendsto (fun k ↦ ∑ x : Fin (cutCount m k) → ZMod (n k) × Fin (g k),
      ((√(n k * g k) ^ cutCount m k)⁻¹ *
        cutLaw ξ (cutJitter q) k (fun i ↦ gridPoint (x i))) ^ 2 • ψ (gridPoint (x 0)))
      atTop (𝓝 (∫ v, ψ v)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hψδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hψ) (ε / 2) (half_pos hε)
  filter_upwards [((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn).eventually_lt_const hδ]
    with k hk
  have hosc (u v : UnitAddCircle) (huv : ‖u - v‖ ≤ 1 / n k) : ‖ψ u - ψ v‖ ≤ ε / 2 := by
    rw [← dist_eq_norm] at huv ⊢
    exact (hψδ (huv.trans_lt hk)).le
  let e (i : ZMod (n k)) : Equiv.Perm (Fin (cutCount m k) → ZMod (n k) × Fin (g k)) :=
    Equiv.piCongrRight fun _ ↦ (Equiv.addRight i).prodCongr (Equiv.refl _)
  have he (i x l) : e i x l = ((x l).1 + i, (x l).2) := rfl
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (UnitAddCircle.norm_sum_smul_sub_integral_le (fun _ ↦ sq_nonneg _)
    (sum_weight_sq ξ k hq (hg k).1 (hg k).2) (p := fun x ↦ gridPoint (x 0)) (e := e)
    (fun i x ↦ ?_) (fun i x ↦ ?_) hψ hosc) (half_lt_self hε)
  · simp only [he, cutLaw_shift]
  · simp only [he, gridPoint_add]

/-! ### Operators that act fibre by fibre -/

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {D : MovingVacuumData A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- If `O` takes the fibre of the moving vacuum at every allowed configuration to that of the moving
sector, with a map `Z` that depends only on the position of the cut `0`, then its matrix elements
between the two codes are the averages of those of `Z` for the law of the cuts.
Auxiliary to `module: sector-exterior-comparison.codes`. -/
theorem MovingSectorData.inner_cutCode_apply (E : MovingSectorData D π) {k n g : ℕ} [NeZero n]
    {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {Z : UnitAddCircle → H → K} {O : 𝒟 →L[ℂ] 𝒟}
    (hO : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → ∀ ζ,
        O (movingFibre D.rotation.onCircle b B x (D.movingVacuum k (fun i ↦ gridPoint (x i)) ζ)) =
          movingFibre D.rotation.onCircle b B x
            (E.movingSector k (fun i ↦ gridPoint (x i)) (Z (gridPoint (x 0)) ζ))) (ζ : H) (η : K) :
    ⟪E.cutCode k b B η, O (D.cutCode k b B ζ)⟫_ℂ =
      ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g, ((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i))) ^ 2 •
          ⟪η, Z (gridPoint (x 0)) ζ⟫_ℂ := by
  rw [E.cutCode_apply, D.cutCode_apply, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [inner_sum]
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ x) h)]
  · by_cases hx : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) = 0
    · simp [hx]
    · rw [hO x hx, inner_movingFibre_apply, LinearIsometry.inner_map_map, Complex.real_smul]
      push_cast
      ring
  · by_cases hy : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (y i)) = 0
    · simp [hy]
    · rw [hO y hy, movingFibre_apply, movingFibre_apply, inner_wordFibre b B hyx.symm, mul_zero,
        mul_zero]

end CftAnyons
