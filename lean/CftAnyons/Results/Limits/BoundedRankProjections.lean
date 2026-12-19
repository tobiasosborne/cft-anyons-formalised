/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.BoundedRankProjections.WeakLimit
public import CftAnyons.Results.Limits.BoundedRankProjections.ColumnBound
public import CftAnyons.Results.Limits.BoundedRankProjections.Diffuse
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Bounded-rank projections vanish in diffuse limits -/

@[expose] public section

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "𝓑" => H →L[ℂ] H

/-- Projections of uniformly bounded stage rank tend strongly to zero in a diffuse bicommutant.
`module: bounded-rank-projections-vanish.strong` -/
theorem tendsto_zero_of_hasRankLE
    (B : ℕ → StarSubalgebra ℂ 𝓑) (hB : Monotone B) (_hcl : ∀ n, IsClosed (B n : Set 𝓑))
    (M : VonNeumannAlgebra H)
    (hM : (M : Set 𝓑) = Set.centralizer (Set.centralizer (⋃ n, (B n : Set 𝓑))))
    (hdiff : ∀ e, ¬ IsMinimalProjection M.toStarSubalgebra e)
    (r : ℕ) (p : ℕ → 𝓑) (hp : ∀ n, HasRankLE (B n) r (p n)) (ξ : H) :
    Tendsto (fun n ↦ p n ξ) atTop (𝓝 0) := by
  by_contra hf
  obtain ⟨F, x, hF, hxm, hxs, hxξ, hx⟩ :=
    exists_positive_weak_limit_of_not_tendsto B M hM r p hp ξ hf
  obtain ⟨δ, q, hd, hqm, hq, hqn, hδ⟩ :=
    exists_projection_with_coefficient_lower_bound M x hxm hxs ξ hxξ
  obtain ⟨N, hN⟩ := exists_nat_gt ((r : ℝ) / δ ^ 2)
  obtain ⟨e, he, ho⟩ := exists_orthogonal_projections_le M hdiff q hqm hq hqn N
  have hes (i : Fin N) := (he i).2.1.isSelfAdjoint
  have hsum : ∑ i, e i * e i ≤ 1 := by
    have hh : IsStarProjection (∑ i, e i) :=
      IsStarProjection.sum (fun i _ ↦ (he i).2.1) fun i _ j _ hij ↦
        (hes j).isStarOrtho_iff'.mpr ⟨ho hij, ho hij.symm⟩
    simpa only [(he _).2.1.isIdempotentElem.eq] using
      (hh.le_iff_sub (IsStarProjection.one 𝓑)).mpr hh.one_sub
  choose v hv hvn using fun i ↦ exists_norm_eq_one_of_isStarProjection (he i).2.1 (he i).2.2.1
  have hqv (i : Fin N) : q (v i) = v i := by
    rw [← hv i, ← mul_apply_eq_comp, (he i).2.1.le_iff_mul_eq_right hq |>.mp (he i).2.2.2, hv i]
  have hcoeff :=
    sum_coeff_sq_le_of_weak_limit B hB r p hp (F : Filter ℕ) hF x hx e
      (fun i ↦ by rw [← hM]; exact (he i).1) hes hsum v v
      (fun i ↦ (hvn i).le) (fun i ↦ (hvn i).le)
  have hc (i : Fin N) : δ ≤ ‖⟪v i, e i (x (v i))⟫_ℂ‖ := by
    rw [← adjoint_inner_left (e i) (x (v i)) (v i), isSelfAdjoint_iff'.mp (hes i), hv i]
    exact (hδ (v i) (hqv i) (hvn i)).trans (Complex.re_le_norm _)
  have hle : (N : ℝ) * δ ^ 2 ≤ r := by
    calc
      _ = ∑ _i : Fin N, δ ^ 2 := by simp
      _ ≤ _ := (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hd.le (hc i) 2).trans hcoeff
  exact (not_lt_of_ge hle) ((div_lt_iff₀ (by positivity)).mp hN)

/-- Square-summable vector families give uniformly vanishing weight to projections with bounded
stage rank. `module: bounded-rank-projections-vanish.states` -/
theorem eventually_weight_lt_of_hasRankLE
    (B : ℕ → StarSubalgebra ℂ 𝓑) (hB : Monotone B) (_hcl : ∀ n, IsClosed (B n : Set 𝓑))
    (M : VonNeumannAlgebra H)
    (hM : (M : Set 𝓑) = Set.centralizer (Set.centralizer (⋃ n, (B n : Set 𝓑))))
    (hdiff : ∀ e, ¬ IsMinimalProjection M.toStarSubalgebra e) (r : ℕ)
    (ζ : ℕ → H) (hζ : Summable fun j ↦ ‖ζ j‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ p, HasRankLE (B n) r p →
      ∑' j, (⟪ζ j, p (ζ j)⟫_ℂ).re < ε := by
  classical
  intro ε hε
  by_contra! h
  have hchoose (n : ℕ) : ∃ p : 𝓑, HasRankLE (B n) r p ∧
      ((∃ q, HasRankLE (B n) r q ∧ ε ≤ ∑' j, (⟪ζ j, q (ζ j)⟫_ℂ).re) →
        ε ≤ ∑' j, (⟪ζ j, p (ζ j)⟫_ℂ).re) := by
    by_cases hn : ∃ q, HasRankLE (B n) r q ∧ ε ≤ ∑' j, (⟪ζ j, q (ζ j)⟫_ℂ).re
    · obtain ⟨q, hq, hqε⟩ := hn
      exact ⟨q, hq, fun _ ↦ hqε⟩
    · exact ⟨0, HasRankLE.zero _ _, fun hh ↦ (hn hh).elim⟩
  choose p hp hbad using hchoose
  have hlim (j : ℕ) : Tendsto (fun n ↦ ‖p n (ζ j)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_zero_of_hasRankLE B hB _hcl M hM hdiff r p hp (ζ j)).norm.pow 2
  have htsum : Tendsto (fun n ↦ ∑' j, ‖p n (ζ j)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hζ hlim
      (Eventually.of_forall fun n j ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [one_mul] using
            le_of_opNorm_le _ ((hp n).isStarProjection.norm_le _) (ζ j)) 2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (htsum.eventually (gt_mem_nhds hε))
  obtain ⟨n, hn, q, hq, hqε⟩ := h n₀
  have hbadn := hbad n ⟨q, hq, hqε⟩
  simp only [re_inner_apply_of_isStarProjection (hp n).isStarProjection] at hbadn
  exact (not_lt_of_ge hbadn) (hn₀ n hn)

end CftAnyons
