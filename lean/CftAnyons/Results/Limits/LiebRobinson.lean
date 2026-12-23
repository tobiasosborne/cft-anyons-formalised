/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalInteraction
import CftAnyons.ForMathlib.NormedRingCommutator
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The Lieb-Robinson bound

In a system with local interactions of range `R`, strength `b` and overlap number `g`, the
commutator of an evolved local operator with a distant one is exponentially small outside a cone of
speed `2 e R g b`. So the evolution of an operator in `O` for a bounded time depends, up to an
exponentially small error, only on the terms near `O`.

## Main statements

* `CftAnyons.LocalInteraction.norm_commutator_evolution_le`: the commutator bound.
* `CftAnyons.LocalInteraction.norm_evolution_sub_evolution_le`: the comparison of the full evolution
  with the evolution by the terms inside a set.
* `CftAnyons.LocalInteraction.IsUniformlyLocal.eventually_norm_evolution_sub_lt`: the same along a
  uniformly local family, uniformly in the operator and in bounded times.

## Implementation notes

The commutator bound is proved by induction. The bound with the additional term `(2 g b u) ^ k / k!`
is trivial for `k = 0`, and the terms that meet the support of `B` carry it from `k` to `k + 1`. The
other terms commute with `B` and are removed by a moving frame.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons.LocalInteraction

section Stage

variable {X K T : Type*} [PseudoMetricSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Fintype T]

omit [Fintype T] in
/-- If two supports meet, then their distances to `O` differ by at most the range. -/
private lemma sub_le_dist_of_inter {Φ : LocalInteraction X K T} {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) {O : Set X} {y z : T} (h : (Φ.supp y ∩ Φ.supp z).Nonempty) {d : ℝ}
    (hd : ∀ x ∈ Φ.supp z, ∀ w ∈ O, d ≤ dist x w) :
    ∀ x ∈ Φ.supp y, ∀ w ∈ O, d - R ≤ dist x w := by
  obtain ⟨p, hpy, hpz⟩ := h
  intro x hx w hw
  linarith [hd p hpz w hw, dist_triangle p x w, hΦ.dist_le y p hpy x hx]

omit [Fintype T] in
/-- The support of a term that is not contained in `U` is far from `O`. -/
private lemma sub_le_dist_of_not_subset {Φ : LocalInteraction X K T} {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) {O U : Set X} {ℓ : ℝ} (hℓ : ∀ x ∈ O, ∀ y ∉ U, ℓ ≤ dist x y) {z : T}
    (hz : ¬Φ.supp z ⊆ U) : ∀ x ∈ Φ.supp z, ∀ w ∈ O, ℓ - R ≤ dist x w := by
  obtain ⟨p, hpz, hpU⟩ := Set.not_subset.1 hz
  intro x hx w hw
  linarith [hℓ w hw p hpU, dist_triangle w x p, hΦ.dist_le z x hx p hpz, dist_comm w x]

omit [Fintype T] in
/-- The commutator bound at time zero. -/
private lemma norm_lie_le_exp (Φ : LocalInteraction X K T) {R : ℝ} (hR : 0 < R) {O : Set X} {z : T}
    {d : ℝ} (hd : ∀ x ∈ Φ.supp z, ∀ y ∈ O, d ≤ dist x y) {A B : K →L[ℂ] K} (hA : A ∈ Φ.alg O)
    (hB : B ∈ Φ.alg (Φ.supp z)) : ‖⁅B, A⁆‖ ≤ 2 * ‖A‖ * ‖B‖ * Real.exp (-d / R) := by
  rcases le_or_gt d 0 with h | h
  · have h1 : 1 ≤ Real.exp (-d / R) := Real.one_le_exp (div_nonneg (neg_nonneg.2 h) hR.le)
    calc _ ≤ 2 * ‖A‖ * ‖B‖ := (Ring.norm_lie_le B A).trans_eq (by ring)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  · have h1 : Disjoint (Φ.supp z) O := Set.disjoint_left.2 fun x hx hy ↦ by
      have := hd x hx x hy
      rw [dist_self] at this
      exact h.not_ge this
    rw [Ring.lie_def, (Φ.commute _ _ h1 B hB A hA).eq, sub_self, norm_zero]
    positivity

/-- The moving frame for the commutator of `B` with the evolution of `A`: only the terms that meet
the support of `B` contribute to the derivative. -/
private lemma exists_frame {Φ : LocalInteraction X K T} {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (U : Set X) (z : T) (A : K →L[ℂ] K) {B : K →L[ℂ] K}
    (hB : B ∈ Φ.alg (Φ.supp z)) {s : ℝ} (hs : |s| = 1) :
    ∃ N : Finset T, N.card ≤ g ∧ (∀ y ∈ N, (Φ.supp y ∩ Φ.supp z).Nonempty) ∧
      ∃ E E' : ℝ → K →L[ℂ] K, (∀ u, HasDerivAt E (E' u) u) ∧
        (∀ u, ‖E u‖ = ‖⁅B, Φ.evolution U (s * u) A⁆‖) ∧
        ∀ u, ‖E' u‖ ≤ 2 * ‖B‖ * ∑ y ∈ N, ‖⁅Φ.term y, Φ.evolution U (s * u) A⁆‖ := by
  classical
  let F : Finset T := {y | Φ.supp y ⊆ U}
  let N := F.filter fun y ↦ (Φ.supp y ∩ Φ.supp z).Nonempty
  let H₀ := ∑ y ∈ F.filter (fun y ↦ ¬(Φ.supp y ∩ Φ.supp z).Nonempty), Φ.term y
  have hH : Φ.hamiltonian U - H₀ = ∑ y ∈ N, Φ.term y := by
    rw [sub_eq_iff_eq_add, Finset.sum_filter_add_sum_filter_not, hamiltonian]
  have hN : N.card ≤ g := by
    have h1 : (N : Set T) ⊆ {y | (Φ.supp y ∩ Φ.supp z).Nonempty} := fun y hy ↦
      (Finset.mem_filter.1 hy).2
    have h2 := (Set.encard_le_encard h1).trans (hΦ.encard_le z)
    rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h2
  have hc : Commute B H₀ := Commute.sum_right _ _ _ fun y hy ↦
    (Φ.commute _ _ (Set.not_nonempty_iff_eq_empty.1 (Finset.mem_filter.1 hy).2 |>
      Set.disjoint_iff_inter_eq_empty.2) _ (Φ.term_mem y) _ hB).symm
  obtain ⟨E, E', h1, h2, h3⟩ := NormedSpace.exists_norm_lie_conj_exp_eq (h := Φ.hamiltonian U)
    (isSelfAdjoint_sum _ fun y _ ↦ Φ.isSelfAdjoint_term y) hc A s
    (a := fun u ↦ Φ.evolution U (s * u) A) fun _ ↦ rfl
  refine ⟨N, hN, fun y hy ↦ (Finset.mem_filter.1 hy).2, E, E', h1, h2, fun u ↦ ?_⟩
  rw [h3, hs, one_mul, hH]
  refine (Ring.norm_lie_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-- The commutator bound with an additional term that tends to zero as `k` grows. The evolution is
placed on `A`, and `s = ± 1` is the sign of the time. -/
private lemma norm_lie_evolution_le_add {Φ : LocalInteraction X K T} {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) {O : Set X} (U : Set X) {A : K →L[ℂ] K}
    (hA : A ∈ Φ.alg O) {s : ℝ} (hs : |s| = 1) (k : ℕ) :
    ∀ (z : T) (d : ℝ), (∀ x ∈ Φ.supp z, ∀ y ∈ O, d ≤ dist x y) → ∀ B ∈ Φ.alg (Φ.supp z),
      ∀ u : ℝ, 0 ≤ u → ‖⁅B, Φ.evolution U (s * u) A⁆‖ ≤ 2 * ‖A‖ * ‖B‖ *
        (Real.exp (2 * Real.exp 1 * g * b * u - d / R) + (2 * g * b * u) ^ k / k.factorial) := by
  induction k with
  | zero =>
    intro z d _ B _ u _
    refine (Ring.norm_lie_le _ _).trans ?_
    rw [norm_evolution, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    calc _ = 2 * ‖A‖ * ‖B‖ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) (by positivity)
  | succ k ih =>
    intro z d hd B hB q hq
    have hb : 0 ≤ b := (norm_nonneg _).trans (hΦ.norm_term_le z)
    obtain ⟨N, hN, hNz, E, E', hE, hE0, hE'⟩ := exists_frame hΦ U z A hB hs
    let G (u : ℝ) : ℝ := Real.exp 1 * Real.exp (2 * Real.exp 1 * g * b * u - d / R) +
      (2 * g * b * u) ^ k / k.factorial
    have hβ (u : ℝ) : HasDerivAt (fun u : ℝ ↦ 2 * ‖A‖ * ‖B‖ *
        (Real.exp (2 * Real.exp 1 * g * b * u - d / R) +
          (2 * g * b * u) ^ (k + 1) / (k + 1).factorial))
        (2 * ‖A‖ * ‖B‖ * (2 * g * b * G u)) u := by
      have h1 := (((hasDerivAt_id u).const_mul (2 * Real.exp 1 * g * b)).sub_const (d / R)).exp
      have h2 := (((hasDerivAt_id u).const_mul (2 * g * b)).pow (k + 1)).div_const
        ((k + 1).factorial : ℝ)
      refine ((h1.add h2).const_mul (2 * ‖A‖ * ‖B‖)).congr_deriv ?_
      have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
      simp only [G, id, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      field_simp
    have hbound (u : ℝ) (hu : 0 ≤ u) : ‖E' u‖ ≤ 2 * ‖A‖ * ‖B‖ * (2 * g * b * G u) := by
      have hG : 0 ≤ G u := by positivity
      have h1 (y : T) (hy : y ∈ N) :
          ‖⁅Φ.term y, Φ.evolution U (s * u) A⁆‖ ≤ 2 * ‖A‖ * b * G u := by
        have h2 := ih y (d - R) (sub_le_dist_of_inter hΦ (hNz y hy) hd) _ (Φ.term_mem y) u hu
        have h3 : 2 * Real.exp 1 * g * b * u - (d - R) / R =
            1 + (2 * Real.exp 1 * g * b * u - d / R) := by field_simp; ring
        rw [h3, Real.exp_add] at h2
        refine h2.trans (mul_le_mul_of_nonneg_right ?_ hG)
        exact mul_le_mul_of_nonneg_left (hΦ.norm_term_le y) (by positivity)
      calc _ ≤ 2 * ‖B‖ * ∑ y ∈ N, ‖⁅Φ.term y, Φ.evolution U (s * u) A⁆‖ := hE' u
        _ ≤ 2 * ‖B‖ * (g * (2 * ‖A‖ * b * G u)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by positivity)
        _ = _ := by ring
    rw [← hE0]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := q)
      (fun u _ ↦ (hE u).continuousAt.continuousWithinAt) (fun u _ ↦ (hE u).hasDerivWithinAt) ?_ hβ
      (fun u hu ↦ hbound u hu.1) ⟨hq, le_rfl⟩
    rw [hE0, mul_zero, evolution_zero]
    simpa [neg_div] using norm_lie_le_exp Φ hR hd hA hB

/-- The commutator bound with the evolution placed on `A`. -/
private lemma norm_lie_evolution_le {Φ : LocalInteraction X K T} {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) {O : Set X} (U : Set X) {A : K →L[ℂ] K}
    (hA : A ∈ Φ.alg O) {z : T} {d : ℝ} (hd : ∀ x ∈ Φ.supp z, ∀ y ∈ O, d ≤ dist x y)
    {B : K →L[ℂ] K} (hB : B ∈ Φ.alg (Φ.supp z)) (t : ℝ) :
    ‖⁅B, Φ.evolution U t A⁆‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (2 * Real.exp 1 * g * b * |t| - d / R) := by
  obtain ⟨s, hs, hst⟩ : ∃ s : ℝ, |s| = 1 ∧ s * |t| = t := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨1, abs_one, by rw [one_mul, h]⟩
    · exact ⟨-1, by simp, by rw [h]; ring⟩
  have h1 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * g * b * |t|)).const_add
    (Real.exp (2 * Real.exp 1 * g * b * |t| - d / R))).const_mul (2 * ‖A‖ * ‖B‖)
  rw [add_zero] at h1
  refine ge_of_tendsto' h1 fun k ↦ ?_
  simpa only [hst] using norm_lie_evolution_le_add hΦ hR U hA hs k z d hd B hB |t| (abs_nonneg t)

/-- **Lieb-Robinson bound.** An operator `B` on the support of one term, evolved with the terms
inside `U`, almost commutes with an operator `A` at distance at least `d`.
`module: lieb-robinson.commutator` -/
theorem norm_commutator_evolution_le (Φ : LocalInteraction X K T) {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) (O U : Set X) (z : T) {d : ℝ}
    (hd : ∀ x ∈ Φ.supp z, ∀ y ∈ O, d ≤ dist x y) {A B : K →L[ℂ] K} (hA : A ∈ Φ.alg O)
    (hB : B ∈ Φ.alg (Φ.supp z)) (t : ℝ) :
    ‖Φ.evolution U t B * A - A * Φ.evolution U t B‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (2 * Real.exp 1 * g * b * |t| - d / R) := by
  have h1 := norm_lie_evolution_le hΦ hR U hA hd hB (-t)
  rw [abs_neg, ← norm_evolution Φ U t] at h1
  convert h1 using 2
  have e1 := NormedSpace.exp_I_smul_mul_exp_neg (Φ.hamiltonian U) t
  have e2 (C : K →L[ℂ] K) : NormedSpace.exp (((t : ℂ) * Complex.I) • Φ.hamiltonian U) *
      (NormedSpace.exp ((((-t : ℝ) : ℂ) * Complex.I) • Φ.hamiltonian U) * C) = C := by
    rw [← mul_assoc, e1, one_mul]
  simp only [evolution, Ring.lie_def, neg_neg, mul_sub, sub_mul, mul_assoc, e1, e2, mul_one]

/-- **Local approximation of the dynamics.** On an operator in `O`, the full evolution differs from
the evolution with the terms inside `U` by an amount that is exponentially small in the distance `ℓ`
from `O` to the complement of `U`. `module: lieb-robinson.collar` -/
theorem norm_evolution_sub_evolution_le (Φ : LocalInteraction X K T) {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) (O U : Set X) {ℓ : ℝ}
    (hℓ : ∀ x ∈ O, ∀ y ∉ U, ℓ ≤ dist x y) {A : K →L[ℂ] K} (hA : A ∈ Φ.alg O) (t : ℝ) :
    ‖Φ.evolution Set.univ t A - Φ.evolution U t A‖ ≤
      2 * |t| * (∑ z, ‖Φ.term z‖) * ‖A‖ *
        Real.exp (1 - ℓ / R + 2 * Real.exp 1 * g * b * |t|) := by
  classical
  have hH : Φ.hamiltonian U - Φ.hamiltonian Set.univ = -∑ z with ¬Φ.supp z ⊆ U, Φ.term z := by
    have h1 : Φ.hamiltonian U = ∑ z with Φ.supp z ⊆ U, Φ.term z :=
      Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    rw [hamiltonian_univ, h1,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ Φ.supp z ⊆ U)]
    abel
  let D := Real.exp (1 - ℓ / R + 2 * Real.exp 1 * g * b * |t|)
  have hz (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (z : T) (hz : ¬Φ.supp z ⊆ U) :
      ‖⁅Φ.term z, Φ.evolution U (t * u) A⁆‖ ≤ 2 * ‖A‖ * ‖Φ.term z‖ * D := by
    have hb : 0 ≤ b := (norm_nonneg _).trans (hΦ.norm_term_le z)
    refine (norm_lie_evolution_le hΦ hR U hA (sub_le_dist_of_not_subset hΦ hℓ hz)
      (Φ.term_mem z) (t * u)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (by positivity))
    have h1 : |t * u| ≤ |t| := by
      rw [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_of_le_one_right (abs_nonneg t) hu.2.le
    have h2 : 2 * Real.exp 1 * g * b * |t * u| ≤ 2 * Real.exp 1 * g * b * |t| :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [sub_div, div_self hR.ne']
    linarith
  refine (NormedSpace.norm_conj_exp_sub_conj_exp_le (Φ.isSelfAdjoint_hamiltonian Set.univ)
    (Φ.hamiltonian U) A t (C := ∑ z, 2 * ‖A‖ * ‖Φ.term z‖ * D) fun u hu ↦ ?_).trans_eq ?_
  · change ‖⁅_, Φ.evolution U (t * u) A⁆‖ ≤ _
    rw [hH, Ring.lie_def, neg_mul, mul_neg, ← neg_sub', norm_neg, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z h ↦
      hz u hu z (Finset.mem_filter.1 h).2).trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun z _ _ ↦ by positivity
  · rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring

end Stage

/-- For a uniformly local family with speed `v = 2 e r g J`, the evolution of a contraction in `O`
up to a time `S` with `v * S < ℓ` is given in the limit by the terms inside `U`, uniformly in the
contraction and in the time. `module: lieb-robinson.uniform` -/
theorem IsUniformlyLocal.eventually_norm_evolution_sub_lt {X ι : Type*} [PseudoMetricSpace X]
    {K T : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] [∀ i, Fintype (T i)] {Φ : ∀ i, LocalInteraction X (K i) (T i)}
    {l : Filter ι} {a : ι → ℝ} {r J : ℝ} {g : ℕ} (hΦ : IsUniformlyLocal Φ l a r J g)
    (O U : Set X) {ℓ S : ℝ} (hℓ : ∀ x ∈ O, ∀ y ∉ U, ℓ ≤ dist x y)
    (hS : 2 * Real.exp 1 * r * g * J * S < ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t : ℝ, |t| ≤ S → ∀ A ∈ (Φ i).alg O, ‖A‖ ≤ 1 →
      ‖(Φ i).evolution Set.univ t A - (Φ i).evolution U t A‖ < ε := by
  rcases lt_or_ge S 0 with hS0 | hS0
  · exact .of_forall fun i t ht ↦ absurd (abs_nonneg t) (ht.trans_lt hS0).not_ge
  have hr := hΦ.range_pos
  have hJ := hΦ.strength_pos
  let κ := (ℓ - 2 * Real.exp 1 * r * g * J * S) / r
  have hκ : 0 < κ := div_pos (sub_pos.2 hS) hr
  -- The bound `2 S exp (1 - κ / (2 a))` tends to zero with the mesh `a`.
  have hlim : Tendsto (fun i ↦ 2 * S * Real.exp (1 - κ / 2 * (a i)⁻¹)) l (𝓝 0) := by
    have h1 : Tendsto (fun i ↦ (a i)⁻¹) l atTop := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hΦ.tendsto_mesh, .of_forall hΦ.mesh_pos⟩)
    have h2 : Tendsto (fun i ↦ 1 - κ / 2 * (a i)⁻¹) l atBot :=
      tendsto_atBot_add_const_left l 1
        (tendsto_neg_atTop_atBot.comp (h1.const_mul_atTop (half_pos hκ)))
    simpa using (Real.tendsto_exp_atBot.comp h2).const_mul (2 * S)
  filter_upwards [hlim.eventually_lt_const hε, hΦ.tendsto_log.eventually_lt_const (half_pos hκ)]
    with i hi hlog t ht A hA hA1
  have ha := hΦ.mesh_pos i
  refine lt_of_le_of_lt ?_ hi
  refine (norm_evolution_sub_evolution_le (Φ i) (hΦ.isBoundedBy i) (mul_pos hr ha) O U hℓ hA
    t).trans ?_
  have hsum : 0 ≤ ∑ z, ‖(Φ i).term z‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let L := Real.log (1 + ∑ z, ‖(Φ i).term z‖)
  have hL : ∑ z, ‖(Φ i).term z‖ ≤ Real.exp L := by
    rw [Real.exp_log (by positivity)]
    linarith
  have hLa : L ≤ κ / 2 * (a i)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
    exact hlog.le
  have hκa : -(ℓ / (r * a i)) + 2 * Real.exp 1 * g * (J / a i) * S = -(κ * (a i)⁻¹) := by
    simp only [κ]
    field_simp
    ring
  have ht' : 2 * Real.exp 1 * g * (J / a i) * |t| ≤ 2 * Real.exp 1 * g * (J / a i) * S :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  calc _ ≤ 2 * S * Real.exp L * 1 *
        Real.exp (1 - ℓ / (r * a i) + 2 * Real.exp 1 * g * (J / a i) * |t|) := by gcongr
    _ = 2 * S * Real.exp (L + (1 - ℓ / (r * a i) + 2 * Real.exp 1 * g * (J / a i) * |t|)) := by
      rw [Real.exp_add L]; ring
    _ ≤ _ := by
      gcongr
      linarith

end CftAnyons.LocalInteraction
