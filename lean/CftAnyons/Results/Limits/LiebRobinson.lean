/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalInteraction

/-! # The Lieb-Robinson bound -/

@[expose] public section

open Filter
open scoped Topology

namespace CftAnyons.LocalInteraction

section Stage

variable {X K T : Type*} [PseudoMetricSpace X] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Fintype T]

/-- **Lieb-Robinson bound.** An operator `B` on the support of one term, evolved with the terms
inside `U`, almost commutes with an operator `A` at distance at least `d`.
`module: lieb-robinson.commutator` -/
theorem norm_commutator_evolution_le (Φ : LocalInteraction X K T) {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) (O U : Set X) (z : T) {d : ℝ}
    (hd : ∀ x ∈ Φ.supp z, ∀ y ∈ O, d ≤ dist x y) {A B : K →L[ℂ] K} (hA : A ∈ Φ.alg O)
    (hB : B ∈ Φ.alg (Φ.supp z)) (t : ℝ) :
    ‖Φ.evolution U t B * A - A * Φ.evolution U t B‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (2 * Real.exp 1 * g * b * |t| - d / R) := by
  sorry

/-- **Local approximation of the dynamics.** On an operator in `O`, the full evolution differs from
the evolution with the terms inside `U` by an amount that is exponentially small in the distance `ℓ`
from `O` to the complement of `U`. `module: lieb-robinson.collar` -/
theorem norm_evolution_sub_evolution_le (Φ : LocalInteraction X K T) {R b : ℝ} {g : ℕ}
    (hΦ : Φ.IsBoundedBy R b g) (hR : 0 < R) (O U : Set X) {ℓ : ℝ}
    (hℓ : ∀ x ∈ O, ∀ y ∉ U, ℓ ≤ dist x y) {A : K →L[ℂ] K} (hA : A ∈ Φ.alg O) (t : ℝ) :
    ‖Φ.evolution Set.univ t A - Φ.evolution U t A‖ ≤
      2 * |t| * (∑ z, ‖Φ.term z‖) * ‖A‖ *
        Real.exp (1 - ℓ / R + 2 * Real.exp 1 * g * b * |t|) := by
  sorry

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
  sorry

end CftAnyons.LocalInteraction
