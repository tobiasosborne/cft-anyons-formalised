/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Bounded families of operators on totally bounded sets of vectors

A norm-bounded family of operators with totally bounded orbits maps a totally bounded set of
vectors to a totally bounded set. A norm-bounded family that tends to zero pointwise, uniformly
in a parameter, does so uniformly on totally bounded sets of vectors.
-/

@[expose] public section

open Filter Set

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {Λ : Type*}

/-- The differences of two families with totally bounded ranges have totally bounded range. -/
theorem TotallyBounded.range_sub {f g : Λ → E} (hf : TotallyBounded (range f))
    (hg : TotallyBounded (range g)) : TotallyBounded (range fun a ↦ f a - g a) := by
  rw [Metric.totallyBounded_iff] at hf hg ⊢
  intro δ hδ
  obtain ⟨s, hs, hsf⟩ := hf (δ / 2) (half_pos hδ)
  obtain ⟨t, ht, htg⟩ := hg (δ / 2) (half_pos hδ)
  refine ⟨image2 (· - ·) s t, hs.image2 _ ht, ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨v, hv, hfv⟩ := mem_iUnion₂.mp (hsf ⟨a, rfl⟩)
  obtain ⟨w, hw, hgw⟩ := mem_iUnion₂.mp (htg ⟨a, rfl⟩)
  refine mem_iUnion₂.mpr ⟨v - w, mem_image2_of_mem hv hw, ?_⟩
  rw [Metric.mem_ball] at hfv hgw ⊢
  linarith [dist_sub_sub_le (f a) (g a) v w]

namespace ContinuousLinearMap

/-- A norm-bounded family of operators with totally bounded orbits maps a family of vectors
with totally bounded range to a family with totally bounded range. -/
theorem totallyBounded_range_apply {Λ' : Type*} {a : Λ → E →L[𝕜] F} {z : Λ' → E} {M : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (ha : ∀ v, TotallyBounded (range fun x ↦ a x v))
    (hz : TotallyBounded (range z)) :
    TotallyBounded (range fun p : Λ × Λ' ↦ a p.1 (z p.2)) := by
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  have hc : 0 < 2 * (|M| + 1) := by positivity
  obtain ⟨s, hs, hsz⟩ := Metric.totallyBounded_iff.mp hz (δ / (2 * (|M| + 1))) (by positivity)
  choose t ht hta using fun v ↦ Metric.totallyBounded_iff.mp (ha v) (δ / 2) (half_pos hδ)
  refine ⟨⋃ v ∈ s, t v, hs.biUnion fun v _ ↦ ht v, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hsz ⟨y, rfl⟩)
  obtain ⟨w, hw, haw⟩ := mem_iUnion₂.mp (hta v ⟨x, rfl⟩)
  refine mem_iUnion₂.mpr ⟨w, mem_iUnion₂.mpr ⟨v, hv, hw⟩, ?_⟩
  rw [Metric.mem_ball] at hzv haw ⊢
  have h1 : dist (a x (z y)) (a x v) ≤ δ / 2 := by
    rw [dist_eq_norm, ← map_sub]
    refine ((a x).le_of_opNorm_le_of_le ((hM x).trans (by linarith [le_abs_self M]))
      (by rw [← dist_eq_norm]; exact hzv.le)).trans_eq
      (show (|M| + 1) * (δ / (2 * (|M| + 1))) = δ / 2 by field_simp)
  linarith [dist_triangle (a x (z y)) (a x v) w]

/-- A norm-bounded family of operators that tends to zero pointwise, uniformly in a parameter,
does so uniformly on a totally bounded family of vectors. -/
theorem eventually_forall_norm_apply_lt {ι Λ' : Type*} {l : Filter ι} {A : ι → Λ → E →L[𝕜] F}
    {z : Λ' → E} {M : ℝ} (hM : ∀ i x, ‖A i x‖ ≤ M)
    (hA : ∀ v, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, ‖A i x v‖ < ε)
    (hz : TotallyBounded (range z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ x y, ‖A i x (z y)‖ < ε := by
  obtain ⟨s, hs, hsz⟩ := Metric.totallyBounded_iff.mp hz (ε / (2 * (|M| + 1))) (by positivity)
  filter_upwards [(eventually_all_finite hs).mpr fun v _ ↦ hA v (ε / 2) (half_pos hε)]
    with i hi x y
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hsz ⟨y, rfl⟩)
  rw [Metric.mem_ball, dist_eq_norm] at hzv
  have h1 : ‖A i x (z y - v)‖ ≤ ε / 2 :=
    ((A i x).le_of_opNorm_le_of_le ((hM i x).trans (by linarith [le_abs_self M])) hzv.le).trans_eq
      (show (|M| + 1) * (ε / (2 * (|M| + 1))) = ε / 2 by field_simp)
  rw [show z y = (z y - v) + v by abel, map_add]
  linarith [norm_add_le (A i x (z y - v)) (A i x v), hi v hv x]

end ContinuousLinearMap
