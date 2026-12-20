/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Results.Limits.HeatFunctions

/-! # Operators on the comparison space that restrict to the stage operators

Let `A i` be uniformly bounded operators on the comparison space `G` of a heat limit which
restrict to operators `B i` on the embedded stages. On a vector of the embedded limit space the
operators `A i` and `j_i B_i j_i*` agree in the limit, because the stage projections `j_i j_i*`
converge there to the identity. So the strip unitaries and the families in full output have the
same limits when they are represented by operators on `G`.
-/

@[expose] public section

open Filter Topology
open scoped InnerProduct

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Uniformly bounded operators `A θ i` on the comparison space that restrict to `B θ i` on the
embedded stages agree in the limit with `j_i (B θ i) j_i*` on the embedded limit space, uniformly
in the parameter `θ`. `module: represented-agreement.agree` -/
theorem HeatLimit.eventually_norm_represented_sub_lt (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (A : Θ → ι → G →L[ℂ] G) (B : Θ → ∀ i, K i →L[ℂ] K i) (M : ℝ) (hM : ∀ θ i, ‖A θ i‖ ≤ M)
    (hAB : ∀ θ i (ψ : K i), A θ i (P.emb i ψ) = P.emb i (B θ i ψ)) (ξ : 𝓗) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
      ‖A θ i (P.limitEmb ξ) -
        P.emb i (B θ i (((P.emb i).toContinuousLinearMap†) (P.limitEmb ξ)))‖ < ε := by
  intro ε hε
  have hM' : 0 < |M| + 1 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (P.tendsto_proj ξ) (ε / (|M| + 1)) (div_pos hε hM')]
    with i hi θ
  rw [dist_comm, dist_eq_norm, lt_div_iff₀' hM'] at hi
  rw [← hAB, ← map_sub]
  exact ((A θ i).le_of_opNorm_le ((hM θ i).trans (by linarith [le_abs_self M])) _).trans_lt hi

/-- Uniformly bounded operators `W i t` on the comparison space that restrict to the strip
unitaries of the stages converge on the embedded limit space to the strip unitaries of the limit
heat, uniformly for `t` in a bounded interval. `module: represented-agreement.dynamics` -/
theorem HeatLimit.tendsto_represented_stripUnitary (P : HeatLimit l K G 𝓗)
    (W : ι → ℝ → G →L[ℂ] G) (M : ℝ) (hM : ∀ i t, ‖W i t‖ ≤ M)
    (hW : ∀ i t (ψ : K i), W i t (P.emb i ψ) = P.emb i (stripUnitary (P.heat i) t ψ))
    (T : ℝ) (ξ : 𝓗) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t ∈ Set.Icc (-T) T,
      ‖W i t (P.limitEmb ξ) - P.limitEmb (stripUnitary P.limitHeat t ξ)‖ < ε := by
  intro ε hε
  filter_upwards [P.eventually_norm_represented_sub_lt (fun t i ↦ W i t)
      (fun t i ↦ stripUnitary (P.heat i) t) M (fun t i ↦ hM i t) (fun t i ↦ hW i t) ξ
      (ε / 2) (half_pos hε), P.tendsto_stripUnitary T ξ (ε / 2) (half_pos hε)] with i h₁ h₂ t ht
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add (h₁ t) (h₂ t ht)).trans_eq (add_halves ε))

/-- If the families `B θ` converge in full output to `b θ`, and uniformly bounded operators
`A θ i` on the comparison space and their adjoints restrict to `B θ i` and its adjoint, then
`A θ i` and its adjoint converge on the embedded limit space to `b θ` and its adjoint, uniformly
in `θ`. `module: represented-agreement.full_output` -/
theorem HeatLimit.FullOutput.represented (P : HeatLimit l K G 𝓗) {Θ : Type*}
    (A : Θ → ι → G →L[ℂ] G) (B : Θ → ∀ i, K i →L[ℂ] K i) (b : Θ → 𝓗 →L[ℂ] 𝓗) (M : ℝ)
    (hM : ∀ θ i, ‖A θ i‖ ≤ M)
    (hAB : ∀ θ i (ψ : K i), A θ i (P.emb i ψ) = P.emb i (B θ i ψ))
    (hAB' : ∀ θ i (ψ : K i), ((A θ i)†) (P.emb i ψ) = P.emb i (((B θ i)†) ψ))
    (hB : P.FullOutput B b) :
    (∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
        ‖A θ i (P.limitEmb ξ) - P.limitEmb (b θ ξ)‖ < ε) ∧
      ∀ ξ : 𝓗, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ θ,
        ‖((A θ i)†) (P.limitEmb ξ) - P.limitEmb (((b θ)†) ξ)‖ < ε := by
  refine ⟨fun ξ ε hε ↦ ?_, fun ξ ε hε ↦ ?_⟩
  · filter_upwards [P.eventually_norm_represented_sub_lt A B M hM hAB ξ (ε / 2) (half_pos hε),
      hB.tendsto ξ (ε / 2) (half_pos hε)] with i h₁ h₂ θ
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (h₁ θ) (h₂ θ)).trans_eq (add_halves ε))
  · filter_upwards [P.eventually_norm_represented_sub_lt (fun θ i ↦ (A θ i)†)
        (fun θ i ↦ (B θ i)†) M
        (fun θ i ↦ (ContinuousLinearMap.adjoint.norm_map _).trans_le (hM θ i))
        hAB' ξ (ε / 2) (half_pos hε),
      hB.tendsto_adjoint ξ (ε / 2) (half_pos hε)] with i h₁ h₂ θ
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add (h₁ θ) (h₂ θ)).trans_eq (add_halves ε))

end CftAnyons
