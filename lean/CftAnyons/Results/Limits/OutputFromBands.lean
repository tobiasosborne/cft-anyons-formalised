/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FullOutput
public import CftAnyons.Defs.HasWeakLimit
public import CftAnyons.Defs.NoEscape
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds
public import CftAnyons.ForMathlib.FiniteRankWeakLimit
public import CftAnyons.ForMathlib.IndicatorCfc
public import CftAnyons.Results.Limits.ExtendedTraceNorm
public import CftAnyons.Results.Limits.HeatBands
public import CftAnyons.Results.Limits.HeatFunctions

/-! # No escape to high energy gives full output convergence

A bounded family of probes on a heat limit with a weak physical limit `b` that does not escape to
high energy converges to `b` in full output. Full output convergence holds if and only if `B_i`,
`B_i† B_i` and `B_i B_i†` have the weak physical limits `b`, `b† b` and `b b†`. Both hold along
every filter.

The low energy bands of the limit heat exhaust every vector. Applied to the input `ξ` and to the
output `c ξ`, this gives one band that nearly contains both; bands converge in norm, and a band of
finite rank turns the weak limit into a norm limit.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)]
  [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

/-- Step <1>6: matrix elements of `j S† T j†`. -/
private theorem inner_emb_adjoint_comp (P : HeatLimit l K G 𝓗) (i : ι) (S T : K i →L[ℂ] K i)
    (y z : G) :
    ⟪z, (P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint S (T
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap y)))⟫_ℂ =
      ⟪(P.emb i).toContinuousLinearMap
          (S (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap z)),
        (P.emb i).toContinuousLinearMap
          (T (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap y))⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  exact ((P.emb i).inner_map_map _ _).symm

/-- Step <1>9: the adjoints have the adjoint weak limit. -/
private theorem hasWeakLimit_adjoint {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} (h : P.HasWeakLimit C c) :
    P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i)) (ContinuousLinearMap.adjoint c) := by
  intro ξ η
  have h1 := (Complex.continuous_conj.tendsto _).comp (h η ξ)
  rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right] at h1
  refine h1.congr fun i ↦ ?_
  rw [Function.comp_apply, inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Step <1>10: full output for one family is the convergence of the outputs and of the adjoint
outputs. -/
private theorem fullOutput_unit_iff (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) :
    P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b) ↔
      (∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (B i
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))) l
        (𝓝 (P.limitEmb.toContinuousLinearMap (b ξ)))) ∧
      ∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (ContinuousLinearMap.adjoint (B i)
        (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
          (P.limitEmb.toContinuousLinearMap ξ)))) l
        (𝓝 (P.limitEmb.toContinuousLinearMap (ContinuousLinearMap.adjoint b ξ))) := by
  simp only [Metric.tendsto_nhds, dist_eq_norm]
  constructor
  · exact fun h ↦ ⟨fun ξ ε hε ↦ (h.tendsto ξ ε hε).mono fun i hi ↦ hi (),
      fun ξ ε hε ↦ (h.tendsto_adjoint ξ ε hε).mono fun i hi ↦ hi ()⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨M, hM⟩ := hB
    exact ⟨⟨max M ‖b‖, fun _ i ↦ (hM i).trans (le_max_left _ _), fun _ ↦ le_max_right _ _⟩,
      fun ξ ↦ (Set.finite_range _).totallyBounded, fun ξ ↦ (Set.finite_range _).totallyBounded,
      fun ξ ε hε ↦ (h1 ξ ε hε).mono fun i hi _ ↦ hi,
      fun ξ ε hε ↦ (h2 ξ ε hε).mono fun i hi _ ↦ hi⟩

/-- Step <1>12: output convergence gives the weak limit and the square limit. -/
private theorem hasWeakLimit_of_tendsto {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗}
    (h : ∀ ξ, Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (C i
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ)))) l
      (𝓝 (P.limitEmb.toContinuousLinearMap (c ξ)))) :
    P.HasWeakLimit C c ∧
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i) ∘L C i)
        (ContinuousLinearMap.adjoint c ∘L c) := by
  have hJ (x y : 𝓗) : ⟪P.limitEmb.toContinuousLinearMap x, P.limitEmb.toContinuousLinearMap y⟫_ℂ =
      ⟪x, y⟫_ℂ := P.limitEmb.inner_map_map x y
  refine ⟨fun ξ η ↦ ?_, fun ξ η ↦ ?_⟩
  · have h1 := (tendsto_const_nhds (x := P.limitEmb.toContinuousLinearMap η)).inner (𝕜 := ℂ) (h ξ)
    rwa [hJ] at h1
  · have h1 := (h η).inner (𝕜 := ℂ) (h ξ)
    rw [hJ, ← ContinuousLinearMap.adjoint_inner_right] at h1
    exact h1.congr fun i ↦ (inner_emb_adjoint_comp P i (C i) (C i) _ _).symm

/-- Step <1>13: the weak limit and the square limit give output convergence. -/
private theorem tendsto_of_hasWeakLimit {P : HeatLimit l K G 𝓗} {C : ∀ i, K i →L[ℂ] K i}
    {c : 𝓗 →L[ℂ] 𝓗} (h : P.HasWeakLimit C c)
    (h2 : P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (C i) ∘L C i)
      (ContinuousLinearMap.adjoint c ∘L c)) (ξ : 𝓗) :
    Tendsto (fun i ↦ (P.emb i).toContinuousLinearMap (C i
      (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
        (P.limitEmb.toContinuousLinearMap ξ)))) l
      (𝓝 (P.limitEmb.toContinuousLinearMap (c ξ))) := by
  set v : ι → G := fun i ↦ (P.emb i).toContinuousLinearMap (C i
    (ContinuousLinearMap.adjoint (P.emb i).toContinuousLinearMap
      (P.limitEmb.toContinuousLinearMap ξ)))
  have hJ : ‖P.limitEmb.toContinuousLinearMap (c ξ)‖ = ‖c ξ‖ := P.limitEmb.norm_map _
  have hsq : Tendsto (fun i ↦ ‖v i‖ ^ 2) l (𝓝 (‖c ξ‖ ^ 2)) := by
    have h3 := (Complex.continuous_re.tendsto _).comp (h2 ξ ξ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h3
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    refine h3.congr fun i ↦ ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (inner_emb_adjoint_comp P i (C i) (C i) _ _)
  have hre : Tendsto (fun i ↦ RCLike.re ⟪v i, P.limitEmb.toContinuousLinearMap (c ξ)⟫_ℂ) l
      (𝓝 (‖c ξ‖ ^ 2)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    simp only [inner_re_symm (v _)]
    exact (Complex.continuous_re.tendsto _).comp (h ξ (c ξ))
  have hlim : Tendsto (fun i ↦ ‖v i - P.limitEmb.toContinuousLinearMap (c ξ)‖ ^ 2) l (𝓝 0) := by
    simp only [norm_sub_sq (𝕜 := ℂ), hJ]
    convert (hsq.sub (hre.const_mul 2)).add_const (‖c ξ‖ ^ 2) using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.sqrt_sq] using hlim.sqrt

/-- A bounded family of probes on a heat limit along any filter converges to `b` in full output if
and only if `B_i`, `B_i† B_i` and `B_i B_i†` have the weak physical limits `b`, `b† b` and `b b†`.
`module: output-from-bands.squares` -/
theorem HeatLimit.fullOutput_iff_squares (P : HeatLimit l K G 𝓗) (B : ∀ i, K i →L[ℂ] K i)
    (hB : ∃ M : ℝ, ∀ i, ‖B i‖ ≤ M) (b : 𝓗 →L[ℂ] 𝓗) :
    P.FullOutput (Θ := Unit) (fun _ ↦ B) (fun _ ↦ b) ↔
      P.HasWeakLimit B b ∧
      P.HasWeakLimit (fun i ↦ ContinuousLinearMap.adjoint (B i) ∘L B i)
        (ContinuousLinearMap.adjoint b ∘L b) ∧
      P.HasWeakLimit (fun i ↦ B i ∘L ContinuousLinearMap.adjoint (B i))
        (b ∘L ContinuousLinearMap.adjoint b) := by
  rw [fullOutput_unit_iff P B hB b]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := (hasWeakLimit_of_tendsto h2).2
    simp only [ContinuousLinearMap.adjoint_adjoint] at h3
    exact ⟨(hasWeakLimit_of_tendsto h1).1, (hasWeakLimit_of_tendsto h1).2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨tendsto_of_hasWeakLimit h1 h2, tendsto_of_hasWeakLimit (hasWeakLimit_adjoint h1) ?_⟩
    simpa only [ContinuousLinearMap.adjoint_adjoint] using h3

end CftAnyons
