/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! # Strongly measurable families of bounded operators

A family `A x` of bounded operators is used here through its orbits `x ↦ A x e`. Measurability of
functions with values in a normed space is always `StronglyMeasurable`, so no measurable structure
on the space is needed. -/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped InnerProductSpace

section NormedSpace

variable {X 𝕜 E F : Type*} [MeasurableSpace X] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {A : X → E →L[𝕜] F}

/-- A family of bounded operators with strongly measurable orbits maps strongly measurable
functions to strongly measurable functions. -/
theorem MeasureTheory.StronglyMeasurable.clm_apply_of_forall
    (hA : ∀ e, StronglyMeasurable fun x ↦ A x e) {f : X → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable fun x ↦ A x (f x) := by
  classical
  have hs (s : SimpleFunc X E) : StronglyMeasurable fun x ↦ A x (s x) := by
    have : (fun x ↦ A x (s x)) =
        fun x ↦ ∑ e ∈ s.range, (s ⁻¹' {e}).indicator (fun x ↦ A x e) x := by
      funext x
      rw [Finset.sum_eq_single (s x)]
      · simp
      · intro e _ he
        exact Set.indicator_of_notMem (fun h : s x = e ↦ he h.symm) _
      · exact fun h ↦ absurd (s.mem_range_self x) h
    rw [this]
    exact Finset.stronglyMeasurable_fun_sum _ fun e _ ↦ (hA e).indicator (s.measurableSet_fiber e)
  exact stronglyMeasurable_of_tendsto atTop (fun n ↦ hs (hf.approx n))
    (tendsto_pi_nhds.2 fun x ↦ ((A x).continuous.tendsto _).comp (hf.tendsto_approx x))

/-- The vectors with a strongly measurable orbit form a closed subspace: if it contains `S`, it
contains the closed span of `S`. -/
theorem MeasureTheory.StronglyMeasurable.clm_apply_of_mem_closure_span {S : Set E}
    (hS : ∀ e ∈ S, StronglyMeasurable fun x ↦ A x e) {ζ : E}
    (hζ : ζ ∈ (Submodule.span 𝕜 S).topologicalClosure) :
    StronglyMeasurable fun x ↦ A x ζ := by
  have hspan (z : E) (hz : z ∈ Submodule.span 𝕜 S) : StronglyMeasurable fun x ↦ A x z := by
    induction hz using Submodule.span_induction with
    | mem e he => exact hS e he
    | zero => simpa using stronglyMeasurable_const
    | add e e' _ _ h h' => simpa [Pi.add_def] using h.add h'
    | smul k e _ h => simpa [Pi.smul_def] using h.const_smul k
  obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
  exact stronglyMeasurable_of_tendsto atTop (fun n ↦ hspan (z n) (hz n))
    (tendsto_pi_nhds.2 fun x ↦ ((A x).continuous.tendsto _).comp hlim)

end NormedSpace

section InnerProductSpace

variable {X 𝕜 E F : Type*} [MeasurableSpace X] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Pettis' theorem** for separable inner product spaces: a weakly measurable function is strongly
measurable. -/
theorem stronglyMeasurable_of_forall_inner [SeparableSpace F] {f : X → F}
    (hf : ∀ η, StronglyMeasurable fun x ↦ ⟪η, f x⟫_𝕜) : StronglyMeasurable f := by
  let U : ℕ → Submodule 𝕜 F := fun n ↦ Submodule.span 𝕜 (denseSeq F '' Set.Iio n)
  have hfin (n : ℕ) : FiniteDimensional 𝕜 (U n) :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio n).image _)
  have hU : Monotone U := fun m n h ↦
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))
  have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
    intro y _
    refine closure_mono ?_ (denseRange_denseSeq F y)
    rintro _ ⟨n, rfl⟩
    exact le_iSup U (n + 1) (Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩)
  refine stronglyMeasurable_of_tendsto atTop (f := fun n x ↦ (U n).starProjection (f x))
    (fun n ↦ ?_) (tendsto_pi_nhds.2 fun x ↦
      Submodule.starProjection_tendsto_self U hU (f x) hdense)
  simp only [(stdOrthonormalBasis 𝕜 (U n)).starProjection_eq_sum_rankOne,
    sum_apply, InnerProductSpace.rankOne_apply]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hf _).smul_const _

/-- The adjoints of a family of bounded operators with strongly measurable orbits have strongly
measurable orbits. -/
theorem MeasureTheory.StronglyMeasurable.adjoint_apply [CompleteSpace E] [CompleteSpace F]
    [SeparableSpace E] {A : X → E →L[𝕜] F} (hA : ∀ e, StronglyMeasurable fun x ↦ A x e) (η : F) :
    StronglyMeasurable fun x ↦ (A x).adjoint η := by
  refine stronglyMeasurable_of_forall_inner (𝕜 := 𝕜) fun e ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_right]
  exact (hA e).inner stronglyMeasurable_const

end InnerProductSpace

section Phase

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : X → E →L[ℂ] F}

/-- If the moduli of all matrix elements are measurable, so are all products of a matrix element
with the conjugate of another one. -/
theorem measurable_inner_mul_conj_inner_of_norm
    (hV : ∀ ξ η, Measurable fun x ↦ ‖⟪η, V x ξ⟫_ℂ‖) (ξ ξ' : E) (η η' : F) :
    Measurable fun x ↦ ⟪η, V x ξ⟫_ℂ * starRingEnd ℂ ⟪η', V x ξ'⟫_ℂ := by
  have polar (z w : ℂ) : z * starRingEnd ℂ w =
      ((‖w + z‖ : ℂ) ^ 2 - (‖w - z‖ : ℂ) ^ 2 +
        ((‖w - Complex.I * z‖ : ℂ) ^ 2 - (‖w + Complex.I * z‖ : ℂ) ^ 2) * Complex.I) / 4 := by
    simpa using inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) w z
  -- polarise in the second slot, with the same vector of `E` in both factors
  have h₁ (ξ : E) (η η' : F) :
      Measurable fun x ↦ ⟪η, V x ξ⟫_ℂ * starRingEnd ℂ ⟪η', V x ξ⟫_ℂ := by
    have e (x : X) : ⟪η, V x ξ⟫_ℂ * starRingEnd ℂ ⟪η', V x ξ⟫_ℂ =
        ((‖⟪η' + η, V x ξ⟫_ℂ‖ : ℂ) ^ 2 - (‖⟪η' - η, V x ξ⟫_ℂ‖ : ℂ) ^ 2 +
          ((‖⟪η' + Complex.I • η, V x ξ⟫_ℂ‖ : ℂ) ^ 2 -
            (‖⟪η' - Complex.I • η, V x ξ⟫_ℂ‖ : ℂ) ^ 2) * Complex.I) / 4 := by
      rw [polar]
      simp [inner_add_left, inner_smul_left, sub_eq_add_neg]
    simp only [e]
    have m (ζ : F) : Measurable fun x ↦ ((‖⟪ζ, V x ξ⟫_ℂ‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.measurable.comp (hV ξ ζ)
    exact ((((m _).pow_const 2).sub ((m _).pow_const 2)).add
      ((((m _).pow_const 2).sub ((m _).pow_const 2)).mul_const _)).div_const _
  -- polarise in the vector of `E`
  have e (x : X) : ⟪η, V x ξ⟫_ℂ * starRingEnd ℂ ⟪η', V x ξ'⟫_ℂ =
      (⟪η, V x (ξ + ξ')⟫_ℂ * starRingEnd ℂ ⟪η', V x (ξ + ξ')⟫_ℂ -
        ⟪η, V x (ξ - ξ')⟫_ℂ * starRingEnd ℂ ⟪η', V x (ξ - ξ')⟫_ℂ +
        (⟪η, V x (ξ + Complex.I • ξ')⟫_ℂ * starRingEnd ℂ ⟪η', V x (ξ + Complex.I • ξ')⟫_ℂ -
          ⟪η, V x (ξ - Complex.I • ξ')⟫_ℂ * starRingEnd ℂ ⟪η', V x (ξ - Complex.I • ξ')⟫_ℂ) *
          Complex.I) / 4 := by
    simp only [map_add, map_sub, map_smul, inner_add_right, inner_sub_right, inner_smul_right,
      map_mul, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp only [e]
  exact (((h₁ _ _ _).sub (h₁ _ _ _)).add
    (((h₁ _ _ _).sub (h₁ _ _ _)).mul_const _)).div_const _

/-- **Measurable choice of phases.** If the moduli of all matrix elements of a family of bounded
operators between separable spaces are measurable, then the family has strongly measurable orbits
after multiplication by suitable phases. -/
theorem exists_phase_stronglyMeasurable [SeparableSpace E] [SeparableSpace F]
    (hV : ∀ ξ η, Measurable fun x ↦ ‖⟪η, V x ξ⟫_ℂ‖) :
    ∃ c : X → ℂ, (∀ x, ‖c x‖ = 1) ∧ ∀ ξ, StronglyMeasurable fun x ↦ c x • V x ξ := by
  classical
  -- a dense sequence of matrix elements, and the first that does not vanish at `x`
  let a : ℕ → X → ℂ := fun n x ↦ ⟪(denseSeq (E × F) n).2, V x (denseSeq (E × F) n).1⟫_ℂ
  have ha (x : X) (h : ∀ n, a n x = 0) : V x = 0 := by
    have h0 : (fun p : E × F ↦ ⟪p.2, V x p.1⟫_ℂ) = fun _ ↦ 0 :=
      (denseRange_denseSeq (E × F)).equalizer (by fun_prop) continuous_const (funext h)
    ext ξ
    exact inner_self_eq_zero.1 (congr_fun h0 (ξ, V x ξ))
  have hm (n : ℕ) : MeasurableSet {x | a n x = 0} := by
    have h := hV (denseSeq (E × F) n).1 (denseSeq (E × F) n).2 (measurableSet_singleton 0)
    convert h using 1
    ext x
    exact norm_eq_zero.symm
  have hex (x : X) : ∃ n, a n x ≠ 0 ∨ ∀ m, a m x = 0 := by
    by_cases h : ∀ m, a m x = 0
    · exact ⟨0, .inr h⟩
    · obtain ⟨n, hn⟩ := not_forall.1 h
      exact ⟨n, .inl hn⟩
  let N : X → ℕ := fun x ↦ Nat.find (hex x)
  have hN : Measurable N := measurable_find hex fun k ↦ by
    simp only [Set.ofPred_or, Set.ofPred_forall]
    exact (hm k).compl.union (.iInter hm)
  let b : X → ℂ := fun x ↦ a (N x) x
  have hb (x : X) (h : b x = 0) : V x = 0 :=
    ha x ((Nat.find_spec (hex x)).resolve_left (not_not.2 h))
  refine ⟨fun x ↦ if b x = 0 then 1 else starRingEnd ℂ (b x) / ‖b x‖, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · dsimp only
    split_ifs with h
    · simp
    · simp [h]
  · refine stronglyMeasurable_of_forall_inner (𝕜 := ℂ) fun η ↦ Measurable.stronglyMeasurable ?_
    let G : ℕ × X → ℂ := fun p ↦ ⟪η, V p.2 ξ⟫_ℂ * starRingEnd ℂ (a p.1 p.2) / ‖a p.1 p.2‖
    have hG : Measurable G := measurable_from_prod_countable_right fun n ↦
      (measurable_inner_mul_conj_inner_of_norm hV ξ (denseSeq (E × F) n).1 η
        (denseSeq (E × F) n).2).div
        (Complex.continuous_ofReal.measurable.comp
          (hV (denseSeq (E × F) n).1 (denseSeq (E × F) n).2))
    convert hG.comp (hN.prodMk measurable_id) using 2 with x
    change _ = ⟪η, V x ξ⟫_ℂ * starRingEnd ℂ (b x) / ‖b x‖
    dsimp only
    split_ifs with h
    · simp [hb x h]
    · rw [inner_smul_right]; ring

end Phase
