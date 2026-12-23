/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.MonoidHom
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import CftAnyons.ForMathlib.LpAdjoint
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Operators that act pointwise on `Lp`

`ContinuousLinearMap.compLpL` is multiplicative, so a representation of a monoid with involution on
`E` acts pointwise on `L²(μ; E)`. A bounded map into `Lp` that multiplies a fixed scalar function
with a vector intertwines the two actions, and the images of these maps span a dense subspace, for
every measure.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousLinearMap

variable {X 𝕜 E F G : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise application of operators to `Lp` functions preserves composition. -/
theorem compLpL_comp (A : F →L[𝕜] G) (B : E →L[𝕜] F) :
    (A ∘L B).compLpL p μ = A.compLpL p μ ∘L B.compLpL p μ := by
  ext1 f
  apply Lp.ext
  change (A ∘L B).compLp f =ᵐ[μ] A.compLp (B.compLp f)
  filter_upwards [(A ∘L B).coeFn_compLp f, A.coeFn_compLp (B.compLp f), B.coeFn_compLp f]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, comp_apply]

/-- Pointwise application of the identity to `Lp` functions is the identity. -/
@[simp] theorem compLpL_one : (1 : E →L[𝕜] E).compLpL p μ = 1 := by
  ext1 f
  exact Lp.ext ((1 : E →L[𝕜] E).coeFn_compLp f)

end ContinuousLinearMap

/-- A representation of a monoid with involution on `E` acts pointwise on `L²(μ; E)`. -/
noncomputable def StarMonoidHom.compLpL {S X E : Type*} [Monoid S] [StarMul S] [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : S →⋆* (E →L[ℂ] E)) (μ : Measure X) : S →⋆* (Lp E 2 μ →L[ℂ] Lp E 2 μ) where
  toFun s := (ρ s).compLpL 2 μ
  map_one' := by rw [map_one, ContinuousLinearMap.compLpL_one]
  map_mul' s t := by rw [map_mul]; exact ContinuousLinearMap.compLpL_comp _ _
  map_star' s := by
    rw [map_star]
    exact (ContinuousLinearMap.adjoint_compLp (ρ s)).symm

namespace MeasureTheory.Lp

variable {X 𝕜 E F : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The bounded map `x ↦ u · x` from vectors to `Lp` functions, for a scalar `Lp` function `u`. -/
noncomputable def smulConstL (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (u : Lp 𝕜 p μ) :
    E →L[𝕜] Lp E p μ :=
  (ContinuousLinearMap.compLpL₂ p μ (ContinuousLinearMap.lsmul 𝕜 𝕜).flip).flip u

/-- The function `u · x` is the scalar function `u` times the constant `x`. -/
theorem coeFn_smulConstL (u : Lp 𝕜 p μ) (x : E) :
    smulConstL E u x =ᵐ[μ] fun t ↦ u t • x :=
  ContinuousLinearMap.coeFn_compLp ((ContinuousLinearMap.lsmul 𝕜 𝕜).flip x) u

/-- Pointwise application of an operator to `u · x` applies it to `x`. -/
theorem compLpL_comp_smulConstL (A : E →L[𝕜] F) (u : Lp 𝕜 p μ) :
    A.compLpL p μ ∘L smulConstL E u = smulConstL F u ∘L A := by
  ext1 x
  apply Lp.ext
  change A.compLp (smulConstL E u x) =ᵐ[μ] smulConstL F u (A x)
  filter_upwards [A.coeFn_compLp (smulConstL E u x), coeFn_smulConstL u x,
    coeFn_smulConstL u (A x)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_smul]

/-- For the indicator of a set `u · x` is the indicator with the value `x`. -/
theorem smulConstL_indicatorConstLp {s : Set X} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : E) :
    smulConstL E (indicatorConstLp p hs hμs (1 : 𝕜)) x = indicatorConstLp p hs hμs x := by
  apply Lp.ext
  filter_upwards [coeFn_smulConstL (indicatorConstLp p hs hμs (1 : 𝕜)) x,
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := (1 : 𝕜)),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := x)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  by_cases ht : t ∈ s <;> simp [ht]

variable (𝕜) in
/-- A closed subspace of `Lp` that contains all functions `u · x` is the whole space, for every
measure and every finite exponent. -/
theorem mem_of_forall_smulConstL_mem (hp : p ≠ ∞) {P : Submodule 𝕜 (Lp E p μ)}
    (hP : IsClosed (P : Set (Lp E p μ))) (h : ∀ (u : Lp 𝕜 p μ) (x : E), smulConstL E u x ∈ P)
    (f : Lp E p μ) : f ∈ P := by
  refine Lp.induction hp (· ∈ P) (fun c s hs hμs ↦ ?_) (fun _ _ _ _ _ hf hg ↦ P.add_mem hf hg) hP f
  rw [Lp.simpleFunc.coe_indicatorConst, ← smulConstL_indicatorConstLp (𝕜 := 𝕜)]
  exact h _ c

end MeasureTheory.Lp
