/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The continuous functional calculus on a finite spectrum

On an element with finite spectrum, `cfc f a` is the value at `a` of the Lagrange interpolation
polynomial of `f` on the spectrum. For an operator on a finite-dimensional space this shows that
`cfc f a` acts on an eigenvector of `a` with eigenvalue `c` as multiplication by `f c`, and that
`cfc f a` commutes with every operator that commutes with `a`.

## Main results

* `cfc_eq_aeval_of_finite_spectrum`: `cfc f a` is a polynomial in `a`.
* `Commute.cfc_of_finite_spectrum`: commutation with `a` passes to `cfc f a`.
* `ContinuousLinearMap.cfc_apply_of_apply_eq_smul`: `cfc f a x = f c • x` if `a x = c • x`.
-/

@[expose] public section

open Polynomial

section Generic

variable {R A : Type*} {p : A → Prop} [Field R] [StarRing R] [MetricSpace R]
  [IsTopologicalSemiring R] [ContinuousStar R] [TopologicalSpace A] [Ring A] [StarRing A]
  [Algebra R A] [ContinuousFunctionalCalculus R A p]

/-- On an element with finite spectrum, `cfc f a` is the value at `a` of a polynomial that agrees
with `f` on the spectrum. -/
theorem cfc_eq_aeval_of_finite_spectrum (f : R → R) (a : A) (hs : (spectrum R a).Finite)
    (ha : p a := by cfc_tac) :
    ∃ q : R[X], cfc f a = aeval a q ∧ Set.EqOn (fun x ↦ q.eval x) f (spectrum R a) := by
  classical
  let q := Lagrange.interpolate hs.toFinset id f
  have hq : Set.EqOn (fun x ↦ q.eval x) f (spectrum R a) := fun x hx ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hs.mem_toFinset.2 hx)
  exact ⟨q, by rw [← cfc_polynomial q a, cfc_congr hq.symm], hq⟩

/-- On an element with finite spectrum, `cfc f a` commutes with every element that commutes with
`a`. No commutation with `star a` is needed. -/
theorem Commute.cfc_of_finite_spectrum {a b : A} (hs : (spectrum R a).Finite) (hab : Commute b a)
    (f : R → R) : Commute b (cfc f a) := by
  by_cases ha : p a
  · obtain ⟨q, hq, -⟩ := cfc_eq_aeval_of_finite_spectrum f a hs ha
    rw [hq]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Algebra.self_mem_adjoin_singleton R a
      |> fun h ↦ (Polynomial.aeval_mem_adjoin_singleton R a)) hab
  · rw [cfc_apply_of_not_predicate a ha]
    exact Commute.zero_right b

end Generic

namespace ContinuousLinearMap

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An operator on a finite-dimensional space over a complete field has finite spectrum. -/
theorem finite_spectrum [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] (a : E →L[𝕜] E) :
    (spectrum 𝕜 a).Finite := by
  have := FiniteDimensional.completeSpace 𝕜 E
  rw [spectrum_eq]
  exact Module.End.finite_spectrum _

/-- The eigenvalue of a nonzero eigenvector lies in the spectrum. -/
theorem mem_spectrum_of_apply_eq_smul {a : E →L[𝕜] E} {c : 𝕜} {x : E} (hx : a x = c • x)
    (h0 : x ≠ 0) : c ∈ spectrum 𝕜 a := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hux : (u : E →L[𝕜] E) x = 0 := by
    rw [hu, sub_apply, algebraMap_apply, hx, sub_self]
  have := congr((↑u⁻¹ : E →L[𝕜] E) $hux)
  exact h0 (by rwa [← mul_apply_eq_comp, Units.inv_mul, one_def, id_apply, map_zero] at this)

/-- A polynomial in `a` acts on an eigenvector of `a` with eigenvalue `c` as multiplication by its
value at `c`. -/
theorem aeval_apply_of_apply_eq_smul (a : E →L[𝕜] E) (q : 𝕜[X]) {c : 𝕜} {x : E}
    (hx : a x = c • x) : aeval a q x = q.eval c • x := by
  have hpow (n : ℕ) : (a ^ n) x = c ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr, add_smul]
  | monomial n b => simp [aeval_monomial, hpow, smul_smul, mul_comm]

end Normed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [FiniteDimensional 𝕜 E] {p : (E →L[𝕜] E) → Prop} [ContinuousFunctionalCalculus 𝕜 (E →L[𝕜] E) p]

/-- In finite dimension, `cfc f a` acts on an eigenvector of `a` with eigenvalue `c` as
multiplication by `f c`. -/
theorem cfc_apply_of_apply_eq_smul (f : 𝕜 → 𝕜) (a : E →L[𝕜] E) {c : 𝕜} {x : E}
    (hx : a x = c • x) (ha : p a := by cfc_tac) : cfc f a x = f c • x := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  obtain ⟨q, hq, hqf⟩ := cfc_eq_aeval_of_finite_spectrum f a a.finite_spectrum ha
  rw [hq, aeval_apply_of_apply_eq_smul a q hx,
    show q.eval c = f c from hqf (mem_spectrum_of_apply_eq_smul hx h0)]

end ContinuousLinearMap
