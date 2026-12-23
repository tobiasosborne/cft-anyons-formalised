/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # A von Neumann subalgebra with the same real vectors is the whole algebra

Let `N ≤ M` be von Neumann algebras and let `Ω` be cyclic for the commutant of `M`. For `c` in the
commutant of `N` and `a`, `b` in the commutant of `M`, the identity `⟪b Ω, c a v⟫ = ⟪b v, c a Ω⟫`
holds for `v = y Ω` with `y` self-adjoint in `N`. It is closed in `v`, so it passes to `v = x Ω`
with `x` self-adjoint in `M`. Hence `x` commutes with `c`, and `x` is in the bicommutant of `N`.
-/

@[expose] public section

namespace CftAnyons

open ComplexStarModule
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Operators in the commutant of `S` commute with those of `S`, on vectors. -/
private lemma apply_comm {S : VonNeumannAlgebra H} {a y : H →L[ℂ] H} (ha : a ∈ S.commutant)
    (hy : y ∈ S) (v : H) : a (y v) = y (a v) :=
  (congr($(VonNeumannAlgebra.mem_commutant_iff.1 ha y hy) v)).symm

/-- A self-adjoint operator moves across the inner product. -/
private lemma inner_apply_comm {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) (u v : H) :
    ⟪x u, v⟫_ℂ = ⟪u, x v⟫_ℂ :=
  hx.isSymmetric u v

/-- The step from real vectors to operators: a self-adjoint `x ∈ M` whose vector `x Ω` is a limit of
vectors `y Ω` with `y` self-adjoint in `N` commutes with the commutant of `N`. -/
private lemma commute_of_apply_mem_closure {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {Ω : H} (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M.commutant : Set (H →L[ℂ] H))))
    {x c : H →L[ℂ] H} (hxM : x ∈ M) (hx : IsSelfAdjoint x)
    (h : x Ω ∈ closure ((fun T : H →L[ℂ] H ↦ T Ω) '' {y | y ∈ N ∧ IsSelfAdjoint y}))
    (hc : c ∈ N.commutant) : c * x = x * c := by
  have key : ∀ a ∈ M.commutant, ∀ b ∈ M.commutant,
      ⟪b Ω, c (a (x Ω))⟫_ℂ = ⟪b (x Ω), c (a Ω)⟫_ℂ := by
    intro a ha b hb
    refine closure_minimal (t := {v | ⟪b Ω, c (a v)⟫_ℂ = ⟪b v, c (a Ω)⟫_ℂ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) h
    rintro _ ⟨y, ⟨hyN, hy⟩, rfl⟩
    change ⟪b Ω, c (a (y Ω))⟫_ℂ = ⟪b (y Ω), c (a Ω)⟫_ℂ
    rw [apply_comm ha (hNM hyN), apply_comm hc hyN, apply_comm hb (hNM hyN), inner_apply_comm hy]
  refine ContinuousLinearMap.coeFn_injective
    (Continuous.ext_on hΩ (c * x).continuous (x * c).continuous ?_)
  rintro _ ⟨a, ha, rfl⟩
  refine hΩ.eq_of_inner_right ℂ ?_
  rintro _ ⟨b, hb, rfl⟩
  change ⟪b Ω, c (x (a Ω))⟫_ℂ = ⟪b Ω, x (c (a Ω))⟫_ℂ
  rw [← apply_comm ha hxM, key a ha b hb, apply_comm hb hxM, inner_apply_comm hx]

/-- Let `N ≤ M` and let `Ω` be cyclic for the commutant of `M`. If every vector `x Ω` with `x`
self-adjoint in `M` is a limit of vectors `y Ω` with `y` self-adjoint in `N`, then `N = M`.
`module: commutant-from-real-vectors.main` -/
theorem VonNeumannAlgebra.eq_of_forall_apply_mem_closure {N M : VonNeumannAlgebra H} (hNM : N ≤ M)
    {Ω : H} (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M.commutant : Set (H →L[ℂ] H))))
    (h : ∀ x ∈ M, IsSelfAdjoint x →
      x Ω ∈ closure ((fun T : H →L[ℂ] H ↦ T Ω) '' {y | y ∈ N ∧ IsSelfAdjoint y})) : N = M := by
  have hsa : ∀ x ∈ M, IsSelfAdjoint x → x ∈ N := fun x hxM hx ↦ by
    rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    exact fun c hc ↦ commute_of_apply_mem_closure hNM hΩ hxM hx (h x hxM hx) hc
  refine le_antisymm hNM fun x hx ↦ ?_
  have hx' : star x ∈ M := star_mem hx
  have hre : (ℜ x : H →L[ℂ] H) ∈ M := by
    rw [realPart_apply_coe]
    exact M.toStarSubalgebra.smul_mem (add_mem hx hx') ((2⁻¹ : ℝ) : ℂ)
  have him : (ℑ x : H →L[ℂ] H) ∈ M := by
    rw [imaginaryPart_apply_coe]
    exact M.toStarSubalgebra.smul_mem
      (M.toStarSubalgebra.smul_mem (sub_mem hx hx') ((2⁻¹ : ℝ) : ℂ)) (-Complex.I)
  rw [← realPart_add_I_smul_imaginaryPart x]
  exact add_mem (hsa _ hre (ℜ x).2)
    (N.toStarSubalgebra.smul_mem (hsa _ him (ℑ x).2) Complex.I)

end CftAnyons
