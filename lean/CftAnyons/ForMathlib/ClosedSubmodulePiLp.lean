/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import CftAnyons.ForMathlib.ClosedRealSubspace

/-!
# Closed real subspaces of a finite Hilbert direct sum, component by component

A closed real subspace `K` of a complex Hilbert space `h` gives the closed real subspace `K.piLp ι`
of the Hilbert direct sum of copies of `h`. Intersection, closed sum, multiplication by `i` and the
real orthogonal complement act component by component.
-/

@[expose] public section

open scoped ClosedSubmodule

namespace ClosedSubmodule

/-- The vectors of the Hilbert direct sum of copies of `h` indexed by `ι` whose components all lie
in the closed real subspace `K`. -/
def piLp (ι : Type*) [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (K : ClosedSubmodule ℝ h) : ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ h) where
  carrier := {x | ∀ i, x i ∈ K}
  add_mem' hx hy i := K.add_mem (hx i) (hy i)
  zero_mem' _ := K.zero_mem
  smul_mem' r _ hx i := K.smul_mem r (hx i)
  isClosed' := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ K.isClosed.preimage (PiLp.continuous_apply 2 _ i)

/-- A vector lies in `K.piLp ι` if and only if its components lie in `K`. -/
@[simp]
theorem mem_piLp {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    {K : ClosedSubmodule ℝ h} {x : PiLp 2 fun _ : ι ↦ h} : x ∈ K.piLp ι ↔ ∀ i, x i ∈ K :=
  Iff.rfl

variable {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  {K L : ClosedSubmodule ℝ h}

/-- The space `K.piLp ι` grows with `K`. -/
theorem piLp_mono (hKL : K ≤ L) : K.piLp ι ≤ L.piLp ι :=
  fun _ hx i ↦ hKL (hx i)

/-- The copies of the zero space form the zero space. -/
@[simp]
theorem piLp_bot : (⊥ : ClosedSubmodule ℝ h).piLp ι = ⊥ := by
  ext x
  exact ⟨fun hx ↦ mem_bot.mpr (PiLp.ext fun i ↦ mem_bot.mp (hx i)),
    fun hx i ↦ by rw [mem_bot.mp hx]; exact zero_mem _⟩

/-- The copies of the whole space form the whole space. -/
@[simp]
theorem piLp_top : (⊤ : ClosedSubmodule ℝ h).piLp ι = ⊤ :=
  eq_top_iff.mpr fun _ _ _ ↦ mem_top

/-- The intersection acts component by component. -/
theorem piLp_inf : (K ⊓ L).piLp ι = K.piLp ι ⊓ L.piLp ι := by
  ext x
  exact forall_and

/-- The multiplication by `i` acts component by component. -/
theorem mulI_piLp : (K.piLp ι).mulI = K.mulI.piLp ι := by
  ext x
  change x ∈ (K.piLp ι).mulI ↔ ∀ i, x i ∈ K.mulI
  simp only [mem_mulI_iff']
  rfl

/-- The real orthogonal complement acts component by component. -/
theorem orthogonal_piLp : (K.piLp ι)ᗮ = Kᗮ.piLp ι := by
  classical
  ext x
  change x ∈ (K.piLp ι)ᗮ ↔ ∀ i, x i ∈ Kᗮ
  simp only [mem_orthogonal_iff_re]
  refine ⟨fun hx i y hy ↦ ?_, fun hx y hy ↦ ?_⟩
  · have h₀ := hx (PiLp.single 2 i y) fun k ↦ by
      by_cases hk : k = i
      · subst hk
        simpa using hy
      · simp [hk]
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at h₀
    simpa using h₀
  · rw [PiLp.inner_apply, Complex.re_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hx i _ (hy i)

/-- The closed sum acts component by component. -/
theorem piLp_sup [CompleteSpace h] : (K ⊔ L).piLp ι = K.piLp ι ⊔ L.piLp ι := by
  rw [← orthogonal_orthogonal_eq ((K ⊔ L).piLp ι), orthogonal_piLp, ← inf_orthogonal, piLp_inf,
    ← orthogonal_piLp, ← orthogonal_piLp, inf_orthogonal, orthogonal_orthogonal_eq]

end ClosedSubmodule
