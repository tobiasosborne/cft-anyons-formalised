/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic

/-!
# Continuous multilinear maps on sets of dense span

A continuous multilinear map in finitely many variables takes values in a closed submodule if it
does so on a product of sets of dense span.
-/

@[expose] public section

/-- A continuous multilinear map takes values in a closed submodule if it does so on a product of
sets of dense span. -/
theorem ContinuousMultilinearMap.mem_of_dense_span {R ι N : Type*} {M : ι → Type*} [Finite ι]
    [Semiring R] [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, TopologicalSpace (M i)]
    [AddCommMonoid N] [Module R N] [TopologicalSpace N] (f : ContinuousMultilinearMap R M N)
    {s : ∀ i, Set (M i)} (hs : ∀ i, Dense (Submodule.span R (s i) : Set (M i)))
    {P : Submodule R N} (hP : IsClosed (P : Set N)) (h : ∀ x, (∀ i, x i ∈ s i) → f x ∈ P)
    (x : ∀ i, M i) : f x ∈ P := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ (F : Finset ι) (x : ∀ i, M i), (∀ i ∉ F, x i ∈ s i) → f x ∈ P from
    key Finset.univ x fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun x hx ↦ h x fun i ↦ hx i (Finset.notMem_empty i)
  | insert j F _ ih =>
    intro x hx
    let g := f.toContinuousLinearMap x j
    have hg : Submodule.span R (s j) ≤ P.comap g.toLinearMap := by
      refine Submodule.span_le.2 fun t ht ↦ ih (Function.update x j t) fun i hi ↦ ?_
      obtain rfl | hij := eq_or_ne i j
      · simpa using ht
      · simpa [hij] using hx i (by simp [hij, hi])
    have hx' : g (x j) ∈ P := closure_minimal hg (hP.preimage g.continuous) (hs j (x j))
    simpa [g] using hx'
