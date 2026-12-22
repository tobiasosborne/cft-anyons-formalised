/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.InnerProductFamily
public import CftAnyons.Results.Limits.ObservableLimit
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Hilbert direct limits

A sequence of linear isometries `V k : K k → K (k + 1)` between complex inner product spaces has a
Hilbert direct limit: a Hilbert space `G` with compatible isometries `j k : K k → G` whose ranges
have a dense union. It is unique up to a unique unitary. The space is the completion of Mathlib's
algebraic `DirectLimit`, with the inner product computed at a common stage.

## Main results

* `CftAnyons.exists_hilbertDirectLimit`: existence, in the universe of the stages.
* `CftAnyons.existsUnique_hilbertDirectLimit_equiv`: uniqueness.
-/

@[expose] public section

open scoped InnerProductSpace
open UniformSpace

universe u

namespace CftAnyons

section Transition

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1))

/-- The composition of the isometries `V i, …, V (l - 1)`. -/
private def transition (i l : ℕ) (h : i ≤ l) : K i →ₗᵢ[ℂ] K l :=
  Nat.leRec (motive := fun l _ ↦ K i →ₗᵢ[ℂ] K l) LinearIsometry.id (fun l _ f ↦ (V l).comp f) h

private theorem transition_self (i : ℕ) (x : K i) : transition V i i le_rfl x = x := by
  simp [transition]

private theorem transition_succ {i l : ℕ} (h : i ≤ l) (x : K i) :
    transition V i (l + 1) (h.trans l.le_succ) x = V l (transition V i l h x) := by
  simp [transition, Nat.leRec_succ _ _ h]

private instance : DirectedSystem K (transition V · · ·) where
  map_self := transition_self V
  map_map m l i hil hlm x := by
    induction m, hlm using Nat.le_induction with
    | base => exact transition_self V _ _
    | succ m hlm ih => rw [transition_succ V hlm, transition_succ V (hil.trans hlm), ih]

/-- Compatible isometries absorb the transition maps. -/
private theorem apply_transition {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {j : ∀ k, K k →ₗᵢ[ℂ] G} (hj : ∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ) {k m : ℕ} (h : k ≤ m)
    (ψ : K k) : j m (transition V k m h ψ) = j k ψ := by
  induction m, h using Nat.le_induction with
  | base => rw [transition_self]
  | succ m h ih => rw [transition_succ V h, hj, ih]

/-- The inner product of the algebraic direct limit, computed at a common stage. -/
private noncomputable abbrev directLimitCore :
    InnerProductSpace.Core ℂ (DirectLimit K (transition V)) where
  inner := DirectLimit.lift₂ _ _ (fun _ x y ↦ ⟪x, y⟫_ℂ) fun i l h x y ↦
    ((transition V i l h).inner_map_map x y).symm
  conj_inner_symm := DirectLimit.induction₂ _ fun i x y ↦ by
    simp only [DirectLimit.lift₂_def, inner_conj_symm]
  re_inner_nonneg := DirectLimit.induction _ fun i x ↦ by
    simpa only [DirectLimit.lift₂_def] using inner_self_nonneg (𝕜 := ℂ) (x := x)
  add_left := DirectLimit.induction₃ _ fun i x y z ↦ by
    simp only [DirectLimit.add_def, DirectLimit.lift₂_def, inner_add_left]
  smul_left x y r := by
    induction x, y using DirectLimit.induction₂ with
    | ih i x y => simp only [DirectLimit.smul_def, DirectLimit.lift₂_def, inner_smul_left]
  definite := DirectLimit.induction _ fun i x h ↦ by
    simp only [DirectLimit.lift₂_def, inner_self_eq_zero] at h
    rw [h, ← DirectLimit.zero_def]

end Transition

/-- Linear isometries `V k : K k → K (k + 1)` between complex inner product spaces have a Hilbert
direct limit in the universe of the stages: a complex Hilbert space with compatible isometries `j k`
whose ranges have a dense union. The stages need not be complete.
`module: hilbert-direct-limit.exists` -/
theorem exists_hilbertDirectLimit {K : ℕ → Type u} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1)) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, K k →ₗᵢ[ℂ] G), (∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ) ∧
        Dense (⋃ k, Set.range (j k)) := by
  let E := DirectLimit K (transition V)
  let : NormedAddCommGroup E := (directLimitCore V).toNormedAddCommGroup
  let : InnerProductSpace ℂ E := .ofCore (directLimitCore V).toCore
  let e (k : ℕ) : K k →ₗᵢ[ℂ] E := LinearMap.isometryOfInner
    { toFun x := ⟦⟨k, x⟩⟧
      map_add' _ _ := (DirectLimit.add_def ..).symm
      map_smul' _ _ := (DirectLimit.smul_def ..).symm }
    fun _ _ ↦ DirectLimit.lift₂_def ..
  have he (k : ℕ) (ψ : K k) : e (k + 1) (V k ψ) = e k ψ := by
    have h := DirectLimit.mk_apply (f := transition V) k (k + 1) ψ k.le_succ
    rwa [transition_succ V le_rfl, transition_self] at h
  refine ⟨Completion E, inferInstance, inferInstance, inferInstance,
    fun k ↦ Completion.toComplₗᵢ.comp (e k),
    fun k ψ ↦ congrArg ((↑) : E → Completion E) (he k ψ), ?_⟩
  refine (Completion.denseRange_coe (α := E)).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, ψ, rfl⟩ := DirectLimit.exists_eq_mk _ x
  exact Set.mem_iUnion.2 ⟨k, ψ, rfl⟩

section Unique

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1)}
  {G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
  {j : ∀ k, K k →ₗᵢ[ℂ] G} {j' : ∀ k, K k →ₗᵢ[ℂ] G'}

private theorem inner_apply_eq (hj : ∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ)
    (hj' : ∀ k (ψ : K k), j' (k + 1) (V k ψ) = j' k ψ) (x y : Σ k, K k) :
    ⟪j' x.1 x.2, j' y.1 y.2⟫_ℂ = ⟪j x.1 x.2, j y.1 y.2⟫_ℂ := by
  have hx := le_max_left x.1 y.1
  have hy := le_max_right x.1 y.1
  rw [← apply_transition V hj hx, ← apply_transition V hj hy, ← apply_transition V hj' hx,
    ← apply_transition V hj' hy, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]

private theorem exists_linearIsometry [CompleteSpace G']
    (hj : ∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ) (hdense : Dense (⋃ k, Set.range (j k)))
    (hj' : ∀ k (ψ : K k), j' (k + 1) (V k ψ) = j' k ψ) :
    ∃ U : G →ₗᵢ[ℂ] G', ∀ k (ψ : K k), U (j k ψ) = j' k ψ := by
  obtain ⟨U, hU⟩ := exists_linearIsometry_of_inner_eq (𝕜 := ℂ) (fun x : Σ k, K k ↦ j x.1 x.2)
    (fun x ↦ j' x.1 x.2)
    (hdense.mono (Set.iUnion_subset fun k ↦ Set.range_subset_iff.2 fun ψ ↦
      Submodule.subset_span ⟨⟨k, ψ⟩, rfl⟩))
    (inner_apply_eq hj hj')
  exact ⟨U, fun k ψ ↦ hU ⟨k, ψ⟩⟩

end Unique

/-- Two Hilbert spaces with compatible isometries from the stages whose ranges have a dense union
are related by exactly one unitary that intertwines the isometries.
`module: hilbert-direct-limit.unique` -/
theorem existsUnique_hilbertDirectLimit_equiv {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)]
    [∀ k, InnerProductSpace ℂ (K k)] (V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1))
    {G G' : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [CompleteSpace G']
    (j : ∀ k, K k →ₗᵢ[ℂ] G) (hj : ∀ k (ψ : K k), j (k + 1) (V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k)))
    (j' : ∀ k, K k →ₗᵢ[ℂ] G') (hj' : ∀ k (ψ : K k), j' (k + 1) (V k ψ) = j' k ψ)
    (hdense' : Dense (⋃ k, Set.range (j' k))) :
    ∃! U : G ≃ₗᵢ[ℂ] G', ∀ k (ψ : K k), U (j k ψ) = j' k ψ := by
  obtain ⟨U, hU⟩ := exists_linearIsometry hj hdense hj'
  have hsurj : Function.Surjective U := by
    rw [← Set.range_eq_univ, ← U.isometry.isClosedEmbedding.isClosed_range.closure_eq]
    refine (hdense'.mono (Set.iUnion_subset fun k ↦ ?_)).closure_eq
    rintro _ ⟨ψ, rfl⟩
    exact ⟨j k ψ, hU k ψ⟩
  refine ⟨.ofSurjective U hsurj, hU, fun W hW ↦ LinearIsometryEquiv.ext fun x ↦ ?_⟩
  refine congrFun (Continuous.ext_on hdense W.continuous U.continuous ?_) x
  intro y hy
  obtain ⟨k, ψ, rfl⟩ := Set.mem_iUnion.1 hy
  exact (hW k ψ).trans (hU k ψ).symm

/-- Every observable tower is represented on a Hilbert direct limit of its stages, which
`exists_hilbertDirectLimit` supplies. -/
example {K : ℕ → Type u} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, CompleteSpace (K k)] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    [CompleteSpace 𝓗] {T : StageTower K 𝓗} (O : T.Observables) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℂ G) (_ : CompleteSpace G)
      (j : ∀ k, K k →ₗᵢ[ℂ] G) (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)),
      Dense (⋃ k, Set.range (j k)) ∧ (∀ k (ψ : K k), j (k + 1) (T.V k ψ) = j k ψ) ∧
        (∀ k a (ψ : K k), σ k a (j k ψ) = j k (O.π k a ψ)) ∧
          ∀ k a, σ (k + 1) (O.α k a) = σ k a := by
  obtain ⟨G, _, _, _, j, hj, hdense⟩ := exists_hilbertDirectLimit T.V
  obtain ⟨σ, hσ, hα⟩ := O.exists_limitRep j hj hdense
  exact ⟨G, _, _, inferInstance, j, σ, hdense, hj, hσ, hα⟩

end CftAnyons
