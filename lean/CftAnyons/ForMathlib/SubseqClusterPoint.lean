/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences

/-! # A subsequence along which every cluster point is a limit

In a second countable space every sequence of nonempty sets has a subsequence along which every
point that the sets approach infinitely often is the limit of a sequence of points of the sets. One
subsequence serves countably many sequences of sets. No compactness of the space is needed: for
every basic open set the subsequence is chosen such that almost all or almost none of the sets meet
it.
-/

@[expose] public section

open Filter Set
open scoped Topology

/-- For countably many sequences of propositions there is one subsequence along which each of them
is eventually true or eventually false. -/
theorem exists_strictMono_forall_eventually_or_eventually_not {κ : Type*} [Countable κ]
    (p : κ → ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, (∀ᶠ n in atTop, p k (φ n)) ∨ ∀ᶠ n in atTop, ¬p k (φ n) := by
  classical
  obtain ⟨a, φ, hφ, ha⟩ := SeqCompactSpace.tendsto_subseq fun n k ↦ decide (p k n)
  refine ⟨φ, hφ, fun k ↦ ?_⟩
  have hk := tendsto_pi_nhds.mp ha k
  rw [nhds_discrete, tendsto_pure] at hk
  cases h : a k
  · exact .inr (hk.mono fun n hn ↦ by simpa [h] using hn)
  · exact .inl (hk.mono fun n hn ↦ by simpa [h] using hn)

/-- If nonempty sets `A n` eventually meet every neighbourhood of `x`, then some points `y n ∈ A n`
tend to `x`. -/
theorem exists_forall_mem_tendsto_of_eventually_inter_nonempty {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {A : ℕ → Set X} (hA : ∀ n, (A n).Nonempty) {x : X}
    (h : ∀ U ∈ 𝓝 x, ∀ᶠ n in atTop, (A n ∩ U).Nonempty) :
    ∃ y : ℕ → X, (∀ n, y n ∈ A n) ∧ Tendsto y atTop (𝓝 x) := by
  classical
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  let r (n : ℕ) : ℕ := Nat.findGreatest (fun r ↦ (A n ∩ V r).Nonempty) n
  have hy (n : ℕ) : ∃ y ∈ A n, (A n ∩ V (r n)).Nonempty → y ∈ V (r n) := by
    by_cases hn : (A n ∩ V (r n)).Nonempty
    · exact ⟨hn.some, hn.some_mem.1, fun _ ↦ hn.some_mem.2⟩
    · exact ⟨(hA n).some, (hA n).some_mem, fun h ↦ (hn h).elim⟩
  choose y hyA hyV using hy
  refine ⟨y, hyA, hV.toHasBasis.tendsto_right_iff.mpr fun m _ ↦ ?_⟩
  filter_upwards [h _ (hV.mem m), eventually_ge_atTop m] with n hn hmn
  exact hV.antitone (Nat.le_findGreatest hmn hn)
    (hyV n (Nat.findGreatest_spec (P := fun r ↦ (A n ∩ V r).Nonempty) hmn hn))

/-- For countably many sequences `A k` of nonempty sets in a second countable space there is one
subsequence `φ` such that every point `x` whose neighbourhoods meet `A k (φ n)` for infinitely many
`n` is the limit of points `y n ∈ A k (φ n)`. -/
theorem exists_strictMono_forall_frequently_exists_tendsto {X κ : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [Countable κ] {A : κ → ℕ → Set X}
    (hA : ∀ k n, (A k n).Nonempty) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ (k : κ) (x : X),
      (∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, (A k (φ n) ∩ U).Nonempty) →
        ∃ y : ℕ → X, (∀ n, y n ∈ A k (φ n)) ∧ Tendsto y atTop (𝓝 x) := by
  have hc := TopologicalSpace.countable_countableBasis X
  have := hc.to_subtype
  obtain ⟨φ, hφ, h⟩ := exists_strictMono_forall_eventually_or_eventually_not
    fun (q : κ × TopologicalSpace.countableBasis X) n ↦ (A q.1 n ∩ q.2).Nonempty
  refine ⟨φ, hφ, fun k x hx ↦
    exists_forall_mem_tendsto_of_eventually_inter_nonempty (fun n ↦ hA k (φ n)) fun U hU ↦ ?_⟩
  obtain ⟨V, hV, hxV, hVU⟩ :=
    (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hU
  have hVx := (TopologicalSpace.isOpen_of_mem_countableBasis hV).mem_nhds hxV
  exact ((h (k, ⟨V, hV⟩)).resolve_right (hx V hVx)).mono
    fun n hn ↦ hn.mono (inter_subset_inter_right _ hVU)
