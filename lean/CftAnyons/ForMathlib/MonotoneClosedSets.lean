/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Bases

/-! # Increasing families of closed sets in a second countable space -/

@[expose] public section

open Set TopologicalSpace

/-- In a second countable space an increasing family of closed sets, indexed by a linear order, is
continuous from the right at all but countably many indices. -/
theorem Monotone.countable_setOf_ne_iInter_Ioi {α Y : Type*} [LinearOrder α] [TopologicalSpace Y]
    [SecondCountableTopology Y] {F : α → Set Y} (hF : Monotone F) (hc : ∀ t, IsClosed (F t)) :
    {t | F t ≠ ⋂ u ∈ Ioi t, F u}.Countable := by
  have key (t : {t | F t ≠ ⋂ u ∈ Ioi t, F u}) :
      ∃ G ∈ countableBasis Y, Disjoint G (F t) ∧ ∀ u > t.1, (G ∩ F u).Nonempty := by
    obtain ⟨z, hz, hzt⟩ := not_subset.mp fun h ↦
      t.2 (Subset.antisymm (subset_iInter₂ fun _ hu ↦ hF (le_of_lt hu)) h)
    obtain ⟨G, hG, hzG, hGt⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open
      (mem_compl hzt) (hc t).isOpen_compl
    exact ⟨G, hG, subset_compl_iff_disjoint_right.mp hGt,
      fun u hu ↦ ⟨z, hzG, mem_iInter₂.mp hz u hu⟩⟩
  choose G hG hdisj hmeet using key
  have hne {t t' : {t | F t ≠ ⋂ u ∈ Ioi t, F u}} (h : t < t') : G t ≠ G t' := fun he ↦
    (hmeet t t' h).ne_empty (he ▸ (hdisj t').inter_eq)
  have := (countable_countableBasis Y).to_subtype
  refine countable_coe_iff.mp (Function.Injective.countable (β := countableBasis Y)
    (f := fun t ↦ ⟨G t, hG t⟩) fun t t' h ↦ ?_)
  by_contra hn
  have he : G t = G t' := congrArg Subtype.val h
  exact (lt_or_gt_of_ne hn).elim (fun h ↦ hne h he) (fun h ↦ hne h he.symm)
