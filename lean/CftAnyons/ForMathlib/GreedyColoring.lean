/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Greedy colouring of a finite graph -/

@[expose] public section

namespace SimpleGraph

/-- A finite graph in which every vertex has fewer than `n` neighbours has a colouring with `n`
colours. `module: layered-heat.layers` -/
theorem colorable_of_forall_degree_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (h : ∀ v, G.degree v < n) : G.Colorable n := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact .of_isEmpty n
  have hn : 0 < n := (Nat.zero_le _).trans_lt (h v₀)
  suffices H : ∀ s : Finset V, ∃ c : V → Fin n, ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → c i ≠ c j by
    obtain ⟨c, hc⟩ := H Finset.univ
    exact ⟨Coloring.mk c fun {i j} ↦ hc i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ⟨0, hn⟩, by simp⟩
  | insert v s hv ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ (G.neighborFinset v).image c := by
      by_contra! hall
      have := (Finset.card_le_card fun a (_ : a ∈ Finset.univ) ↦ hall a).trans
        Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at this
      exact (h v).not_ge this
    simp only [Finset.mem_image, mem_neighborFinset, not_exists, not_and] at ha
    refine ⟨Function.update c v a, fun i hi j hj hij ↦ ?_⟩
    rcases eq_or_ne i v with rfl | hiv
    · rw [Function.update_self, Function.update_of_ne hij.ne']
      exact Ne.symm (ha j hij)
    rcases eq_or_ne j v with rfl | hjv
    · rw [Function.update_self, Function.update_of_ne hiv]
      exact ha i hij.symm
    rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
    exact hc i (Finset.mem_of_mem_insert_of_ne hi hiv) j (Finset.mem_of_mem_insert_of_ne hj hjv) hij

end SimpleGraph
