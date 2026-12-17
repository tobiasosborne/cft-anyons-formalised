/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Results.Fusion.LieProduct
import CftAnyons.ForMathlib.ExpListSum
import CftAnyons.ForMathlib.GreedyColoring

/-! # Layers of disjoint arcs and the local factorisation of the heat

For `k ≥ 1`, the arcs of `k` cells on a nonempty ring split into `2 * k - 1` layers of disjoint
arcs. If the terms of a sum over the sites commute when their arcs are disjoint, the exponential of
the sum is a limit of powers of a product of layers.
-/

@[expose] public section

open Filter NormedSpace Topology

namespace CftAnyons

/-- Arcs of `k` cells that meet start at most `k - 1` cells apart, in one of the two directions. -/
private theorem mem_of_not_disjoint_cyclicArc {M k : ℕ} [NeZero M] {i j : ZMod M}
    (hij : i ≠ j) (h : ¬ Disjoint (cyclicArc M k i) (cyclicArc M k j)) :
    j ∈ (Finset.Ico 1 k).image (fun d : ℕ ↦ i + (d : ZMod M)) ∪
      (Finset.Ico 1 k).image (fun d : ℕ ↦ i - (d : ZMod M)) := by
  simp only [Finset.not_disjoint_iff, mem_cyclicArc] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := h
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  have hne : a ≠ b := by
    rintro rfl
    exact hij (add_right_cancel hab).symm
  have hj : j = i + a - b := eq_sub_of_add_eq hab
  rcases hne.lt_or_gt with hlt | hlt
  · exact .inr ⟨b - a, by lia, by rw [Nat.cast_sub hlt.le, hj]; ring⟩
  · exact .inl ⟨a - b, by lia, by rw [Nat.cast_sub hlt.le, hj]; ring⟩

/-- On a ring the arcs of `k ≥ 1` cells have a colouring with `2 * k - 1` colours in which different
arcs of one colour are disjoint. The module states it for `M > 2 * k`, which is not needed.
`module: layered-heat.layers` -/
theorem exists_layers_cyclicArc (M k : ℕ) [NeZero M] (hk : 1 ≤ k) :
    ∃ c : ZMod M → Fin (2 * k - 1), ∀ i j, i ≠ j → c i = c j →
      Disjoint (cyclicArc M k i) (cyclicArc M k j) := by
  classical
  let G : SimpleGraph (ZMod M) :=
    { Adj := fun i j ↦ i ≠ j ∧ ¬ Disjoint (cyclicArc M k i) (cyclicArc M k j)
      symm := ⟨fun i j h ↦ ⟨h.1.symm, fun h' ↦ h.2 h'.symm⟩⟩
      loopless := ⟨fun i h ↦ h.1 rfl⟩ }
  have hdeg (i : ZMod M) : G.degree i < 2 * k - 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset i ⊆ (Finset.Ico 1 k).image (fun d : ℕ ↦ i + (d : ZMod M)) ∪
        (Finset.Ico 1 k).image (fun d : ℕ ↦ i - (d : ZMod M)) := fun j hj ↦ by
      have hG : G.Adj i j := by simpa using hj
      exact mem_of_not_disjoint_cyclicArc hG.1 hG.2
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le))
    rw [Nat.card_Ico] at hcard
    lia
  obtain ⟨c⟩ := G.colorable_of_forall_degree_lt hdeg
  refine ⟨c, fun i j hij hc ↦ ?_⟩
  by_contra h
  exact c.valid (show G.Adj i j from ⟨hij, h⟩) hc

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- If terms indexed by the sites of a ring commute when their arcs are disjoint, the powers of the
product over the layers of their exponentials at step `1 / q` converge to the exponential of the
sum. Within a layer the order of the factors is arbitrary.
`module: layered-heat.factorisation` -/
theorem tendsto_layered_exp_pow {M k p : ℕ} [NeZero M] (c : ZMod M → Fin p)
    (hc : ∀ i j, i ≠ j → c i = c j → Disjoint (cyclicArc M k i) (cyclicArc M k j))
    (X : ZMod M → A)
    (hX : ∀ i j, Disjoint (cyclicArc M k i) (cyclicArc M k j) → Commute (X i) (X j))
    (l : Fin p → List (ZMod M)) (hl : ∀ r, (l r).Nodup ∧ ∀ j, j ∈ l r ↔ c j = r) :
    Tendsto
      (fun q : ℕ ↦ (List.ofFn fun r ↦ ((l r).map fun j ↦ exp ((q : ℂ)⁻¹ • X j)).prod).prod ^ q)
      atTop (𝓝 (exp (∑ j, X j))) := by
  classical
  have hlayer (z : ℂ) (r : Fin p) :
      ((l r).map fun j ↦ exp (z • X j)).prod = exp (z • ((l r).map X).sum) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [List.smul_sum, List.map_map, exp_list_sum_of_pairwise_commute, List.map_map]
    · rfl
    · refine List.pairwise_map.2 ((hl r).1.imp_of_mem fun {i j} hi hj hij ↦ ?_)
      have hcol : c i = c j := (((hl r).2 i).1 hi).trans (((hl r).2 j).1 hj).symm
      exact ((hX i j (hc i j hij hcol)).smul_left z).smul_right z
  have hsum : ∑ r, ((l r).map X).sum = ∑ j, X j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := c)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← List.sum_toFinset X (hl r).1]
    congr 1
    ext j
    simp [(hl r).2 j]
  simp only [hlayer, ← hsum]
  exact tendsto_listProd_exp_pow fun r ↦ ((l r).map X).sum

end CftAnyons
