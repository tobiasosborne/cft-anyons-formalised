/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.BinRun
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.NaturalFamily

/-! # Layers of unitary natural families on runs of groups of sites

The lifts of the gates of a circuit form such layers, and their product acts as the circuit does
wherever each lift acts as its gate. -/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

namespace CategoryTheory.Center

/-- Layers of unitary natural families on runs of groups of `s` sites on a ring of `m` groups: at
most `depth` layers, disjoint runs inside a layer, at most `width` groups per run. An entry is
(first group, number of groups, family). `db: arc-unitary-layers` -/
def ArcUnitaryLayers {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (m s : ℕ) {M : ℕ} [NeZero m]
    [NeZero M] (depth width : ℕ)
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))) : Prop :=
  layers.length ≤ depth ∧
  (∀ E ∈ layers, E.Pairwise (fun g g' ↦
    Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1))) ∧
  ∀ E ∈ layers, ∀ g ∈ E, g.2.1 ≤ width ∧ g.2.2 ∈ unitary (naturalFamilyAlgebra C Y M) ∧
    ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
      g.2.2 ∈ arcSubalgebra Y Y' h ((s * g.1.val : ℕ) : ZMod M)

section Gates

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] {Y : C} {m s M depth width : ℕ} [NeZero m]
  {β E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {b : HilbertBasis (ZMod m → β) ℂ E}

/-- Lifts of the gates of a circuit, gate by gate, are layers of arc unitaries. A gate longer than
the ring is a gate on the whole ring. `db: arc-unitary-layers` -/
theorem ArcUnitaryLayers.of_gates (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] [NeZero M]
    {W : BinGate b width → naturalFamilyAlgebra C Y M}
    (hW : ∀ G, W G ∈ unitary (naturalFamilyAlgebra C Y M))
    (hWa : ∀ G, ∃ h : s * min G.size m + (M - s * min G.size m) = M,
      W G ∈ arcSubalgebra Y Y' h ((s * G.start.val : ℕ) : ZMod M))
    {Ls : List (List (BinGate b width))} (hdepth : Ls.length ≤ depth)
    (hdisj : ∀ L ∈ Ls, L.Pairwise fun G G' ↦
      Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) :
    ArcUnitaryLayers Y Y' m s depth width
      (Ls.map (List.map fun G ↦ (G.start, min G.size m, W G))) := by
  refine ⟨by simpa using hdepth, ?_, ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro L hL
    refine List.pairwise_map.2 ((hdisj L hL).imp fun {G G'} hd ↦ ?_)
    simpa only [cyclicArc_min] using hd
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun L _ G _ ↦ ⟨(min_le_left _ _).trans G.size_le, hW G, hWa G⟩

omit [CompleteSpace E] [CompleteSpace K] in
/-- Intertwining relations multiply. -/
private theorem mul_comp_eq_comp_mul {V : E →L[ℂ] K} {P Q : K →L[ℂ] K} {A B : E →L[ℂ] E}
    (hA : P ∘L V = V ∘L A) (hB : Q ∘L V = V ∘L B) : (P * Q) ∘L V = V ∘L (A * B) :=
  ContinuousLinearMap.ext fun x ↦
    (congrArg P (DFunLike.congr_fun hB x)).trans (DFunLike.congr_fun hA (B x))

/-- If a map intertwines every gate with its lift in a representation, it intertwines the product of
the layers with the product of the lifted layers. `db: arc-unitary-layers` -/
theorem prod_layers_comp (π : naturalFamilyAlgebra C Y M →⋆ₐ[ℂ] (K →L[ℂ] K))
    {W : BinGate b width → naturalFamilyAlgebra C Y M} {V : E →L[ℂ] K}
    (h : ∀ G, π (W G) ∘L V = V ∘L G.op) (Ls : List (List (BinGate b width))) :
    π ((Ls.map (List.map fun G ↦ (G.start, min G.size m, W G))).map
        (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L V =
      V ∘L (Ls.map fun L ↦ (L.map BinGate.op).prod).reverse.prod := by
  have hL (L : List (BinGate b width)) :
      π ((L.map fun G ↦ (G.start, min G.size m, W G)).map (fun g ↦ g.2.2)).prod ∘L V =
        V ∘L (L.map BinGate.op).prod := by
    induction L with
    | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
    | cons G L ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      exact mul_comp_eq_comp_mul (h G) ih
  induction Ls with
  | nil => simp only [List.map_nil, List.reverse_nil, List.prod_nil, map_one]; rfl
  | cons L Ls ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, map_mul]
    exact mul_comp_eq_comp_mul ih (hL L)

end Gates

end CategoryTheory.Center
