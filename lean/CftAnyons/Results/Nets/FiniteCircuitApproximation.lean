/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Nets.LocalGateApproximation
public import CftAnyons.Results.Nets.PairStepApproximation
public import CftAnyons.Results.Nets.StrongGateApproximation
public import CftAnyons.Results.Nets.UniformSubspaceCutoff

/-! # Finite-alphabet approximation of local refinement circuits -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

private noncomputable def extendGate {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H →L[ℂ] K) (U : H →L[ℂ] H) : K →L[ℂ] K :=
  e ∘L U ∘L e† + (1 - e ∘L e†)

private theorem extendGate_comp_chart {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H →L[ℂ] K) (he : e† ∘L e = 1) (U : H →L[ℂ] H) :
    extendGate e U ∘L e = e ∘L U := by
  simp only [extendGate, add_comp, sub_comp, comp_assoc, he, one_def, comp_id, id_comp,
    sub_self, add_zero]

private theorem extendGate_mem_unitary {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H →L[ℂ] K) (he : e† ∘L e = 1) (U : H →L[ℂ] H)
    (hu : U ∈ unitary _) : extendGate e U ∈ unitary _ := by
  have hh (A B : H →L[ℂ] H) :
      (e ∘L A ∘L e†) ∘L (e ∘L B ∘L e†) = e ∘L (A ∘L B) ∘L e† := by
    simp only [comp_assoc, ← comp_assoc (e†) e, he, one_def, id_comp]
  have hs (A : H →L[ℂ] H) :
      (e ∘L A ∘L e†)† = e ∘L A† ∘L e† := by simp only [adjoint_comp, adjoint_adjoint, comp_assoc]
  have hmul (A B : H →L[ℂ] H) :
      extendGate e A * extendGate e B = extendGate e (A * B) := by
    let P := e ∘L e†
    let X := e ∘L A ∘L e†
    let Y := e ∘L B ∘L e†
    have hXP : X * P = X := by
      simpa only [X, P, mul_def, one_def, id_comp, comp_id] using hh A 1
    have hPY : P * Y = Y := by
      simpa only [Y, P, mul_def, one_def, id_comp, comp_id] using hh 1 B
    have hPP : P * P = P := by
      simpa only [P, mul_def, one_def, id_comp] using hh 1 1
    have hXY : X * Y = e ∘L (A * B) ∘L e† := hh A B
    change (X + (1 - P)) * (Y + (1 - P)) = _
    simp only [add_mul, mul_add, sub_mul, mul_sub, mul_one, one_mul, hXP, hPY, hPP, hXY,
      sub_self, add_zero, extendGate, P]
    abel
  have hstar : star (extendGate e U) = extendGate e (star U) := by
    simp only [extendGate, star_eq_adjoint, map_add, map_sub, adjoint_one, hs,
      adjoint_comp, adjoint_adjoint]
  have hone : extendGate e (1 : H →L[ℂ] H) = 1 := by
    simp only [extendGate, one_def, id_comp, add_sub_cancel]
  rw [Unitary.mem_iff] at hu ⊢
  simp only [hstar, hmul, hu.1, hu.2, hone, and_self]

private theorem orderedGateProduct {α M : Type*} [Monoid M] (layers : List (List α))
    (f : α → M) :
    (layers.map fun layer ↦ (layer.map f).prod).reverse.prod =
      (layers.reverse.flatten.map f).prod := by
  rw [← List.map_reverse, List.map_flatten, List.prod_flatten, List.map_map]
  rfl

/-- `module: finite-circuit-approximation.approx` -/
theorem exists_spin_circuit_approx {β β' E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] [CompleteSpace E'] [Countable β'] {n m : ℕ} [NeZero n] [NeZero m]
    {hm : m = 2 * n} {depth width : ℕ} {b : HilbertBasis (ZMod n → β) ℂ E}
    {b' : HilbertBasis (ZMod m → β') ℂ E'} (V : BinCircuit n m hm b b' depth width)
    {d : ℕ} (σ : Fin d ↪ β) (e : SpinWords n d →L[ℂ] E)
    (he : ∀ v, e (spinWordBasis n d v) = b (σ ∘ v)) (he1 : e† ∘L e = 1)
    (G : ℕ → Finset β') (hG : Monotone G) (hGβ : ∀ x, ∃ j, x ∈ G j)
    (d' : ℕ → ℕ) (σ' : ∀ j, Fin (d' j) ↪ β') (hσ' : ∀ j, Set.range (σ' j) = G j)
    (e' : ∀ j, SpinWords m (d' j) →L[ℂ] E')
    (he' : ∀ j v, e' j (spinWordBasis m (d' j) v) = b' (σ' j ∘ v))
    (he'1 : ∀ j, (e' j)† ∘L e' j = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m (d' j)) depth width,
      ‖e' j ∘L L.op - V.op ∘L e‖ ≤ ε := by
  classical
  have hex (g : BinGate b' width) :=
    exists_spin_gates_tendsto b' g G hG hGβ d' σ' hσ' e' he' he'1
  choose L hL hlim using hex
  let U (j : ℕ) (g : BinGate b' width) := extendGate (e' j) (L g j).op
  have hU (j : ℕ) (g : BinGate b' width) : U j g ∈ unitary _ :=
    extendGate_mem_unitary _ (he'1 j) _ (L g j).op_mem_unitary
  let T (l : List (BinGate b' width)) := (l.map BinGate.op).prod
  let A (j : ℕ) (l : List (BinGate b' width)) := (l.map (U j)).prod
  let S (j : ℕ) (l : List (BinGate b' width)) := (l.map fun g ↦ (L g j).op).prod
  have hAu (l) (j : ℕ) : A j l ∈ unitary _ := by
    apply Submonoid.list_prod_mem
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ g _ rfl
    exact hU j g
  have hAt (l) (x : E') : Tendsto (fun j ↦ A j l x) atTop (𝓝 (T l x)) := by
    induction l generalizing x with
    | nil => exact tendsto_const_nhds
    | cons g l ih =>
      change Tendsto (fun j ↦ (U j g ∘L A j l) x) atTop (𝓝 ((g.op ∘L T l) x))
      exact tendsto_comp_apply_of_bounded (fun j ↦ U j g) g.op (fun j ↦ A j l)
        (T l) 1 (fun j ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          rw [(U j g).norm_map_of_mem_unitary (hU j g), one_mul]) (hlim g) ih x
  have hAe (j) (l) : A j l ∘L e' j = e' j ∘L S j l := by
    induction l with
    | nil => simp [A, S, one_def]
    | cons g l ih =>
      change (U j g ∘L A j l) ∘L e' j = e' j ∘L ((L g j).op ∘L S j l)
      rw [comp_assoc, ih, ← comp_assoc (U j g), extendGate_comp_chart _ (he'1 j), comp_assoc]
  let l := V.layers.reverse.flatten
  let P := V.pairOp ∘L e
  have hV : V.op ∘L e = T l ∘L P := by
    simp only [P, BinCircuit.op, comp_assoc, orderedGateProduct, T, l]
  have hnorm := tendsto_norm_sub_comp_of_finiteDimensional_range (fun j ↦ A j l) (T l) (hAt l) P
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [hnorm.eventually_lt_const hhalf,
    exists_spin_pair_step V σ e he he1 G hG hGβ d' σ' hσ' e' he' he'1 (ε / 2) hhalf]
    with j hj ⟨c, W, hc, hW, hclose⟩
  let s (g : BinGate b' width) := L g j
  let C : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m (d' j)) depth width :=
    { pair := c
      hasSum_pair := by
        intro p a a'
        by_cases h : a = a'
        · simpa only [ite_eq_left h] using hc p a a'
        · simpa only [ite_eq_right h] using hc p a a'
      pairOp := W
      inner_pairOp := hW
      layers := V.layers.map (fun layer ↦ layer.map s)
      length_layers_le := by simpa only [List.length_map] using V.length_layers_le
      pairwise_disjoint := by
        intro layer hla
        obtain ⟨orig, ho, rfl⟩ := List.mem_map.mp hla
        refine (V.pairwise_disjoint orig ho).map s ?_
        intro a b hab
        simpa only [s, (hL a j).1, (hL a j).2, (hL b j).1, (hL b j).2] using hab }
  have hCop : C.op = S j l ∘L W := by
    simp only [BinCircuit.op, C, l, S, ← List.map_reverse, List.map_map, Function.comp_def, s]
    rw [← orderedGateProduct, ← List.map_reverse]
  refine ⟨C, ?_⟩
  have herr : e' j ∘L C.op - V.op ∘L e =
      A j l ∘L (e' j ∘L W - P) + (A j l - T l) ∘L P := by
    rw [hCop, ← comp_assoc, ← hAe, comp_assoc, hV, comp_sub, sub_comp]
    abel
  rw [herr]
  have hcontrol : ‖A j l ∘L (e' j ∘L W - P)‖ ≤ ‖e' j ∘L W - P‖ := by
    have ha : ‖A j l‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [(A j l).norm_map_of_mem_unitary (hAu l j), one_mul]
    have h := mul_le_mul_of_nonneg_right ha (norm_nonneg (e' j ∘L W - P))
    exact (opNorm_comp_le _ _).trans (by simpa only [one_mul] using h)
  exact (norm_add_le _ _).trans (by linarith)

end CftAnyons
