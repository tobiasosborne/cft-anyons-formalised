/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CyclicArc

/-! # Local refinement circuits on rings of bins -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A gate: a unitary that acts only on a run of at most `width` consecutive bins of a ring of
`m` bins. `db: bin-gate` -/
structure BinGate {m : ℕ} [NeZero m] (b : HilbertBasis (ZMod m → β) ℂ E) (width : ℕ) where
  /-- The first bin of the run. -/
  start : ZMod m
  /-- The number of bins of the run. -/
  size : ℕ
  /-- The run fits within the allowed width. -/
  size_le : size ≤ width
  /-- The gate as an operator on the whole space. -/
  op : E →L[ℂ] E
  /-- The gate acts unitarily. -/
  op_mem_unitary : op ∈ unitary (E →L[ℂ] E)
  /-- The operator acts only on the indicated run. -/
  isBinSupportedOn : IsBinSupportedOn b (cyclicArc m size start : Set (ZMod m)) op

variable {β' E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']

open scoped Classical in
/-- A local refinement circuit from a ring of `n` bins to a ring of `m = 2n` bins, parent `p` having
the children `2p` and `2p + 1`: first one isometry per parent onto its two children (given by its
matrix, whose columns are orthonormal, and the operator `pairOp` with the product matrix), then
at most `depth` layers, each a list of gates on pairwise disjoint runs of at most `width` bins.
`db: bin-circuit` -/
structure BinCircuit (n m : ℕ) [NeZero n] [NeZero m] (hm : m = 2 * n)
    (bIn : HilbertBasis (ZMod n → β) ℂ E) (bOut : HilbertBasis (ZMod m → β') ℂ E')
    (depth width : ℕ) where
  /-- The matrix of the isometry of parent `p`: the coefficient of the pair of child letters `x`
  in the image of the letter `a`. -/
  pair : ZMod n → β → β' × β' → ℂ
  /-- The columns of each parent's matrix are orthonormal. -/
  hasSum_pair : ∀ p a a', HasSum (fun x ↦ starRingEnd ℂ (pair p a x) * pair p a' x)
    (if a = a' then 1 else 0)
  /-- The product of the parent isometries. -/
  pairOp : E →L[ℂ] E'
  /-- The matrix coefficients factor over the parents. -/
  inner_pairOp : ∀ (w : ZMod n → β) (w' : ZMod m → β'), ⟪bOut w', pairOp (bIn w)⟫_ℂ =
    ∏ p, pair p (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1))
  /-- The layers of gates, applied in the order of the list. -/
  layers : List (List (BinGate bOut width))
  /-- The number of layers fits within the allowed depth. -/
  length_layers_le : layers.length ≤ depth
  /-- Gates in each layer act on disjoint runs. -/
  pairwise_disjoint : ∀ L ∈ layers, L.Pairwise fun g g' ↦
    Disjoint (cyclicArc m g.size g.start) (cyclicArc m g'.size g'.start)

/-- The operator of a local refinement circuit: the parent isometries, then the layers in list
order; within a layer the gates commute. `db: bin-circuit-operator` -/
noncomputable def BinCircuit.op {n m : ℕ} [NeZero n] [NeZero m] {hm : m = 2 * n}
    {bIn : HilbertBasis (ZMod n → β) ℂ E} {bOut : HilbertBasis (ZMod m → β') ℂ E'}
    {depth width : ℕ} (C : BinCircuit n m hm bIn bOut depth width) : E →L[ℂ] E' :=
  (C.layers.map fun L ↦ (L.map BinGate.op).prod).reverse.prod ∘L C.pairOp

private theorem child_val {n : ℕ} [NeZero n] [NeZero (2 * n)] (q : ZMod n × Fin 2) :
    (2 * (q.1.val : ZMod (2 * n)) + (q.2.val : ZMod (2 * n))).val =
      2 * q.1.val + q.2.val := by
  rw [← Nat.cast_ofNat (R := ZMod (2 * n)) (n := 2), ← Nat.cast_mul, ← Nat.cast_add]
  apply ZMod.val_natCast_of_lt
  change 2 * q.1.val + q.2.val < 2 * n
  have := q.1.val_lt
  have := q.2.isLt
  omega

private def childEquiv (n : ℕ) [NeZero n] [NeZero (2 * n)] : ZMod n × Fin 2 ≃ ZMod (2 * n) where
  toFun q := 2 * (q.1.val : ZMod (2 * n)) + (q.2.val : ZMod (2 * n))
  invFun j := ⟨(↑(j.val / 2) : ZMod n), ⟨j.val % 2, by omega⟩⟩
  left_inv q := by
    have hp := q.1.val_lt
    have hq := q.2.isLt
    apply Prod.ext
    · apply ZMod.val_injective n
      simp only [child_val, ZMod.val_natCast_of_lt (by omega : (2 * q.1.val + q.2.val) / 2 < n)]
      omega
    · apply Fin.ext
      simp only [child_val]
      omega
  right_inv j := by
    have hj := j.val_lt
    apply ZMod.val_injective (2 * n)
    rw [child_val]
    change 2 * (↑(j.val / 2) : ZMod n).val + j.val % 2 = j.val
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

/-- The child-bin indexing map is bijective. Its inverse uses quotient and remainder by two.
`db: bin-circuit` -/
theorem binChildren_bijective (n : ℕ) [NeZero n] [NeZero (2 * n)] :
    Function.Bijective (fun q : ZMod n × Fin 2 ↦
      2 * (q.1.val : ZMod (2 * n)) + (q.2.val : ZMod (2 * n))) :=
  (childEquiv n).bijective

/-- Quotient and remainder by two recover the parent and child from a bin index.
`db: bin-circuit` -/
theorem binChildren_inverse (n : ℕ) [NeZero n] [NeZero (2 * n)] (j : ZMod (2 * n)) :
    2 * (((j.val / 2 : ℕ) : ZMod n).val : ZMod (2 * n)) + (j.val % 2 : ℕ) = j :=
  (childEquiv n).apply_symm_apply j

private def childWords (n : ℕ) [NeZero n] [NeZero (2 * n)] :
    (ZMod (2 * n) → β') ≃ (ZMod n → β' × β') where
  toFun w p := (w (childEquiv n (p, 0)), w (childEquiv n (p, 1)))
  invFun w j := let q := (childEquiv n).symm j; if q.2 = 0 then (w q.1).1 else (w q.1).2
  left_inv w := by
    funext j
    let q := (childEquiv n).symm j
    have hj : childEquiv n q = j := (childEquiv n).apply_symm_apply j
    change (if q.2 = 0 then w (childEquiv n (q.1, 0)) else w (childEquiv n (q.1, 1))) = w j
    have h : q.2 = 0 ∨ q.2 = 1 := by omega
    rcases h with h | h
    · rw [ite_eq_left h]
      have hq : (q.1, (0 : Fin 2)) = q := Prod.ext rfl h.symm
      exact congrArg w ((congrArg (childEquiv n) hq).trans hj)
    · rw [ite_eq_right (by omega : q.2 ≠ 0)]
      have hq : (q.1, (1 : Fin 2)) = q := Prod.ext rfl h.symm
      exact congrArg w ((congrArg (childEquiv n) hq).trans hj)
  right_inv w := by
    funext p
    simp

private theorem hasSum_pi_product {ι X : Type*} [Fintype ι] {f : ι → X → ℂ}
    {s : ι → ℂ} (h : ∀ i, HasSum (f i) (s i))
    (hs : Summable (fun x : ι → X ↦ ∏ i, f i (x i))) :
    HasSum (fun x : ι → X ↦ ∏ i, f i (x i)) (∏ i, s i) := by
  classical
  let boxes (t : Finset X) := Fintype.piFinset (fun _ : ι ↦ t)
  have hc : Tendsto boxes atTop atTop := by
    apply tendsto_atTop.2
    intro w
    filter_upwards [eventually_ge_atTop (w.biUnion (fun x ↦ Finset.univ.image x))] with t ht
    intro x hx
    apply Fintype.mem_piFinset.2
    intro i
    exact ht (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
  have hbox := hs.hasSum.comp hc
  have hp : Tendsto (fun t : Finset X ↦ ∏ i, ∑ j ∈ t, f i j) atTop (𝓝 (∏ i, s i)) :=
    tendsto_finsetProd _ fun i _ ↦ h i
  have he := tendsto_nhds_unique hbox (by
    simpa only [Function.comp_def, boxes, Finset.sum_prod_piFinset] using hp)
  exact he ▸ hs.hasSum

variable {n m depth width : ℕ} [NeZero n] [NeZero m] {hm : m = 2 * n}
variable {bIn : HilbertBasis (ZMod n → β) ℂ E} {bOut : HilbertBasis (ZMod m → β') ℂ E'}
variable (C : BinCircuit n m hm bIn bOut depth width)

omit [CompleteSpace E] in
/-- Gates of each layer commute pairwise. `db: bin-circuit` -/
theorem BinCircuit.layer_pairwise_commute {L : List (BinGate bOut width)} (hL : L ∈ C.layers) :
    L.Pairwise (fun g g' ↦ Commute g.op g'.op) :=
  (C.pairwise_disjoint L hL).imp fun {g g'} h ↦
    IsBinSupportedOn.commute (by simpa using h) g.isBinSupportedOn g'.isBinSupportedOn

/-- The factorized parent operator is an isometry, including for infinite alphabets.
`db: bin-circuit` -/
theorem BinCircuit.adjoint_comp_pairOp : (C.pairOp)† ∘L C.pairOp = 1 := by
  classical
  subst m
  refine wordBasis_matrix_ext (b := bIn) bIn ?_
  intro u v
  simp only [comp_apply, adjoint_inner_right]
  change _ = ⟪bIn u, bIn v⟫_ℂ
  let coefficient (p : ZMod n) (x : β' × β') :=
    starRingEnd ℂ (C.pair p (u p) x) * C.pair p (v p) x
  let e : (ZMod (2 * n) → β') ≃ (ZMod n → β' × β') := childWords n
  have hterm (w : ZMod (2 * n) → β') :
      ⟪C.pairOp (bIn u), bOut w⟫_ℂ * ⟪bOut w, C.pairOp (bIn v)⟫_ℂ =
        ∏ p, coefficient p (e w p) := by
    rw [← inner_conj_symm, C.inner_pairOp, C.inner_pairOp, map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    simp [coefficient, e, childWords, childEquiv]
  have hs := bOut.hasSum_inner_mul_inner (C.pairOp (bIn u)) (C.pairOp (bIn v))
  simp only [hterm] at hs
  let f (z : ZMod n → β' × β') := ∏ p, coefficient p (z p)
  have hs' := (e.hasSum_iff (f := f)).mp hs
  have hp := hasSum_pi_product (fun p ↦ C.hasSum_pair p (u p) (v p)) hs'.summable
  rw [hs'.unique hp, orthonormal_iff_ite.mp bIn.orthonormal]
  by_cases huv : u = v
  · subst v
    simp
  · obtain ⟨p, hp⟩ : ∃ p, u p ≠ v p := by simpa [funext_iff] using huv
    rw [ite_eq_right huv, Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)]

/-- A refinement circuit is an isometry. `db: bin-circuit-operator` -/
theorem BinCircuit.adjoint_comp_op : (C.op)† ∘L C.op = 1 := by
  let G := (C.layers.map fun L ↦ (L.map BinGate.op).prod).reverse.prod
  have hG : G ∈ unitary (E' →L[ℂ] E') := by
    apply Submonoid.list_prod_mem
    simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp]
    rintro _ L _ rfl
    apply Submonoid.list_prod_mem
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ g _ rfl
    exact g.op_mem_unitary
  have hGG : G† ∘L G = 1 := Unitary.star_mul_self_of_mem hG
  change (G ∘L C.pairOp)† ∘L (G ∘L C.pairOp) = 1
  rw [ContinuousLinearMap.adjoint_comp, comp_assoc, ← comp_assoc (G†), hGG]
  exact C.adjoint_comp_pairOp

end CftAnyons
