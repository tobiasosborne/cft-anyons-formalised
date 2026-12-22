/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.InterleavedLabels
public import CftAnyons.Defs.LabelSpread
public import CftAnyons.Defs.PairWindow
public import CftAnyons.Defs.TensorPairPlace
public import CftAnyons.Defs.TensorSlots
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.Results.Nets.CreationLayers
import CftAnyons.Results.Nets.PairGateLayers
import CftAnyons.Results.Nets.SpreadIsometry
import CftAnyons.Results.Nets.TensorSlotExtension

/-! # The refinement circuit of the cut code

On a ring of `n` bins with `N` labels, a circuit of depth eight and width four spreads every label
over the fine places above its place, creates a new label between any two neighbours, moves the old
labels, first at the even and then at the odd cuts, and inserts the new ones. The two-slot unitaries
of the moves and insertions are arbitrary and may depend on the places of both labels. The labels
move and are created inside windows of four bins. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

/-! ### Neighbouring labels -/

/-- On a ring with an even number of labels, neighbours have different parities. -/
private theorem val_sub_one_mod_two {N : ℕ} [NeZero N] (hN : Even N) (i : Fin N) :
    (i - 1).val % 2 ≠ i.val % 2 := by
  have h : i.val = ((i - 1).val + 1) % N := by
    conv_lhs => rw [← sub_add_cancel i 1, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  obtain ⟨d, rfl⟩ := hN
  have := (i - 1).isLt
  rcases (by omega : (i - 1).val + 1 < d + d ∨ (i - 1).val + 1 = d + d) with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at h
    omega
  · rw [h', Nat.mod_self] at h
    omega

/-- The pairs of old labels at the cuts of one parity are disjoint. -/
private theorem pairwise_cuts {N : ℕ} [NeZero N] (hN : Even N) (r : ℕ) :
    ((List.finRange N).filter fun i ↦ i.val % 2 = r).Pairwise fun i j ↦
      evenLabel (i - 1) ≠ evenLabel (j - 1) ∧ evenLabel (i - 1) ≠ evenLabel j ∧
        evenLabel i ≠ evenLabel (j - 1) ∧ evenLabel i ≠ evenLabel j := by
  refine ((List.nodup_finRange N).filter _).imp_of_mem fun {i j} hi hj hij ↦ ?_
  have hi' : i.val % 2 = r := by simpa using (List.mem_filter.1 hi).2
  have hj' : j.val % 2 = r := by simpa using (List.mem_filter.1 hj).2
  simp only [evenLabel.injective.ne_iff]
  refine ⟨fun h ↦ hij (sub_left_injective h), ?_, ?_, hij⟩
  · intro h
    exact val_sub_one_mod_two hN i (by rw [h, hi', hj'])
  · intro h
    exact val_sub_one_mod_two hN j (by rw [← h, hi', hj'])

/-- The pairs of an old label and the new label after it are disjoint. -/
private theorem pairwise_cells (N : ℕ) : (List.finRange N).Pairwise fun i j ↦
    evenLabel i ≠ evenLabel j ∧ evenLabel i ≠ oddLabel j ∧
      oddLabel i ≠ evenLabel j ∧ oddLabel i ≠ oddLabel j :=
  (List.nodup_finRange N).imp fun {i j} h ↦ ⟨evenLabel.injective.ne h, evenLabel_ne_oddLabel i j,
    (evenLabel_ne_oddLabel j i).symm, oddLabel.injective.ne h⟩

/-! ### The slots -/

section slots

variable {H 𝒟 J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N m g : ℕ}

/-- A product of operators extended along the old slots acts before the new slots are filled. -/
private theorem prod_extendSlots_fillSlots {κ : Type*} (f : Fin N ↪ Fin m) {ω : H} (hω : ‖ω‖ = 1)
    (T : κ → HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N) (l : List κ)
    (ζ : HilbertTensorPow H N) :
    (l.map fun i ↦ extendSlots f (T i)).prod (fillSlots f ω hω ζ) =
      fillSlots f ω hω ((l.map T).prod ζ) := by
  have h := congrArg (· ζ) (extendSlots_fillSlots f ω hω (l.map T).prod)
  rwa [map_list_prod, List.map_map] at h

variable [NeZero m] [NeZero N]

/-- Pair gates of old labels in their windows act before the new slots are filled. -/
private theorem moves_fillSlots (hi : ∀ i : Fin N, i - 1 ≠ i) {ω : H} (hω : ‖ω‖ = 1)
    (G : Fin N → ZMod m × Fin g → ZMod m × Fin g → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H))
    {q : Fin N → ZMod m × Fin g} (y : Fin N → ZMod m × Fin g)
    (hq : ∀ i, InPairWindow (q (i - 1)).1 (q i).1) (l : List (Fin N))
    (ζ : HilbertTensorPow H N) :
    (l.map fun i ↦ if InPairWindow (interleave q y (evenLabel (i - 1))).1
        (interleave q y (evenLabel i)).1 then
      placePair (evenLabel (i - 1)) (evenLabel i) (evenLabel.injective.ne (hi i))
        (G i (interleave q y (evenLabel (i - 1))) (interleave q y (evenLabel i))).val else 1).prod
        (fillSlots evenLabel ω hω ζ) =
      fillSlots evenLabel ω hω
        ((l.map fun i ↦ placePair (i - 1) i (hi i) (G i (q (i - 1)) (q i)).val).prod ζ) := by
  rw [← prod_extendSlots_fillSlots]
  simp only [interleave_evenLabel, hq, ite_true, extendSlots_placePair]

omit [NeZero m] [NeZero N] in
/-- The list with one entry at all new labels. -/
private theorem extend_evenLabel {A : Type*} (u : Fin N → A) (a : A) :
    Function.extend evenLabel u (fun _ ↦ a) = interleave u fun _ ↦ a := by
  funext l
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
  · rw [evenLabel.injective.extend_apply, interleave_evenLabel]
  · rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ evenLabel_ne_oddLabel j i hj,
      interleave_oddLabel]

omit [NeZero m] [NeZero N] in
/-- A word with the letter `j₀` at all new labels is the image of a basis vector under filling. -/
private theorem wordFibre_fillSlots_ptmul (b : HilbertBasis J ℂ H) (j₀ : J)
    (B : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g J) ℂ 𝒟)
    (z : Fin (2 * N) → ZMod m × Fin g) (e : Fin N → J) :
    wordFibre b B z (fillSlots evenLabel (b j₀) (b.orthonormal.norm_eq_one j₀) (ptmul (b ∘ e))) =
      B (placedWord z (interleave e fun _ ↦ j₀)) := by
  rw [fillSlots_ptmul, extend_evenLabel, ← wordFibre_ptmul b]
  congr 2
  funext l
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l <;> simp

end slots

/-! ### Spreading and creation -/

/-- If `T` creates the new labels between related neighbours, then the spread isometry followed by
`T` sends the encoding at `x` to the encodings at the child places of `x` and all places of the new
labels, provided that all child places of neighbours are related. -/
private theorem create_spread {H 𝒟 𝒟' J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟'] {N n m g g' M : ℕ}
    [NeZero n] [NeZero m] [NeZero M] [NeZero N] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (b : HilbertBasis J ℂ H) (j₀ : J) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    {near : ZMod m × Fin g' → ZMod m × Fin g' → Prop}
    {α : ZMod m × Fin g' → ZMod m × Fin g' → ZMod m × Fin g' → ℂ} (T : 𝒟' →L[ℂ] 𝒟')
    (hT : ∀ q : Fin N → ZMod m × Fin g', (∀ i, near (q i) (q (i + 1))) → ∀ e : Fin N → J,
      T (B' (partialWord (interleave (fun i ↦ some (q i)) fun _ ↦ none)
        (interleave e fun _ ↦ j₀))) =
        ∑ y : Fin N → ZMod m × Fin g', (∏ i, α (q i) (q (i + 1)) (y i)) •
          B' (placedWord (interleave q y) (interleave e fun _ ↦ j₀)))
    (x : Fin N → ZMod n × Fin g)
    (hx : ∀ (c : Fin N → Fin M) (i : Fin N),
      near (childPlace m hg (x i) (c i)) (childPlace m hg (x (i + 1)) (c (i + 1))))
    (ζ : HilbertTensorPow H N) :
    T (spreadIsometry B B' hm hg evenLabel (wordFibre b B x ζ)) =
      ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod m × Fin g',
        let x' := fun i ↦ childPlace m hg (x i) (c i)
        ((((√M : ℝ) : ℂ)⁻¹) ^ N * ∏ i, α (x' i) (x' (i + 1)) (y i)) •
          wordFibre b B' (interleave x' y)
            (fillSlots evenLabel (b j₀) (b.orthonormal.norm_eq_one j₀) ζ) := by
  have key : T ∘L (spreadIsometry B B' hm hg evenLabel).toContinuousLinearMap ∘L
        (wordFibre b B x).toContinuousLinearMap =
      ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod m × Fin g',
        let x' := fun i ↦ childPlace m hg (x i) (c i)
        ((((√M : ℝ) : ℂ)⁻¹) ^ N * ∏ i, α (x' i) (x' (i + 1)) (y i)) •
          ((wordFibre b B' (interleave x' y)).toContinuousLinearMap ∘L
            (fillSlots evenLabel (b j₀) (b.orthonormal.norm_eq_one j₀)).toContinuousLinearMap) := by
    refine (b.tensorPow N).ext_clm fun e ↦ ?_
    simp only [HilbertBasis.tensorPow_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      LinearIsometry.coe_toContinuousLinearMap, wordFibre_fillSlots_ptmul]
    rw [wordFibre_ptmul, spreadIsometry_placedWord B B' hm hg evenLabel x e
      (interleave e fun _ ↦ j₀) (interleave_evenLabel _ _), map_smul, map_sum, Fintype.card_fin,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [extend_evenLabel, hT _ (hx c), Finset.smul_sum]
    simp only [smul_smul]
  simpa using congrArg (· ζ) key

/-! ### The circuit -/

/-- For every creation rule and all two-slot unitaries `G` and `K` there is a refinement circuit of
depth eight and width four that spreads every label over its child places, creates a new label
between any two neighbours, applies `G` to neighbouring old labels, first at the even and then at
the odd cuts, and applies `K` to each old label and the new label after it. The formula is its
action on the encoding at places `x` whose child places are related for all neighbours and every
choice of the children. The hypothesis `hi` follows from `hN`; the statement uses it as a term.
`module: cut-circuit.exists` -/
theorem exists_binCircuit_of_creationRule {H 𝒟 𝒟' J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
    {N n m g g' M : ℕ} [NeZero n] [NeZero m] [NeZero M] [NeZero N] (hN : Even N)
    (hi : ∀ i : Fin N, i - 1 ≠ i) (hn : Even n) (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (b : HilbertBasis J ℂ H) (j₀ : J)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    {near : ZMod m × Fin g' → ZMod m × Fin g' → Prop}
    {α : ZMod m × Fin g' → ZMod m × Fin g' → ZMod m × Fin g' → ℂ} (h : IsCreationRule near α)
    (G K : Fin N → ZMod m × Fin g' → ZMod m × Fin g' → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    ∃ C : BinCircuit n m hm B B' 8 4, ∀ x : Fin N → ZMod n × Fin g,
      (∀ (c : Fin N → Fin M) (i : Fin N),
        near (childPlace m hg (x i) (c i)) (childPlace m hg (x (i + 1)) (c (i + 1)))) →
      ∀ ζ : HilbertTensorPow H N, C.op (wordFibre b B x ζ) =
        ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod m × Fin g',
          let x' := fun i ↦ childPlace m hg (x i) (c i)
          ((((√M : ℝ) : ℂ)⁻¹) ^ N * ∏ i, α (x' i) (x' (i + 1)) (y i)) •
            wordFibre b B' (interleave x' y)
              (((List.finRange N).map fun i ↦ placePair (evenLabel i) (oddLabel i)
                  (evenLabel_ne_oddLabel i i) (K i (x' i) (y i)).val).prod
                (fillSlots evenLabel (b j₀) (b.orthonormal.norm_eq_one j₀)
                  ((((List.finRange N).filter fun i ↦ i.val % 2 = 1).map fun i ↦
                      placePair (i - 1) i (hi i) (G i (x' (i - 1)) (x' i)).val).prod
                    ((((List.finRange N).filter fun i ↦ i.val % 2 = 0).map fun i ↦
                      placePair (i - 1) i (hi i) (G i (x' (i - 1)) (x' i)).val).prod ζ)))) := by
  have h4 : 4 ∣ m := by
    obtain ⟨d, rfl⟩ := hn
    exact ⟨d, by omega⟩
  obtain ⟨c₀, c₁, hc₀, hc₁, hc⟩ := exists_creationLayers h4 B' j₀ h
  obtain ⟨e₀, e₁, he₀, he₁, he⟩ := exists_pairGateLayers h4 b B'
    (s := fun i ↦ evenLabel (i - 1)) (t := fun i ↦ evenLabel i)
    (fun i ↦ evenLabel.injective.ne (hi i)) G (pairwise_cuts hN 0)
  obtain ⟨o₀, o₁, ho₀, ho₁, ho⟩ := exists_pairGateLayers h4 b B'
    (s := fun i ↦ evenLabel (i - 1)) (t := fun i ↦ evenLabel i)
    (fun i ↦ evenLabel.injective.ne (hi i)) G (pairwise_cuts hN 1)
  obtain ⟨k₀, k₁, hk₀, hk₁, hk⟩ := exists_pairGateLayers h4 b B'
    (s := fun i ↦ evenLabel i) (t := fun i ↦ oddLabel i)
    (fun i ↦ evenLabel_ne_oddLabel i i) K (pairwise_cells N)
  let C : BinCircuit n m hm B B' 8 4 :=
    { pair := fun _ ↦ spreadMatrix M evenLabel
      hasSum_pair := fun _ a a' ↦ by convert hasSum_spreadMatrix hg evenLabel a a'
      pairOp := (spreadIsometry B B' hm hg evenLabel).toContinuousLinearMap
      inner_pairOp := inner_spreadIsometry B B' hm hg evenLabel
      layers := [c₀, c₁, e₀, e₁, o₀, o₁, k₀, k₁]
      length_layers_le := le_rfl
      pairwise_disjoint := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨hc₀, hc₁, he₀, he₁, ho₀, ho₁, hk₀, hk₁⟩ }
  have hC (v : 𝒟) : C.op v = (k₁.map BinGate.op).prod ((k₀.map BinGate.op).prod
      ((o₁.map BinGate.op).prod ((o₀.map BinGate.op).prod
        ((e₁.map BinGate.op).prod ((e₀.map BinGate.op).prod
          (((c₁.map BinGate.op).prod * (c₀.map BinGate.op).prod)
            (spreadIsometry B B' hm hg evenLabel v))))))) := by
    simp [C, BinCircuit.op]
  refine ⟨C, fun x hx ζ ↦ ?_⟩
  rw [hC, create_spread hm hg b j₀ B B' (near := near) (α := α) _ hc x hx]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hw (i : Fin N) : InPairWindow (childPlace m hg (x (i - 1)) (c (i - 1))).1
      (childPlace m hg (x i) (c i)).1 := by
    have := h.window (hx c (i - 1))
    rwa [sub_add_cancel] at this
  by_cases ha : ∏ i, α (childPlace m hg (x i) (c i)) (childPlace m hg (x (i + 1)) (c (i + 1)))
      (y i) = 0
  · simp only [ha, mul_zero, zero_smul]
  congr 1
  have hy (i : Fin N) : InPairWindow (childPlace m hg (x i) (c i)).1 (y i).1 :=
    h.support (hx c i) (Finset.prod_ne_zero_iff.1 ha i (Finset.mem_univ i))
  have hmove := moves_fillSlots hi (b.orthonormal.norm_eq_one j₀) G
    (q := fun i ↦ childPlace m hg (x i) (c i)) y hw
  rw [he, hmove, ho, hmove, hk]
  simp only [interleave_evenLabel, interleave_oddLabel, hy, ite_true]

end CftAnyons
