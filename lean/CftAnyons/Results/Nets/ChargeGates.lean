/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MovingSector
import CftAnyons.Defs.TensorPlaceAll
import CftAnyons.ForMathlib.FinCyclic
import CftAnyons.ForMathlib.UnitaryListConjugation
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.TensorSlotExtension
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! # An operator in slot 0 under the gates of all stages

The gates of all stages carry a unitary in slot `0` of the reference copies to a unitary near slot
`0` that depends only on the cuts there. One pass of moves widens the set of slots by two on each
side, filling doubles the labels, and the gates of the new cuts add one slot. The proof follows the
algebra of the operators that commute with everything outside a set of slots. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### Operators localised in a set of slots -/

/-- The operators that commute with everything in the slots outside `S`. -/
private noncomputable def slotAlgebra (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : Set (Fin n)) :
    StarSubalgebra ℂ (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  .centralizer ℂ {X | ∃ l ∉ S, ∃ v : H →L[ℂ] H, place l v = X}

private theorem mem_slotAlgebra {S : Set (Fin n)}
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} :
    T ∈ slotAlgebra H S ↔ ∀ l ∉ S, ∀ v : H →L[ℂ] H, Commute T (place l v) := by
  rw [slotAlgebra, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h l hl v
    exact (h _ ⟨l, hl, v, rfl⟩).1.symm
  · rintro h _ ⟨l, hl, v, rfl⟩
    refine ⟨(h l hl v).symm, ?_⟩
    rw [← map_star]
    exact (h l hl _).symm

private theorem slotAlgebra_mono {S S' : Set (Fin n)} (h : S ⊆ S') :
    slotAlgebra H S ≤ slotAlgebra H S' := fun _ hT ↦
  mem_slotAlgebra.2 fun l hl ↦ mem_slotAlgebra.1 hT l fun hl' ↦ hl (h hl')

private theorem placePair_mem_slotAlgebra {S : Set (Fin n)} {i j : Fin n} (h : i ≠ j) (hi : i ∈ S)
    (hj : j ∈ S) (G : H ⊗̂ H →L[ℂ] H ⊗̂ H) : placePair i j h G ∈ slotAlgebra H S :=
  mem_slotAlgebra.2 fun _ hl v ↦ (commute_place_placePair h (ne_of_mem_of_not_mem hi hl).symm
    (ne_of_mem_of_not_mem hj hl).symm v G).symm

/-- An operator localised in `S` commutes with every gate in two slots outside `S`. -/
private theorem commute_placePair_of_mem {S : Set (Fin n)}
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H S) {i j : Fin n}
    (h : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (G : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair i j h G) T := by
  let M : VonNeumannAlgebra H :=
    { toStarSubalgebra := ⊤
      centralizer_centralizer' := univ_subset_iff.1 subset_centralizer_centralizer }
  have hM (a : H →L[ℂ] H) : a ∈ M := StarSubalgebra.mem_top
  exact (commute_placePair i j h M M (fun a _ ↦ mem_slotAlgebra.1 hT i hi a)
    (fun a _ ↦ mem_slotAlgebra.1 hT j hj a) G (mem_vonNeumannTensor_of_forall_mem hM hM G)).symm

/-- The extension along an injection of the slots acts trivially in the slots it omits. -/
private theorem commute_extendSlots_place {m : ℕ} (f : Fin m ↪ Fin n) {l : Fin n}
    (hl : ∀ j, f j ≠ l) (T : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) (v : H →L[ℂ] H) :
    Commute (extendSlots f T) (place l v) := by
  have hunit (u : unitary (H →L[ℂ] H)) : Commute (extendSlots f T) (place l u.val) := by
    let U : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
      ⟨place l u.val, Unitary.map_mem (place l) u.2⟩
    have key := eq_extendSlots f (φ := (Unitary.conjStarAlgAut ℂ _ U).toStarAlgHom.comp
      (extendSlots f)) fun j a ↦ by
        change U.val * extendSlots f (place j a) * star U.val = _
        rw [extendSlots_place]
        exact Unitary.conj_eq_of_mul_eq U.2 (place_commute (hl j).symm _ _)
    have h : U.val * extendSlots f T * star U.val = extendSlots f T := DFunLike.congr_fun key T
    exact ((commute_unitary_iff_star_right_conjugate U.2).2 h).symm
  have hv : v ∈ Submodule.span ℂ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) := by
    rw [CStarAlgebra.span_unitary]; trivial
  induction hv using Submodule.span_induction with
  | mem u hu => exact hunit ⟨u, hu⟩
  | zero => rw [map_zero]; exact Commute.zero_right _
  | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
  | smul c a _ ha => rw [map_smul]; exact ha.smul_right c

private theorem extendSlots_mem_slotAlgebra {m : ℕ} (f : Fin m ↪ Fin n) {S : Set (Fin m)}
    {T : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m} (hT : T ∈ slotAlgebra H S) :
    extendSlots f T ∈ slotAlgebra H (f '' S) := mem_slotAlgebra.2 fun l hl v ↦ by
  by_cases h : ∃ j, f j = l
  · obtain ⟨j, rfl⟩ := h
    rw [← extendSlots_place]
    exact (mem_slotAlgebra.1 hT j (fun hj ↦ hl (mem_image_of_mem f hj)) v).map (extendSlots f)
  · exact commute_extendSlots_place f (fun j hj ↦ h ⟨j, hj⟩) T v

/-- Conjugation by the tensor power of a unitary keeps the localisation. -/
private theorem conj_map_mem_slotAlgebra {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    {S : Set (Fin n)} {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (hT : T ∈ slotAlgebra H S) :
    HilbertTensorPow.map n u * T * star (HilbertTensorPow.map n u) ∈ slotAlgebra H S :=
  mem_slotAlgebra.2 fun l hl v ↦ by
    have e : u * star u = 1 := Unitary.mul_star_self_of_mem hu
    have hv : place l v = HilbertTensorPow.map n u * place l (star u * v * u) *
        star (HilbertTensorPow.map n u) := by
      rw [← placeAll_const, placeAll_mul_place_mul_star (fun _ ↦ hu)]
      congr 1
      rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
    rw [hv]
    exact (mem_slotAlgebra.1 hT l hl _).map (Unitary.conjStarAlgAut ℂ _ ⟨_, map_mem_unitary hu⟩)

/-! ### Conjugation by a layer of commuting gates -/

private theorem mul_conj {B : Type*} [Semigroup B] [StarMul B] (a b T : B) :
    a * b * T * star (a * b) = a * (b * T * star b) * star a := by
  simp only [star_mul, mul_assoc]

/-- Two products of commuting unitaries conjugate `A` to the same element if they differ only in
factors that commute with `A`. -/
private theorem list_prod_conj_congr {B ι : Type*} [Monoid B] [StarMul B] {G G' : ι → B}
    (hU : ∀ i, G i ∈ unitary B) (hU' : ∀ i, G' i ∈ unitary B) {A : B} {l : List ι}
    (hl : l.Pairwise fun i j ↦ Commute (G i) (G j))
    (hl' : l.Pairwise fun i j ↦ Commute (G' i) (G' j))
    (h : ∀ i ∈ l, G i = G' i ∨ Commute (G i) A ∧ Commute (G' i) A) :
    (l.map G).prod * A * star (l.map G).prod = (l.map G').prod * A * star (l.map G').prod := by
  have cancel {F : ι → B} (hF : ∀ i, F i ∈ unitary B) {i : ι} {l : List ι}
      (hi : ∀ j ∈ l, Commute (F i) (F j)) (hA : Commute (F i) A) :
      F i * ((l.map F).prod * A * star (l.map F).prod) * star (F i) =
        (l.map F).prod * A * star (l.map F).prod := by
    have hP : Commute (F i) (l.map F).prod := Commute.list_prod_right _ _ fun b hb ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      exact hi j hj
    have hPu : (l.map F).prod ∈ unitary B := Submonoid.list_prod_mem _ fun b hb ↦ by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact hF j
    have hP' : Commute (F i) (star (l.map F).prod) :=
      Commute.units_inv_right (u := Unitary.toUnits ⟨_, hPu⟩) hP
    exact Unitary.conj_eq_of_mul_eq (hF i) ((hP.mul_right hA).mul_right hP')
  have split (F : ι → B) (i : ι) (l : List ι) :
      ((i :: l).map F).prod * A * star ((i :: l).map F).prod =
        F i * ((l.map F).prod * A * star (l.map F).prod) * star (F i) := by
    simp only [List.map_cons, List.prod_cons, star_mul, mul_assoc]
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.pairwise_cons] at hl hl'
    have ih := ih hl.2 hl'.2 h.2
    rw [split, split]
    rcases h.1 with h | h
    · rw [ih, h]
    · rw [cancel hU hl.1 h.1, cancel hU' hl'.1 h.2, ih]

section layer

variable {ι : Type*} {p q : ι → Fin n} (hpq : ∀ i, p i ≠ q i) {l : List ι}
  (hl : l.Pairwise fun i j ↦ ∀ X Y : H ⊗̂ H →L[ℂ] H ⊗̂ H,
    Commute (placePair (p i) (q i) (hpq i) X) (placePair (p j) (q j) (hpq j) Y))
  {S S' : Set (Fin n)}
  (hS : ∀ i ∈ l, (p i ∈ S' ∧ q i ∈ S') ∨ (p i ∉ S ∧ q i ∉ S))

include hl hS

/-- A layer of commuting gates takes an operator localised in `S` to one localised in `S'`, if every
gate acts inside `S'` or outside `S`. -/
private theorem layer_conj_mem (hSS' : S ⊆ S')
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H S)
    (G : ι → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G i).val).prod * T *
      star (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G i).val).prod ∈ slotAlgebra H S' := by
  refine StarSubalgebra.list_prod_conj_mem_of_pairwise _ (fun U hU ↦ ?_)
    (List.pairwise_map.2 (hl.imp fun h ↦ h _ _)) (fun U hU ↦ ?_) (slotAlgebra_mono hSS' hT)
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hU
    exact Unitary.map_mem _ (G i).2
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hU
    exact (hS i hi).imp (fun h ↦ placePair_mem_slotAlgebra _ h.1 h.2 _)
      fun h ↦ commute_placePair_of_mem hT _ h.1 h.2 _

/-- The result depends only on the gates inside `S'`. -/
private theorem layer_conj_congr
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H S)
    {G G' : ι → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)}
    (hG : ∀ i, q i ∈ S' → G i = G' i) :
    (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G i).val).prod * T *
        star (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G i).val).prod =
      (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G' i).val).prod * T *
        star (l.map fun i ↦ placePair (p i) (q i) (hpq i) (G' i).val).prod :=
  list_prod_conj_congr (fun i ↦ Unitary.map_mem _ (G i).2) (fun i ↦ Unitary.map_mem _ (G' i).2)
    (hl.imp fun h ↦ h _ _) (hl.imp fun h ↦ h _ _) fun i hi ↦
      (hS i hi).imp (fun h ↦ by rw [hG i h.2]) fun h ↦
        ⟨commute_placePair_of_mem hT _ h.1 h.2 _, commute_placePair_of_mem hT _ h.1 h.2 _⟩

end layer

/-! ### One pass of moves and the gates of the new cuts -/

section moves

variable [NeZero n] (hn : Even n) {S S₁ S₂ : Set (Fin n)} (h₁ : S ⊆ S₁) (h₂ : S₁ ⊆ S₂)
  (hS : ∀ i : Fin n, i.val % 2 = 0 → (i - 1 ∈ S₁ ∧ i ∈ S₁) ∨ (i - 1 ∉ S ∧ i ∉ S))
  (hS₁ : ∀ i : Fin n, i.val % 2 = 1 → (i - 1 ∈ S₂ ∧ i ∈ S₂) ∨ (i - 1 ∉ S₁ ∧ i ∉ S₁))

include hn

private theorem two_le_of_even : 2 ≤ n := by
  have := NeZero.pos n
  obtain ⟨m, rfl⟩ := hn
  omega

/-- The gates of the labels of one parity commute. -/
private theorem pairwise_commute_round (hi : ∀ i : Fin n, i - 1 ≠ i) (r : ℕ) :
    ((List.finRange n).filter fun i ↦ i.val % 2 = r).Pairwise fun i j ↦
      ∀ X Y : H ⊗̂ H →L[ℂ] H ⊗̂ H,
        Commute (placePair (i - 1) i (hi i) X) (placePair (j - 1) j (hi j) Y) := by
  refine List.Pairwise.imp_of_mem (fun {i j} h h' hij X Y ↦ ?_)
    ((List.nodup_finRange n).filter fun i : Fin n ↦ decide (i.val % 2 = r))
  simp only [List.mem_filter, decide_eq_true_eq] at h h'
  exact CircleNet.commute_round hn hij (h.2.trans h'.2.symm) (hi i) (hi j) X Y

include h₁ h₂ hS hS₁

/-- One pass of moves: the gates of the even labels take `S` to `S₁`, those of the odd labels take
`S₁` to `S₂`. -/
private theorem moveGates_conj_mem
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H S)
    (V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    (moveGates V V').val * T * star (moveGates V V').val ∈ slotAlgebra H S₂ := by
  have hi := Fin.sub_one_ne_self (two_le_of_even hn)
  rw [moveGates_val V V' hi, mul_conj]
  have h := layer_conj_mem hi (pairwise_commute_round hn hi 0)
    (fun i h ↦ hS i (by simpa using h)) h₁ hT fun i ↦ transitionGate (V i) (V' i)
  exact layer_conj_mem hi (pairwise_commute_round hn hi 1)
    (fun i h ↦ hS₁ i (by simpa using h)) h₂ h fun i ↦ transitionGate (V i) (V' i)

/-- After one pass of moves the operator depends only on the gates of the cuts in `S₂`. -/
private theorem moveGates_conj_congr
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H S)
    {V V' U U' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i ∈ S₂, V i = U i ∧ V' i = U' i) :
    (moveGates V V').val * T * star (moveGates V V').val =
      (moveGates U U').val * T * star (moveGates U U').val := by
  have hi := Fin.sub_one_ne_self (two_le_of_even hn)
  have hG (i : Fin n) (hi : i ∈ S₂) :
      transitionGate (V i) (V' i) = transitionGate (U i) (U' i) := by rw [(h i hi).1, (h i hi).2]
  have hm := layer_conj_mem hi (pairwise_commute_round hn hi 0)
    (fun i h ↦ hS i (by simpa using h)) h₁ hT fun i ↦ transitionGate (V i) (V' i)
  have e := layer_conj_congr hi (pairwise_commute_round hn hi 0)
    (fun i h ↦ hS i (by simpa using h)) hT fun i hi ↦ hG i (h₂ hi)
  have e' := layer_conj_congr hi (pairwise_commute_round hn hi 1)
    (fun i h ↦ hS₁ i (by simpa using h)) hm hG
  rw [moveGates_val V V' hi, moveGates_val U U' hi, mul_conj, mul_conj, e', e]

end moves

/-- The gates of the new cuts act in disjoint pairs of slots. -/
private theorem pairwise_commute_insert : (List.finRange n).Pairwise fun i j ↦
    ∀ X Y : H ⊗̂ H →L[ℂ] H ⊗̂ H,
      Commute (placePair (evenLabel i) (oddLabel i) (evenLabel_ne_oddLabel i i) X)
        (placePair (evenLabel j) (oddLabel j) (evenLabel_ne_oddLabel j j) Y) :=
  (List.nodup_finRange n).imp fun hij X Y ↦ commute_placePair_placePair _ _
    (evenLabel.injective.ne hij) (evenLabel_ne_oddLabel _ _) (evenLabel_ne_oddLabel _ _).symm
    (oddLabel.injective.ne hij) X Y

/-! ### The light cone of slot 0 -/

/-- The labels from `4 - a` to `a - 5`, modulo `n`. -/
private def cone (n a : ℕ) : Set (Fin n) := {l | l.val + 5 ≤ a ∨ n + 4 ≤ l.val + a}

/-- The labels two steps around the cone. -/
private def wideCone (n a : ℕ) : Set (Fin n) := {l | l.val + 3 ≤ a ∨ n + 2 ≤ l.val + a}

private theorem val_sub_one [NeZero n] (i : Fin n) :
    (i - 1).val + 1 = i.val ∨ i.val = 0 ∧ (i - 1).val + 1 = n := by
  have h := Fin.val_add_one_eq_ite (i - 1)
  rw [sub_add_cancel] at h
  have := (i - 1).isLt
  split_ifs at h <;> omega

section step

variable {a : ℕ}

/-- A pass of moves widens the cone by two labels on each side. -/
private theorem cone_moves [NeZero n] : ∃ S₁ : Set (Fin n), cone n a ⊆ S₁ ∧ S₁ ⊆ wideCone n a ∧
    (∀ i : Fin n, i.val % 2 = 0 →
      (i - 1 ∈ S₁ ∧ i ∈ S₁) ∨ (i - 1 ∉ cone n a ∧ i ∉ cone n a)) ∧
    ∀ i : Fin n, i.val % 2 = 1 →
      (i - 1 ∈ wideCone n a ∧ i ∈ wideCone n a) ∨ (i - 1 ∉ S₁ ∧ i ∉ S₁) := by
  refine ⟨{l | l.val + 4 ≤ a ∨ n + 3 ≤ l.val + a}, fun l ↦ ?_, fun l ↦ ?_, fun i _ ↦ ?_,
    fun i _ ↦ ?_⟩
  · simp only [cone, mem_ofPred_eq]; omega
  · simp only [wideCone, mem_ofPred_eq]; omega
  all_goals
    have := val_sub_one i
    have := i.isLt
    simp only [cone, wideCone, mem_ofPred_eq]
    omega

private theorem image_wideCone_subset : evenLabel '' wideCone n a ⊆ cone (2 * n) (2 * a) := by
  rintro _ ⟨i, hi, rfl⟩
  simp only [cone, wideCone, mem_ofPred_eq, val_evenLabel] at hi ⊢
  omega

private theorem insert_cone (i : Fin n) :
    (evenLabel i ∈ cone (2 * n) (2 * a) ∧ oddLabel i ∈ cone (2 * n) (2 * a)) ∨
      (evenLabel i ∉ evenLabel '' wideCone n a ∧ oddLabel i ∉ evenLabel '' wideCone n a) := by
  by_cases hi : i ∈ wideCone n a
  · left
    simp only [cone, wideCone, mem_ofPred_eq, val_evenLabel, val_oddLabel] at hi ⊢
    omega
  · refine Or.inr ⟨fun h ↦ hi (evenLabel.injective.mem_set_image.1 h), ?_⟩
    rintro ⟨j, -, hj⟩
    exact evenLabel_ne_oddLabel _ _ hj

variable [NeZero n] (hn : Even n)

include hn

/-- One stage doubles the cone. -/
private theorem stage_mem
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H (cone n a))
    (V V' S W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    (insertGates S W).val *
        extendSlots evenLabel ((moveGates V V').val * T * star (moveGates V V').val) *
        star (insertGates S W).val ∈ slotAlgebra H (cone (2 * n) (2 * a)) := by
  obtain ⟨S₁, h₁, h₂, hS, hS₁⟩ := cone_moves (n := n) (a := a)
  rw [insertGates_val]
  exact layer_conj_mem _ pairwise_commute_insert (fun i _ ↦ insert_cone i)
    image_wideCone_subset
    (extendSlots_mem_slotAlgebra _ (moveGates_conj_mem hn h₁ h₂ hS hS₁ hT V V')) _

/-- The result of one stage depends only on the gates of the cuts in the doubled cone. -/
private theorem stage_congr
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hT : T ∈ slotAlgebra H (cone n a))
    {V V' S W U U' S' W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ i, evenLabel i ∈ cone (2 * n) (2 * a) → V i = U i ∧ V' i = U' i)
    (h' : ∀ i, oddLabel i ∈ cone (2 * n) (2 * a) → S i = S' i ∧ W i = W' i) :
    (insertGates S W).val *
        extendSlots evenLabel ((moveGates V V').val * T * star (moveGates V V').val) *
        star (insertGates S W).val =
      (insertGates S' W').val *
        extendSlots evenLabel ((moveGates U U').val * T * star (moveGates U U').val) *
        star (insertGates S' W').val := by
  obtain ⟨S₁, h₁, h₂, hS, hS₁⟩ := cone_moves (n := n) (a := a)
  rw [moveGates_conj_congr hn h₁ h₂ hS hS₁ hT fun i hi ↦
    h i (image_wideCone_subset (mem_image_of_mem _ hi)), insertGates_val, insertGates_val]
  exact layer_conj_congr _ pairwise_commute_insert (fun i _ ↦ insert_cone i)
    (extendSlots_mem_slotAlgebra _ (moveGates_conj_mem hn h₁ h₂ hS hS₁ hT U U'))
    fun i hi ↦ by rw [(h' i hi).1, (h' i hi).2]

end step

/-- Slot `0` under the moves of stage `0`: the gate of the cut `0` acts in the slots `-1, 0`, and
then those of the cuts `1` and `-1` act in the slots `0, 1` and `-2, -1`. -/
private theorem zero_moves [NeZero n] : ∃ S₁ : Set (Fin n), {0} ⊆ S₁ ∧ S₁ ⊆ cone n 6 ∧
    (∀ i : Fin n, i.val % 2 = 0 →
      (i - 1 ∈ S₁ ∧ i ∈ S₁) ∨ (i - 1 ∉ ({0} : Set (Fin n)) ∧ i ∉ ({0} : Set (Fin n)))) ∧
    ∀ i : Fin n, i.val % 2 = 1 →
      (i - 1 ∈ cone n 6 ∧ i ∈ cone n 6) ∨ (i - 1 ∉ S₁ ∧ i ∉ S₁) := by
  refine ⟨{l | l.val = 0 ∨ l.val + 1 = n}, fun l ↦ ?_, fun l ↦ ?_, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
  · simp only [mem_singleton_iff, mem_ofPred_eq, Fin.ext_iff, Fin.val_zero]; omega
  · simp only [cone, mem_ofPred_eq]; omega
  all_goals
    have := val_sub_one i
    have := i.isLt
    simp only [cone, mem_singleton_iff, mem_ofPred_eq, Fin.ext_iff, Fin.val_zero]
    omega

private theorem place_mem_slotAlgebra (l : Fin n) (v : H →L[ℂ] H) :
    place l v ∈ slotAlgebra H {l} :=
  mem_slotAlgebra.2 fun _ hj _ ↦ place_commute (fun e ↦ hj e.symm) _ _

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- The sharp form: at stage `k` the operator lives on the labels from `4 - 6 * 2 ^ k` to
`6 * 2 ^ k - 5` modulo the number of cuts. -/
private theorem exists_charge_gates_cone (D : MovingVacuumData A R) (u : unitary (H →L[ℂ] H))
    (k : ℕ) :
    ∃ P : (Fin (cutCount D.m k) → UnitAddCircle) →
        unitary (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k)),
      (∀ x ζ, (P x).val (D.cutGates k x ζ) =
        D.cutGates k x (HilbertTensorPow.place 0 (u : H →L[ℂ] H) ζ)) ∧
      (∀ x, (P x).val ∈ slotAlgebra H (cone (cutCount D.m k) (6 * 2 ^ k))) ∧
      ∀ x x', (∀ l ∈ cone (cutCount D.m k) (6 * 2 ^ k), x l = x' l) → P x = P x' := by
  induction k with
  | zero =>
    let U : unitary (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m) :=
      ⟨place 0 u.val, Unitary.map_mem (place 0) u.2⟩
    let Q (x : Fin D.m → UnitAddCircle) :
        unitary (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m) :=
      ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x 0) : H →L[ℂ] H),
        map_mem_unitary (D.rotation.onCircle (x 0)).2⟩
    let M (x : Fin D.m → UnitAddCircle) := moveGates D.V fun i ↦ D.W 0 (x i - x 0)
    obtain ⟨S₁, h₁, h₂, hS, hS₁⟩ := zero_moves (n := D.m)
    have hU : U.val ∈ slotAlgebra H {0} := place_mem_slotAlgebra 0 u.val
    refine ⟨fun x ↦ Q x * (M x * U * star (M x)) * star (Q x), fun x ζ ↦ ?_, fun x ↦ ?_,
      fun x x' h ↦ Subtype.ext ?_⟩
    · have e : Q x * (M x * U * star (M x)) * star (Q x) * (Q x * M x) = Q x * M x * U := by
        have h : star (Q x) * (Q x * M x) = M x := by
          rw [← mul_assoc, Unitary.star_mul_self, one_mul]
        rw [mul_assoc _ (star (Q x)), h, mul_assoc, mul_assoc (M x * U), Unitary.star_mul_self,
          mul_one, ← mul_assoc]
      exact congrArg (fun X : unitary (HilbertTensorPow H D.m →L[ℂ] HilbertTensorPow H D.m) ↦
        X.val ζ) e
    · exact conj_map_mem_slotAlgebra (D.rotation.onCircle (x 0)).2
        (moveGates_conj_mem D.even h₁ h₂ hS hS₁ hU _ _)
    · have h₀ : x (0 : Fin D.m) = x' (0 : Fin D.m) := h (0 : Fin D.m) (h₂ (h₁ rfl))
      have hM : (M x).val * U.val * star (M x).val = (M x').val * U.val * star (M x').val :=
        moveGates_conj_congr D.even h₁ h₂ hS hS₁ hU fun i hi ↦ ⟨rfl, by rw [h₀, h i hi]⟩
      have hQ : Q x = Q x' := by simp only [Q, h₀]
      change (Q x).val * ((M x).val * U.val * star (M x).val) * star (Q x).val = _
      rw [hM, hQ]
      rfl
  | succ k ih =>
    obtain ⟨P, hP, hloc, hdep⟩ := ih
    have hn : Even (cutCount D.m k) := by rw [cutCount_eq]; exact D.even.mul_left _
    have hcone : cone (cutCount D.m (k + 1)) (6 * 2 ^ (k + 1)) =
        cone (2 * cutCount D.m k) (2 * (6 * 2 ^ k)) := by
      rw [pow_succ, mul_comm (2 ^ k), mul_left_comm]; rfl
    rw [hcone]
    let E := Unitary.map (StarMonoidHom.ofClass
      (extendSlots (H := H) (evenLabel (n := cutCount D.m k))))
    let M (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) :=
      moveGates (fun i ↦ D.W k (z (evenLabel i))) fun i ↦ D.W (k + 1) (z (evenLabel i))
    let B (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) :=
      insertGates (fun i ↦ D.S (z (oddLabel i))) fun i ↦ D.W (k + 1) (z (oddLabel i))
    refine ⟨fun z ↦ B z * E (M z * P (z ∘ evenLabel) * star (M z)) * star (B z), fun z ζ ↦ ?_,
      fun z ↦ stage_mem hn (hloc _) _ _ _ _, fun z z' h ↦ Subtype.ext ?_⟩
    · set X := M z * P (z ∘ evenLabel) * star (M z) with hX
      have e₁ : B z * E X * star (B z) * B z = B z * E X := by
        rw [mul_assoc, Unitary.star_mul_self, mul_one]
      have e₂ : X * M z = M z * P (z ∘ evenLabel) := by
        rw [hX, mul_assoc, Unitary.star_mul_self, mul_one]
      set η := D.cutGates k (z ∘ evenLabel) ζ with hη
      set F := fillSlots (evenLabel (n := cutCount D.m k)) A.vacuum A.vacuum_norm
      have h₁ : (B z * E X * star (B z)).val ((B z).val (F ((M z).val η))) =
          (B z).val ((E X).val (F ((M z).val η))) :=
        congrArg (fun Y ↦ Y.val (F ((M z).val η))) e₁
      have h₂ : (E X).val (F ((M z).val η)) = F (X.val ((M z).val η)) :=
        DFunLike.congr_fun (extendSlots_fillSlots evenLabel A.vacuum A.vacuum_norm X.val) _
      have h₃ : X.val ((M z).val η) = (M z).val ((P (z ∘ evenLabel)).val η) :=
        congrArg (fun Y ↦ Y.val η) e₂
      refine (congrArg _ (D.cutGates_succ_apply k z ζ)).trans (h₁.trans ?_)
      rw [h₂, h₃, hη, hP]
      exact (D.cutGates_succ_apply k z _).symm
    · have hd : P (z ∘ evenLabel) = P (z' ∘ evenLabel) := hdep _ _ fun l hl ↦
        h _ (image_wideCone_subset (mem_image_of_mem _ (by
          simp only [cone, wideCone, mem_ofPred_eq] at hl ⊢; omega)))
      simp only [hd]
      exact stage_congr hn (hloc _) (fun i hi ↦ by rw [h _ hi]; exact ⟨rfl, rfl⟩)
        fun i hi ↦ by rw [h _ hi]; exact ⟨rfl, rfl⟩

/-- **The light cone of slot 0.** The gates of stage `k` carry a unitary `u` in slot `0` of the
reference copies to a unitary `P x`, which commutes with every operator in a slot at distance at
least `6 * 2 ^ k` from the label `0` and depends only on the cuts that are nearer. The unitary `u`
is arbitrary. `module: charge-gates.exists` -/
theorem exists_charge_gates (D : MovingVacuumData A R) (u : unitary (H →L[ℂ] H)) (k : ℕ) :
    ∃ P : (Fin (cutCount D.m k) → UnitAddCircle) →
        unitary (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k)),
      (∀ x ζ, (P x).val (D.cutGates k x ζ) =
        D.cutGates k x (HilbertTensorPow.place 0 (u : H →L[ℂ] H) ζ)) ∧
      (∀ x (l : Fin (cutCount D.m k)), 6 * 2 ^ k ≤ l.val → l.val + 6 * 2 ^ k < cutCount D.m k →
        ∀ v : H →L[ℂ] H, Commute (P x).val (HilbertTensorPow.place l v)) ∧
      ∀ x x', (∀ l : Fin (cutCount D.m k),
        l.val < 6 * 2 ^ k ∨ cutCount D.m k ≤ l.val + 6 * 2 ^ k → x l = x' l) → P x = P x' := by
  obtain ⟨P, hP, hloc, hdep⟩ := D.exists_charge_gates_cone u k
  refine ⟨P, hP, fun x l h₁ h₂ v ↦ mem_slotAlgebra.1 (hloc x) l (fun hl ↦ ?_) v,
    fun x x' h ↦ hdep x x' fun l hl ↦ h l ?_⟩ <;>
  · simp only [cone, mem_ofPred_eq] at hl
    omega

end MovingVacuumData

end CftAnyons
