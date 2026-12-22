/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutMoves
public import CftAnyons.Defs.TensorPlaceAll
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! # Two-slot gates between moving frames

A frame is a unitary in every slot of a tensor power. A gate that carries the frame `w` in its two
slots to the frame `w'` carries the product of the frames over all slots along. So the gates of the
moves and of the insertions can be written in the frames of the places. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-- Conjugation by a unitary in every slot acts on a two-slot operator through its two slots. -/
private theorem placeAll_mul_placePair_mul_star {w : Fin n → H →L[ℂ] H}
    (hw : ∀ l, w l ∈ unitary (H →L[ℂ] H)) {i j : Fin n} (h : i ≠ j) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    placeAll w * placePair i j h T * star (placeAll w) =
      placePair i j h
        (HilbertTensor.map (w i) (w j) * T * star (HilbertTensor.map (w i) (w j))) := by
  let P : unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ⟨placeAll w, placeAll_mem_unitary hw⟩
  let Q : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map (w i) (w j), HilbertTensor.map_mem_unitary (hw i) (hw j)⟩
  have hP : star P.val * P.val = 1 := Unitary.star_mul_self_of_mem P.2
  have hQ : star Q.val * Q.val = 1 := Unitary.star_mul_self_of_mem Q.2
  let φ : (H ⊗̂ H →L[ℂ] H ⊗̂ H) →⋆ₐ[ℂ] (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
    ((Unitary.conjStarAlgAut ℂ _ (star P)).toStarAlgHom.comp (placePair i j h)).comp
      (Unitary.conjStarAlgAut ℂ _ Q).toStarAlgHom
  have hφ (S : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
      φ S = star P.val * placePair i j h (Q.val * S * star Q.val) * P.val := by
    change (star P).val * placePair i j h (Q.val * S * star Q.val) * star (star P).val = _
    simp
  have key : φ = placePair i j h := eq_placePair i j h fun a b ↦ by
    have hm : Q.val * HilbertTensor.map a b * star Q.val =
        HilbertTensor.map (w i * a * star (w i)) (w j * b * star (w j)) := by
      change HilbertTensor.map (w i) (w j) * _ * star (HilbertTensor.map (w i) (w j)) = _
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    rw [hφ, hm, placePair_map, ← placeAll_mul_place_mul_star hw, ← placeAll_mul_place_mul_star hw]
    change star P.val * ((P.val * _ * star P.val) * (P.val * _ * star P.val)) * P.val = _
    simp only [mul_assoc, hP, mul_one]
    rw [← mul_assoc (star P.val) P.val, hP, one_mul, ← mul_assoc (star P.val) P.val, hP, one_mul]
  have hT := hφ T
  rw [key] at hT
  have hP' : P.val * star P.val = 1 := Unitary.mul_star_self_of_mem P.2
  change P.val * _ * star P.val = placePair i j h (Q.val * T * star Q.val)
  rw [hT]
  simp only [mul_assoc, hP', mul_one]
  rw [← mul_assoc, hP', one_mul]

/-- A gate that carries the frame `w` in its two slots to the frame `w'` carries the product of `w`
over all slots to that of `w'`, if the two frames agree in the other slots. -/
private theorem placePair_mul_placeAll {w w' : Fin n → H →L[ℂ] H}
    (hw : ∀ l, w l ∈ unitary (H →L[ℂ] H)) {i j : Fin n} (h : i ≠ j)
    (hww : ∀ l, l ≠ i → l ≠ j → w' l = w l) {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hT : T * HilbertTensor.map (w i) (w j) = HilbertTensor.map (w' i) (w' j) * T') :
    placePair i j h T * placeAll w = placeAll w' * placePair i j h T' := by
  have hu (l) : star (w l) * w l = 1 := Unitary.star_mul_self_of_mem (hw l)
  have hP : star (placeAll w) * placeAll w = 1 :=
    Unitary.star_mul_self_of_mem (placeAll_mem_unitary hw)
  have hQ : HilbertTensor.map (w i) (w j) * star (HilbertTensor.map (w i) (w j)) = 1 :=
    Unitary.mul_star_self_of_mem (HilbertTensor.map_mem_unitary (hw i) (hw j))
  -- The change of frames happens in the two slots.
  have hd : placeAll w' = placePair i j h (HilbertTensor.map (w' i) (w' j) *
      star (HilbertTensor.map (w i) (w j))) * placeAll w := by
    have e : HilbertTensor.map (w' i) (w' j) * star (HilbertTensor.map (w i) (w j)) =
        HilbertTensor.map (w' i * star (w i)) (w' j * star (w j)) := by
      rw [HilbertTensor.star_map]
      exact HilbertTensor.ext_tmul fun x y ↦ by simp [mul_apply_eq_comp]
    have hs (l) (x : H) : star (w l) (w l x) = x :=
      congrArg (fun S : H →L[ℂ] H ↦ S x) (hu l)
    rw [e, placePair_map]
    refine ext_ptmul fun v ↦ ?_
    simp only [mul_apply_eq_comp, place_ptmul, placeAll_ptmul]
    congr 1
    funext l
    by_cases hi : l = i
    · subst hi; simp [h, hs]
    · by_cases hj : l = j
      · subst hj; simp [hi, hs]
      · simp [hi, hj, hww l hi hj]
  have hc : placeAll w * placePair i j h T' = placePair i j h (HilbertTensor.map (w i) (w j) * T' *
      star (HilbertTensor.map (w i) (w j))) * placeAll w := by
    rw [← placeAll_mul_placePair_mul_star hw, mul_assoc, hP, mul_one]
  have hs : star (HilbertTensor.map (w i) (w j)) * HilbertTensor.map (w i) (w j) = 1 :=
    Unitary.star_mul_self_of_mem (HilbertTensor.map_mem_unitary (hw i) (hw j))
  rw [hd, mul_assoc, hc, ← mul_assoc, ← map_mul]
  congr 2
  rw [mul_assoc, ← mul_assoc (star _), ← mul_assoc (star _), hs, one_mul, ← mul_assoc, ← hT,
    mul_assoc, hQ, mul_one]

/-! ### The even gates -/

section moves

variable [NeZero n]

/-- On a ring of even length neighbouring labels have different parity. -/
private theorem val_sub_one_mod_two (hn : Even n) (i : Fin n) :
    (i - 1).val % 2 = (i.val + 1) % 2 := by
  obtain ⟨d, hd⟩ := hn
  have hn₀ := NeZero.pos n
  have h1 : ((1 : Fin n) : ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hi := i.isLt
  rw [Fin.sub_def]
  simp only [h1]
  rcases Nat.eq_zero_or_pos i.val with h | h
  · rw [h, add_zero, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
    omega
  · rw [show n - 1 + i.val = i.val - 1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show i.val - 1 < n by omega)]
    omega

/-- The gates of some even cuts change the frames of the slots at these cuts from `u` to `u'`. -/
private theorem prod_even_mul_placeAll (hn : Even n) (hi : ∀ i : Fin n, i - 1 ≠ i)
    {u u' : Fin n → H →L[ℂ] H} (hu : ∀ l, u l ∈ unitary (H →L[ℂ] H))
    (hu' : ∀ l, u' l ∈ unitary (H →L[ℂ] H)) {G T : Fin n → H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hG : ∀ i : Fin n, i.val % 2 = 0 → G i * HilbertTensor.map (u (i - 1)) (u i) =
      HilbertTensor.map (u' (i - 1)) (u' i) * T i) (L : List (Fin n)) (hL : L.Nodup)
    (hL' : ∀ i ∈ L, i.val % 2 = 0) :
    (L.map fun i ↦ placePair (i - 1) i (hi i) (G i)).prod * placeAll u =
      placeAll (fun l ↦ if l ∈ L ∨ l + 1 ∈ L then u' l else u l) *
        (L.map fun i ↦ placePair (i - 1) i (hi i) (T i)).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.nodup_cons] at hL
    have hi₀ := hL' i List.mem_cons_self
    have hL₀ : ∀ i ∈ L, i.val % 2 = 0 := fun k hk ↦ hL' k (List.mem_cons_of_mem _ hk)
    have hpar := val_sub_one_mod_two hn
    -- The slots `i - 1` and `i` belong to no other even cut.
    have h₁ : ¬ (i ∈ L ∨ i + 1 ∈ L) := by
      rintro (h | h)
      · exact hL.1 h
      · have := hpar (i + 1)
        rw [add_sub_cancel_right] at this
        have := hL₀ _ h
        omega
    have h₂ : ¬ (i - 1 ∈ L ∨ i - 1 + 1 ∈ L) := by
      rw [sub_add_cancel]
      rintro (h | h)
      · have := hpar i
        have := hL₀ _ h
        omega
      · exact hL.1 h
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih hL.2 hL₀,
      ← mul_assoc, ← mul_assoc]
    congr 1
    refine placePair_mul_placeAll (fun l ↦ ?_) (hi i) (fun l hl hl' ↦ ?_) ?_
    · split_ifs
      exacts [hu' l, hu l]
    · have : l + 1 ≠ i := fun h ↦ hl (by rw [← h, add_sub_cancel_right])
      simp only [List.mem_cons, hl', this, false_or]
    · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left (Or.inl List.mem_cons_self),
        ite_eq_left (Or.inr (by rw [sub_add_cancel]; exact List.mem_cons_self))]
      exact hG i hi₀

/-- The gates of all even cuts change the frames of all slots from `u` to `u'`. -/
private theorem prod_all_even_mul_placeAll (hn : Even n) (hi : ∀ i : Fin n, i - 1 ≠ i)
    {u u' : Fin n → H →L[ℂ] H} (hu : ∀ l, u l ∈ unitary (H →L[ℂ] H))
    (hu' : ∀ l, u' l ∈ unitary (H →L[ℂ] H)) {G T : Fin n → H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hG : ∀ i : Fin n, i.val % 2 = 0 → G i * HilbertTensor.map (u (i - 1)) (u i) =
      HilbertTensor.map (u' (i - 1)) (u' i) * T i) :
    (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
        placePair (i - 1) i (hi i) (G i)).prod * placeAll u =
      placeAll u' * (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
        placePair (i - 1) i (hi i) (T i)).prod := by
  rw [prod_even_mul_placeAll hn hi hu hu' hG _ ((List.nodup_finRange n).filter _) (by simp)]
  congr 2
  funext l
  refine ite_eq_left ?_
  have := val_sub_one_mod_two hn (l + 1)
  rw [add_sub_cancel_right] at this
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  omega

end moves

/-- Gates that keep the frame `w` commute with the product of `w` over all slots. -/
private theorem prod_mul_placeAll {ι : Type*} {w : Fin n → H →L[ℂ] H}
    (hw : ∀ l, w l ∈ unitary (H →L[ℂ] H)) {s t : ι → Fin n} (hst : ∀ i, s i ≠ t i)
    {G T : ι → H ⊗̂ H →L[ℂ] H ⊗̂ H} (L : List ι)
    (hG : ∀ i ∈ L, G i * HilbertTensor.map (w (s i)) (w (t i)) =
      HilbertTensor.map (w (s i)) (w (t i)) * T i) :
    (L.map fun i ↦ placePair (s i) (t i) (hst i) (G i)).prod * placeAll w =
      placeAll w * (L.map fun i ↦ placePair (s i) (t i) (hst i) (T i)).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc,
      ih fun k hk ↦ hG k (List.mem_cons_of_mem _ hk), ← mul_assoc, ← mul_assoc,
      placePair_mul_placeAll hw (hst i) (fun _ _ _ ↦ rfl) (hG i List.mem_cons_self)]

/-! ### Fresh slots and the whole step -/

/-- A frame that fixes `ω` in the fresh slots passes through the filling with `ω`. -/
private theorem fillSlots_placeAll {ω : H} (hω : ‖ω‖ = 1) {u v : Fin n → H →L[ℂ] H}
    (hv : ∀ i, v i ω = ω) (ζ : HilbertTensorPow H n) :
    fillSlots evenLabel ω hω (placeAll u ζ) =
      placeAll (interleave u v) (fillSlots evenLabel ω hω ζ) := by
  refine congrArg (fun S : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H (2 * n) ↦ S ζ)
    (ext_ptmul (f := (fillSlots evenLabel ω hω).toContinuousLinearMap ∘L placeAll u)
      (g := placeAll (interleave u v) ∘L (fillSlots evenLabel ω hω).toContinuousLinearMap)
      fun x ↦ ?_)
  change fillSlots evenLabel ω hω (placeAll u (ptmul x)) =
    placeAll (interleave u v) (fillSlots evenLabel ω hω (ptmul x))
  rw [placeAll_ptmul, fillSlots_ptmul, fillSlots_ptmul, placeAll_ptmul]
  congr 1
  funext l
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
  · rw [evenLabel.injective.extend_apply, evenLabel.injective.extend_apply, interleave_evenLabel]
  · have h : ¬ ∃ j, evenLabel j = oddLabel i := fun ⟨j, hj⟩ ↦ evenLabel_ne_oddLabel j i hj
    rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, interleave_oddLabel, hv]

/-- The even move gates turn the frames `u` of the slots into `u'`, the odd ones and the insertions
keep the new frames. Their product with the frame `u` is the product of the bare gates with the new
frame. `module: cut-refinement.exists` -/
theorem prod_framed_gates [NeZero n] (hn : Even n) (hi : ∀ i : Fin n, i - 1 ≠ i)
    {u u' v : Fin n → H →L[ℂ] H} (hu : ∀ l, u l ∈ unitary (H →L[ℂ] H))
    (hu' : ∀ l, u' l ∈ unitary (H →L[ℂ] H)) (hv : ∀ l, v l ∈ unitary (H →L[ℂ] H))
    {ω : H} (hω : ‖ω‖ = 1) (hvω : ∀ i, v i ω = ω) (V V' S V'' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H)
    {G K : Fin n → H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hG₀ : ∀ i : Fin n, i.val % 2 = 0 → G i * HilbertTensor.map (u (i - 1)) (u i) =
      HilbertTensor.map (u' (i - 1)) (u' i) * (transitionGate (V i) (V' i)).val)
    (hG₁ : ∀ i : Fin n, i.val % 2 = 1 → G i * HilbertTensor.map (u' (i - 1)) (u' i) =
      HilbertTensor.map (u' (i - 1)) (u' i) * (transitionGate (V i) (V' i)).val)
    (hK : ∀ i, K i * HilbertTensor.map (u' i) (v i) =
      HilbertTensor.map (u' i) (v i) * (transitionGate (S i) (V'' i)).val)
    (ζ : HilbertTensorPow H n) :
    ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
        (evenLabel_ne_oddLabel i i) (K i)).prod
      (fillSlots evenLabel ω hω
        ((((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
            placePair (i - 1) i (hi i) (G i)).prod
          ((((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
            placePair (i - 1) i (hi i) (G i)).prod (placeAll u ζ)))) =
      placeAll (interleave u' v) ((insertGates S V'').val
        (fillSlots evenLabel ω hω ((moveGates V V').val ζ))) := by
  have happ {m : ℕ} {P Q P' Q' : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m}
      (h : P * Q = P' * Q') (z) : P (Q z) = P' (Q' z) :=
    congrArg (fun S : HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m ↦ S z) h
  have hz (l) : interleave u' v l ∈ unitary (H →L[ℂ] H) := by
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := eq_evenLabel_or_oddLabel l
    · rw [interleave_evenLabel]; exact hu' i
    · rw [interleave_oddLabel]; exact hv i
  rw [happ (prod_all_even_mul_placeAll hn hi hu hu' hG₀),
    happ (prod_mul_placeAll hu' hi _ fun i h ↦ hG₁ i (by simpa using h)),
    fillSlots_placeAll hω hvω,
    happ (prod_mul_placeAll hz (fun i ↦ evenLabel_ne_oddLabel i i) (List.finRange n) fun i _ ↦ by
      rw [interleave_evenLabel, interleave_oddLabel]; exact hK i),
    insertGates_val, moveGates_val V V' hi]
  rfl

end CftAnyons
