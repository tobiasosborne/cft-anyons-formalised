/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.InterleavedLabels
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.TransitionGate
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.TransitionGateRules

/-! # Insertion of one cut in every cell of a pasted representation

The old slot `i` becomes `2 i` and the slot `2 i + 1` is fresh. The gate of cell `i` distributes the
algebra of the enlarged cell `i` over these two slots. The gates act on disjoint pairs of slots.
Strong additivity of the net is not used. The example at the end moves sixteen cuts of the trivial
net and then inserts one cut in every new cell. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### Placed gates and permutations -/

/-- A permutation of the slots moves placements. -/
private theorem permUnitary_conj_place (σ : Equiv.Perm (Fin n)) (k : Fin n) (a : H →L[ℂ] H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (place k a) = place (σ k) a := by
  ext z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have := congrArg (fun S : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n ↦
    S ((permUnitary (E := H) σ).symm z)) (permUnitary_place σ k a)
  simpa using this

section gate
variable {W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} {i j : Fin n} (h : i ≠ j)

private theorem placeGate_star_mul : star (placePair i j h (transitionGate W W' :
    H ⊗̂ H →L[ℂ] H ⊗̂ H)) *
    placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.coe_star_mul_self, _root_.map_one]

private theorem placeGate_mul_star : placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) *
    star (placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H)) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.mul_star_self_of_mem (transitionGate W W').2,
      _root_.map_one]

/-- The placed gate as a unitary. -/
private noncomputable def placeGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  ⟨placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H),
    placeGate_star_mul h, placeGate_mul_star h⟩

private theorem conj_of_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (G : unitary (K →L[ℂ] K)) {T T' : K →L[ℂ] K}
    (hc : (G : K →L[ℂ] K) * T = T' * G) : (G : K →L[ℂ] K) * T * star (G : K →L[ℂ] K) = T' := by
  rw [hc, mul_assoc, Unitary.mul_star_self_of_mem G.2, mul_one]


end gate

namespace CircleNet

variable {A : CircleNet H}

/-- Arcs one turn apart are equal. -/
private theorem image_shift (a b : ℝ) :
    circleTurnPoint '' Ioo (a + 1) (b + 1) = circleTurnPoint '' Ioo a b := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic.sub_eq t⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic t⟩

private theorem sub_one_ne' [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun he ↦ by
  have h₁ : (1 : Fin n) = 0 := by simpa using sub_eq_self.1 he
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem IsTwoCopyTransition.left_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x - 1 / 8) (x - r)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map a 1 :=
  hW.left a (A.algebras.monotone hI ha)

private theorem IsTwoCopyTransition.right_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x + r) (x + 1 / 8)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map 1 a :=
  hW.right a (A.algebras.monotone hI ha)

variable [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

private theorem val_add_one' {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 < m then a.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

omit [NeZero n] in
private theorem placePair_congr {i i' j j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' :
    i' ≠ j')
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : placePair i j h T = placePair i' j' h' T := by
  subst hi hj; rfl

/-- The distance from `x (j + 1)` to the next cut of `j` is `0` or `1` and does not depend on the
cuts. -/
private theorem nextCut_sub_eq (x X : Fin n → ℝ) (j : Fin n) :
    nextCut X j = nextCut x j + (X (j + 1) - x (j + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · have h0 : j + 1 = 0 := Fin.ext (by rw [val_add_one', ite_eq_right h, Fin.val_zero])
    rw [h0]; ring

/-- The gaps between the cuts add up to one turn. -/
private theorem sum_gap (x : Fin n → ℝ) : ∑ i, (nextCut x i - x i) = 1 := by
  have h (i : Fin n) : nextCut x i = x (i + 1) + if i = -1 then 1 else 0 := by
    have h0 : i = -1 ↔ ¬ i.val + 1 < n := by
      rw [eq_neg_iff_add_eq_zero, Fin.ext_iff, val_add_one', Fin.val_zero]
      split_ifs <;> simp_all
    unfold nextCut
    by_cases hi : i.val + 1 < n
    · rw [ite_eq_left hi, ite_eq_right (fun e ↦ h0.1 e hi), add_zero]
    · rw [ite_eq_right hi, ite_eq_left (h0.2 hi), h0.2 hi, neg_add_cancel]
  have h₁ : ∑ i, x (i + 1) = ∑ i, x i := Equiv.sum_comp (Equiv.addRight (1 : Fin n)) x
  simp [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, h₁]

/-- If every gap is less than `1 / k` turns, there are more than `k` cuts. -/
private theorem lt_of_gap_lt (x : Fin n → ℝ) {k : ℕ} (hk : 0 < k)
    (h : ∀ i, nextCut x i - x i < 1 / k) : k < n := by
  have h₁ : ∑ i, (nextCut x i - x i) < ∑ _i : Fin n, (1 / k : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun i _ ↦ h i
  rw [sum_gap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div, one_lt_div (by exact_mod_cast hk)] at h₁
  exact_mod_cast h₁

/-! ### Interleaved cuts -/

/-- The cut after an old cut is the cut inserted after it. -/
theorem nextCut_evenLabel (x y : Fin n → ℝ) (i : Fin n) : nextCut (interleave x y)
    (evenLabel i) = y i := by
  unfold nextCut
  rw [ite_eq_left (by rw [val_evenLabel]; omega), evenLabel_add_one, interleave_oddLabel]

/-- The cut after an inserted cut is the next old one, also at the seam. -/
theorem nextCut_oddLabel (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (oddLabel i) = nextCut x i := by
  unfold nextCut
  rw [oddLabel_add_one, interleave_evenLabel, show (0 : Fin (2 * n)) = evenLabel 0 from Fin.ext (by
    rw [val_evenLabel, Fin.val_zero, Fin.val_zero]), interleave_evenLabel, val_oddLabel]
  split_ifs <;> first | rfl | omega

/-- One cut in every core, with room for its middle, gives circle cuts. -/
theorem _root_.CftAnyons.IsCircleCuts.interleave {y ρ : Fin n → ℝ} (hx : IsCircleCuts x r)
    (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8) (hl : ∀ i, x i + r i < y i - ρ i)
    (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1)) :
    IsCircleCuts (interleave x y) (interleave r ρ) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases eq_evenLabel_or_oddLabel m with ⟨i,
      rfl⟩ | ⟨i, rfl⟩
  · rw [interleave_evenLabel]; exact hx.pos i
  · rw [interleave_oddLabel]; exact hρ i
  · rw [interleave_evenLabel]; exact hx.small i
  · rw [interleave_oddLabel]; exact hρ' i
  · rw [nextCut_evenLabel, evenLabel_add_one, interleave_evenLabel, interleave_evenLabel,
      interleave_oddLabel]; exact hl i
  · rw [nextCut_oddLabel, oddLabel_add_one, interleave_evenLabel, interleave_oddLabel,
      interleave_oddLabel]; exact hr i

omit [NeZero n] in
/-- A product of operators acts through its factor `i` where the others commute. -/
private theorem prod_mul_of_factor {ι G : Type*} [Monoid G] {l : List ι} (hl : l.Nodup) (g : ι → G)
    {i : ι} (hi : i ∈ l) {T T' : G} (h : g i * T = T' * g i)
    (hc : ∀ j, j ≠ i → Commute (g j) T ∧ Commute (g j) T') :
    (l.map g).prod * T = T' * (l.map g).prod := by
  have hrest (l : List ι) (hl : i ∉ l) (T : G) (hT : ∀ j, j ≠ i → Commute (g j) T) :
      Commute (l.map g).prod T := by
    refine Commute.list_prod_left _ _ fun b hb ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact hT j fun e ↦ hl (e ▸ hj)
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases hk : k = i
    · subst hk
      rw [mul_assoc, (hrest l hl.1 T fun j hj ↦ (hc j hj).1).eq, ← mul_assoc, h, mul_assoc]
    · rw [mul_assoc, ih hl.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hk)), ← mul_assoc,
        (hc k hk).2.eq, mul_assoc]

/-- The product of the insertion gates of all cells. They act on disjoint pairs of slots. -/
private noncomputable def insertGates (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦ placeGate (evenLabel_ne_oddLabel i i) (S i) (V i)).prod

omit [NeZero n] in
private theorem insertGates_val (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) : (insertGates S V).val =
    ((List.finRange n).map fun i ↦ (placeGate (evenLabel_ne_oddLabel i i) (S i)
        (V i)).val).prod := by
  rw [insertGates, Submonoid.coe_list_prod, List.map_map]
  rfl

/-- Insertion in every cell at once. One new cut `y i` in each cell `i`. The old slot `i` becomes
`2 i`, the fresh slot after it is `2 i + 1`. -/
private theorem IsPasted.insertAll (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {y ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8)
    (hl : ∀ i, x i + r i < y i - ρ i) (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1))
    (hl' : ∀ i, y i - 1 / 8 ≤ x i - r i) (hr' : ∀ i, nextCut x i + r (i + 1) ≤ y i + 1 / 8)
    {V S : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (y i) (ρ i) (hρ i) (hρ' i) (V i))
    (hS : ∀ i, ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, (S i).conjStarAlgEquiv a = HilbertTensor.map a 1) :
    A.IsPasted (interleave x y) (interleave r ρ) (interleave W V)
      (fun I a ↦ (insertGates S V).val * extendSlots evenLabel (π I a) * star
          (insertGates S V).val) := by
  let G := insertGates S V
  -- The product acts on what is placed in the slots of cell `i` through the gate of cell `i`.
  have factor (i : Fin n) {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
      (hT : (transitionGate (S i) (V i)).val * T = T' * (transitionGate (S i) (V i)).val) :
      G.val * placePair _ _ (evenLabel_ne_oddLabel i i) T = placePair _ _
          (evenLabel_ne_oddLabel i i) T' * G.val := by
    rw [show G.val = _ from insertGates_val S V]
    have hc (j : Fin n) (hj : j ≠ i) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
        Commute (placeGate (evenLabel_ne_oddLabel j j) (S j) (V j)).val (placePair _ _
            (evenLabel_ne_oddLabel i i) T) :=
      commute_placePair_placePair _ _ (evenLabel.injective.ne hj) (evenLabel_ne_oddLabel j i)
          (evenLabel_ne_oddLabel i j).symm
        (oddLabel.injective.ne hj) _ _
    refine prod_mul_of_factor (List.nodup_finRange n)
      (fun i ↦ (placeGate (evenLabel_ne_oddLabel i i) (S i) (V i)).val) (List.mem_finRange i) ?_
      fun j hj ↦ ⟨hc j hj T, hc j hj T'⟩
    change placePair _ _ _ _ * _ = _ * placePair _ _ _ _
    rw [← _root_.map_mul, hT, _root_.map_mul]
  have hev (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (evenLabel_ne_oddLabel i i) (HilbertTensor.map a 1) = place
          (evenLabel i) a := by
    rw [placePair_map, _root_.map_one, mul_one]
  have hod (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (evenLabel_ne_oddLabel i i) (HilbertTensor.map 1 a) = place (oddLabel i) a := by
    rw [placePair_map, _root_.map_one, one_mul]
  have g₁ (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a =
        placePair _ _ (evenLabel_ne_oddLabel i i) ((V i).conjStarAlgEquiv a) * G.val := by
    rw [← hev, ← hS i I hI a ha]
    exact factor i (transitionGate_mul_conj _ _ a)
  have gl (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (y i - ρ i)) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a = place (evenLabel i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_right
        (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha,
      (hV i).left_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_left (hl' i)))) ha, hev]
  have gr (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (y i + ρ i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evenLabel i) a = place (oddLabel i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_left
        (by linarith [hl i, hρ i, hx.pos i])))) ha,
      (hV i).right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_right (hr' i)))) ha, hod]
  refine ⟨(h.family.starAlgHom_comp (extendSlots evenLabel) (isNormalOn_extendSlots _)).conj G,
    fun m I hI a ha ↦ conj_of_commute G ?_, fun m hm I hI a ha ↦ conj_of_commute G ?_⟩ <;>
    rcases eq_evenLabel_or_oddLabel m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [nextCut_evenLabel, evenLabel_add_one, interleave_evenLabel, interleave_evenLabel,
      interleave_oddLabel] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_right
      (by linarith [hr i, hρ i])))) a ha, extendSlots_place]
    exact gl i (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith [hx.pos i])))) ha
  · rw [nextCut_oddLabel, oddLabel_add_one, interleave_evenLabel, interleave_oddLabel,
      interleave_oddLabel] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_left
      (by linarith [hl i, hρ i])))) a ha, extendSlots_place]
    exact gr i (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith [hx.pos (i + 1)])))) ha
  · -- an old middle: its left leg moves to the fresh slot of the cell before it
    simp only [interleave_evenLabel] at hI ⊢
    have hj₁ := sub_one_ne' hn i
    let M : ProperArc := .ofTurnIoo (x i - r i) (x i + r i) (by linarith [hx.pos i])
      (by linarith [hx.small i])
    have hY := (hW i).middle a (A.algebras.monotone (show I ≤ M from hI) ha)
    rw [h.middle i hj₁ I hI a ha, extendSlots_placePair]
    have hM : (M : Set (OnePoint ℝ)) ⊆ circleTurnPoint ''
        Ioo (y (i - 1) + ρ (i - 1)) (nextCut x (i - 1) + r (i - 1 + 1)) := by
      have hr₁ := hr (i - 1)
      change circleTurnPoint '' Ioo (x i - r i) (x i + r i) ⊆ _
      rw [sub_add_cancel] at hr₁ ⊢
      rcases nextCut_sub_one x i with e | e <;> rw [e] at hr₁ ⊢
      · exact image_mono (Ioo_subset_Ioo_left hr₁.le)
      · rw [← image_shift]
        exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
    let σ := Equiv.swap (evenLabel (i - 1)) (oddLabel (i - 1))
    let F : unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
      Unitary.linearIsometryEquiv.symm (permUnitary σ)
    have hF {T T'} (hT : (permUnitary (E := H) σ).conjStarAlgEquiv T = T') :
        F.val * T = T' * F.val := by
      subst hT
      ext z
      simp [F, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    let C := star F.val * G.val
    have hFF : F.val * star F.val = 1 := Unitary.mul_star_self_of_mem F.2
    have hFF' : star F.val * F.val = 1 := Unitary.star_mul_self_of_mem F.2
    have hback {T T' : HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)}
        (h₁ : F.val * T = T' * F.val) (h₂ : G.val * T = T' * G.val) : Commute C T := by
      change star F.val * G.val * T = T * (star F.val * G.val)
      have h₃ : star F.val * T' = T * star F.val := by
        calc star F.val * T' = star F.val * (T' * F.val) * star F.val := by
              rw [mul_assoc, mul_assoc, hFF, mul_one]
          _ = T * star F.val := by rw [← h₁, ← mul_assoc, hFF', one_mul]
      rw [mul_assoc, h₂, ← mul_assoc, h₃, mul_assoc]
    have hσs : σ (evenLabel i) = evenLabel i :=
      Equiv.swap_apply_of_ne_of_ne (evenLabel.injective.ne hj₁.symm) (evenLabel_ne_oddLabel _ _)
    have hσp : σ (evenLabel (i - 1)) = oddLabel (i - 1) := Equiv.swap_apply_left _ _
    have hC := commute_placePair (evenLabel (i - 1)) (evenLabel i)
        (evenLabel.injective.ne hj₁) _ _ (C := C)
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσp]; exact gr (i - 1) (I := M) hM he))
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσs]
        exact gl i (I := M) (image_mono (Ioo_subset_Ioo_right (hl i).le)) he)) _ hY
    have hFY := hF (permUnitary_placePair σ (evenLabel.injective.ne hj₁) ((W i).conjStarAlgEquiv a))
    rw [placePair_congr (sub_eq_of_eq_add (by rw [oddLabel_add_one, sub_add_cancel])) rfl hm
      (evenLabel_ne_oddLabel _ _).symm]
    rw [placePair_congr hσp hσs _ (evenLabel_ne_oddLabel _ _).symm] at hFY
    have hGC : G.val = F.val * C := by
      change _ = F.val * (star F.val * G.val)
      rw [← mul_assoc, hFF, one_mul]
    change G.val * _ = _ * G.val
    rw [hGC, mul_assoc, hC.eq, ← mul_assoc, hFY, mul_assoc]
  · simp only [interleave_oddLabel] at hI ⊢
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i])
      (by linarith [hr i])))) a ha, extendSlots_place,
      placePair_congr (sub_eq_of_eq_add (evenLabel_add_one i).symm) rfl hm
          (evenLabel_ne_oddLabel i i)]
    exact g₁ i (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i, hρ i, hx.pos i])
      (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha

/-- **Insertion of one cut in every cell.** The new cut `y i` lies in cell `i`, the old slot `i`
becomes `2 i` and the fresh slot after it is `2 i + 1`. The unitary `S i` absorbs a fresh copy next
to the enlarged cell `i`. The hypotheses force at least five cuts.
`module: refinement-gates.insert_all` -/
theorem IsPasted.insert_all (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {y ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8)
    (hl : ∀ i, x i + r i < y i - ρ i) (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1))
    (hl' : ∀ i, y i - 1 / 8 ≤ x i - r i) (hr' : ∀ i, nextCut x i + r (i + 1) ≤ y i + 1 / 8)
    {V S : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (y i) (ρ i) (hρ i) (hρ' i) (V i))
    (hS : ∀ i, ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, (S i).conjStarAlgEquiv a = HilbertTensor.map a 1)
    {G : HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)}
    (hG : G = ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i) (transitionGate (S i) (V i)).val).prod) :
    5 ≤ n ∧ G ∈ unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) ∧
      IsCircleCuts (interleave x y) (interleave r ρ) ∧
      A.IsPasted (interleave x y) (interleave r ρ) (interleave W V)
        (fun I a ↦ G * extendSlots evenLabel (π I a) * star G) := by
  have h5 : 5 ≤ n := lt_of_gap_lt x (k := 4) (by norm_num) fun i ↦ by
    push_cast; linarith [hl' i, hr' i, hx.pos i, hx.pos (i + 1)]
  have hG' : G = (insertGates S V).val := by rw [hG, insertGates_val]; rfl
  subst hG'
  exact ⟨h5, (insertGates S V).2, hx.interleave hρ hρ' hl hr,
    h.insertAll (by omega) hx hW hρ hρ' hl hr hl' hr' hV hS⟩

omit [NeZero n] in
/-- For covariant families the insertion gates, applied after filling the new slots with the
vacuum, are covariant under the tensor powers of the rotations, and they are strongly continuous in
the new cuts.
`module: refinement-gates.family` -/
theorem insert_all_family {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    {S S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ))
    {G : (Fin n → ℝ) → (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n))}
    (hG : ∀ y, G y = ((List.finRange n).map fun i ↦ placePair (evenLabel i) (oddLabel i)
      (evenLabel_ne_oddLabel i i) (transitionGate (S (y i)) (S' (y i))).val).prod)
    {F : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H (2 * n)}
    (hF : F = (fillSlots evenLabel A.vacuum A.vacuum_norm).toContinuousLinearMap) :
    (∀ u y, (G (fun i ↦ y i + u) ∘L F) ∘L HilbertTensorPow.map n (R u : H →L[ℂ] H) =
        HilbertTensorPow.map (2 * n) (R u : H →L[ℂ] H) ∘L (G y ∘L F)) ∧
      ∀ z, Continuous fun y ↦ G y z := by
  constructor
  · intro u y
    have h := prod_gates_covariant (p := evenLabel) (q := oddLabel)
      (fun i ↦ evenLabel_ne_oddLabel i i) (R u) (V := fun i ↦ S (y i)) (V' := fun i ↦ S' (y i))
      (fun i ↦ hS u (y i)) (fun i ↦ hS' u (y i)) (List.finRange n)
    rw [ContinuousLinearMap.comp_assoc, hF, ← map_fillSlots _ _ (hR.vacuum u),
      ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, hG, hG]
    exact congrArg (· ∘L _) h
  · intro z
    have hc (i : Fin n) (z : H ⊗̂ H) : Continuous fun y : Fin n → ℝ ↦
        (transitionGate (S (y i)) (S' (y i))).val z := by
      have hφ : Continuous fun y : Fin n → ℝ ↦ (y i, y i) := by fun_prop
      exact (continuous_transitionGate hR hS hS' z).comp hφ
    simp only [hG]
    have h := continuous_prod_gates (p := evenLabel) (q := oddLabel)
      (fun i ↦ evenLabel_ne_oddLabel i i) (V := fun (y : Fin n → ℝ) i ↦ S (y i))
      (V' := fun y i ↦ S' (y i)) hc (List.finRange n)
    exact h z

omit [NeZero n] in
/-- Filling with a unit vector carries intertwiners from the vacuum to intertwiners from the
vacuum.
`module: refinement-gates.intertwiner` -/
theorem intertwiner_fillSlots {A : CircleNet H}
    {m : ℕ} (f : Fin n ↪ Fin m) (ω : H) (hω : ‖ω‖ = 1)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    {J : H →L[ℂ] HilbertTensorPow H n} (hJ : A.IsVacuumIntertwiner π J) :
    A.IsVacuumIntertwiner (fun I a ↦ extendSlots f (π I a))
      ((fillSlots f ω hω).toContinuousLinearMap ∘L J) := by
  intro I a ha
  rw [← ContinuousLinearMap.comp_assoc, extendSlots_fillSlots, ContinuousLinearMap.comp_assoc,
    hJ I a ha, ContinuousLinearMap.comp_assoc]

omit [NeZero n] in
/-- All hypotheses of `IsPasted.change_all` and `IsPasted.insert_all` hold together: sixteen cuts of
the trivial net are moved with halved radii, and then one cut is inserted in every new cell. -/
example : ∃ (x r x' r' y ρ : Fin 16 → ℝ) (W W' V S : Fin 16 → ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ)
    (π : ProperArc → (ℂ →L[ℂ] ℂ) → (HilbertTensorPow ℂ 16 →L[ℂ] HilbertTensorPow ℂ 16))
    (G : HilbertTensorPow ℂ 16 →L[ℂ] HilbertTensorPow ℂ 16)
    (G' : HilbertTensorPow ℂ (2 * 16) →L[ℂ] HilbertTensorPow ℂ (2 * 16)),
    trivialCircleNet.IsPasted x r W π ∧ (∀ i, x i ≠ x' i) ∧
      trivialCircleNet.IsPasted x' r' W' (fun I a ↦ G * π I a * star G) ∧
      G' = ((List.finRange 16).map fun i ↦ placePair (evenLabel i) (oddLabel i)
        (evenLabel_ne_oddLabel i i) (transitionGate (S i) (V i)).val).prod ∧
      trivialCircleNet.IsPasted (interleave x' y) (interleave r' ρ) (interleave W' V)
        (fun I a ↦ G' * extendSlots evenLabel (G * π I a * star G) * star G') := by
  let x : Fin 16 → ℝ := fun i ↦ i.val / 16
  let x' : Fin 16 → ℝ := fun i ↦ i.val / 16 + 1 / 1024
  let e : ℂ ≃ₗᵢ[ℂ] ℂ ⊗̂ ℂ := HilbertTensor.lid.symm
  have hnx (i : Fin 16) : nextCut x i = x i + 1 / 16 := by
    fin_cases i <;> simp [nextCut, x] <;> norm_num
  have hxx (i : Fin 16) : x' i = x i + 1 / 1024 := rfl
  have hnx' (i : Fin 16) : nextCut x' i = x i + 1 / 16 + 1 / 1024 := by
    rw [nextCut_sub_eq x x', hnx, hxx]; ring
  have hx : IsCircleCuts x fun _ ↦ 1 / 512 :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by rw [hnx]; linarith⟩
  have hx' : IsCircleCuts x' fun _ ↦ 1 / 1024 :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun i ↦ by rw [hnx', hxx]; linarith⟩
  have hs (a : ℂ →L[ℂ] ℂ) : a = algebraMap ℂ (ℂ →L[ℂ] ℂ) (a 1) := by
    ext; simp [Algebra.algebraMap_eq_smul_one]
  have hπ : trivialCircleNet.IsPasted x (fun _ ↦ 1 / 512) (fun _ ↦ e)
      fun _ ↦ place (0 : Fin 16) := by
    refine ⟨((CircleNet.isLocallyNormalRep_id trivialCircleNet univ).starAlgHom_comp (place 0)
      (isNormalOn_place 0)).isLocallyNormalFamily, fun i _ _ a _ ↦ ?_, fun i h _ _ a _ ↦ ?_⟩
    · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes]
    · rw [hs a, AlgHomClass.commutes, AlgHomClass.commutes, AlgHomClass.commutes]
  have hW (x r : ℝ) (h₀ : 0 < r) (h₁ : r < 1 / 8) :
      trivialCircleNet.IsTwoCopyTransition x r h₀ h₁ e :=
    trivialCircleNet_isTwoCopyTransition _ _ _ _ _
  have h := (hπ.change_all trivialCircleNet_isStronglyAdditive hx (fun i ↦ hW _ _ _ _)
    (x' := x') (r' := fun _ ↦ 1 / 1024) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun i ↦ by rw [hxx]; linarith) (fun i ↦ by rw [hxx]; linarith)
    (fun i ↦ by rw [hnx]; linarith) (fun i ↦ by rw [hnx']; linarith)
    (fun i ↦ by rw [hnx]; linarith) (fun i ↦ by rw [hnx, hxx]; linarith)
    (W' := fun _ ↦ e) (fun i ↦ hW _ _ _ _) (by decide) rfl).2.2
  refine ⟨x, _, x', _, fun i ↦ x' i + 1 / 32, fun _ ↦ 1 / 1024, _, _, fun _ ↦ e, fun _ ↦ e, _, _, _,
    hπ, fun i ↦ by rw [hxx]; linarith, h, rfl,
    (h.insert_all hx' (fun i ↦ hW _ _ _ _) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
      (fun i ↦ by linarith) (fun i ↦ by rw [hnx', hxx]; linarith) (fun i ↦ by linarith)
      (fun i ↦ by rw [hnx', hxx]; linarith) (fun i ↦ hW _ _ _ _) (fun i I hI a ha ↦ ?_) rfl).2.2.2⟩
  exact (hW 0 (1 / 16) (by norm_num) (by norm_num)).left a (by
    rw [hs a]; exact (trivialCircleNet.algebras _).toStarSubalgebra.algebraMap_mem _)

end CircleNet

end CftAnyons
