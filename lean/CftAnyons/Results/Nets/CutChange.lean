/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.TransitionGate
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.TransitionGateRules

/-! # Change of the cuts of a pasted representation

One gate, placed in the two slots at a cut, moves this cut inside its old middle and takes the
pasted representation for the old transition to the one for the new transition. The product of the
gates of all cuts, first the even ones and then the odd ones, changes all cuts. Strong additivity of
the net enters once in each of the two cores next to a changed cut. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}

/-! ### One placed gate -/

private theorem norm_le_one {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a : K →L[ℂ] K} (ha : a ∈ unitary (K →L[ℂ] K)) : ‖a‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv ⟨a, ha⟩).norm_map ξ).le

private theorem continuous_apply_of_norm_le_one {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {T : X → E →L[ℂ] F}
    (hT : ∀ x, ‖T x‖ ≤ 1) (hc : ∀ z, Continuous fun x ↦ T x z) {v : X → E} (hv : Continuous v) :
    Continuous fun x ↦ T x (v x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ : Filter.Tendsto (fun x ↦ ‖v x - v x₀‖ + ‖T x (v x₀) - T x₀ (v x₀)‖) (nhds x₀)
      (nhds 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((hc (v x₀)).tendsto x₀)
    simpa using a.add b
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h₁
  calc ‖T x (v x) - T x₀ (v x₀)‖ = ‖T x (v x - v x₀) + (T x (v x₀) - T x₀ (v x₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T x (v x - v x₀)‖ + ‖T x (v x₀) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      exact ((T x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT x))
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

/-- The gate takes the first transition to the second, in a power. -/
private theorem placeGate_mul (a : H →L[ℂ] H) :
    (placeGate h W W').val * placePair i j h (W.conjStarAlgEquiv a) =
      placePair i j h (W'.conjStarAlgEquiv a) * (placeGate h W W').val := by
  change placePair i j h _ * _ = _ * placePair i j h _
  rw [← _root_.map_mul, transitionGate_mul_conj, _root_.map_mul]

/-- What both transitions take to the first copy commutes with the gate in the first slot. -/
private theorem commute_placeGate_left {e : H →L[ℂ] H} (h₁ :
    W.conjStarAlgEquiv e = HilbertTensor.map e 1)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map e 1) :
    Commute (placeGate h W W').val (place i e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, mul_one] at this
  exact this

/-- What both transitions take to the second copy commutes with the gate in the second slot. -/
private theorem commute_placeGate_right {e : H →L[ℂ] H} (h₁ :
    W.conjStarAlgEquiv e = HilbertTensor.map 1 e)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map 1 e) :
    Commute (placeGate h W W').val (place j e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, one_mul] at this
  exact this

private theorem commute_placeGate_other {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (e : H →L[ℂ] H) :
    Commute (placeGate h W W').val (place k e) :=
  (commute_place_placePair h hi hj e _).symm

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

private theorem val_add_one' {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 < m then a.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

variable [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

omit [NeZero n] in
private theorem placePair_congr {i i' j j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' :
    i' ≠ j')
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : placePair i j h T = placePair i' j' h' T := by
  subst hi hj; rfl

private theorem nextCut_eq_or (x : Fin n → ℝ) (i : Fin n) :
    nextCut x i = x (i + 1) ∨ nextCut x i = x (i + 1) + 1 := by
  simpa using nextCut_sub_one x (i + 1)

/-- An arc in a turn interval that misses an inner point lies on one side of it. -/
private theorem split_at {I : ProperArc} {a b c : ℝ} (hac : a < c) (hcb : c < b) (hb : b < a + 1)
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a b) (hc : circleTurnPoint c ∉ I) :
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a c ∨
      (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo c b := by
  have hout {d : ℝ} (hd : d = a ∨ d = b) : circleTurnPoint d ∉ I := fun hd' ↦ by
    obtain ⟨s, ⟨hs₁, hs₂⟩, he⟩ := hI hd'
    have := circleTurnPoint_injOn_Ico a ⟨hs₁.le, by linarith⟩
      (x₂ := d) (by rcases hd with rfl | rfl <;> constructor <;> linarith) he
    rcases hd with rfl | rfl <;> linarith
  obtain ⟨p, hpI⟩ := I.isConnected.nonempty
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hI hpI
  rcases lt_trichotomy t c with h | rfl | h
  · exact Or.inl (ProperArc.le_ofTurnIoo_of_mem hac (by linarith) (hout (Or.inl rfl)) hc
      ⟨ht₁, h⟩ hpI)
  · exact absurd hpI hc
  · exact Or.inr (ProperArc.le_ofTurnIoo_of_mem hcb (by linarith) hc (hout (Or.inr rfl))
      ⟨h, ht₂⟩ hpI)

/-- Moving the cut `i` changes the next cut of `i - 1` only. -/
private theorem nextCut_update (x : Fin n → ℝ) (i j : Fin n) (x' : ℝ) :
    nextCut (Function.update x i x') j =
      if j + 1 = i then nextCut x j + (x' - x i) else nextCut x j := by
  have h0 (h : ¬j.val + 1 < n) : j + 1 = 0 := by
    apply Fin.ext
    rw [val_add_one', ite_eq_right h, Fin.val_zero]
  unfold nextCut
  split_ifs with h₁ h₂ h₂
  · subst h₂; simp
  · rw [Function.update_of_ne h₂]
  · rw [h0 h₁] at h₂; subst h₂; simp; ring
  · rw [h0 h₁] at h₂; rw [Function.update_of_ne h₂]

/-- Change of transition. Let `W'` be any transition whose middle lies in the middle of the
cut `i`. If the two neighbouring middles lie in the shoulders of both transitions, the gate `W' W*`
turns the pasted representation for the old data at `i` into the one for the new data. No
diffeomorphism, implementer, phase, duality or inner continuity enters. The inequalities exclude `n
= 2`: the two enlarged cells would then cover the circle and have total length at most `1 / 4`. -/
private theorem IsPasted.change_aux (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r')
    (h₁ : r' < 1 / 8) (hnl : x i - r i ≤ x' - r') (hnr : x' + r' ≤ x i + r i)
    (hl : nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : nextCut x (i - 1) + (x' - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : nextCut x i + r (i + 1) ≤ x i + 1 / 8) (hr' : nextCut x i + r (i + 1) ≤ x' + 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W') :
    A.IsPasted (Function.update x i x') (Function.update r i r') (Function.update W i W')
      (fun I a ↦ (placeGate hi (W i) W').val * π I a * star (placeGate hi (W i) W').val) := by
  have hn : 3 ≤ n := by
    by_contra hlt
    have hn := NeZero.pos n
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · exact hi (Subsingleton.elim _ _)
    · have p₀ := hx.pos 0
      have p₁ := hx.pos 1
      fin_cases i
      · have e : (0 : Fin 2) - 1 = 1 := rfl
        simp [nextCut, e] at hl hr
        linarith
      · have e' : (1 : Fin 2) + 1 = 0 := rfl
        simp [nextCut, e'] at hl hr
        linarith
  have hri := hx.pos i
  have hrp := hx.pos (i - 1)
  have hrn := hx.pos (i + 1)
  have hsi := hx.small i
  have hgi := hx.gap i
  have hgp := hx.gap (i - 1)
  rw [sub_add_cancel] at hgp
  have hi' : i + 1 ≠ i := fun e ↦ hi (by rw [sub_eq_iff_eq_add]; exact e.symm)
  have hii : i + 1 ≠ i - 1 := fun e ↦ by
    have h₂ : (1 : Fin n) + 1 = 0 := by
      have : i + (1 + 1) = i := by rw [← add_assoc, e, sub_add_cancel]
      simpa using this
    have := congrArg Fin.val h₂
    rw [val_add_one', Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      at this
    simp at this
  let G := placeGate (n := n) hi (W i) W'
  -- Turn intervals before the cut `i` are written from the cut `i - 1`.
  have shift {a b : ℝ} : ∃ q : ℝ, nextCut x (i - 1) = x i + q ∧
      circleTurnPoint '' Ioo (a + q) (b + q) = circleTurnPoint '' Ioo a b := by
    rcases nextCut_sub_one x i with e | e
    · exact ⟨0, by rw [e, add_zero], by simp⟩
    · exact ⟨1, e, image_shift a b⟩
  -- What lies in the enlarged cell before the cut and off the larger middle.
  have gl {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x (i - 1) - r (i - 1)) (nextCut x (i - 1) - r i)) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place (i - 1) a) := by
    obtain ⟨q, hq, hs⟩ := shift (a := x i - 1 / 8) (b := x i - r i)
    have hI' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - 1 / 8) (x i - r i) := by
      rw [← hs]
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    obtain ⟨q', hq', hs'⟩ := shift (a := x' - 1 / 8) (b := x' - r')
    have hI'' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' - 1 / 8) (x' - r') := by
      rw [← hs']
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    exact commute_placeGate_left hi ((hW i).left_of_subset hI' ha)
      (hW'.left_of_subset hI'' ha)
  have gr {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i + r i) (nextCut x i + r (i + 1))) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place i a) := by
    have hI' := hI.trans (image_mono (Ioo_subset_Ioo_right
      (show nextCut x i + r (i + 1) ≤ x i + 1 / 8 by linarith)))
    exact commute_placeGate_right hi ((hW i).right_of_subset hI' ha)
      (hW'.right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) hr'))) ha)
  have gc {j : Fin n} (hj : j ≠ i - 1) (hj' : j ≠ i) (a : H →L[ℂ] H) :
      Commute G.val (place j a) := commute_placeGate_other hi hj hj' a
  -- On the old middle the gate changes the transition.
  have gm {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (x i + r i)) {a} (ha : a ∈ A.algebras I) :
      G.val * π I a = placePair (i - 1) i hi (W'.conjStarAlgEquiv a) * G.val := by
    rw [h.middle i hi I hI a ha]
    exact placeGate_mul hi a
  have hfam := h.family.conj G
  refine ⟨hfam, fun j I hI a ha ↦ ?_, fun j hj I hI a ha ↦ ?_⟩
  · by_cases hji : j = i
    · -- the core after the cut
      subst hji
      rw [nextCut_update, ite_eq_right hi', Function.update_self, Function.update_self,
        Function.update_of_ne hi'] at hI
      refine hA.eqOn_of_finite I (F := {circleTurnPoint (x j + r j)}) (finite_singleton _)
        (hfam.rep I (mem_univ _)) ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place j)
          (isNormalOn_place j)) (fun I' hI' hF b hb ↦ ?_) ha
      have hc : circleTurnPoint (x j + r j) ∉ I' := fun h ↦ disjoint_left.1 hF h rfl
      change G.val * π I b * star G.val = place j b
      rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
      apply conj_of_commute G
      have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
      have hside : (I' : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' + r') (x j + r j) ∨
          (I' : Set (OnePoint ℝ)) ⊆
            circleTurnPoint '' Ioo (x j + r j) (nextCut x j - r (j + 1)) := by
        rcases hnr.lt_or_eq with hlt | heq
        · exact split_at hlt hgi (by linarith) hI'' hc
        · exact Or.inr (heq ▸ hI'')
      rcases hside with hs | hs
      · rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
          hW'.right_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
          placePair_map, _root_.map_one, one_mul]
      · rw [h.core j I' hs b hb]
        exact gr (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, nextCut_update] at hI
      by_cases hjp : j = i - 1
      · -- the core before the cut
        subst hjp
        rw [sub_add_cancel, ite_eq_left rfl, Function.update_self] at hI
        refine hA.eqOn_of_finite I (F := {circleTurnPoint (nextCut x (i - 1) - r i)})
          (finite_singleton _) (hfam.rep I (mem_univ _))
          ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place (i - 1))
            (isNormalOn_place (i - 1))) (fun I' hI' hF b hb ↦ ?_) ha
        have hc : circleTurnPoint (nextCut x (i - 1) - r i) ∉ I' := fun h ↦
          disjoint_left.1 hF h rfl
        change G.val * π I b * star G.val = place (i - 1) b
        rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
        apply conj_of_commute G
        have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
        have hside : (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (nextCut x (i - 1) - r i)
                (nextCut x (i - 1) + (x' - x i) - r') ∨
            (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (x (i - 1) + r (i - 1)) (nextCut x (i - 1) - r i) := by
          rcases hnl.lt_or_eq with hlt | heq
          · exact (split_at hgp (by linarith) (by linarith) hI'' hc).symm
          · exact Or.inr (hI''.trans (image_mono (Ioo_subset_Ioo_right (by linarith))))
        rcases hside with hs | hs
        · obtain ⟨q, hq, hq'⟩ := shift (a := x i - r i) (b := x' - r')
          rw [hq, show x i + q - r i = x i - r i + q by ring,
            show x i + q + (x' - x i) - r' = x' - r' + q by ring, hq'] at hs
          rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
            hW'.left_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
            placePair_map, _root_.map_one, mul_one]
        · rw [h.core (i - 1) I' (by rw [sub_add_cancel]; exact hs) b hb]
          exact gl (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb
      · -- the other cores
        rw [ite_eq_right (fun e ↦ hjp (eq_sub_of_add_eq e)),
          Function.update_of_ne (fun e ↦ hjp (eq_sub_of_add_eq e))] at hI
        change G.val * π I a * star G.val = _
        rw [h.core j I hI a ha]
        exact conj_of_commute G (gc hjp hji a)
  · change G.val * π I a * star G.val = _
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hI ⊢
      exact conj_of_commute G
        (gm (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) ha)
    · simp only [Function.update_of_ne hji] at hI ⊢
      let M : ProperArc := .ofTurnIoo (x j - r j) (x j + r j) (by linarith [hx.pos j])
        (by linarith [hx.small j])
      rw [h.middle j hj I hI a ha]
      refine conj_of_commute G (commute_placePair (j - 1) j hj _ _ (fun e he ↦ ?_)
        (fun e he ↦ ?_) _ ((hW j).middle a (A.algebras.monotone (show I ≤ M from hI) ha)))
      · by_cases h₂ : j - 1 = i
        · -- the middle after the next cell
          have hj₂ : j = i + 1 := by rw [← h₂, sub_add_cancel]
          rw [h₂]
          refine gr (I := M) ?_ he
          change circleTurnPoint '' Ioo (x j - r j) (x j + r j) ⊆ _
          rcases nextCut_eq_or x i with e | e <;> rw [e, ← hj₂] at hgi ⊢
          · exact image_mono (Ioo_subset_Ioo_left hgi.le)
          · rw [← image_shift]
            exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
        · exact gc (fun e' ↦ hji (sub_left_injective e')) h₂ e
      · by_cases h₂ : j = i - 1
        · subst h₂
          exact gl (I := M) (image_mono (Ioo_subset_Ioo_right (by linarith))) he
        · exact gc h₂ hji e

/-- The distance from `x (j + 1)` to the next cut of `j` is `0` or `1` and does not depend on the
cuts. -/
private theorem nextCut_sub_eq (x X : Fin n → ℝ) (j : Fin n) :
    nextCut X j = nextCut x j + (X (j + 1) - x (j + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · have h0 : j + 1 = 0 := Fin.ext (by rw [val_add_one', ite_eq_right h, Fin.val_zero])
    rw [h0]; ring

omit [NeZero n] in
private theorem update_ite_mem {α : Type*} (l : List (Fin n)) (i : Fin n) (u v : Fin n → α) :
    Function.update (fun j ↦ if j ∈ l then u j else v j) i (u i) =
      fun j ↦ if j ∈ i :: l then u j else v j := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [hj]

/-- Change of the transitions of a list, one after the other in the order of a list `l` (its last
member first). With all even labels first and then all odd ones the gates of one round act on
disjoint pairs of slots. Nothing is said about the commutation of neighbouring gates. -/
private theorem IsPasted.changeList (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (hi : ∀ i : Fin n, i - 1 ≠ i) {x' r' : Fin n → ℝ}
    (h₀ : ∀ i, 0 < r' i) (h₁ : ∀ i, r' i < 1 / 8) (hnl : ∀ i, x i - r i ≤ x' i - r' i)
    (hnr : ∀ i, x' i + r' i ≤ x i + r i)
    (hl : ∀ i, nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : ∀ i, nextCut x (i - 1) + (x' i - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : ∀ i, nextCut x i + r (i + 1) ≤ x i + 1 / 8)
    (hr' : ∀ i, nextCut x i + r (i + 1) ≤ x' i + 1 / 8)
    {W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW' : ∀ i, A.IsTwoCopyTransition (x' i) (r' i) (h₀ i) (h₁ i) (W' i)) (l : List (Fin n))
    (hnd : l.Nodup) :
    A.IsPasted (fun i ↦ if i ∈ l then x' i else x i) (fun i ↦ if i ∈ l then r' i else r i)
      (fun i ↦ if i ∈ l then W' i else W i)
      (fun I a ↦ (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val * π I a *
        star (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    have ih := ih hnd.2
    set X : Fin n → ℝ := fun i ↦ if i ∈ l then x' i else x i with hX
    set Q : Fin n → ℝ := fun i ↦ if i ∈ l then r' i else r i with hQ
    set Y : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H := fun i ↦ if i ∈ l then W' i else W i with hY
    have hXi : X i = x i := ite_eq_right hnd.1
    have hQi : Q i = r i := ite_eq_right hnd.1
    have hYi : Y i = W i := ite_eq_right hnd.1
    have hlo (j : Fin n) : x j - r j ≤ X j - Q j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnl j]
    have hup (j : Fin n) : X j + Q j ≤ x j + r j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnr j]
    have hXQ : IsCircleCuts X Q := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j ∈ l <;> simp [hQ, hj, h₀ j, hx.pos j]
      · by_cases hj : j ∈ l
        · simpa [hQ, hj] using h₁ j
        · simpa [hQ, hj] using hx.small j
      · rw [nextCut_sub_eq x X]
        linarith [hx.gap j, hup j, hlo (j + 1)]
    have hXW (j : Fin n) : A.IsTwoCopyTransition (X j) (Q j) (hXQ.pos j) (hXQ.small j) (Y j) := by
      by_cases hj : j ∈ l
      · have e₁ : X j = x' j := ite_eq_left hj
        have e₂ : Q j = r' j := ite_eq_left hj
        have e₃ : Y j = W' j := ite_eq_left hj
        simpa only [e₁, e₂, e₃] using hW' j
      · have e₁ : X j = x j := ite_eq_right hj
        have e₂ : Q j = r j := ite_eq_right hj
        have e₃ : Y j = W j := ite_eq_right hj
        simpa only [e₁, e₂, e₃] using hW j
    have hN₁ := nextCut_sub_eq x X (i - 1)
    have hN₂ := nextCut_sub_eq x X i
    rw [sub_add_cancel] at hN₁
    have key := ih.change_aux hA hXQ hXW i (hi i) (h₀ i) (h₁ i) (by rw [hXi, hQi]; exact hnl i)
      (by rw [hXi, hQi]; exact hnr i) (by linarith [hl i, hlo (i - 1)])
      (by linarith [hl' i, hlo (i - 1)]) (by linarith [hr i, hup (i + 1)])
      (by linarith [hr' i, hup (i + 1)]) (hW' i)
    rw [hX, hQ, hY, update_ite_mem, update_ite_mem, update_ite_mem] at key
    convert key using 3 with I a
    rw [List.map_cons, List.prod_cons]
    have hg : placeGate (hi i) (if i ∈ l then W' i else W i) (W' i) =
        placeGate (hi i) (W i) (W' i) := by rw [ite_eq_right hnd.1]
    rw [hg]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- **Change of one cut.** Let `W'` be any transition whose middle lies in the middle of the cut
`i`. If the two neighbouring middles lie in the shoulders of both transitions, the gate from `W i`
to `W'` turns the pasted representation for the old data at `i` into the one for the new data.
`module: cut-change.change` -/
theorem IsPasted.change (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r')
    (h₁ : r' < 1 / 8) (hnl : x i - r i ≤ x' - r') (hnr : x' + r' ≤ x i + r i)
    (hl : nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : nextCut x (i - 1) + (x' - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : nextCut x i + r (i + 1) ≤ x i + 1 / 8) (hr' : nextCut x i + r (i + 1) ≤ x' + 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W')
    {G : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (hG : G = placePair (i - 1) i hi (transitionGate (W i) W').val) :
    A.IsPasted (Function.update x i x') (Function.update r i r') (Function.update W i W')
      (fun I a ↦ G * π I a * star G) := by
  subst hG
  exact h.change_aux hA hx hW i hi h₀ h₁ hnl hnr hl hl' hr hr' hW'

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

/-- **Change of all cuts.** The new data `x', r', W'` replace all old ones. The gates of the even
labels act first, those of the odd labels after them. The hypotheses force at least nine cuts.
`module: cut-change.change_all` -/
theorem IsPasted.change_all (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {x' r' : Fin n → ℝ} (h₀ : ∀ i, 0 < r' i) (h₁ : ∀ i, r' i < 1 / 8)
    (hnl : ∀ i, x i - r i ≤ x' i - r' i) (hnr : ∀ i, x' i + r' i ≤ x i + r i)
    (hl : ∀ i, nextCut x i + r i ≤ x i + 1 / 8) (hl' : ∀ i, nextCut x' i + r i ≤ x i + 1 / 8)
    (hr : ∀ i, nextCut x i + r (i + 1) ≤ x i + 1 / 8)
    (hr' : ∀ i, nextCut x i + r (i + 1) ≤ x' i + 1 / 8) {W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW' : ∀ i, A.IsTwoCopyTransition (x' i) (r' i) (h₀ i) (h₁ i) (W' i))
    (hi : ∀ i : Fin n, i - 1 ≠ i) {G : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (hG : G = (((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (W i) (W' i)).val).prod *
        (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (W i) (W' i)).val).prod) :
    9 ≤ n ∧ G ∈ unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) ∧
      A.IsPasted x' r' W' (fun I a ↦ G * π I a * star G) := by
  have hmem (i : Fin n) : i ∈ (List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
      (List.finRange n).filter (fun i ↦ i.val % 2 = 0) := by
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    omega
  have hN (i : Fin n) := nextCut_sub_eq x x' (i - 1)
  simp only [sub_add_cancel] at hN
  have key := h.changeList hA hx hW hi h₀ h₁ hnl hnr (fun i ↦ by linarith [hl (i - 1)])
    (fun i ↦ by linarith [hl' (i - 1), hN i]) hr hr' hW' _
    (List.Nodup.append ((List.nodup_finRange n).filter fun i ↦ i.val % 2 = 1)
      ((List.nodup_finRange n).filter fun i ↦ i.val % 2 = 0) (by
        intro i h₁ h₂
        simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
        omega))
  have hG' : G = (((List.finRange n).filter (fun i ↦ i.val % 2 = 1) ++
      (List.finRange n).filter (fun i ↦ i.val % 2 = 0)).map
        fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val := by
    rw [hG, Submonoid.coe_list_prod, List.map_map, List.map_append, List.prod_append]
    rfl
  simp only [hmem, ite_true] at key
  rw [← hG'] at key
  exact ⟨lt_of_gap_lt x (k := 8) (by norm_num) fun i ↦ by
    push_cast; linarith [hl i, hx.pos i], hG' ▸ Subtype.property _, key⟩

/-- With an even number of cuts the gates of one round act on disjoint pairs of slots, so they
commute.
`module: cut-change.round` -/
theorem commute_round (hn : Even n) {i j : Fin n} (hij : i ≠ j) (hp : i.val % 2 = j.val % 2)
    (hi : i - 1 ≠ i) (hj : j - 1 ≠ j) (S T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair (i - 1) i hi S) (placePair (j - 1) j hj T) := by
  have hpar {k : Fin n} : (k - 1).val % 2 ≠ k.val % 2 := by
    have h := val_add_one' (k - 1)
    rw [sub_add_cancel] at h
    obtain ⟨m, hm⟩ := hn
    split_ifs at h <;> omega
  exact commute_placePair_placePair _ _ (sub_left_injective.ne hij)
    (fun e ↦ hpar (k := i) (by rw [e, hp])) (fun e ↦ hpar (k := j) (by rw [← e, hp])) hij S T

/-- For covariant families of transitions the pass over all cuts is covariant under the tensor
powers of the rotations and strongly continuous in the old and the new cuts.
`module: cut-change.family` -/
theorem change_all_family {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    {S S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ))
    (hi : ∀ i : Fin n, i - 1 ≠ i)
    {G : (Fin n → ℝ) → (Fin n → ℝ) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hG : ∀ x x', G x x' = (((List.finRange n).filter fun i ↦ i.val % 2 = 1).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (S (x i)) (S' (x' i))).val).prod *
        (((List.finRange n).filter fun i ↦ i.val % 2 = 0).map fun i ↦
          placePair (i - 1) i (hi i) (transitionGate (S (x i)) (S' (x' i))).val).prod) :
    (∀ u x x', G (fun i ↦ x i + u) (fun i ↦ x' i + u) * HilbertTensorPow.map n (R u : H →L[ℂ] H) =
        HilbertTensorPow.map n (R u : H →L[ℂ] H) * G x x') ∧
      ∀ z, Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ G p.1 p.2 z := by
  constructor
  · intro u x x'
    have h (l : List (Fin n)) := prod_gates_covariant (p := fun i ↦ i - 1) (q := id) hi (R u)
      (V := fun i ↦ S (x i)) (V' := fun i ↦ S' (x' i)) (fun i ↦ hS u (x i))
      (fun i ↦ hS' u (x' i)) l
    simp only [id] at h
    rw [hG, hG, mul_assoc, h, ← mul_assoc, h, mul_assoc]
  · intro z
    have hc (i : Fin n) (z : H ⊗̂ H) : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        (transitionGate (S (p.1 i)) (S' (p.2 i))).val z := by
      have hφ : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (p.1 i, p.2 i) := by fun_prop
      exact (continuous_transitionGate hR hS hS' z).comp hφ
    have h (l : List (Fin n)) := continuous_prod_gates (p := fun i ↦ i - 1) (q := id) hi
      (V := fun (p : (Fin n → ℝ) × (Fin n → ℝ)) i ↦ S (p.1 i)) (V' := fun p i ↦ S' (p.2 i))
      hc l
    have hu (l : List (Fin n)) (p : (Fin n → ℝ) × (Fin n → ℝ)) := norm_le_one
      (prod_gates_mem_unitary (p := fun i ↦ i - 1) (q := id) hi (fun i ↦ S (p.1 i))
        (fun i ↦ S' (p.2 i)) l)
    simp only [hG, mul_apply_eq_comp]
    exact continuous_apply_of_norm_le_one (hu ((List.finRange n).filter fun i ↦ i.val % 2 = 1))
      (h ((List.finRange n).filter fun i ↦ i.val % 2 = 1))
      (h ((List.finRange n).filter fun i ↦ i.val % 2 = 0) z)
omit [NeZero n] in
/-- A unitary carries intertwiners from the vacuum to intertwiners from the vacuum.
`module: cut-change.intertwiner` -/
theorem intertwiner_conj {A : CircleNet H}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {G : K →L[ℂ] K} (hG : G ∈ unitary (K →L[ℂ] K))
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {J : H →L[ℂ] K}
    (hJ : A.IsVacuumIntertwiner π J) :
    A.IsVacuumIntertwiner (fun I a ↦ G * π I a * star G) (G ∘L J) := by
  intro I a ha
  have hG : star G * G = 1 := Unitary.star_mul_self_of_mem hG
  ext ξ
  have h₁ := congrArg (fun S : K →L[ℂ] K ↦ S (J ξ)) hG
  have h₂ := congrArg (fun S : H →L[ℂ] K ↦ S ξ) (hJ I a ha)
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, one_apply_eq_self] at h₁ h₂ ⊢
  rw [h₁, h₂]

end CircleNet

end CftAnyons
