/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.PastedRepresentation.Cuts
import CftAnyons.Results.Nets.ShortArcExtension
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # The pasted representation of a net along circle cuts

A strongly additive net with local implementers has exactly one representation on `n ≥ 2` copies
in which the core of cell `i` acts in slot `i` and the middle of cut `i` acts through the two-copy
transition `W i` in the slots `i - 1` and `i`. On arcs shorter than some `δ` it is given by these
maps themselves, which agree on the shoulders of the cuts. The extension from short arcs does the
rest. The other results say which operators in one slot commute with the representation. -/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {n : ℕ} [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

namespace CircleNet

variable {A : CircleNet H}

/-! ### The maps on cores and middles -/

/-- The core of a cell (`inl`) or the middle of a cut (`inr`). -/
private noncomputable def piece (x r : Fin n → ℝ) : Fin n ⊕ Fin n → Set (OnePoint ℝ)
  | .inl i => circleTurnPoint '' Ioo (x i + r i) (nextCut x i - r (i + 1))
  | .inr i => circleTurnPoint '' Ioo (x i - r i) (x i + r i)

/-- The map that a pasted representation has on a core or on a middle. -/
private noncomputable def chart (hn : ∀ i : Fin n, i - 1 ≠ i) (W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    Fin n ⊕ Fin n → (H →L[ℂ] H) →⋆ₐ[ℂ] (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)
  | .inl i => place i
  | .inr i => (placePair (i - 1) i (hn i)).comp (W i).conjStarAlgEquiv.toStarAlgHom

private theorem chart_inl (hn : ∀ i : Fin n, i - 1 ≠ i) (i : Fin n) (a : H →L[ℂ] H) :
    chart hn W (.inl i) a = place i a := rfl

private theorem chart_inr (hn : ∀ i : Fin n, i - 1 ≠ i) (i : Fin n) (a : H →L[ℂ] H) :
    chart hn W (.inr i) a = placePair (i - 1) i (hn i) ((W i).conjStarAlgEquiv a) := rfl

private theorem sub_one_ne (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun he ↦ by
  have h₁ : (1 : Fin n) = 0 := by simpa using sub_eq_self.1 he
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega

private theorem isLocallyNormalRep_chart (hn : ∀ i : Fin n, i - 1 ≠ i) (p : Fin n ⊕ Fin n)
    (S : Set ProperArc) : A.IsLocallyNormalRep S (chart hn W p) := by
  refine (isLocallyNormalRep_id A S).starAlgHom_comp (chart hn W p) ?_
  rcases p with i | i
  · exact isNormalOn_place i
  · have h : IsNormalOn univ (fun a : H →L[ℂ] H ↦ (W i).conjStarAlgEquiv a) :=
      (IsNormalOn.id _).comp_clm (W i : H →L[ℂ] H ⊗̂ H) ((W i).symm : H ⊗̂ H →L[ℂ] H)
    exact (isNormalOn_placePair (i - 1) i (hn i)).comp h fun s ↦ ⟨s, fun X _ hX ↦ ⟨mem_univ _,
      (NonUnitalStarAlgHom.norm_apply_le (W i).conjStarAlgEquiv X).trans hX⟩⟩

private theorem IsPasted.eq_chart (hn : ∀ i : Fin n, i - 1 ≠ i)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {p : Fin n ⊕ Fin n} {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ piece x r p) : EqOn (π I) (chart hn W p) (A.algebras I) := by
  rcases p with i | i
  · exact h.core i I hI
  · exact h.middle i (hn i) I hI

/-! ### Arcs that miss the ends of the middles -/

/-- The ends of the middles. -/
private noncomputable def ends (x r : Fin n → ℝ) : Set (OnePoint ℝ) :=
  range (fun i ↦ circleTurnPoint (x i - r i)) ∪ range (fun i ↦ circleTurnPoint (x i + r i))

omit [NeZero n] in
private theorem finite_ends (x r : Fin n → ℝ) : (ends x r).Finite :=
  (finite_range _).union (finite_range _)

private theorem exists_piece (hx : IsCircleCuts x r) {I : ProperArc}
    (hI : Disjoint (I : Set (OnePoint ℝ)) (ends x r)) :
    ∃ p, (I : Set (OnePoint ℝ)) ⊆ piece x r p := by
  obtain ⟨i, h | h⟩ := hx.exists_core_or_middle (I := I)
    (fun i h ↦ disjoint_left.1 hI h (Or.inl ⟨i, rfl⟩))
    (fun i h ↦ disjoint_left.1 hI h (Or.inr ⟨i, rfl⟩))
  · exact ⟨.inl i, h⟩
  · exact ⟨.inr i, h⟩

private theorem disjoint_piece (hx : IsCircleCuts x r) {p q : Fin n ⊕ Fin n} (hpq : p ≠ q) :
    Disjoint (piece x r p) (piece x r q) := by
  rcases p with i | i <;> rcases q with j | j
  · exact hx.disjoint_core fun h ↦ hpq (h ▸ rfl)
  · exact hx.disjoint_core_middle i j
  · exact (hx.disjoint_core_middle j i).symm
  · exact hx.disjoint_middle fun h ↦ hpq (h ▸ rfl)

private theorem piece_unique (hx : IsCircleCuts x r) {I : ProperArc} {p q : Fin n ⊕ Fin n}
    (hp : (I : Set (OnePoint ℝ)) ⊆ piece x r p) (hq : (I : Set (OnePoint ℝ)) ⊆ piece x r q) :
    p = q := by
  by_contra h
  obtain ⟨t, ht⟩ := I.isConnected.nonempty
  exact disjoint_left.1 (disjoint_piece hx h) (hp ht) (hq ht)

/-- An operator that commutes with the values on the arcs off a finite set commutes with all
values. -/
private theorem commute_of_finite (hA : A.IsStronglyAdditive) {I : ProperArc}
    {F : Set (OnePoint ℝ)} (hF : F.Finite) {ρ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hρ : A.IsLocallyNormalRep {I} ρ) {T : K →L[ℂ] K}
    (h : ∀ I' : ProperArc, I' ≤ I → Disjoint (I' : Set (OnePoint ℝ)) F →
      ∀ a ∈ A.algebras I', Commute (ρ a) T) : ∀ a ∈ A.algebras I, Commute (ρ a) T := by
  refine hρ.commute_of_generating (iUnion_subset fun J ↦ A.algebras.monotone J.2.1)
    (fun a ha ↦ ?_) (hA.generated_off_finite I hF).symm fun a ha ↦ ?_
  · obtain ⟨J, hJ⟩ := mem_iUnion.1 ha
    exact mem_iUnion.2 ⟨J, star_mem hJ⟩
  · obtain ⟨J, hJ⟩ := mem_iUnion.1 ha
    exact h J.1 J.2.1 J.2.2 a hJ

/-! ### Uniqueness and the formula on the enlarged middles -/

/-- A net has at most one pasted representation for given cuts and unitaries.
`module: pasted-representation.unique` -/
theorem IsPasted.eqOn (hA : A.IsStronglyAdditive) (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    {π₁ π₂ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h₁ : A.IsPasted x r W π₁) (h₂ : A.IsPasted x r W π₂) (I : ProperArc) :
    EqOn (π₁ I) (π₂ I) (A.algebras I) := by
  refine hA.eqOn_of_finite I (finite_ends x r) (h₁.family.rep I (mem_univ _))
    (h₂.family.rep I (mem_univ _)) fun I' hI' hF a ha ↦ ?_
  obtain ⟨p, hp⟩ := exists_piece hx hF
  rw [← h₁.family.compatible I' (mem_univ _) I (mem_univ _) hI' a ha,
    ← h₂.family.compatible I' (mem_univ _) I (mem_univ _) hI' a ha,
    h₁.eq_chart (sub_one_ne hn) hp ha, h₂.eq_chart (sub_one_ne hn) hp ha]

/-- Around a cut the map of the middle agrees on every piece with the map of the piece. -/
private theorem exists_piece_eqOn (hn : ∀ i : Fin n, i - 1 ≠ i) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i)) {i : Fin n}
    {l : ℝ} (hl : l ≤ 1 / 8) (hleft : x (i - 1) + r (i - 1) ≤ nextCut x (i - 1) - l)
    (hright : x i + l ≤ nextCut x i - r (i + 1)) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - l) (x i + l))
    (hF : Disjoint (I : Set (OnePoint ℝ)) (ends x r)) :
    ∃ p, (I : Set (OnePoint ℝ)) ⊆ piece x r p ∧
      EqOn (chart hn W (.inr i)) (chart hn W p) (A.algebras I) := by
  rcases hx.middle_or_shoulder hl hleft hright hI
    (fun h ↦ disjoint_left.1 hF h (Or.inl ⟨i, rfl⟩))
    (fun h ↦ disjoint_left.1 hF h (Or.inr ⟨i, rfl⟩)) with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact ⟨.inr i, h, fun _ _ ↦ rfl⟩
  · refine ⟨.inl (i - 1), h, fun a ha ↦ ?_⟩
    rw [chart_inr, chart_inl, (hW i).left a (A.algebras.monotone h' ha), placePair_map,
      _root_.map_one, mul_one]
  · refine ⟨.inl i, h, fun a ha ↦ ?_⟩
    rw [chart_inr, chart_inl, (hW i).right a (A.algebras.monotone h' ha), placePair_map,
      _root_.map_one, one_mul]

/-- Around a cut the pasted representation is given by the transition, not only on the middle but
up to the next middles and up to the distance `1 / 8` from the cut.
`module: pasted-representation.cut_chart` -/
theorem IsPasted.cut_chart (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {l : ℝ} (hl : l ≤ 1 / 8)
    (hleft : x (i - 1) + r (i - 1) ≤ nextCut x (i - 1) - l)
    (hright : x i + l ≤ nextCut x i - r (i + 1)) (I : ProperArc)
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - l) (x i + l)) :
    ∀ a ∈ A.algebras I, π I a = placePair (i - 1) i hi ((W i).conjStarAlgEquiv a) := by
  have hn : ∀ j : Fin n, j - 1 ≠ j := fun j hj ↦
    hi (sub_eq_self.2 (sub_eq_self.1 hj))
  refine hA.eqOn_of_finite I (finite_ends x r) (h.family.rep I (mem_univ _))
    (isLocallyNormalRep_chart (W := W) hn (.inr i) {I}) fun I' hI' hF a ha ↦ ?_
  obtain ⟨p, hp, he⟩ := exists_piece_eqOn hn hx hW hl hleft hright (Subset.trans hI' hI) hF
  rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' a ha, h.eq_chart hn hp ha, ← he ha,
    chart_inr]

/-! ### Operators in one slot that commute with the representation -/

omit [NeZero n] in
private theorem commute_place_place (p q : Fin n) {c d : H →L[ℂ] H} (h : Commute c d) :
    Commute (place p c) (place q d) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact h.map (place p)
  · exact place_commute hpq c d

/-- What commutes with the algebra of a middle in the two slots at the cut commutes with the values
on the middle. -/
private theorem commute_chart_inr (hn : ∀ i : Fin n, i - 1 ≠ i) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i)) (k : Fin n)
    {M : ProperArc} (hM : (M : Set (OnePoint ℝ)) = piece x r (.inr k))
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n}
    (h : ∀ d ∈ A.algebras M, Commute T (place (k - 1) d) ∧ Commute T (place k d)) :
    ∀ b ∈ A.algebras M, Commute T (chart hn W (.inr k) b) := by
  obtain rfl : M = .ofTurnIoo (x k - r k) (x k + r k) (by linarith [hx.pos k])
    (by linarith [hx.small k]) := ProperArc.ext hM
  exact fun b hb ↦ commute_placePair (k - 1) k (hn k) _ _ (fun d hd ↦ (h d hd).1)
    (fun d hd ↦ (h d hd).2) _ ((hW k).middle b hb)

-- The proof works for every slot `j`; the interface names the two slots at the cut.
set_option linter.unusedVariables false in
/-- An operator in one of the two slots at a cut that commutes with the algebra of the middle
commutes with the representation of the middle. `module: pasted-representation.commute_middle` -/
theorem IsPasted.commute_place_middle (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i j : Fin n) (hj : j = i - 1 ∨ j = i) (M : ProperArc)
    (hM : (M : Set (OnePoint ℝ)) = circleTurnPoint '' Ioo (x i - r i) (x i + r i)) :
    ∀ a ∈ A.algebras M, ∀ v ∈ (A.algebras M).commutant, Commute (π M a) (place j v) := by
  intro a ha v hv
  have hv' (d : H →L[ℂ] H) (hd : d ∈ A.algebras M) : Commute v d :=
    ((VonNeumannAlgebra.mem_commutant_iff.1 hv) d hd).symm
  rw [h.eq_chart (sub_one_ne hn) (p := .inr i) hM.subset ha]
  exact (commute_chart_inr (sub_one_ne hn) hx hW i hM (fun d hd ↦
    ⟨commute_place_place _ _ (hv' d hd), commute_place_place _ _ (hv' d hd)⟩) a ha).symm

/-- The algebra of all bounded operators. -/
private noncomputable def allOperators (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := univ_subset_iff.1 Set.subset_centralizer_centralizer

/-- The representation of an arc away from cell `i` and the middles at its two ends commutes with
all operators in slot `i`. `module: pasted-representation.commute_place` -/
theorem IsPasted.commute_place (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (J : ProperArc)
    (hJ : Disjoint (J : Set (OnePoint ℝ))
      (circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)))) :
    ∀ a ∈ A.algebras J, ∀ v : H →L[ℂ] H, Commute (π J a) (place i v) := by
  have hr := hx.pos i
  have hr' := hx.pos (i + 1)
  have hg := hx.gap i
  have hn : 2 ≤ n := by
    by_contra hlt
    -- For one cell the interval is longer than a turn.
    have h₁ : i.val = 0 := by omega
    obtain ⟨p, hp⟩ := J.isConnected.nonempty
    obtain ⟨t₀, rfl⟩ := circleTurnPoint_surjective p
    obtain ⟨t, ht, he⟩ := circleTurnPoint_periodic.exists_mem_Ico zero_lt_one t₀ (x i)
    have hnx : nextCut x i = x i + 1 := by
      rw [nextCut, ite_eq_right (by omega), show (0 : Fin n) = i from Fin.ext h₁.symm]
    exact disjoint_left.1 hJ hp ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, he.symm⟩
  intro a ha v
  refine commute_of_finite hA (finite_ends x r) (h.family.rep J (mem_univ _))
    (fun J' hJ' hF b hb ↦ ?_) a ha
  obtain ⟨t, ht⟩ := J'.isConnected.nonempty
  obtain ⟨p, hp⟩ := exists_piece hx hF
  -- The piece is none of those that touch cell `i`.
  have hne {q : Fin n ⊕ Fin n}
      (hq : piece x r q ⊆ circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) :
      p ≠ q := by
    rintro rfl
    exact disjoint_left.1 hJ (hJ' ht) (hq (hp ht))
  rw [← h.family.compatible J' (mem_univ _) J (mem_univ _) hJ' b hb,
    h.eq_chart (sub_one_ne hn) hp hb]
  rcases p with j | j
  · refine place_commute (fun hj : j = i ↦ hne (q := .inl i) ?_ (hj ▸ rfl)) b v
    exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
  · have h₁ : i ≠ j := fun hj ↦ hne (q := .inr i)
      (image_mono (Ioo_subset_Ioo le_rfl (by linarith))) (hj ▸ rfl)
    have h₂ : i ≠ j - 1 := fun hj ↦ by
      refine hne (q := .inr (i + 1)) ?_ (by rw [hj, sub_add_cancel])
      rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
      rcases nextCut_eq_or x i with e | e <;> rw [e] at hg ⊢
      · exact ⟨s, ⟨by linarith, hs₂⟩, rfl⟩
      · exact ⟨s + 1, ⟨by linarith, by linarith⟩, circleTurnPoint_periodic s⟩
    exact (commute_placePair (j - 1) j (sub_one_ne hn j) (allOperators H) (allOperators H)
      (fun d _ ↦ place_commute h₂ v d) (fun d _ ↦ place_commute h₁ v d) _
      (mem_vonNeumannTensor_of_forall_mem (fun _ ↦ StarSubalgebra.mem_top)
        (fun _ ↦ StarSubalgebra.mem_top) _)).symm

/-! ### Existence -/

section existence

variable (hn : ∀ i : Fin n, i - 1 ≠ i) (hx : IsCircleCuts x r)
  (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
include hn hW

/-- The maps of two disjoint pieces have commuting values. -/
private theorem commute_chart {p q : Fin n ⊕ Fin n} {I J : ProperArc}
    (hp : (I : Set (OnePoint ℝ)) ⊆ piece x r p) (hq : (J : Set (OnePoint ℝ)) ⊆ piece x r q)
    (hd : Disjoint (I : Set (OnePoint ℝ)) J) :
    ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (chart hn W p a) (chart hn W q b) := by
  intro a ha b hb
  rcases eq_or_ne p q with rfl | hpq
  · exact (A.locality hd a ha b hb).map (chart hn W p)
  let M (k : Fin n) : ProperArc := .ofTurnIoo (x k - r k) (x k + r k) (by linarith [hx.pos k])
    (by linarith [hx.small k])
  -- What is placed in one slot and comes from an arc off a middle commutes with the middle.
  have key {L : ProperArc} {k : Fin n} (hL : Disjoint (L : Set (OnePoint ℝ)) (M k)) (j : Fin n)
      {c : H →L[ℂ] H} (hc : c ∈ A.algebras L) {d : H →L[ℂ] H} (hd : d ∈ A.algebras (M k)) :
      Commute (place j c) (chart hn W (.inr k) d) :=
    commute_chart_inr hn hx hW k rfl (fun e he ↦
      ⟨commute_place_place _ _ (A.locality hL c hc e he),
        commute_place_place _ _ (A.locality hL c hc e he)⟩) d hd
  have hdis := disjoint_piece hx hpq
  rcases p with i | i <;> rcases q with j | j
  · exact place_commute (fun h : i = j ↦ hpq (h ▸ rfl)) a b
  · exact key (hdis.mono_left hp) i ha (A.algebras.monotone hq hb)
  · exact (key (hdis.symm.mono_left hq) j hb (A.algebras.monotone hp ha)).symm
  · exact (commute_chart_inr hn hx hW i (M := M i) rfl (fun e he ↦
      ⟨(key hdis (i - 1) he (A.algebras.monotone hq hb)).symm,
        (key hdis i he (A.algebras.monotone hq hb)).symm⟩) a (A.algebras.monotone hp ha)).symm

omit hn hW in
/-- The domain of a map: a core, or a middle enlarged by `δ`. -/
private noncomputable def domain (x r : Fin n → ℝ) (δ : ℝ) : Fin n ⊕ Fin n → Set (OnePoint ℝ)
  | .inl i => piece x r (.inl i)
  | .inr i => circleTurnPoint '' Ioo (x i - (r i + δ)) (x i + (r i + δ))

variable {δ : ℝ} (hδ : ∀ i, r i + δ ≤ 1 / 8 ∧ x i + (r i + δ) ≤ nextCut x i - r (i + 1))
include hδ

/-- On a piece in its domain every map is the map of the piece. -/
private theorem chart_eqOn_piece {p q : Fin n ⊕ Fin n} {I : ProperArc}
    (hp : (I : Set (OnePoint ℝ)) ⊆ domain x r δ p) (hq : (I : Set (OnePoint ℝ)) ⊆ piece x r q)
    (hF : Disjoint (I : Set (OnePoint ℝ)) (ends x r)) :
    EqOn (chart hn W p) (chart hn W q) (A.algebras I) := by
  rcases p with i | i
  · obtain rfl := piece_unique hx (p := .inl i) hp hq
    exact fun _ _ ↦ rfl
  · have h := (hδ (i - 1)).2
    rw [sub_add_cancel] at h
    obtain ⟨p', hp', he⟩ := exists_piece_eqOn hn hx hW (hδ i).1 (by linarith) (hδ i).2 hp hF
    rwa [← piece_unique hx hp' hq]

/-- Two maps agree on the smaller of two nested arcs in their domains. -/
private theorem chart_eqOn (hA : A.IsStronglyAdditive) {p q : Fin n ⊕ Fin n} {I J : ProperArc}
    (hp : (I : Set (OnePoint ℝ)) ⊆ domain x r δ p) (hq : (J : Set (OnePoint ℝ)) ⊆ domain x r δ q)
    (hIJ : I ≤ J) : EqOn (chart hn W p) (chart hn W q) (A.algebras I) := by
  refine hA.eqOn_of_finite I (finite_ends x r) (isLocallyNormalRep_chart hn p _)
    (isLocallyNormalRep_chart hn q _) fun I' hI' hF a ha ↦ ?_
  obtain ⟨s, hs⟩ := exists_piece hx hF
  rw [chart_eqOn_piece hn hx hW hδ (Subset.trans hI' hp) hs hF ha,
    chart_eqOn_piece hn hx hW hδ (Subset.trans (hI'.trans hIJ) hq) hs hF ha]

/-- The maps have commuting values on disjoint arcs in their domains. -/
private theorem commute_chart_domain (hA : A.IsStronglyAdditive) {p q : Fin n ⊕ Fin n}
    {I J : ProperArc} (hp : (I : Set (OnePoint ℝ)) ⊆ domain x r δ p)
    (hq : (J : Set (OnePoint ℝ)) ⊆ domain x r δ q) (hd : Disjoint (I : Set (OnePoint ℝ)) J) :
    ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, Commute (chart hn W p a) (chart hn W q b) := by
  intro a ha b hb
  refine commute_of_finite hA (finite_ends x r) (isLocallyNormalRep_chart hn p {I})
    (fun I' hI' hF a' ha' ↦ ?_) a ha
  refine (commute_of_finite hA (finite_ends x r) (isLocallyNormalRep_chart hn q {J})
    (fun J' hJ' hF' b' hb' ↦ ?_) b hb).symm
  obtain ⟨s, hs⟩ := exists_piece hx hF
  obtain ⟨t, ht⟩ := exists_piece hx hF'
  rw [chart_eqOn_piece hn hx hW hδ (Subset.trans hI' hp) hs hF ha',
    chart_eqOn_piece hn hx hW hδ (Subset.trans hJ' hq) ht hF' hb']
  exact (commute_chart hn hx hW hs ht (hd.mono hI' hJ') a' ha' b' hb').symm

end existence

/-- A strongly additive net with local implementers has a pasted representation for all circle cuts
and two-copy transitions at the cuts. `module: pasted-representation.exists` -/
theorem exists_isPasted (hA : A.IsStronglyAdditive)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i)) :
    ∃ π : ProperArc → (H →L[ℂ] H) →
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n), A.IsPasted x r W π := by
  classical
  have hn' := sub_one_ne hn
  obtain ⟨δ, hδ₀, hδ⟩ := hx.exists_margin
  have hdom (I : ProperArc) (hI : I.IsShorterThan δ) :
      ∃ p, (I : Set (OnePoint ℝ)) ⊆ domain x r δ p := by
    obtain ⟨i, h | h⟩ := hx.exists_core_or_wide_middle hδ₀ hI
    · exact ⟨.inl i, h⟩
    · exact ⟨.inr i, h⟩
  -- Choose a map for every short arc.
  choose! p hp using hdom
  obtain ⟨π, hπ, he⟩ := exists_extension_of_short hA hU hδ₀ (π₀ := fun I ↦ chart hn' W (p I))
    ⟨fun I _ ↦ isLocallyNormalRep_chart hn' (p I) {I},
      fun I hI J hJ hIJ a ha ↦ chart_eqOn hn' hx hW hδ hA (hp I hI) (hp J hJ) hIJ ha⟩
    fun I J hI hJ hd ↦ commute_chart_domain hn' hx hW hδ hA (hp I hI) (hp J hJ) hd
  -- The extension has the value of a map on every arc in its domain.
  have key {q : Fin n ⊕ Fin n} {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆ domain x r δ q) :
      EqOn (π I) (chart hn' W q) (A.algebras I) := by
    refine hA.eqOn_of_short I hδ₀ (hπ.rep I (mem_univ _)) (isLocallyNormalRep_chart hn' q _)
      fun I' hI' hs a ha ↦ ?_
    rw [← hπ.compatible I' (mem_univ _) I (mem_univ _) hI' a ha, he I' hs ha]
    exact chart_eqOn hn' hx hW hδ hA (hp I' hs) (Subset.trans hI' hI) le_rfl ha
  exact ⟨π, hπ, fun i I hI a ha ↦ key (q := .inl i) hI ha, fun i _ I hI a ha ↦ key (q := .inr i)
    (Subset.trans hI (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) ha⟩

end CircleNet
end CftAnyons
