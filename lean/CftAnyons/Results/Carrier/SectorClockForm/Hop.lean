/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.SectorClockForm.Arc
public import CftAnyons.Results.Carrier.SectorClockForm.Window
public import CftAnyons.Results.Limits.AllPunctureBound

/-!
# The hops of the idle marks on the sectors of the clock words

Module `sector-clock-form`, steps ⟨1⟩15, ⟨1⟩16 and ⟨1⟩20. The hop gate at a cell maps the sector of
a word with `B⁰ R` at the cell into the sector of the hopped word and vanishes on all other sectors.
So the hopping gates act on the sectors as the hopping of the abstract clock, and a hop has norm at
most one at every puncture.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing ContinuousLinearMap CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

section general

/-- A sum over words, cells and trials that vanishes off the hop edges is a sum over the hop
edges. -/
private theorem sum_eq_sum_hopEdge {Q M : Type*} [Fintype Q] [DecidableEq Q] [AddCommMonoid M]
    {n : ℕ} (f : (Fin n → ClockLetter Q n) → Fin n → Q → M)
    (hf : ∀ w j q, ¬(w j = .B0 q ∧ w (finRotate n j) = .R) → f w j q = 0) :
    ∑ w, ∑ j, ∑ q, f w j q = ∑ e : HopEdge Q n, f e.src e.1.2.1 e.1.2.2 := by
  refine Eq.trans ?_ (Fintype.sum_of_injective (Subtype.val : HopEdge Q n → _)
    Subtype.val_injective _ (fun t ↦ f t.1 t.2.1 t.2.2)
    (fun t ht ↦ hf _ _ _ fun hw ↦ ht ⟨⟨t, hw⟩, rfl⟩) fun _ ↦ rfl).symm
  simp only [Fintype.sum_prod_type]

/-- If `J` is an isometry, `A J = J ∑ X i`, and `A†` maps the range of `J` into itself, then the
self-adjoint part of `A` acts through `J` as that of the sum. -/
private theorem neg_add_adjoint_comp {E F ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [Fintype ι] {J : E →L[ℂ] F} {A : F →L[ℂ] F} {X : ι → E →L[ℂ] E}
    (hJ : adjoint J ∘L J = 1) (hA : A ∘L J = J ∘L ∑ i, X i)
    (hA' : adjoint A ∘L J = J ∘L adjoint J ∘L adjoint A ∘L J) :
    (-(A + adjoint A)) ∘L J = -(J ∘L ∑ i, (X i + adjoint (X i))) := by
  have hL : adjoint J ∘L A ∘L J = ∑ i, X i := by
    rw [hA, ← ContinuousLinearMap.comp_assoc, hJ]
    rfl
  have hA₂ : adjoint A ∘L J = J ∘L adjoint (∑ i, X i) := by
    rw [hA', ← hL, adjoint_comp, adjoint_comp, adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  rw [Finset.sum_add_distrib, ← map_sum, ContinuousLinearMap.neg_comp,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hA, hA₂]

end general

section payload

variable {n R : ℕ} {V : Type*}

/-- The payloads of `R B⁰` with the data of a pair of payloads of `B⁰ R`. -/
private def swapPayload (x : Payload n R V (.B0 ()) × Payload n R V .R) :
    Payload n R V .R × Payload n R V (.B0 ()) := (⟨x.1.1, trivial⟩, ⟨x.2.1, trivial⟩)

private theorem pairData_eq_iff (x : Payload n R V (.B0 ()) × Payload n R V .R)
    (y : Payload n R V .R × Payload n R V (.B0 ())) :
    pairData x = pairData y ↔ y = swapPayload x := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [payloadLength])
    exact Prod.ext (Subtype.ext (List.ofFn_injective (n := 1) h₁).symm)
      (Subtype.ext (List.ofFn_injective (n := 1) h₂).symm)
  · rintro rfl
    rfl

private theorem swapPayload_injective : Function.Injective
    (swapPayload : Payload n R V (.B0 ()) × Payload n R V .R → _) := fun _ _ e ↦
  Prod.ext (Subtype.ext (congrArg (fun y ↦ y.1.1) e)) (Subtype.ext (congrArg (fun y ↦ y.2.1) e))

end payload

section gate

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C]

/-- A sum of transitions between two families of orthonormal copies by one coisometry is a partial
isometry `G`, so that `1 - G G†` is a square. -/
private theorem exists_transition_factor [DaggerPreadditive C] {ι : Type*} [Fintype ι] {A B Y : C}
    {a : ι → (A ⟶ Y)} {b : ι → (B ⟶ Y)} (ha : IsObjectCopies (A := fun _ ↦ A) a)
    (hb : IsObjectCopies (A := fun _ ↦ B) b) {k : A ⟶ B} (hk : k ≫ k† = 𝟙 A) :
    ∃ g : Y ⟶ Y, 𝟙 Y - (∑ x, (a x)† ≫ k ≫ b x) ≫ (∑ x, (a x)† ≫ k ≫ b x)† = g ≫ g† := by
  -- reading one member of a family of copies in a sum over the family
  have key {A' Z : C} {c : ι → (A' ⟶ Y)} (hc : IsObjectCopies (A := fun _ ↦ A') c)
      (f : ι → (A' ⟶ Z)) (x : ι) : c x ≫ ∑ y, (c y)† ≫ f y = f x := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single x]
    · rw [← Category.assoc, hc.1, Category.id_comp]
    · intro y _ hy
      rw [← Category.assoc, hc.2 _ _ hy.symm, Limits.zero_comp]
    · exact fun h ↦ absurd (Finset.mem_univ x) h
  set P : Y ⟶ Y := ∑ x, (a x)† ≫ a x with hP
  have h₁ : (∑ x, (a x)† ≫ k ≫ b x) ≫ (∑ x, (a x)† ≫ k ≫ b x)† = P := by
    simp only [DaggerCategory.dagger_sum, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_dagger, Category.assoc, Preadditive.sum_comp, key hb]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Category.assoc k, hk, Category.id_comp]
  have h₂ : P ≫ P = P := by
    conv_lhs => enter [1]; rw [hP]
    simp only [Preadditive.sum_comp, Category.assoc, hP, key ha]
  have h₃ : P† = P := by simp [hP]
  refine ⟨𝟙 Y - P, ?_⟩
  rw [h₁, DaggerCategory.dagger_sub, h₃, DaggerCategory.dagger_id, Preadditive.sub_comp,
    Preadditive.comp_sub, Preadditive.comp_sub, h₂, Category.id_comp, Category.id_comp,
    Category.comp_id, sub_self, sub_zero]

variable [MonoidalCategory C] {Q : Type*} {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*}
  [Fintype V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

/-- The hop gate as one sum over the payloads of `B⁰ R`. -/
private theorem hopGate_eq (q : Q) : hopGate v q =
    ∑ x : Payload n R V (.B0 ()) × Payload n R V .R,
      (letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩))† ≫
        ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) ≫
          letterPair (v ⟨.R, (swapPayload x).1⟩) (v ⟨.B0 q, (swapPayload x).2⟩) := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [pairData_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm

variable [Linear ℂ C] [IsUnitaryFusionCategory C] {v}

private theorem exists_hopGate_factor (hv : IsObjectCopies v) (q : Q) :
    ∃ g : tensorPow X 2 ⟶ tensorPow X 2,
      𝟙 _ - hopGate v q ≫ (hopGate v q)† = g ≫ g† := by
  have hp := hv.letterPair
  rw [hopGate_eq]
  refine exists_transition_factor (A := T.mark q ⊗ 𝟙_ C) (B := 𝟙_ C ⊗ T.mark q)
    (a := fun x : Payload n R V (.B0 ()) × Payload n R V .R ↦
      letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩))
    (b := fun x ↦ letterPair (v ⟨.R, (swapPayload x).1⟩) (v ⟨.B0 q, (swapPayload x).2⟩))
    (k := (ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv)
    ⟨fun x ↦ hp.1 (⟨.B0 q, x.1⟩, ⟨.R, x.2⟩), fun x y hxy ↦
      hp.2 (⟨.B0 q, x.1⟩, ⟨.R, x.2⟩) (⟨.B0 q, y.1⟩, ⟨.R, y.2⟩) fun e ↦ hxy ?_⟩
    ⟨fun x ↦ hp.1 (⟨.R, (swapPayload x).1⟩, ⟨.B0 q, (swapPayload x).2⟩), fun x y hxy ↦
      hp.2 (⟨.R, (swapPayload x).1⟩, ⟨.B0 q, (swapPayload x).2⟩)
        (⟨.R, (swapPayload y).1⟩, ⟨.B0 q, (swapPayload y).2⟩) fun e ↦
          hxy (swapPayload_injective ?_)⟩ ?_
  · exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).1).2)
      (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).2).2)
  · exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).1).2)
      (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).2).2)
  · simp

end gate

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X'] {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}
  (hv : IsObjectCopies v) (h : 2 ≤ n * R)

include hz hv

omit [Fintype Q] in
/-- A hop gate has norm at most one at every puncture. `module: sector-clock-form.bounds` -/
theorem norm_arcOp_hopGate_le (j : ℤ) (q : Q) :
    ‖ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j (hopGate v q))‖ ≤ 1 := by
  obtain ⟨g, hg⟩ := exists_hopGate_factor hv q
  exact norm_ringOp_arcOp_le z hz a' X X' _ _ _ g 1 zero_le_one
    (by rw [Complex.ofReal_one, one_pow, one_smul, hg])

omit [Fintype Q] [IsStandard z.1 a'] in
/-- The hop gate maps the sector of the source of a hop edge into that of the target.
`module: sector-clock-form.form` -/
theorem arcOp_hopGate_mem (e : HopEdge Q (n * R)) {ψ} (hψ : ψ ∈ wordSector z a' X v e.src) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ)
      (hopGate v e.1.2.2)) ψ ∈ wordSector z a' X v e.tgt := by
  rw [hopGate_eq, ringOp_arcOp_sum, sum_apply]
  exact Submodule.sum_mem _ fun x _ ↦ arcOp_letterPair_mem z a' X X' hz hv h e.1.2.1
    (a := ⟨.B0 e.1.2.2, x.1⟩) (b := ⟨.R, x.2⟩) (c := ⟨.R, (swapPayload x).1⟩)
    (d := ⟨.B0 e.1.2.2, (swapPayload x).2⟩) (Prod.ext e.2.1 e.2.2) _ hψ

omit [Fintype Q] [IsStandard z.1 a'] in
/-- The hop gate vanishes on the words that do not have `B⁰ R` at the two cells.
`module: sector-clock-form.form` -/
theorem arcOp_hopGate_eq_zero {w : Fin (n * R) → ClockLetter Q (n * R)} {j : Fin (n * R)} {q : Q}
    (hw : ¬(w j = .B0 q ∧ w (finRotate _ j) = .R)) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q)) ψ =
      0 := by
  rw [hopGate_eq, ringOp_arcOp_sum, sum_apply]
  exact Finset.sum_eq_zero fun x _ ↦ arcOp_letterPair_eq_zero z a' X X' hz hv h j
    (a := ⟨.B0 q, x.1⟩) (b := ⟨.R, x.2⟩) (fun e ↦ hw (Prod.ext_iff.1 e)) _ hψ

omit [Fintype Q] [IsStandard z.1 a'] in
/-- The hop of a hop edge is the hop gate on the sector of its source.
`module: sector-clock-form.form` -/
theorem coe_sectorHop_apply (e : HopEdge Q (n * R)) (ψ : wordSector z a' X v e.src) :
    (sectorHop z a' X X' v h e ψ : RingSpace z a' X (n * R)) =
      ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ)
        (hopGate v e.1.2.2)) ψ :=
  congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨_, arcOp_hopGate_mem z hz a' X X' hv h e ψ.2⟩)

omit [Fintype Q] in
/-- The hop of every hop edge has norm at most one. `module: sector-clock-form.bounds` -/
theorem norm_sectorHop_le (e : HopEdge Q (n * R)) : ‖sectorHop z a' X X' v h e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  change ‖(sectorHop z a' X X' v h e ψ : RingSpace z a' X (n * R))‖ ≤ _
  rw [coe_sectorHop_apply z hz a' X X' hv h]
  exact (le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_arcOp_hopGate_le z hz a' X X' hv h _ _) (norm_nonneg _))

omit [IsStandard z.1 a'] in
/-- The adjoint of a hop gate maps the sectors of the clock words into their sum.
`module: sector-clock-form.form` -/
theorem arcOp_dagger_hopGate_mem (j : Fin (n * R)) (q : Q)
    (w : Fin (n * R) → ClockLetter Q (n * R)) {ψ} (hψ : ψ ∈ wordSector z a' X v w) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q)†) ψ ∈
      LinearMap.range (wordSectorMap z a' X v).toLinearMap := by
  rw [hopGate_eq, DaggerCategory.dagger_sum, ringOp_arcOp_sum, sum_apply, range_wordSectorMap]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
    Category.assoc]
  by_cases hw : (w j, w (finRotate _ j)) = (.R, .B0 q)
  · exact Submodule.mem_iSup_of_mem _ (arcOp_letterPair_mem z a' X X' hz hv h j
      (a := ⟨.R, (swapPayload x).1⟩) (b := ⟨.B0 q, (swapPayload x).2⟩) (c := ⟨.B0 q, x.1⟩)
      (d := ⟨.R, x.2⟩) hw _ hψ)
  · exact Set.mem_of_eq_of_mem (arcOp_letterPair_eq_zero z a' X X' hz hv h j
      (a := ⟨.R, (swapPayload x).1⟩) (b := ⟨.B0 q, (swapPayload x).2⟩) hw _ hψ)
      (Submodule.zero_mem _)

omit [IsStandard z.1 a'] in
/-- The hop of a hop edge, as a block of the sum of the sectors, is the hop gate on the source
component. -/
private theorem wordSectorMap_blockOp_sectorHop [DecidableEq Q] (e : HopEdge Q (n * R)) (ψ) :
    wordSectorMap z a' X v (blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt
      (sectorHop z a' X X' v h e) ψ) = ringOp a' (arcOp z X X'
        (show 2 + (n * R - 2) = n * R by omega) (e.1.2.1 : ℕ) (hopGate v e.1.2.2)) (ψ e.src) := by
  rw [← coe_sectorHop_apply z hz a' X X' hv h, blockOp_apply]
  generalize sectorHop z a' X X' v h e (ψ e.src) = φ
  rw [wordSectorMap, sum_apply, Finset.sum_eq_single e.tgt]
  · change ((PiLp.single 2 e.tgt φ : PiLp 2 fun w ↦ wordSector z a' X v w) e.tgt :
      RingSpace z a' X (n * R)) = φ
    rw [PiLp.single_eq_same]
  · intro w _ hw
    change ((PiLp.single 2 e.tgt φ : PiLp 2 fun w ↦ wordSector z a' X v w) w :
      RingSpace z a' X (n * R)) = 0
    rw [PiLp.single_eq_of_ne _ hw]
    rfl
  · exact fun h ↦ absurd (Finset.mem_univ _) h

omit [IsStandard z.1 a'] in
/-- The hop gates of all cells with their phases act as the sum of the hops. -/
private theorem sum_arcOp_hopGate_comp_wordSectorMap [DecidableEq Q] (p : Q → ℂ) :
    (∑ j : Fin (n * R), ∑ q, p q • ringOp a' (arcOp z X X'
      (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q))) ∘L wordSectorMap z a' X v =
        wordSectorMap z a' X v ∘L ∑ e : HopEdge Q (n * R), p e.1.2.2 •
          blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt
            (sectorHop z a' X X' v h e) := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  have hJ : wordSectorMap z a' X v ψ = ∑ w, (ψ w : RingSpace z a' X (n * R)) := by
    simp [wordSectorMap, sum_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hJ]
  simp only [sum_apply, smul_apply, map_sum, map_smul,
    wordSectorMap_blockOp_sectorHop z hz a' X X' hv h]
  refine sum_eq_sum_hopEdge (fun w (j : Fin (n * R)) q ↦ p q • ringOp a' (arcOp z X X'
    (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q)) (ψ w)) fun w j q hw ↦ ?_
  rw [arcOp_hopGate_eq_zero z hz a' X X' hv h hw (ψ w).2, smul_zero]

omit hz [IsStandard z.1 a'] [IsStandard X X'] hv in
/-- The hopping gate on an arc in terms of the hop gates and their adjoints. -/
private theorem arcOp_sectorHoppingGate (p : Q → ℂ) (j : ℤ) :
    ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j (sectorHoppingGate v p)) =
      -(∑ q, p q • ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j
          (hopGate v q)) +
        ∑ q, star (p q) • ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) j
          (hopGate v q)†)) := by
  rw [sectorHoppingGate, ringOp_arcOp_neg, ringOp_arcOp_sum, ← Finset.sum_add_distrib]
  simp only [arcOp_add, arcOp_smul, ringOp_add, ringOp_smul]

/-- The hopping gates act on the sectors of the clock words as the hopping of the idle marks.
`module: sector-clock-form.form` -/
theorem sum_arcOp_sectorHoppingGate_comp_wordSectorMap [DecidableEq Q] (p : Q → ℂ) :
    (∑ j : Fin (n * R), ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (j : ℕ)
      (sectorHoppingGate v p))) ∘L wordSectorMap z a' X v =
        -(wordSectorMap z a' X v ∘L ∑ e : HopEdge Q (n * R),
          (p e.1.2.2 • blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt
              (sectorHop z a' X X' v h e) +
            adjoint (p e.1.2.2 • blockOp (F := fun w ↦ wordSector z a' X v w) e.src e.tgt
              (sectorHop z a' X X' v h e)))) := by
  have hA := sum_arcOp_hopGate_comp_wordSectorMap z hz a' X X' hv h p
  set A := ∑ j : Fin (n * R), ∑ q, p q • ringOp a' (arcOp z X X'
      (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q)) with hA'
  have hAd : adjoint A = ∑ j : Fin (n * R), ∑ q, star (p q) • ringOp a' (arcOp z X X'
      (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (hopGate v q)†) := by
    rw [hA', map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ (map_sum _ _ _).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
    rw [map_smulₛₗ, adjoint_ringOp_arcOp z a' X X' _ _ hz]
    rfl
  have hgate : ∑ j : Fin (n * R), ringOp a' (arcOp z X X'
      (show 2 + (n * R - 2) = n * R by omega) (j : ℕ) (sectorHoppingGate v p)) =
        -(A + adjoint A) := by
    rw [hAd, hA', ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ arcOp_sectorHoppingGate z a' X X' h p j
  rw [hgate]
  refine neg_add_adjoint_comp (adjoint_wordSectorMap_comp_self z a' X hv) hA
    (comp_wordSectorMap_eq z a' X hv (S := adjoint A) fun w ψ hψ ↦ ?_)
  rw [hAd]
  simp only [sum_apply, smul_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (arcOp_dagger_hopGate_mem z hz a' X X' hv h j q w hψ)

end Center

end CategoryTheory
