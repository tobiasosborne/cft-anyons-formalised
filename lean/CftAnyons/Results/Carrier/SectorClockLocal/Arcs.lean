/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import CftAnyons.Results.Carrier.SectorClockLocal.Certificates
public import CftAnyons.Results.Carrier.SectorClockLocal.Terms
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Limits.AllPunctureBound

/-!
# The gates of the ring Hamiltonian on the arcs of the ring

Part of module `sector-clock-local`. Arc operators are compatible with adjoints and keep positivity.
The unused projections are commuting orthogonal projections, and the arc operators of the two terms
of the Hamiltonian commute with them. The arc operators of the hopping and of the program are
bounded.
-/

@[expose] public section

universe v u

open scoped CategoryTheory.DaggerCategory InnerProductSpace
open CftAnyons CftAnyons.UnitChart

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

section Regroup

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {X A P P' : D}

private theorem regroup_first (S : X ⟶ X) {g : A ⊗ P ⟶ P'} (e : (X ⊗ A) ⊗ P ≅ X ⊗ P')
    (he : e.hom = (α_ X A P).hom ≫ X ◁ g) : e.inv ≫ (S ▷ A) ▷ P ≫ e.hom = S ▷ P' := by
  rw [Iso.inv_comp_eq, he, Category.assoc, whisker_exchange]
  monoidal

private theorem regroup_second {U : A ⟶ A} {U' : P' ⟶ P'} {g : A ⊗ P ⟶ P'}
    (hg : U ▷ P ≫ g = g ≫ U') (e : (X ⊗ A) ⊗ P ≅ X ⊗ P') (he : e.hom = (α_ X A P).hom ≫ X ◁ g) :
    e.inv ≫ (X ◁ U) ▷ P ≫ e.hom = X ◁ U' := by
  rw [Iso.inv_comp_eq, he, Category.assoc, ← whiskerLeft_comp, ← hg, whiskerLeft_comp]
  monoidal

private theorem regroup_tail (W : P ⟶ P) (e : (X ⊗ 𝟙_ D) ⊗ P ≅ X ⊗ P)
    (he : e.hom = (α_ X (𝟙_ D) P).hom ≫ X ◁ (λ_ P).hom) :
    e.inv ≫ (X ⊗ 𝟙_ D) ◁ W ≫ e.hom = X ◁ W := by
  rw [Iso.inv_comp_eq, he]
  monoidal

private theorem tensorPowIso_one_hom (X : D) {m : ℕ} (h : 1 + m = m + 1) : (tensorPowIso X h).hom =
    (α_ X (𝟙_ D) (tensorPow X m)).hom ≫ X ◁ (λ_ (tensorPow X m)).hom :=
  (tensorPowIso_succ_hom X h (Nat.zero_add m)).trans (by rw [tensorPowIso_zero]; rfl)

end Regroup

section Cells

variable (z : Center C) (X X' : C) [ExactPairing X X'] {n m M : ℕ}

private theorem arcOp_congr {k k' : ℕ} (h : k + n = M) (h' : k' + m = M) (d : ℤ)
    {S : tensorPow X k ⟶ tensorPow X k} {T : tensorPow X k' ⟶ tensorPow X k'}
    (e : arcOp z X X' h d S = arcOp z X X' h' 0 T) (i : ℤ) :
    arcOp z X X' h (d + i) S = arcOp z X X' h' i T := by
  rw [arcOp_add_start, e, ← arcOp_add_start, zero_add]

/-- An endomorphism of the first cell, read on one cell and on two cells. -/
private theorem arcOp_first_cell (h₁ : 1 + n = M) (h₂ : 2 + m = M) (S : X ⟶ X) (i : ℤ) :
    arcOp z X X' h₁ i (S ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) =
      arcOp z X X' h₂ i (S ▷ tensorPow X 1 : tensorPow X 2 ⟶ tensorPow X 2) := by
  obtain rfl : M = m + 2 := by omega
  obtain rfl : n = m + 1 := by omega
  refine (congrArg (fun l ↦ arcOp z X X' h₁ l (S ▷ 𝟙_ C)) (zero_add i).symm).trans
    (arcOp_congr z X X' h₁ h₂ 0 (congrArg (Linear.rightComp ℂ z.1) ?_) i)
  exact (regroup_first S (tensorPowIso X h₁) (tensorPowIso_one_hom X h₁)).trans
    (regroup_first S (tensorPowIso X h₂) (tensorPowIso_succ_hom X h₂ (Nat.add_comm 1 m))).symm

/-- An endomorphism of the second cell, read on one cell and on two cells. -/
private theorem arcOp_second_cell (h₁ : 1 + n = M) (h₂ : 2 + m = M) (S : X ⟶ X) (i : ℤ) :
    arcOp z X X' h₁ (1 + i) (S ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) =
      arcOp z X X' h₂ i (X ◁ (S ▷ 𝟙_ C) : tensorPow X 2 ⟶ tensorPow X 2) := by
  obtain rfl : M = m + 2 := by omega
  obtain rfl : n = m + 1 := by omega
  have e₁ {N : ℕ} (hN : 1 + m = N) (h' : 1 + N = m + 2) : (tensorPowIso X h').inv ≫
      tensorPow X 1 ◁ ((tensorPowIso X hN).inv ≫
        (S ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) ▷ tensorPow X m ≫ (tensorPowIso X hN).hom) ≫
          (tensorPowIso X h').hom = X ◁ (S ▷ tensorPow X m) := by
    obtain rfl : N = m + 1 := by omega
    exact (regroup_tail _ (tensorPowIso X h') (tensorPowIso_one_hom X h')).trans
      (congrArg (X ◁ ·) (regroup_first S (tensorPowIso X hN) (tensorPowIso_one_hom X hN)))
  have hg := (Iso.inv_comp_eq _).1 (regroup_first S (tensorPowIso X (Nat.add_comm 1 m))
    (tensorPowIso_one_hom X (Nat.add_comm 1 m)))
  have e₂ := regroup_second hg (tensorPowIso X h₂)
    (tensorPowIso_succ_hom X h₂ (Nat.add_comm 1 m))
  have e₃ := arcOp_natCast z X X' h₁ (l := 1) (p := m) (by omega)
    (S ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1)
  exact arcOp_congr z X X' h₁ h₂ 1
    (e₃.trans (congrArg (Linear.rightComp ℂ z.1) ((e₁ rfl _).trans e₂.symm))) i

end Cells

variable (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
  [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']

include hz in
/-- The adjoint of an arc operator. Auxiliary to `module: sector-clock-local.unused`. -/
theorem star_ringOp_arcOp {k m M : ℕ} (h : k + m = M) (j : ℤ)
    (T : tensorPow X k ⟶ tensorPow X k) :
    star (ringOp a' (arcOp z X X' h j T)) = ringOp a' (arcOp z X X' h j T†) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact traceForm_arcOp z hz a' X X' h j T f g

include hz in
/-- The arc operator of `f f†` is positive. Auxiliary to `module: sector-clock-local.unused`. -/
theorem ringOp_arcOp_comp_dagger_nonneg {k m M : ℕ} (h : k + m = M) (j : ℤ) {Y : C}
    (f : tensorPow X k ⟶ Y) : 0 ≤ ringOp a' (arcOp z X X' h j (f ≫ f†)) := by
  obtain ⟨g, hg⟩ := DaggerPositive.exists_end_comp_dagger_eq f
  have e : ringOp a' (arcOp z X X' h j (f ≫ f†)) =
      star (ringOp a' (arcOp z X X' h j g)) * ringOp a' (arcOp z X X' h j g) := by
    rw [star_ringOp_arcOp z hz, ← hg]
    exact congrArg (ringOp a') (arcOp_comp ..)
  rw [e]
  exact star_mul_self_nonneg _

omit [IsStandard z.1 a'] [IsStandard X X'] in
/-- Arc operators commute with finite sums. Auxiliary to `module: sector-clock-local.unused`. -/
theorem ringOp_arcOp_sum {k m M : ℕ} (h : k + m = M) (j : ℤ) {ι : Type*} (s : Finset ι)
    (F : ι → (tensorPow X k ⟶ tensorPow X k)) :
    ringOp a' (arcOp z X X' h j (∑ i ∈ s, F i)) = ∑ i ∈ s, ringOp a' (arcOp z X X' h j (F i)) :=
  map_sum (AddMonoidHom.mk' (fun T ↦ ringOp a' (arcOp z X X' h j T)) fun S T ↦
    congrArg (ringOp a') (arcOp_add z X X' h j S T)) F s

omit [IsStandard z.1 a'] [IsStandard X X'] in
/-- Endomorphisms that commute have commuting arc operators on one arc. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem commute_ringOp_arcOp_of_comp {k m M : ℕ} (h : k + m = M) (j : ℤ)
    {S T : tensorPow X k ⟶ tensorPow X k} (hST : S ≫ T = T ≫ S) :
    Commute (ringOp a' (arcOp z X X' h j S)) (ringOp a' (arcOp z X X' h j T)) :=
  ((congrArg (ringOp a') (arcOp_comp z X X' h j T S)).symm.trans
    (congrArg (fun W ↦ ringOp a' (arcOp z X X' h j W)) hST.symm)).trans
      (congrArg (ringOp a') (arcOp_comp z X X' h j S T))

include hz in
private theorem commute_of_disjoint {k m n M : ℕ} (hM : 0 < M) (h : k + m = M) (h₁ : 1 + n = M)
    (i j : ℤ) (T : tensorPow X k ⟶ tensorPow X k) (S : tensorPow X 1 ⟶ tensorPow X 1)
    (hij : ∀ r < k, ((r + i : ℤ) : ZMod M) ≠ j) :
    Commute (ringOp a' (arcOp z X X' h i T)) (ringOp a' (arcOp z X X' h₁ j S)) := by
  have : NeZero M := ⟨hM.ne'⟩
  refine congrArg (ringOp a') (commute_arcOp z hz a' X X' h h₁ i j T S ?_).eq
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨r, hr, rfl⟩ := mem_cyclicArc.1 hx
  obtain ⟨r', hr', e⟩ := mem_cyclicArc.1 hy
  obtain rfl : r' = 0 := by omega
  refine hij r hr ?_
  push_cast at e ⊢
  rw [add_comm, ← e, add_zero]

section Sector

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V]
  {X} {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

include hz in
/-- The unused projection depends on the cell modulo the length of the ring. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem unusedSectorAt_congr (h : 1 ≤ n * R) {i j : ℤ} (hij : (i : ZMod (n * R)) = j) :
    unusedSectorAt z a' X X' v h i = unusedSectorAt z a' X X' v h j :=
  congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' X X' _ hij _)

include hz in
/-- A gate on one cell that commutes with the projection onto the states that are no letter commutes
with all unused projections. Auxiliary to `module: sector-clock-local.unused`. -/
theorem commute_unusedSectorAt_one (h : 1 ≤ n * R) (i j : ℤ) {S : tensorPow X 1 ⟶ tensorPow X 1}
    (hS : (𝟙 _ - letterProjection v fun _ ↦ True) ≫ S =
      S ≫ (𝟙 _ - letterProjection v fun _ ↦ True)) :
    Commute (ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) i S))
      (unusedSectorAt z a' X X' v h j) := by
  by_cases hij : (i : ZMod (n * R)) = j
  · rw [← unusedSectorAt_congr z hz a' X' h hij]
    exact commute_ringOp_arcOp_of_comp z a' X X' _ i hS.symm
  · refine commute_of_disjoint z hz a' X X' h _ _ i j S _ fun r hr e ↦ hij ?_
    obtain rfl : r = 0 := by omega
    simpa using e

include hz in
/-- The gate on two cells commutes with all unused projections. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem commute_sectorBondTerm (hv : IsObjectCopies v) (h : 2 ≤ n * R) (p : Q → ℂ) (i j : ℤ) :
    Commute (ringOp a' (arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) i
      (sectorBondTerm v p))) (unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) j) := by
  set E : X ⟶ X := 𝟙 X - ∑ l, (v l)† ≫ v l with hE
  have hEd : E† = E := dagger_compl_copies v
  have hu (l : ℤ) : unusedSectorAt z a' X X' v (show 1 ≤ n * R by omega) l =
      ringOp a' (arcOp z X X' (show 1 + (n * R - 1) = n * R by omega) l
        (E ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1)) :=
    congrArg (fun W ↦ ringOp a' (arcOp z X X' _ l W)) one_sub_letterProjection
  by_cases h₀ : (i : ZMod (n * R)) = j
  · rw [← unusedSectorAt_congr z hz a' X' _ h₀, hu,
      arcOp_first_cell z X X' _ (show 2 + (n * R - 2) = n * R by omega)]
    have hd : (E ▷ tensorPow X 1 : tensorPow X 2 ⟶ tensorPow X 2)† = E ▷ tensorPow X 1 :=
      (DaggerMonoidal.dagger_whiskerRight E (tensorPow X 1)).trans (by rw [hEd])
    obtain ⟨e₁, e₂⟩ := sectorBondTerm_comp_eq_zero hd hv.letterPair_comp_left p
    exact commute_ringOp_arcOp_of_comp z a' X X' _ i (e₂.trans e₁.symm)
  by_cases h₁ : ((1 + i : ℤ) : ZMod (n * R)) = j
  · rw [← unusedSectorAt_congr z hz a' X' _ h₁, hu,
      arcOp_second_cell z X X' _ (show 2 + (n * R - 2) = n * R by omega)]
    have hd : (X ◁ (E ▷ 𝟙_ C) : tensorPow X 2 ⟶ tensorPow X 2)† = X ◁ (E ▷ 𝟙_ C) := by
      have e : (X ◁ (E ▷ 𝟙_ C))† = X ◁ (E ▷ 𝟙_ C) := by
        rw [DaggerMonoidal.dagger_whiskerLeft, DaggerMonoidal.dagger_whiskerRight, hEd]
      exact e
    obtain ⟨e₁, e₂⟩ := sectorBondTerm_comp_eq_zero hd hv.letterPair_comp_right p
    exact commute_ringOp_arcOp_of_comp z a' X X' _ i (e₂.trans e₁.symm)
  · refine commute_of_disjoint z hz a' X X' (by omega) _ _ i j _ _ fun r hr e ↦ ?_
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · exact h₀ (by simpa using e)
    · exact h₁ (by simpa using e)

include hz in
/-- The unused projections are orthogonal projections. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem isStarProjection_unusedSectorAt (hv : IsObjectCopies v) (h : 1 ≤ n * R) (j : ℤ) :
    IsStarProjection (unusedSectorAt z a' X X' v h j) := by
  have hE : (𝟙 (tensorPow X 1) - letterProjection v fun _ ↦ True) ≫
      (𝟙 _ - letterProjection v fun _ ↦ True) = 𝟙 _ - letterProjection v fun _ ↦ True := by
    rw [one_sub_letterProjection]
    exact (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ 𝟙_ C) hv.compl_comp_compl)
  have hd : (𝟙 (tensorPow X 1) - letterProjection v fun _ ↦ True)† =
      𝟙 _ - letterProjection v fun _ ↦ True := by
    rw [DaggerCategory.dagger_sub, DaggerCategory.dagger_id, dagger_letterProjection]
  refine ⟨?_, ?_⟩
  · exact (congrArg (ringOp a') (arcOp_comp z X X' _ j _ _)).symm.trans
      (congrArg (fun W ↦ ringOp a' (arcOp z X X' _ j W)) hE)
  · exact (star_ringOp_arcOp z hz a' X X' _ j _).trans
      (congrArg (fun W ↦ ringOp a' (arcOp z X X' _ j W)) hd)

include hz in
/-- The arc operators of the selector are positive. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem ringOp_arcOp_selectorGate_nonneg {m M : ℕ} (h : 2 + m = M) (δ : ℝ) (j : ℤ) :
    0 ≤ ringOp a' (arcOp z X X' h j (selectorGate v δ)) := by
  classical
  have e : ringOp a' (arcOp z X X' h j (selectorGate v δ)) =
      ringOp a' (arcOp z X X' h j (violationGate v)) +
        ringOp a' (arcOp z X X' h j (∑ μ : ClockMove Q (n * R), ∑ x,
          moveRowGate v δ μ x ≫ (moveRowGate v δ μ x)†)) :=
    congrArg (ringOp a') (arcOp_add ..)
  rw [e]
  refine add_nonneg ?_ ?_
  · rw [violationGate, ringOp_arcOp_sum]
    refine Finset.sum_nonneg fun a _ ↦ ?_
    rw [ringOp_arcOp_sum]
    refine Finset.sum_nonneg fun b _ ↦ ?_
    split_ifs
    · exact (map_zero (AddMonoidHom.mk' (fun T ↦ ringOp a' (arcOp z X X' h j T)) fun S T ↦
        congrArg (ringOp a') (arcOp_add z X X' h j S T))).ge
    · have := ringOp_arcOp_comp_dagger_nonneg z hz a' X X' h j (letterPair (v a) (v b))†
      rwa [DaggerCategory.dagger_dagger] at this
  · rw [ringOp_arcOp_sum]
    refine Finset.sum_nonneg fun μ _ ↦ ?_
    rw [ringOp_arcOp_sum]
    exact Finset.sum_nonneg fun x _ ↦ ringOp_arcOp_comp_dagger_nonneg z hz a' X X' h j _

include hz in
/-- The arc operators of a letter projection are positive. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem ringOp_arcOp_letterProjection_nonneg {m M : ℕ} (h : 1 + m = M)
    (s : SectorLetter Q n R V → Prop) [DecidablePred s] (j : ℤ) :
    0 ≤ ringOp a' (arcOp z X X' h j (letterProjection v s)) := by
  let F (a : SectorLetter Q n R V) : tensorPow X 1 ⟶ tensorPow X 1 :=
    (if s a then (v a)† ≫ v a else 0) ▷ 𝟙_ C
  have e : letterProjection v s = ∑ a, F a := sum_whiskerRight _ _ _
  rw [e, ringOp_arcOp_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  by_cases hs : s a
  · let f : tensorPow X 1 ⟶ T.obj a.1 ⊗ 𝟙_ C := (v a)† ▷ 𝟙_ C
    have e' : ((v a)† ≫ v a) ▷ 𝟙_ C = (v a)† ▷ 𝟙_ C ≫ ((v a)† ▷ 𝟙_ C)† := by
      rw [DaggerMonoidal.dagger_whiskerRight, DaggerCategory.dagger_dagger, comp_whiskerRight]
    have hF : F a = f ≫ f† := by
      simp only [F, hs, ite_true]
      exact e'
    rw [hF]
    exact ringOp_arcOp_comp_dagger_nonneg z hz a' X X' h j f
  · have hF : F a = 0 := by
      simp only [F, hs, ite_false]
      exact MonoidalPreadditive.zero_whiskerRight
    rw [hF]
    exact (map_zero (AddMonoidHom.mk' (fun T ↦ ringOp a' (arcOp z X X' h j T)) fun S T ↦
      congrArg (ringOp a') (arcOp_add z X X' h j S T))).ge

include hz in
/-- The arc operators of the hopping have norm at most two. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem norm_ringOp_arcOp_sectorHoppingGate_le {m M : ℕ} (h : 2 + m = M) (hv : IsObjectCopies v)
    {p : Q → ℂ} (hp : ∀ q, ‖p q‖ = 1) (j : ℤ) :
    ‖ringOp a' (arcOp z X X' h j (sectorHoppingGate v p))‖ ≤ 2 := by
  obtain ⟨g, hg⟩ := hv.exists_hopGate_certificate hp
  let W : tensorPow X 2 ⟶ tensorPow X 2 := ∑ q, p q • hopGate v q
  let A := ringOp a' (arcOp z X X' h j W)
  have hA : ‖A‖ ≤ 1 := norm_ringOp_arcOp_le z hz a' X X' h j W g 1 zero_le_one
    (by rw [Complex.ofReal_one, one_pow, one_smul]; exact hg)
  have e : sectorHoppingGate v p = (-1 : ℂ) • (W + W†) := by
    rw [neg_one_smul, sectorHoppingGate, Finset.sum_add_distrib, DaggerCategory.dagger_sum]
    simp only [DaggerLinear.dagger_smul]
    rfl
  have e' : ringOp a' (arcOp z X X' h j (sectorHoppingGate v p)) = (-1 : ℂ) • (A + star A) := by
    rw [e, star_ringOp_arcOp z hz]
    exact (congrArg (ringOp a') (arcOp_smul ..)).trans
      (congrArg (fun B ↦ (-1 : ℂ) • ringOp a' B) (arcOp_add ..))
  rw [e', norm_smul, norm_neg, norm_one, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star]
  linarith

include hz in
/-- The arc operators of the program have norm at most `2 N ^ 5`. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem norm_ringOp_arcOp_sectorProgramGate_le [DecidableEq V] {m M : ℕ} (h₁ : 1 + m = M)
    (hv : IsObjectCopies v) (h : 2 ≤ n * R) {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} (hK : ∀ q, ‖K q‖ ≤ (n * R : ℕ))
    (t : Fin (n * R)) (j : ℤ) :
    ‖ringOp a' (arcOp z X X' h₁ j (sectorProgramGate v h K t))‖ ≤ 2 * ((n * R : ℕ) : ℝ) ^ 5 := by
  set N : ℝ := ((n * R : ℕ) : ℝ) with hN
  have hN2 : 2 ≤ N := Nat.ofNat_le_cast.2 h
  obtain ⟨hZ, hZ'⟩ := clockNorm_bounds h
  obtain ⟨g, hg⟩ := hv.exists_sectorProgramGate_certificate h (κ := 2 * N ^ 5) (fun q ↦ by
    calc _ ≤ 2 / ((N ^ 2)⁻¹) ^ 2 * N := by
          gcongr
          · linarith
          · exact hK q
      _ = 2 * N ^ 5 := by field_simp) t
  exact norm_ringOp_arcOp_le z hz a' X X' h₁ j _ g _ (by positivity) hg

end Sector

end CategoryTheory.Center
