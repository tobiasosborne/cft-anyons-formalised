/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorModel
import CftAnyons.Results.Fusion.ChargedGroupCode

/-!
# The site code is the idle comparison of the ring Hamiltonian

Module `sector-site-code`. The comparison map of a sector has two descriptions, the charged group
code on groups and the idle comparison of the ring Hamiltonian on blocks. For the idle letters of
the clock they agree after the regrouping of blocks to sites. On a basis word both are the wave of
the words with the marked letter at one block, and these words have the same letters.
-/

public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open ContinuousLinearMap

namespace CategoryTheory

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {b X : C} {κ κ' : Type*}

/-- A unit word depends only on its letters. -/
private theorem unitWord_congr {v : κ → (𝟙_ C ⟶ X)} {v' : κ' → (𝟙_ C ⟶ X)} {M : ℕ}
    {w : Fin M → κ} {w' : Fin M → κ'} (h : ∀ i, v (w i) = v' (w' i)) :
    unitWord v M w = unitWord v' M w' := by
  induction M with
  | zero => rfl
  | succ M ih =>
    exact congrArg₂ (fun f g ↦ (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) (h 0) (ih fun i ↦ h i.succ)

/-- A word with one charged letter depends only on its letters. -/
private theorem markWord_congr (c : b ⟶ X) {v : κ → (𝟙_ C ⟶ X)} {v' : κ' → (𝟙_ C ⟶ X)} {M : ℕ}
    (j : Fin M) {w : Fin M → κ} {w' : Fin M → κ'} (h : ∀ i, v (w i) = v' (w' i)) :
    markWord c v M j w = markWord c v' M j w' := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero => exact congrArg (fun g ↦ (ρ_ b).inv ≫ (c ⊗ₘ g)) (unitWord_congr fun i ↦ h i.succ)
    | succ j => exact congrArg₂ (fun f g ↦ (λ_ b).inv ≫ (f ⊗ₘ g)) (h 0) (ih j fun i ↦ h i.succ)

end Words

/-- Composition with a fixed morphism is linear, for the sums in a wave. -/
private theorem smul_sum_comp {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] {X Y Z : C} {κ : Type*} [Fintype κ] (c : ℂ) (a : κ → ℂ)
    (f : κ → (X ⟶ Y)) (g : Y ⟶ Z) :
    (c • ∑ l, a l • f l) ≫ g = c • ∑ l, a l • (f l ≫ g) := by
  simp only [Linear.smul_comp, Preadditive.sum_comp]

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The idle comparison on a basis word. -/
private theorem sectorComparison_apply {Q : Type*} {T : TrialObjects C Q} {n R d : ℕ} [NeZero n]
    (z : Center C) (a' X : C) [ExactPairing z.1 a']
    (v : ∀ p : SectorLetter Q n R (Fin d), T.obj p.1 ⟶ X) (hR : 0 < R) (p : Q → ℂ) (q : Q)
    (f : z.1 ⟶ T.mark q) (w : ZMod n → Fin d) :
    sectorComparison z a' X v hR p q f (spinWordBasis n d w) =
      ((((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) • (∑ j : Fin (n * R), p q ^ (j : ℕ) •
        (f ≫ markWord (v ⟨.B0 q, ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) j, trivial⟩⟩)
          (fun i ↦ v ⟨.R, ⟨fun _ ↦ sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) i, trivial⟩⟩)
          (n * R) j id) : z.1 ⟶ tensorPow X (n * R))) := by
  classical
  have hw (w' : ZMod n → Fin d) :
      innerSL ℂ (EuclideanSpace.single w' (1 : ℂ) : SpinWords n d) (spinWordBasis n d w) =
        if w' = w then 1 else 0 := by
    simp [EuclideanSpace.inner_single_left]
  rw [sectorComparison, sum_apply, Finset.sum_eq_single w]
  · exact (congrArg (· • _) ((hw w).trans (ite_eq_left rfl))).trans (one_smul ℂ _)
  · intro w' _ h
    exact (congrArg (· • _) ((hw w').trans (ite_eq_right h))).trans (zero_smul ℂ _)
  · exact fun h ↦ (h (Finset.mem_univ w)).elim

/-- The site code of the idle letters of the clock is the regrouping of blocks to sites after the
idle comparison of the ring Hamiltonian, with the phases of the spins and the normalised identity
of the puncture. `module: sector-site-code.comparison` -/
theorem chargedSiteCode_idleLetters {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {ι : Type*} {ζ : ι → Puncture C} (P : SectorProbe ζ) (spin : ι → ℝ) {Y : C} {n R m d : ℕ}
    [NeZero n] (hR : 0 < R)
    (v : ∀ a : SectorLetter ι n R (Fin d), P.trials.obj a.1 ⟶ tensorPow Y m) (s : ι) :
    chargedSiteCode ζ spin (R := R) (idleLetters P v) s =
      siteRegroup (ζ s).obj.obj (ζ s).dual Y m (n * R) (Nat.mul_assoc _ _ _) ∘L
        sectorComparison (T := P.trials) (ζ s).obj.obj (ζ s).dual (tensorPow Y m) v hR
          (fun r ↦ markPhase (spin r) (n * R)) s (ζ s).unitVector := by
  refine wordBasis_ext (b := spinWordBasis n d) fun w ↦ ?_
  refine (chargedSiteCode_apply ζ spin (idleLetters P v) s w).trans ?_
  have hx (l : Fin (n * R)) : sparseWord ⟨0, hR⟩ (w ∘ ZMod.finEquiv n) l =
      if l.modNat.val = 0 then some (w (ZMod.finEquiv n l.divNat)) else none :=
    if_congr Fin.ext_iff rfl rfl
  refine Eq.trans ?_ (congrArg (siteRegroup _ _ Y m (n * R) (Nat.mul_assoc _ _ _))
    (sectorComparison_apply _ _ _ v hR _ s _ w)).symm
  refine Eq.trans ?_ (smul_sum_comp _ _ _ _).symm
  refine congrArg (_ • ·) (Finset.sum_congr rfl fun l _ ↦ congrArg (_ • ·) ?_)
  refine Eq.trans (congrArg ((ζ s).unitVector ≫ · ≫ _) ?_) (Category.assoc _ _ _).symm
  rw [hx l]
  exact markWord_congr _ l fun i ↦ by rw [id, hx i]; rfl

end Center

end CategoryTheory
