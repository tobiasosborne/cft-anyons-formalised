/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.ForMathlib.RunWord
import CftAnyons.Results.Carrier.OneMarkRotation
import CftAnyons.Results.Fusion.InverseTwistScalar

/-!
# Words with a mark on a run of cells

A part of the module `charged-gate-lift`. Seen from the start of a run, a word with a mark is a word
with the mark at another cell, and the vector of the puncture changes by a twist if the mark crosses
the seam. An endomorphism that acts by one matrix on the words of the run, with and without a mark,
acts by this matrix on the letters of the run of every word on the ring.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing ZMod

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### A word with a mark, seen from the start of the run -/

/-- One step of the rotation, back from the cell `a`: the vector of the puncture changes by a twist
if the mark crosses the seam, whatever the letters are. -/
private theorem exists_recut_step (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C} {κ : Type*}
    (v : κ → (𝟙_ C ⟶ X)) (f : z.1 ⟶ b) {M : ℕ} (a : Fin M) :
    ∃ f' : z.1 ⟶ b, ∀ (c : b ⟶ X) (w : Fin M → κ), f ≫ markWord c v M (finRotate M a) w =
      ringRotation z X X' M (f' ≫ markWord c v M a (w ∘ finRotate M)) := by
  obtain _ | M := M
  · exact a.elim0
  have hw (w : Fin (M + 1) → κ) : (w ∘ finRotate (M + 1)) ∘ (finRotate (M + 1)).symm = w :=
    funext fun i ↦ congrArg w (Equiv.apply_symm_apply _ i)
  cases a using Fin.lastCases with
  | cast a =>
    refine ⟨f, fun c w ↦ ?_⟩
    rw [ringRotation_comp_markWord_castSucc z hz, hw, finRotate_apply, Fin.coeSucc_eq_succ]
  | last =>
    obtain ⟨τ, hτ⟩ := exists_hom_f_eq_inverseTwist z hz a'
    refine ⟨τ.f ≫ f, fun c w ↦ ?_⟩
    have h := inverseTwist_comp_ringRotation_comp_markWord_last z hz a' X X' z.1 a' (f ≫ c) v M
      (𝟙 z.1) (w ∘ finRotate (M + 1))
    rw [Category.id_comp, Category.id_comp, hw, markWord_precomp, markWord_precomp, ← hτ,
      ← ringRotation_centre_comp z hz] at h
    rw [finRotate_last, Category.assoc, h]

/-- A word with a mark is the `j`-th rotation of the word read from the cell `j`. The vector of the
puncture may change, but not with the letters. -/
private theorem exists_recut (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] (X X' : C) [ExactPairing X X'] [IsStandard X X'] {b : C} {κ : Type*}
    (v : κ → (𝟙_ C ⟶ X)) (f : z.1 ⟶ b) {M : ℕ} (a : Fin M) (j : ℕ) :
    ∃ f' : z.1 ⟶ b, ∀ (c : b ⟶ X) (w : Fin M → κ),
      f ≫ markWord c v M ((finRotate M ^ j) a) w =
        (ringRotation z X X' M ^ j) (f' ≫ markWord c v M a (w ∘ ⇑(finRotate M ^ j))) := by
  induction j generalizing f with
  | zero => exact ⟨f, fun c w ↦ rfl⟩
  | succ j ih =>
    obtain ⟨f₁, h₁⟩ := exists_recut_step z hz a' X X' v f ((finRotate M ^ j) a)
    obtain ⟨f₂, h₂⟩ := ih f₁
    refine ⟨f₂, fun c w ↦ ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, h₁, h₂, pow_succ' (ringRotation z X X' M)]
    rfl

/-! ### Operators on the letters of a run -/

section Run

variable {η : Type*} {b : η → C} {X : C} {d : ℕ} {v : Fin d → (𝟙_ C ⟶ X)} {c : Fin d → ∀ y, b y ⟶ X}

omit [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- An endomorphism that acts by a matrix on the words of a run acts by the same matrix on the words
that start with the run, wherever the mark is. -/
private theorem markWord_append_comp [MonoidalPreadditive C] [MonoidalLinear ℂ C] {r k M : ℕ}
    (h : r + k = M) {B : tensorPow X r ⟶ tensorPow X r}
    {F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ}
    (hB : ∀ u, unitWord v r u ≫ B = ∑ u', F u' u • unitWord v r u')
    (hB' : ∀ u x y, markWord (c (u x) y) v r x u ≫ B =
      ∑ u', F u' u • markWord (c (u' x) y) v r x u')
    (y : η) (a : Fin M) (u : Fin r → Fin d) (e : Fin k → Fin d) :
    let w (u : Fin r → Fin d) := Fin.append u e ∘ Fin.cast h.symm
    markWord (c (w u a) y) v M a (w u) ≫
        (tensorPowIso X h).inv ≫ B ▷ tensorPow X k ≫ (tensorPowIso X h).hom =
      ∑ u', F u' u • markWord (c (w u' a) y) v M a (w u') := by
  intro w
  obtain ⟨a, rfl⟩ : ∃ a', a = Fin.cast h a' := ⟨Fin.cast h.symm a, by simp⟩
  refine Fin.addCases (fun x ↦ ?_) (fun x ↦ ?_) a
  · have hw (u : Fin r → Fin d) : w u (Fin.cast h (Fin.castAdd k x)) = u x :=
      Fin.append_left u e x
    simp only [hw, w, ← markWord_append_mark, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_whiskerRight_assoc, hB', sum_tensor, Preadditive.comp_sum,
      Preadditive.sum_comp]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
  · have hw (u : Fin r → Fin d) : w u (Fin.cast h (Fin.natAdd r x)) = e x :=
      Fin.append_right u e x
    simp only [hw, w, ← markWord_append_unit, Category.assoc, Iso.hom_inv_id_assoc,
      tensorHom_comp_whiskerRight_assoc, hB, sum_tensor, Preadditive.comp_sum,
      Preadditive.sum_comp]
    simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The arc operator of such an endomorphism acts by the matrix on the letters of the run of every
word with a mark, at every puncture. Auxiliary to `module: charged-gate-lift.operator`. -/
theorem arcOp_comp_markWord_run (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (X' : C) [ExactPairing X X'] [IsStandard X X']
    {m r k : ℕ} [NeZero m] (h : r + k = m) (j : ZMod m) {B : tensorPow X r ⟶ tensorPow X r}
    {F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ}
    (hB : ∀ u, unitWord v r u ≫ B = ∑ u', F u' u • unitWord v r u')
    (hB' : ∀ u x y, markWord (c (u x) y) v r x u ≫ B =
      ∑ u', F u' u • markWord (c (u' x) y) v r x u')
    (y : η) (f : z.1 ⟶ b y) (a : Fin m) (u : Fin r → Fin d) (e : Fin k → Fin d) :
    let w (u : Fin r → Fin d) := runWord h j u e ∘ ZMod.finEquiv m
    arcOp z X X' h j.val B (f ≫ markWord (c (w u a) y) v m a (w u)) =
      ∑ u', F u' u • (f ≫ markWord (c (w u' a) y) v m a (w u')) := by
  intro w
  obtain ⟨a, rfl⟩ := (finRotate m ^ j.val).surjective a
  obtain ⟨f', hf⟩ := exists_recut z hz a' X X' v f a j.val
  let w' (u : Fin r → Fin d) := Fin.append u e ∘ Fin.cast h.symm
  have hw (u : Fin r → Fin d) (i : Fin m) : w u ((finRotate m ^ j.val) i) = w' u i := by
    refine (runWord_finEquiv h j u e _).trans ?_
    rw [zpow_neg, zpow_natCast]
    exact congrArg (w' u) ((finRotate m ^ j.val).symm_apply_apply i)
  have key (u : Fin r → Fin d) :
      f ≫ markWord (c (w u ((finRotate m ^ j.val) a)) y) v m ((finRotate m ^ j.val) a) (w u) =
        (ringRotation z X X' m ^ j.val) (f' ≫ markWord (c (w' u a) y) v m a (w' u)) := by
    rw [hf, hw, show w u ∘ ⇑(finRotate m ^ j.val) = w' u from funext (hw u)]
  have hU (q : z.1 ⟶ tensorPow X m) :
      (ringRotation z X X' m ^ j.val)⁻¹ ((ringRotation z X X' m ^ j.val) q) = q :=
    (ringRotation z X X' m ^ j.val).symm_apply_apply q
  simp only [key]
  rw [arcOp_apply, zpow_neg, zpow_natCast, hU, Category.assoc,
    markWord_append_comp h hB hB' y a u e, Preadditive.comp_sum, map_sum]
  simp only [Linear.comp_smul, map_smul]
  rfl

end Run

end CategoryTheory.Center
