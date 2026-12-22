/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.ObjectWords

/-!
# A window of cells in a word on the ring

Module `object-word-window`. Every state of a word can be read at the `k` cells from any cell on,
across the seam as well: turn the ring back by `j` cells and cut after `k` cells. The map on the
coefficients depends on the integer `j`, not only on `j` modulo the length of the ring, since a full
turn of the ring need not be the identity. It does not depend on the letters.

## Main results

* `CategoryTheory.Center.exists_objectWord_window`: a word read at `k` consecutive cells.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

/-- A word on the ring is the `j`-th power of the rotation applied to the word whose letters are
turned back by `j` cells. -/
private theorem exists_ringRotation_zpow_comp_objectWord {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) {m : ℕ} (j : ℤ) (π : Equiv.Perm (Fin (m + 1)))
    (hπ : π = finRotate (m + 1) ^ j) (A : Fin (m + 1) → C) :
    ∃ Φ : (z.1 ⟶ wordObj (m + 1) A) ≃ₗ[ℂ] (z.1 ⟶ wordObj (m + 1) fun i ↦ A (π i)),
      (∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g),
        traceForm a' (Φ f) (Φ g) = traceForm a' f g) ∧
      ∀ (X X' : C) [ExactPairing X X'] [IsStandard X X'] (v : ∀ i, A i ⟶ X) (f),
        f ≫ objectWord (m + 1) v = (ringRotation z X X' (m + 1) ^ j)
          (Φ f ≫ objectWord (m + 1) fun i ↦ v (π i)) := by
  induction j using Int.induction_on generalizing π with
  | zero =>
    subst hπ
    exact ⟨LinearEquiv.refl ℂ _, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨Φ, hΦ, hword⟩ := ih (π * (finRotate (m + 1))⁻¹)
      (by rw [hπ, zpow_add_one, mul_inv_cancel_right])
    obtain ⟨R, hR, hrot⟩ := exists_ringRotation_comp_objectWord z hz fun i ↦ A (π i)
    refine ⟨Φ.trans R.symm, fun a' _ _ f g ↦ ?_, fun X X' _ _ v f ↦ ?_⟩
    · rw [← hR a', ← hΦ a' f g]
      exact congrArg₂ _ (R.apply_symm_apply _) (R.apply_symm_apply _)
    · rw [hword X X' v f, zpow_add_one, mul_apply_eq_comp]
      congr 1
      refine .trans ?_ (hrot X X' (fun i ↦ v (π i)) (R.symm (Φ f))).symm
      exact congrArg (· ≫ _) (R.apply_symm_apply _).symm
  | pred j ih =>
    obtain ⟨Φ, hΦ, hword⟩ := ih _ rfl
    obtain ⟨R, hR, hrot⟩ := exists_ringRotation_comp_objectWord z hz
      fun i ↦ A ((finRotate (m + 1) ^ (-(j : ℤ))) i)
    rw [zpow_sub_one] at hπ
    subst hπ
    refine ⟨Φ.trans R, fun a' _ _ f g ↦ (hR a' _ _).trans (hΦ a' f g), fun X X' _ _ v f ↦ ?_⟩
    rw [hword X X' v f, zpow_sub_one, mul_apply_eq_comp]
    congr 1
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    exact hrot X X' (fun i ↦ v ((finRotate (m + 1) ^ (-(j : ℤ))) i)) (Φ f)

/-- A word on the ring, read at the `k` cells from the cell `j` on: it is the `j`-th power of the
rotation applied to the word of these `k` cells beside the word of the remaining `n` cells. On the
coefficients this is a linear bijection that preserves the trace form and does not depend on the
letters. `module: object-word-window.window` -/
theorem exists_objectWord_window {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (z : Center C)
    (hz : z.2.IsUnitary) {k n M : ℕ} [NeZero M] (h : k + n = M) (j : ℤ) (A : Fin M → C) :
    let l : Fin k → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.castAdd n i))
    let r : Fin n → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.natAdd k i))
    ∃ Ψ : (z.1 ⟶ wordObj M A) ≃ₗ[ℂ]
        (z.1 ⟶ wordObj k (fun i ↦ A (l i)) ⊗ wordObj n fun i ↦ A (r i)),
      (∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g),
        traceForm a' (Ψ f) (Ψ g) = traceForm a' f g) ∧
      ∀ (X X' : C) [ExactPairing X X'] [IsStandard X X'] (v : ∀ i, A i ⟶ X) (f),
        f ≫ objectWord M v = (ringRotation z X X' M ^ j)
          (Ψ f ≫ (objectWord k (fun i ↦ v (l i)) ⊗ₘ objectWord n fun i ↦ v (r i)) ≫
            (tensorPowIso X h).hom) := by
  intro l r
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  obtain ⟨Φ, hΦ, hword⟩ := exists_ringRotation_zpow_comp_objectWord z hz j _ rfl A
  obtain ⟨E, hE, hsplit⟩ := exists_objectWord_split h fun i ↦ A ((finRotate (m + 1) ^ j) i)
  have happly (f) : (Φ.trans (Linear.homCongr ℂ (Iso.refl z.1) E.symm)) f = Φ f ≫ E.inv := by
    simp [Linear.homCongr_apply]
  refine ⟨Φ.trans (Linear.homCongr ℂ (Iso.refl z.1) E.symm), fun a' _ _ f g ↦ ?_,
    fun X X' _ _ v f ↦ ?_⟩
  · rw [happly, happly, ← hΦ a' f g]
    exact traceForm_comp_hom a' (i := E.symm) hE.symm (Φ f) (Φ g)
  · rw [hword X X' v f, happly, Category.assoc, hsplit fun i ↦ v ((finRotate (m + 1) ^ j) i),
      E.inv_hom_id_assoc]

end CategoryTheory.Center
