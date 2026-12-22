/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The uniform mark wave

A ring of `n` groups of `R` blocks carries one idle mark in uniform superposition. A configuration
gives every group its mark, `none` for no mark.
-/

@[expose] public section

namespace CftAnyons

noncomputable section

/-- The uniform one-mark amplitudes: `(nR)^(-1/2)` on the configurations with exactly one marked
group, zero on the others. `db: group-mark-wave` -/
def markWave (n R : ℕ) [NeZero n] (l : ZMod n → Option (Fin R)) : ℂ :=
  if (Finset.univ.filter fun p ↦ (l p).isSome).card = 1 then
    (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) else 0

/-- A configuration has exactly one mark if and only if it is empty up to the mark of one group.
`db: group-mark-wave` -/
theorem card_marks_eq_one_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] {l : ι → Option κ} :
    (Finset.univ.filter fun p ↦ (l p).isSome).card = 1 ↔
      ∃ a i, Function.update (fun _ ↦ none) a (some i) = l := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h (p) : (l p).isSome ↔ p = a := by simpa using Finset.ext_iff.1 ha p
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((h a).2 rfl)
    refine ⟨a, i, funext fun p ↦ ?_⟩
    by_cases hp : p = a
    · subst hp; simp [hi]
    · rw [Function.update_of_ne hp]
      exact (Option.not_isSome_iff_eq_none.1 (mt (h p).1 hp)).symm
  · rintro ⟨a, i, rfl⟩
    refine ⟨a, Finset.ext fun p ↦ ?_⟩
    by_cases hp : p = a <;> simp [hp, Function.update_apply]

/-- A sum against the uniform wave is a sum over the marked group and its mark.
`db: group-mark-wave` -/
theorem sum_markWave_smul {n R : ℕ} [NeZero n] {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : (ZMod n → Option (Fin R)) → M) :
    ∑ l, markWave n R l • f l = (((Real.sqrt (n * R : ℕ))⁻¹ : ℝ) : ℂ) •
      ∑ a : ZMod n, ∑ i : Fin R, f (Function.update (fun _ ↦ none) a (some i)) := by
  simp only [markWave, ite_smul, zero_smul]
  rw [← Finset.sum_filter, ← Finset.smul_sum, ← Fintype.sum_prod_type']
  congr 1
  symm
  refine Finset.sum_bij (fun q _ ↦ Function.update (fun _ ↦ none) q.1 (some q.2)) ?_ ?_ ?_ ?_
  · exact fun q _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, card_marks_eq_one_iff.2 ⟨_, _, rfl⟩⟩
  · rintro ⟨a, i⟩ - ⟨b, j⟩ - h
    have hab : a = b := by
      by_contra hne
      simpa [Function.update_of_ne hne] using congrFun h a
    subst hab
    simpa using congrFun h a
  · intro l hl
    obtain ⟨a, i, h⟩ := card_marks_eq_one_iff.1 (Finset.mem_filter.1 hl).2
    exact ⟨(a, i), Finset.mem_univ _, h⟩
  · exact fun _ _ ↦ rfl

end

end CftAnyons
