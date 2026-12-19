/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Shift invariance of word expectations -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

variable {M : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every word of length at most `n` has the same expectation in `Ω` after adding one to
all its site indices. Products follow the order of the list and the empty word is the identity.
`db: word-invariance` -/
def WordInvariant (U : ZMod M → (H →L[ℂ] H)) (Ω : H) (n : ℕ) : Prop :=
  ∀ (rs : List (ZMod M)), rs.length ≤ n →
    ⟪Ω, (rs.map fun r ↦ U (r + 1)).prod Ω⟫_ℂ = ⟪Ω, (rs.map U).prod Ω⟫_ℂ

/-- The shift identity for a word of admissible length. `db: word-invariance` -/
theorem WordInvariant.inner_eq {U : ZMod M → (H →L[ℂ] H)} {Ω : H} {n : ℕ}
    (h : WordInvariant U Ω n) (rs : List (ZMod M)) (hrs : rs.length ≤ n) :
    ⟪Ω, (rs.map fun r ↦ U (r + 1)).prod Ω⟫_ℂ = ⟪Ω, (rs.map U).prod Ω⟫_ℂ := h rs hrs

/-- Word invariance restricts to shorter words. `db: word-invariance` -/
theorem WordInvariant.mono {U : ZMod M → (H →L[ℂ] H)} {Ω : H} {n m : ℕ}
    (h : WordInvariant U Ω n) (hm : m ≤ n) : WordInvariant U Ω m :=
  fun rs hrs ↦ h rs (hrs.trans hm)

/-- Iterating the unit shift gives invariance under every shift of the cyclic indices.
`db: word-invariance` -/
theorem WordInvariant.inner_shift_eq [NeZero M] {U : ZMod M → (H →L[ℂ] H)} {Ω : H}
    {n : ℕ} (h : WordInvariant U Ω n) (rs : List (ZMod M)) (hrs : rs.length ≤ n) (s : ZMod M) :
    ⟪Ω, (rs.map fun r ↦ U (r + s)).prod Ω⟫_ℂ = ⟪Ω, (rs.map U).prod Ω⟫_ℂ := by
  rw [← ZMod.natCast_zmod_val s]
  generalize s.val = a
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.cast_succ]
    refine Eq.trans ?_ ih
    simpa only [← List.map_map, List.map_map, Function.comp_def, add_assoc] using
      h (rs.map (· + (a : ZMod M))) (by simpa using hrs)

end CftAnyons
