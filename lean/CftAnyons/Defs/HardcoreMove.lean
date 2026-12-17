/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Fintype.Prod

/-! # Hard-core moves on a ring -/

@[expose] public section

namespace CftAnyons

/-- An occupied site with an empty cyclic successor. `db: hardcore-move` -/
abbrev HardcoreMove (n k : ℕ) :=
  {p : Set.powersetCard (Fin n) k × Fin n // p.2 ∈ p.1.1 ∧ finRotate n p.2 ∉ p.1.1}

/-- The configuration before the move. `db: hardcore-move-source` -/
def HardcoreMove.source {n k : ℕ} (m : HardcoreMove n k) : Set.powersetCard (Fin n) k :=
  m.1.1

/-- The configuration after moving the site to its successor. `db: hardcore-move-target` -/
def HardcoreMove.target {n k : ℕ} (m : HardcoreMove n k) : Set.powersetCard (Fin n) k :=
  Set.powersetCard.ofCard (s := insert (finRotate n m.1.2) (m.1.1.1.erase m.1.2)) (by
    rw [Finset.card_insert_of_notMem (fun h ↦ m.2.2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem m.2.1]
    have hc : m.1.1.1.card = k := m.1.1.2
    have hp : 0 < m.1.1.1.card := Finset.card_pos.mpr ⟨_, m.2.1⟩
    omega)

end CftAnyons
