/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Basic
public import CftAnyons.Defs.SparseClock
public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Clock letters that carry objects

The clock of the ring Hamiltonian with charged letters has a list `Q` of trials. A decorated letter
is a clock letter with a trial and a payload, and the payload does not depend on the trial. The
clock moves form a type here, since the gates need a sum over the moves with an isometry for each of
them. Every trial has three objects, those of its mark, of its mark while the probe is away and of
its probe, and two isometries that send out the probe and take it back.

## Main definitions

* `CftAnyons.ClockLetter.forget`: the clock letter without its trial.
* `CftAnyons.ClockMove`: the kinds of clock moves, with `src`, `tgt` and `weight`.
* `CftAnyons.SectorLetter`, `CftAnyons.pairData`: decorated letters and the data of a pair of them.
* `CategoryTheory.TrialObjects`: the objects and isometries of a list of trials.
* `CategoryTheory.TrialObjects.obj`, `CategoryTheory.TrialObjects.move`: the object of a clock
  letter and the isometry of a clock move.
-/

@[expose] public section

universe v u

namespace CftAnyons

open UnitChart

namespace ClockLetter

/-- The clock letter without the label of its trial. `db: clock-letter-forget` -/
def forget {Q : Type*} {n : ℕ} : ClockLetter Q n → ClockLetter Unit n
  | .B0 _ => .B0 ()
  | .A _ => .A ()
  | .B1 _ => .B1 ()
  | .P _ => .P ()
  | .R => .R
  | .L _ => .L ()
  | .H _ => .H ()
  | .D _ i hi hn => .D () i hi hn
  | .G _ i hi hn => .G () i hi hn

end ClockLetter

/-- The five kinds of clock moves of the trial `q`. `db: clock-move-kind` -/
inductive ClockMove (Q : Type*) (n : ℕ)
  /-- `(B⁰, R) → (A, H)`: the idle mark sends out the probe. -/
  | emit (q : Q)
  /-- `(H, R) → (L, H)`: the probe moves one cell. -/
  | carry (q : Q)
  /-- `(L, B¹) → (H, A)`: the finished mark, compared with the probe that has come round. -/
  | absorb (q : Q)
  /-- `(B⁰, R) → (P, G₁)`: the idle mark starts to collect the data. -/
  | collect (q : Q) (hn : 2 ≤ n)
  /-- `(G_i, R) → (D_i, G_{i+1})`: the collecting head moves one cell. -/
  | extend (q : Q) (i : ℕ) (hi : 1 ≤ i) (hn : i + 2 ≤ n)

namespace ClockMove

variable {Q : Type*} {n : ℕ}

/-- The pair of letters before the move. `db: clock-move-kind-source` -/
def src : ClockMove Q n → ClockLetter Q n × ClockLetter Q n
  | .emit q => (.B0 q, .R)
  | .carry q => (.H q, .R)
  | .absorb q => (.L q, .B1 q)
  | .collect q _ => (.B0 q, .R)
  | .extend q i hi hn => (.G q i hi (by omega), .R)

/-- The pair of letters after the move. `db: clock-move-kind-target` -/
def tgt : ClockMove Q n → ClockLetter Q n × ClockLetter Q n
  | .emit q => (.A q, .H q)
  | .carry q => (.L q, .H q)
  | .absorb q => (.H q, .A q)
  | .collect q hn => (.P q, .G q 1 (by omega) hn)
  | .extend q i hi hn => (.D q i hi hn, .G q (i + 1) (by omega) (by omega))

/-- The weight is `δ` for the two moves out of the idle mark and one otherwise.
`db: clock-move-kind-weight` -/
def weight (δ : ℝ) : ClockMove Q n → ℝ
  | .emit _ | .collect .. => δ
  | _ => 1

/-- The kinds of clock moves describe the relation `ClockLetter.Move`: there is a kind with the
source `x` and the target `y` exactly if `x → y` is a clock move. `db: clock-move-kind` -/
theorem move_iff (x y : ClockLetter Q n × ClockLetter Q n) :
    ClockLetter.Move x y ↔ ∃ μ : ClockMove Q n, μ.src = x ∧ μ.tgt = y := by
  constructor
  · rintro (q | q | q | ⟨q, hn⟩ | ⟨q, hi, hn⟩)
    exacts [⟨.emit q, rfl, rfl⟩, ⟨.carry q, rfl, rfl⟩, ⟨.absorb q, rfl, rfl⟩,
      ⟨.collect q hn, rfl, rfl⟩, ⟨.extend q _ hi hn, rfl, rfl⟩]
  · rintro ⟨μ, rfl, rfl⟩
    cases μ
    exacts [.b0r_ah _, .hr_lh _, .lb1_ha _, .b0r_pg _ _, .gr_dg _ _ _]

/-- The source and the target pair determine the kind of a clock move. `db: clock-move-kind` -/
theorem src_tgt_injective : Function.Injective fun μ : ClockMove Q n ↦ (μ.src, μ.tgt) := by
  intro μ ν h
  cases μ <;> cases ν <;> simp_all [src, tgt]

/-- There are finitely many kinds of clock moves. `db: clock-move-kind` -/
instance [Finite Q] : Finite (ClockMove Q n) := by
  have := Fintype.ofFinite Q
  exact .of_injective _ src_tgt_injective

/-- The kinds of clock moves form a finite type. `db: clock-move-kind` -/
noncomputable instance [Finite Q] : Fintype (ClockMove Q n) := Fintype.ofFinite _

end ClockMove

/-- A decorated letter: a clock letter with a trial in `Q` and a payload, which does not depend on
the trial. For `Q = Unit` this is `UnitChart.Letter`. `db: sector-letter` -/
abbrev SectorLetter (Q : Type*) (n R : ℕ) (V : Type*) :=
  Σ a : ClockLetter Q (n * R), Payload n R V a.forget

/-- The data registers of a pair of payloads, in their order on the ring. `db: pair-data` -/
def pairData {n R : ℕ} {V : Type*} {a b : ClockLetter Unit (n * R)}
    (x : Payload n R V a × Payload n R V b) : List (Option V) :=
  List.ofFn x.1.1 ++ List.ofFn x.2.1

end CftAnyons

namespace CategoryTheory

open MonoidalCategory CftAnyons
open scoped DaggerCategory

/-- For every trial the objects of its mark, of its mark while the probe is away and of its probe,
and the two isometries by which the mark sends out the probe on one side and takes it back on the
other. No object of the centre occurs. `db: trial-objects` -/
structure TrialObjects (C : Type u) [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
    (Q : Type*) where
  /-- The object of the idle mark, of the finished mark and of the collecting mark. -/
  mark : Q → C
  /-- The object of the mark while the probe is on its way. -/
  swept : Q → C
  /-- The object of the probe. -/
  probe : Q → C
  /-- The probe leaves into the cell after the mark. -/
  after : ∀ q, mark q ⟶ swept q ⊗ probe q
  /-- The probe comes back from the cell before the mark. -/
  before : ∀ q, mark q ⟶ probe q ⊗ swept q
  after_isometry : ∀ q, after q ≫ (after q)† = 𝟙 _
  before_isometry : ∀ q, before q ≫ (before q)† = 𝟙 _

namespace TrialObjects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  {Q : Type*} (T : TrialObjects C Q) {n : ℕ}

/-- The object that a clock letter carries. `db: letter-object` -/
def obj : ClockLetter Q n → C
  | .B0 q | .B1 q | .P q => T.mark q
  | .A q => T.swept q
  | .H q => T.probe q
  | .R | .L _ | .D .. | .G .. => 𝟙_ C

/-- The isometry of the objects that belongs to a clock move. `db: move-isometry` -/
def move : (μ : ClockMove Q n) →
    (T.obj μ.src.1 ⊗ T.obj μ.src.2 ⟶ T.obj μ.tgt.1 ⊗ T.obj μ.tgt.2)
  | .emit q => (ρ_ (T.mark q)).hom ≫ T.after q
  | .carry q => (ρ_ (T.probe q)).hom ≫ (λ_ (T.probe q)).inv
  | .absorb q => (λ_ (T.mark q)).hom ≫ T.before q
  | .collect q _ => 𝟙 (T.mark q ⊗ 𝟙_ C)
  | .extend .. => 𝟙 (𝟙_ C ⊗ 𝟙_ C)

end TrialObjects

end CategoryTheory
