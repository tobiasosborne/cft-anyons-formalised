/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionRing

/-!
# Lift data over a fusion ring

Lift data record the multiplicities of simple labels in the images of central simples. A site
specifies how many copies of each central simple to use.

## Main definitions

* `CftAnyons.FusionRing.LiftData`: lift data over a fusion ring.
* `CftAnyons.FusionRing.LiftData.under`: the underlying element of a site.
* `CftAnyons.FusionRing.LiftData.Admissible`: admissible sites.
-/

@[expose] public section

namespace CftAnyons.FusionRing

universe v

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R]

/-- Central simple labels and their underlying multiplicities in a fusion ring. The central unit
maps to the ring unit, and every central simple has nonempty underlying support. `db: lift-data` -/
structure LiftData (F : FusionRing ι R) where
  /-- The type of central simple labels. -/
  κ : Type v
  /-- The finite enumeration of central simple labels. -/
  [fintype : Fintype κ]
  /-- Equality of central simple labels is decidable. -/
  [decEq : DecidableEq κ]
  /-- The central unit label. -/
  one : κ
  /-- The multiplicity of each simple label in the image of a central simple. -/
  mult : κ → ι → ℕ
  mult_one : ∀ a, mult one a = if a = F.unit then 1 else 0
  exists_pos : ∀ σ, ∃ a, 0 < mult σ a

attribute [instance] LiftData.fintype LiftData.decEq

namespace LiftData

variable {F : FusionRing ι R} (L : LiftData.{v} F)

/-- The underlying fusion ring element of a site with multiplicities `n`.
`db: lift-data-under` -/
noncomputable def under (n : L.κ → ℕ) : R := ∑ σ, ∑ a, (n σ * L.mult σ a) • F.basis a

/-- The coefficients of the underlying element of a site. `db: lift-data-under` -/
theorem repr_under (n : L.κ → ℕ) (a : ι) :
    F.basis.repr (L.under n) a = (∑ σ, n σ * L.mult σ a : ℕ) := by
  simp [under, Finsupp.single_apply, -nsmul_eq_mul]

/-- The underlying element of a single central simple. `db: lift-data-under` -/
theorem under_single (σ : L.κ) : L.under (Pi.single σ 1) = ∑ a, L.mult σ a • F.basis a := by
  rw [under, Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [hτ]) (by simp)]
  simp

/-- The underlying element of a site is the sum of those of its central simples.
`db: lift-data-under` -/
theorem under_eq_sum (n : L.κ → ℕ) : L.under n = ∑ σ, n σ • L.under (Pi.single σ 1) := by
  simp only [under_single, Finset.smul_sum, ← mul_smul]
  rfl

/-- The underlying element of a site is nonnegative. `db: lift-data-under` -/
theorem isNonneg_under (n : L.κ → ℕ) : F.IsNonneg (L.under n) := fun a ↦ by
  rw [repr_under]
  exact Int.natCast_nonneg _

/-- The support of a central simple. `db: lift-data-under` -/
theorem mem_supp_under_single {σ : L.κ} {a : ι} :
    a ∈ F.supp (L.under (Pi.single σ 1)) ↔ 0 < L.mult σ a := by
  simp [under_single, Finsupp.single_apply, Nat.pos_iff_ne_zero, -nsmul_eq_mul]

/-- A site is admissible when it has a central unit copy and its underlying support generates.
`db: admissible-site` -/
def Admissible (n : L.κ → ℕ) : Prop :=
  1 ≤ n L.one ∧ F.Generates (F.supp (L.under n))

end LiftData

end CftAnyons.FusionRing
