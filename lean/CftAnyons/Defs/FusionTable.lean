/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FusionRing
public import Mathlib.Tactic.Ring

/-!
# Fusion rings from multiplication tables

A fusion table is a table of natural numbers on a finite label set that satisfies the axioms of a
fusion ring. It defines a ring on the free abelian group on the labels, and a fusion ring structure
on it whose multiplicities are the entries of the table. For a concrete finite table all axioms
are decidable.

## Main definitions

* `CftAnyons.FusionTable ι`: a table of multiplicities with the axioms of a fusion ring.
* `CftAnyons.FusionTable.Carrier`: the ring that the table defines. It is a structure with one
  field, not a synonym of `ι → ℤ`, so it does not inherit the pointwise product.
* `CftAnyons.FusionTable.toFusionRing`: its fusion ring structure.

## Main results

* `CftAnyons.FusionTable.N_toFusionRing`: the multiplicities are the entries of the table.
-/

@[expose] public section

namespace CftAnyons

/-- A table of multiplicities `mult i j k` on a finite label set, with a unit and a duality, that
satisfies the axioms of a fusion ring. `db: fusion-table` -/
structure FusionTable (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The multiplicity of `k` in the product of `i` and `j`. -/
  mult : ι → ι → ι → ℕ
  /-- The label of the unit. -/
  unit : ι
  /-- The duality of labels. -/
  dual : ι → ι
  unit_mult : ∀ j k, mult unit j k = if j = k then 1 else 0
  mult_assoc : ∀ i j k l, ∑ w, mult i j w * mult w k l = ∑ w, mult j k w * mult i w l
  dual_dual : ∀ i, dual (dual i) = i
  mult_unit : ∀ i j, mult i j unit = if j = dual i then 1 else 0
  mult_dual : ∀ i j k, mult i j k = mult (dual j) (dual i) (dual k)

namespace FusionTable

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (T : FusionTable ι)

/-- The unit is a right unit as well: this follows from the duality. `db: fusion-table` -/
theorem mult_unit_right (i k : ι) : T.mult i T.unit k = if i = k then 1 else 0 := by
  have h : T.dual T.unit = T.unit := by
    have := (T.unit_mult (T.dual T.unit) T.unit).symm.trans (T.mult_unit _ _)
    simpa using this
  rw [T.mult_dual, h, T.unit_mult]
  simp [(Function.LeftInverse.injective T.dual_dual).eq_iff]

/-- The ring defined by a fusion table: formal `ℤ`-linear combinations of the labels.
`db: fusion-table-ring` -/
@[ext]
structure Carrier (T : FusionTable ι) where
  /-- The coefficients of an element. -/
  coeff : ι → ℤ

namespace Carrier

variable {T}

instance : Zero T.Carrier := ⟨⟨0⟩⟩
instance : Add T.Carrier := ⟨fun X Y ↦ ⟨X.coeff + Y.coeff⟩⟩
instance : Neg T.Carrier := ⟨fun X ↦ ⟨-X.coeff⟩⟩
instance : Sub T.Carrier := ⟨fun X Y ↦ ⟨X.coeff - Y.coeff⟩⟩
instance : SMul ℕ T.Carrier := ⟨fun n X ↦ ⟨n • X.coeff⟩⟩
instance : SMul ℤ T.Carrier := ⟨fun n X ↦ ⟨n • X.coeff⟩⟩
instance : One T.Carrier := ⟨⟨Pi.single T.unit 1⟩⟩
instance : Mul T.Carrier :=
  ⟨fun X Y ↦ ⟨fun k ↦ ∑ i, ∑ j, X.coeff i * Y.coeff j * T.mult i j k⟩⟩

instance : AddCommGroup T.Carrier :=
  Function.Injective.addCommGroup coeff (fun _ _ ↦ Carrier.ext) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Coefficients of zero. `db: fusion-table-ring` -/
@[simp]
theorem coeff_zero : (0 : T.Carrier).coeff = 0 := rfl

/-- Coefficients of a sum. `db: fusion-table-ring` -/
@[simp]
theorem coeff_add (X Y : T.Carrier) : (X + Y).coeff = X.coeff + Y.coeff := rfl

/-- Coefficients of an integer multiple. `db: fusion-table-ring` -/
@[simp]
theorem coeff_zsmul (n : ℤ) (X : T.Carrier) : (n • X).coeff = n • X.coeff := rfl

/-- The unit of the ring is the unit label. `db: fusion-table-ring` -/
theorem coeff_one : (1 : T.Carrier).coeff = Pi.single T.unit 1 := rfl

/-- Coefficients of a product. `db: fusion-table-ring` -/
theorem coeff_mul (X Y : T.Carrier) (k : ι) :
    (X * Y).coeff k = ∑ i, ∑ j, X.coeff i * Y.coeff j * T.mult i j k := rfl

/-- The product of two labels is the row of the table. `db: fusion-table-ring` -/
theorem coeff_single_mul_single (i j k : ι) :
    ((⟨Pi.single i 1⟩ : T.Carrier) * ⟨Pi.single j 1⟩).coeff k = T.mult i j k := by
  rw [coeff_mul, Fintype.sum_eq_single i, Fintype.sum_eq_single j] <;>
    simp +contextual [Pi.single_apply]

instance : Ring T.Carrier where
  __ := (inferInstance : AddCommGroup T.Carrier)
  zero_mul X := by ext; simp [coeff_mul]
  mul_zero X := by ext; simp [coeff_mul]
  left_distrib X Y Z := by ext; simp [coeff_mul, mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib X Y Z := by ext; simp [coeff_mul, add_mul, Finset.sum_add_distrib]
  mul_assoc X Y Z := by
    ext l
    have h (i j k : ι) :
        ∑ w, (T.mult i j w * T.mult w k l : ℤ) = ∑ w, T.mult j k w * T.mult i w l :=
      mod_cast T.mult_assoc i j k l
    simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm_cycle]
    conv_rhs => rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    trans X.coeff i * Y.coeff j * Z.coeff k * ∑ w, (T.mult i j w * T.mult w k l : ℤ)
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    · rw [h, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by push_cast; ring
  one_mul X := by ext; simp [coeff_mul, coeff_one, Pi.single_apply, T.unit_mult]
  mul_one X := by ext; simp [coeff_mul, coeff_one, Pi.single_apply, T.mult_unit_right]

-- All paths to the additive structure and to the scalar multiplications agree by definition.
example : (instRing : Ring T.Carrier).toAddCommGroup = instAddCommGroup := rfl
example : (instRing : Ring T.Carrier).toAddMonoid.toSMul = instSMulNat := rfl
example : (instRing : Ring T.Carrier).toAddGroup.toSMul = instSMulInt := rfl
example : (AddCommGroup.toIntModule T.Carrier).toSMul = instSMulInt := rfl
example : (AddCommMonoid.toNatModule : Module ℕ T.Carrier).toSMul = instSMulNat := rfl

end Carrier

/-- The fusion ring structure on the ring of a fusion table. `db: fusion-table-fusion-ring` -/
noncomputable def toFusionRing : FusionRing ι T.Carrier where
  basis := .ofEquivFun
    { toFun := Carrier.coeff
      invFun := Carrier.mk
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  unit := T.unit
  basis_unit := by ext; simp [Carrier.coeff_one]
  dual := T.dual
  dual_dual := T.dual_dual
  repr_nonneg i j k := by simp [Carrier.coeff_single_mul_single]
  repr_unit i j := by simp [Carrier.coeff_single_mul_single, T.mult_unit]
  repr_dual i j k := by simp [Carrier.coeff_single_mul_single, ← T.mult_dual]

/-- The coefficients in the basis of labels. `db: fusion-table-fusion-ring` -/
@[simp]
theorem repr_toFusionRing (X : T.Carrier) (i : ι) : T.toFusionRing.basis.repr X i = X.coeff i :=
  rfl

/-- The unit label is the one of the table. `db: fusion-table-fusion-ring` -/
@[simp]
theorem unit_toFusionRing : T.toFusionRing.unit = T.unit := rfl

/-- The duality is the one of the table. `db: fusion-table-fusion-ring` -/
@[simp]
theorem dual_toFusionRing : T.toFusionRing.dual = T.dual := rfl

/-- The multiplicities are the entries of the table. `db: fusion-table-fusion-ring` -/
@[simp]
theorem N_toFusionRing (i j k : ι) : T.toFusionRing.N i j k = T.mult i j k := by
  zify
  rw [FusionRing.cast_N]
  simp [toFusionRing, Carrier.coeff_single_mul_single]

end FusionTable

end CftAnyons
