/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.TensorPlaceAll
public import CftAnyons.Defs.WindowOperator
import CftAnyons.ForMathlib.AddCircleLift
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Operators that see a configuration only through a run of bins

An operator on the tensor power that acts on few slots is conjugated by one unitary per slot. The
result acts on the same slots and depends only on the unitaries there. For a configuration of
labelled cuts on a ring of bins these are the labels in a run, and the mask of the run determines
their places. -/

@[expose] public section

namespace CftAnyons

open HilbertTensorPow

/-! ### Conjugation by unitaries in all slots -/

namespace HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {N : ℕ}

/-- Conjugation by a product of unitaries keeps the commutation with all operators in one slot.
`db: tensor-place-all` -/
theorem commute_conj_placeAll {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u : Fin N → unitary (H →L[ℂ] H)) {l : Fin N} (h : ∀ v : H →L[ℂ] H, Commute T (place l v))
    (v : H →L[ℂ] H) :
    Commute ((placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val)) (place l v) := by
  have hv : place l v = (placeAll fun l ↦ (u l).val) * place l (star (u l).val * v * (u l).val) *
      star (placeAll fun l ↦ (u l).val) := by
    have e : (u l).val * star (u l).val = 1 := Unitary.mul_star_self_of_mem (u l).2
    rw [placeAll_mul_place_mul_star (fun l ↦ (u l).2)]
    congr 1
    rw [← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
  rw [hv]
  exact (h _).map (Unitary.conjStarAlgAut ℂ _ ⟨_, placeAll_mem_unitary fun l ↦ (u l).2⟩)

/-- Products of unitaries that differ only in slots that commute with `T` conjugate `T` to the same
operator. `db: tensor-place-all` -/
theorem conj_placeAll_congr {T : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N}
    (u u' : Fin N → unitary (H →L[ℂ] H))
    (h : ∀ l, u l ≠ u' l → ∀ v : H →L[ℂ] H, Commute T (place l v)) :
    (placeAll fun l ↦ (u l).val) * T * star (placeAll fun l ↦ (u l).val) =
      (placeAll fun l ↦ (u' l).val) * T * star (placeAll fun l ↦ (u' l).val) := by
  set U := placeAll fun l ↦ (u l).val
  set U' := placeAll fun l ↦ (u' l).val
  let Z := placeAll fun l ↦ (star (u' l) * u l).val
  have hZ : Commute T Z := commute_placeAll fun l ↦ by
    by_cases hl : u l = u' l
    · simp only [hl, Unitary.star_mul_self, OneMemClass.coe_one, map_one]
      exact Commute.one_right T
    · exact h l hl _
  have hU : U = U' * Z := by
    simp only [U, U', Z, ← placeAll_mul]
    congr 1
    funext l
    exact congrArg Subtype.val (show u l = u' l * (star (u' l) * u l) by
      rw [← mul_assoc, Unitary.mul_star_self, one_mul])
  have hZZ : Z * star Z = 1 :=
    Unitary.mul_star_self_of_mem (placeAll_mem_unitary fun l ↦ (star (u' l) * u l).2)
  rw [hU, star_mul, mul_assoc U', ← hZ.eq]
  calc U' * (T * Z) * (star Z * star U') = U' * T * (Z * star Z) * star U' := by
        simp only [mul_assoc]
    _ = U' * T * star U' := by rw [hZZ, mul_one]

end HilbertTensorPow

/-! ### Places in a run of bins -/

section places

variable {n : ℕ} [NeZero n]

/-- A turn over the point of a place lies in the bin of the place. Any lift is allowed.
`db: grid-point`, `db: cell-bin` -/
theorem circleTurnPoint_mem_cellBin {g : ℕ} {p : ZMod n × Fin g} {t : ℝ}
    (ht : (t : UnitAddCircle) = gridPoint p) : circleTurnPoint t ∈ cellBin n p.1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hg : (0 : ℝ) < g := by exact_mod_cast p.2.pos
  rw [gridPoint, ZMod.toAddCircle_apply, ← AddCircle.coe_add] at ht
  obtain ⟨z, rfl⟩ := UnitAddCircle.exists_int_of_coe_eq ht
  rw [circleTurnPoint_add_int]
  have h₁ : (p.2.val : ℝ) / (n * g) < 1 / n := by
    rw [div_lt_div_iff₀ (by positivity) hn, one_mul, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast p.2.isLt) hn
  refine Set.mem_image_of_mem _ ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  push_cast
  rw [add_div]
  linarith

/-- If a turn over the point of a place is on the arc of a run, then the place is in the run.
`db: grid-point`, `db: cell-arc` -/
theorem fst_mem_cyclicArc {g r : ℕ} {j : ZMod n} (hr : 0 < r) (hrn : r < n)
    {p : ZMod n × Fin g} {t : ℝ} (ht : (t : UnitAddCircle) = gridPoint p)
    (h : circleTurnPoint t ∈ cellArc n r j hr hrn) : p.1 ∈ cyclicArc n r j := by
  change _ ∈ (cellArc n r j hr hrn : Set (OnePoint ℝ)) at h
  rw [coe_cellArc_eq_interior] at h
  obtain ⟨i, hi, h'⟩ := Set.mem_iUnion₂.1 (interior_subset h)
  exact cellBin_eq_of_mem (circleTurnPoint_mem_cellBin ht) h' ▸ hi

omit [NeZero n] in
/-- Places with the same mask agree at every label that is in the window. `db: placement-mask` -/
theorem eq_of_placeMask_eq {N g : ℕ} {S : Set (ZMod n)} {x x' : Fin N → ZMod n × Fin g}
    (h : placeMask S x = placeMask S x') {l : Fin N} (hl : (x l).1 ∈ S) : x' l = x l := by
  have := congrFun (congrFun h ⟨_, hl⟩) l
  simp only [placeMask, ite_true] at this
  split_ifs at this with h₁
  exact Prod.ext h₁ (Option.some_injective _ this).symm

end places

end CftAnyons
