/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HalfE8
public import CftAnyons.ForMathlib.CosPiDivFifteen

/-!
# The half-`E₈` fusion ring and its Frobenius–Perron dimension

Module `half-e8-ring`.

## Main results

* `CftAnyons.HalfE8.table`: all multiplicities, self-duality of the labels, and commutativity.
* `CftAnyons.HalfE8.relations`: the defining relations.
* `CftAnyons.HalfE8.exists_fpdim`: a Frobenius–Perron dimension with explicit values.
* `CftAnyons.HalfE8.site`: the square and the dimension of `1 + x + y + t`, and the global
  dimension.
* `CftAnyons.HalfE8.not_integral`: the dimensions of `x` and `t` are not integers.
-/

public section

open Real
open scoped goldenRatio

namespace CftAnyons.HalfE8

local notation "b" => FusionRing.basis fusionRing

/-- All multiplicities of the half-`E₈` fusion ring. Every label is self-dual and the ring is
commutative. `module: half-e8-ring.axioms` -/
theorem table :
    (fusionRing.unit = .one ∧ ∀ i, fusionRing.dual i = i) ∧
    (∀ i j k, fusionRing.N i j k = fusionRing.N j i k) ∧
    (∀ i k, fusionRing.N .one i k = if i = k then 1 else 0) ∧
    (fusionRing.N .x .x = fun | .one => 1 | .x => 1 | .y => 1 | .t => 0) ∧
    (fusionRing.N .x .y = fun | .one => 0 | .x => 1 | .y => 2 | .t => 1) ∧
    (fusionRing.N .x .t = fun | .one => 0 | .x => 0 | .y => 1 | .t => 0) ∧
    (fusionRing.N .y .y = fun | .one => 1 | .x => 2 | .y => 3 | .t => 1) ∧
    (fusionRing.N .y .t = fun | .one => 0 | .x => 1 | .y => 1 | .t => 0) ∧
    (fusionRing.N .t .t = fun | .one => 1 | .x => 0 | .y => 0 | .t => 1) ∧
    ∀ X Y : fusionTable.Carrier, X * Y = Y * X := by
  have hN : fusionRing.N = fusionTable.mult := by
    ext i j k
    exact fusionTable.N_toFusionRing i j k
  have hcomm : ∀ i j k, fusionTable.mult i j k = fusionTable.mult j i k := by decide
  refine ⟨⟨rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  any_goals rw [hN]
  · exact hcomm
  · decide
  any_goals decide
  exact fusionRing.mul_comm_of_N_comm (by rwa [hN])

/-- A product of two basis elements with given coefficients, written out over the four labels. -/
private theorem basis_mul {i j : Label} (n₁ n₂ n₃ n₄ : ℕ) (h₁ : fusionTable.mult i j .one = n₁)
    (h₂ : fusionTable.mult i j .x = n₂) (h₃ : fusionTable.mult i j .y = n₃)
    (h₄ : fusionTable.mult i j .t = n₄) :
    b i * b j = n₁ • 1 + n₂ • b .x + n₃ • b .y + n₄ • b .t := by
  have h_one : b .one = 1 := fusionRing.basis_unit
  rw [fusionRing.basis_mul_basis, Label.sum_eq, h_one]
  simp only [fusionRing, FusionTable.N_toFusionRing, h₁, h₂, h₃, h₄]

private theorem x_mul_x : b .x * b .x = 1 + b .x + b .y :=
  (basis_mul 1 1 1 0 rfl rfl rfl rfl).trans (by simp)

private theorem x_mul_y : b .x * b .y = b .x + 2 • b .y + b .t :=
  (basis_mul 0 1 2 1 rfl rfl rfl rfl).trans (by simp)

private theorem x_mul_t : b .x * b .t = b .y :=
  (basis_mul 0 0 1 0 rfl rfl rfl rfl).trans (by simp)

private theorem y_mul_y : b .y * b .y = 1 + 2 • b .x + 3 • b .y + b .t :=
  (basis_mul 1 2 3 1 rfl rfl rfl rfl).trans (by simp)

private theorem y_mul_t : b .y * b .t = b .x + b .y :=
  (basis_mul 0 1 1 0 rfl rfl rfl rfl).trans (by simp)

private theorem t_mul_t : b .t * b .t = 1 + b .t :=
  (basis_mul 1 0 0 1 rfl rfl rfl rfl).trans (by simp)

private theorem mul_comm' (X Y : fusionTable.Carrier) : X * Y = Y * X := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hcomm⟩ := table
  exact hcomm X Y

/-- The relations `t² = 1 + t`, `x t = y` and `x² = 1 + x + y`. `module: half-e8-ring.relations` -/
theorem relations : b .t ^ 2 = 1 + b .t ∧ b .x * b .t = b .y ∧ b .x ^ 2 = 1 + b .x + b .y :=
  ⟨by rw [sq, t_mul_t], x_mul_t, by rw [sq, x_mul_x]⟩

/-- Ring homomorphisms to `ℝ` from solutions of the relations. -/
private theorem exists_ringHom {D g : ℝ} (hg : g ^ 2 = g + 1) (hD : D ^ 2 = 1 + D + g * D) :
    ∃ d : fusionTable.Carrier →+* ℝ, d (b .x) = D ∧ d (b .y) = g * D ∧ d (b .t) = g := by
  obtain ⟨d, hd⟩ := fusionRing.exists_ringHom (S := ℝ)
    (fun | .one => 1 | .x => D | .y => g * D | .t => g) rfl (by
      simp only [fusionRing, FusionTable.N_toFusionRing, Label.sum_eq]
      rintro ⟨⟩ ⟨⟩ <;>
      simp only [fusionTable, reduceCtorEq, ite_true, ite_false, nsmul_eq_mul, Nat.cast_zero,
        Nat.cast_one, Nat.cast_ofNat] <;>
      first
      | ring1
      | linear_combination hD
      | linear_combination hg
      | linear_combination D * hg
      | linear_combination g * hD + D * hg
      | linear_combination g ^ 2 * hD + (1 + g * D + 2 * D) * hg)
  exact ⟨d, hd .x, hd .y, hd .t⟩

/-- The half-`E₈` fusion ring has a Frobenius–Perron dimension with `d x = 1 + 2 cos (π / 15)`,
`d y = φ * d x` and `d t = φ`. `module: half-e8-ring.fpdim` -/
theorem exists_fpdim : ∃ d : fusionTable.Carrier →+* ℝ, fusionRing.IsFPDim d ∧
    d (b .x) = 1 + 2 * cos (π / 15) ∧ d (b .y) = φ * (1 + 2 * cos (π / 15)) ∧ d (b .t) = φ := by
  obtain ⟨d, hx, hy, ht⟩ :=
    exists_ringHom goldenRatio_sq sq_one_add_two_mul_cos_pi_div_fifteen
  have hc : 0 < cos (π / 15) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  refine ⟨d, ?_, hx, hy, ht⟩
  rintro ⟨⟩
  · rw [show b .one = 1 from fusionRing.basis_unit, map_one]
    exact one_pos
  · rw [hx]; positivity
  · rw [hy]; have := goldenRatio_pos; positivity
  · rw [ht]; exact goldenRatio_pos

/-- The element `X = 1 + x + y + t` has `X² = 4 + 9 x + 14 y + 6 t`. For a ring homomorphism `d`
with the values of `exists_fpdim`, `d X = φ² (1 + d x)`, and the sum of the squares of the
dimensions is `(1 + φ²) (1 + (d x)²)`. `module: half-e8-ring.site` -/
theorem site : (1 + b .x + b .y + b .t) ^ 2 = 4 + 9 • b .x + 14 • b .y + 6 • b .t ∧
    ∀ d : fusionTable.Carrier →+* ℝ, d (b .x) = 1 + 2 * cos (π / 15) →
      d (b .y) = φ * d (b .x) → d (b .t) = φ →
      d (1 + b .x + b .y + b .t) = φ ^ 2 * (1 + d (b .x)) ∧
        ∑ i, d (b i) ^ 2 = (1 + φ ^ 2) * (1 + d (b .x) ^ 2) := by
  constructor
  · simp only [sq, add_mul, mul_add, one_mul, mul_one, x_mul_x, x_mul_y, x_mul_t, y_mul_y, y_mul_t,
      t_mul_t, mul_comm' (b .y) (b .x), mul_comm' (b .t) _]
    rw [show (4 : fusionTable.Carrier) = 4 • 1 by simp]
    abel
  · intro d _ hy ht
    have h1 : d (b .one) = 1 := by rw [show b .one = 1 from fusionRing.basis_unit, map_one]
    constructor
    · simp only [map_add, map_one, hy, ht]
      linear_combination (-1 - d (b .x)) * goldenRatio_sq
    · rw [Label.sum_eq, h1, hy, ht]
      ring

/-- For a ring homomorphism to `ℝ` with the values of `exists_fpdim`, the dimensions of `x` and `t`
are not integers. `module: half-e8-ring.nonintegral` -/
theorem not_integral (d : fusionTable.Carrier →+* ℝ) (hx : d (b .x) = 1 + 2 * cos (π / 15))
    (ht : d (b .t) = φ) (n : ℤ) : d (b .x) ≠ n ∧ d (b .t) ≠ n := by
  have h1 : cos (π / 15) < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)
  have h2 : 1 / 2 < cos (π / 15) := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos])
  rw [hx, ht]
  refine ⟨fun h ↦ ?_, goldenRatio_irrational.ne_int n⟩
  have h3 : (2 : ℤ) < n := by exact_mod_cast (by linarith : (2 : ℝ) < n)
  have h4 : n < 3 := by exact_mod_cast (by linarith : (n : ℝ) < 3)
  omega

end CftAnyons.HalfE8
