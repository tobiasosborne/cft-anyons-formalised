/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Cylinder
public import CftAnyons.Defs.LiftedMobius
import CftAnyons.Results.Nets.CylinderGeometry
import CftAnyons.Results.Nets.MobiusLift
import Mathlib.Algebra.Order.Interval.Set.Monoid

/-! # Small time-zero diamonds inside a double cone of the cylinder

A pair of lifted Möbius maps carries a time-zero diamond onto a given double cone. The images of
small time-zero diamonds fit into time translates of time-zero diamonds inside that double cone.
-/

@[expose] public section

open Set

namespace CftAnyons

private theorem cylinderLift_mono {P Q : Set (ℝ × ℝ)} (h : P ⊆ Q) :
    cylinderLift P ⊆ cylinderLift Q :=
  iUnion_mono fun _ ↦ image_mono h

private theorem translate_image_cylinderLift (s : ℝ) (P : Set (ℝ × ℝ)) :
    (· + (s, s)) '' cylinderLift P = cylinderLift ((· + (s, s)) '' P) :=
  (cylinderLift_image (φR := (· + s)) (φL := (· + s)) (fun _ ↦ add_right_comm _ _ _)
    (fun _ ↦ add_right_comm _ _ _) P).symm

private theorem translate_image_timeZeroDiamond (α β s : ℝ) :
    (· + (s, s)) '' timeZeroDiamond α β = Ioo (-β + s) (-α + s) ×ˢ Ioo (α + s) (β + s) := by
  change (fun x : ℝ × ℝ ↦ (x.1 + s, x.2 + s)) '' (Ioo (-β) (-α) ×ˢ Ioo α β) = _
  rw [← prod_image_image_eq (m₁ := (· + s)) (m₂ := (· + s)), image_add_const_Ioo,
    image_add_const_Ioo]

/-- Lifted Möbius maps carry a time-zero diamond onto a given double cone so that the image of the
closure of every small diamond over a fixed inner arc lies in a time translate of a time-zero
diamond, and the closure of that translate lies inside the double cone.
`module: fine-cone-cells.cells` -/
theorem exists_fine_cells_cylinderLift
    {pR qR pL qL α β : ℝ} (hR : pR < qR) (hR' : qR - pR < 2 * Real.pi) (hL : pL < qL)
    (hL' : qL - pL < 2 * Real.pi) (h : α < β) (h' : β - α < 2 * Real.pi) :
    ∃ φR φL : ℝ → ℝ, IsLiftedMobius φR ∧ IsLiftedMobius φL ∧
      Prod.map φR φL '' cylinderLift (timeZeroDiamond α β) =
        cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL) ∧
      ∀ α₁ β₁, α < α₁ → β₁ < β → ∃ ε > 0, ∀ c d, α₁ ≤ c → c < d → d ≤ β₁ → d - c < ε →
        ∃ α' β' s : ℝ, α' < β' ∧ β' - α' < 2 * Real.pi ∧
          closure ((· + (s, s)) '' cylinderLift (timeZeroDiamond α' β')) ⊆
            cylinderLift (Set.Ioo pR qR ×ˢ Set.Ioo pL qL) ∧
          Prod.map φR φL '' closure (cylinderLift (timeZeroDiamond c d)) ⊆
            (· + (s, s)) '' cylinderLift (timeZeroDiamond α' β') := by
  obtain ⟨φR, φL, hφR, hφL, hbox⟩ :=
    exists_liftedMobius_pair_image_timeZeroDiamond h h' hR hR' hL hL'
  obtain ⟨hmR, -, hpR⟩ := hφR.strictMono_and_periodic
  obtain ⟨hmL, -, hpL⟩ := hφL.strictMono_and_periodic
  refine ⟨φR, φL, hφR, hφL, by rw [← cylinderLift_image hpR hpL, hbox], fun α₁ β₁ h₁ h₃ ↦ ?_⟩
  obtain ⟨ε, hε, hcell⟩ := exists_fine_equal_boxes hmR hmL hφR.1 hφL.1 h₁ h₃
  refine ⟨ε, hε, fun c d hc hcd hd hdc ↦ ?_⟩
  obtain ⟨α', β', s, hαβ, hout, hin⟩ := hcell c d hc hcd hd hdc
  rw [hbox] at hout
  refine ⟨α', β', s, hαβ, ?_, ?_, ?_⟩
  · have hsub := subset_closure.trans hout
    rw [translate_image_timeZeroDiamond] at hsub
    have hne : (Ioo (-β' + s) (-α' + s)).Nonempty := nonempty_Ioo.mpr (by linarith)
    obtain ⟨x, hx⟩ := hne
    have hL₂ : Ioo (α' + s) (β' + s) ⊆ Ioo pL qL := fun y hy ↦ (hsub (mk_mem_prod hx hy)).2
    obtain ⟨hp, hq⟩ := (Ioo_subset_Ioo_iff (by linarith)).mp hL₂
    linarith
  · rw [translate_image_cylinderLift, translate_image_timeZeroDiamond, closure_cylinderLift,
      ← translate_image_timeZeroDiamond]
    exact cylinderLift_mono hout
  · rw [translate_image_cylinderLift, timeZeroDiamond, closure_cylinderLift,
      ← cylinderLift_image hpR hpL]
    exact cylinderLift_mono hin

end CftAnyons
