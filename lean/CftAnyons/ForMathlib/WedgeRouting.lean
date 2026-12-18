/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.Tactic.Linarith

import CftAnyons.ForMathlib.ExteriorPowerDet
import CftAnyons.ForMathlib.GridInterval
import CftAnyons.ForMathlib.GridRouting

/-! # Evaluating a routed appended wedge family

An appended family of vectors, indexed by an occupied label set `A` and a detail window,
is mapped by a linear map that routes every coarse factor outside a window `(-w, w)` by a
threshold shift, maps every detail factor whose rotated label stays below `n - w`, and
mixes the remaining labels in disjoint two-by-two rotation blocks. The exterior product is
the product of the block phases times the wedge of the routed labels.
-/

@[expose] public section

namespace exteriorPower

variable {E₁ E₃ G F : Type*} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₃]
  [Module ℂ E₃] [AddCommGroup G] [Module ℂ G] [AddCommGroup F] [Module ℂ F]

/-- Evaluation of a routed appended wedge family: coarse factors are routed by the
threshold shift outside `(-w, w)`, detail factors by the rotation below `n - w`, and the
labels in the window are mixed in rotation blocks with phases `φ`. -/
theorem ιMulti_eq_prod_smul_of_routed {a n : ℕ} (hn : 0 < n) {w : ℝ} {A W Jset : Finset ℝ}
    (hWcard : W.card = 2 * n) (hJmem : ∀ {j : ℝ}, j ∈ Jset ↔ j ∈ A ∧ |j| < w)
    {f g x : ℝ → ℝ}
    (hf : ∀ j, f j = if j < w then j - (n : ℝ) else j + (n : ℝ))
    (hg : ∀ y, g y = if y < -(n : ℝ) + w then y + 2 * (n : ℝ) else y)
    (hxapply : ∀ j, x j = if 0 < j then j - (n : ℝ) else j + (n : ℝ))
    (hwD : w ≤ (n : ℝ)) (hgx : ∀ j ∈ Jset, g (x j) = j + (n : ℝ))
    (hWbounds : ∀ {y : ℝ}, y ∈ W → -(n : ℝ) < y ∧ y ≤ (n : ℝ))
    {q : Fin (2 * n) → ℝ}
    (hqk : ∀ {y : ℝ} (hy : y ∈ W), q ((W.orderIsoOfFin hWcard).symm ⟨y, hy⟩) = y)
    (hqinj : Function.Injective q) (hqW : ∀ k, q k ∈ W)
    (hxmem : ∀ j ∈ Jset, x j ∈ W)
    {μ : Fin (A.card + 2 * n) → ℝ}
    (hμc : ∀ i : Fin A.card, μ (Fin.castAdd (2 * n) i) = f (A.orderEmbOfFin rfl i))
    (hμd : ∀ k : Fin (2 * n), μ (Fin.natAdd A.card k) = g (q k))
    {U₁ : ℝ → E₁} {U₃ : ℝ → E₃} {U₂ : ℝ → F} {C : E₁ →ₗ[ℂ] G} {D₀ : E₃ →ₗ[ℂ] G}
    {L : G →ₗ[ℂ] F} {Ŷ : Fin (A.card + 2 * n) → F} {T T₃ : ℝ → F}
    (hT : ∀ j, T j = L (C (U₁ j))) (hT₃ : ∀ j, T₃ j = L (D₀ (U₃ j)))
    (hŶ : ∀ i, Ŷ i = U₂ (μ i))
    (habsA : ∀ j ∈ A, |j| ≤ 2 * (a : ℝ) - w)
    (hroute : ∀ j ∈ A, w ≤ |j| → |j| ≤ 2 * (a : ℝ) - w → T j = U₂ (f j))
    (hsub : ∀ k, (n : ℝ) - w < g (q k) → g (q k) - (n : ℝ) ∈ Jset)
    (hdet : ∀ k, g (q k) ≤ (n : ℝ) - w → T₃ (q k) = U₂ (g (q k)))
    {θ : ℝ → ℝ} {φ : ℝ → ℂ}
    (hblocks : ∀ j ∈ Jset, T j = (Real.cos (θ j) : ℂ) • U₂ (j - (n : ℝ)) +
          (Real.sin (θ j) : ℂ) • U₂ (j + (n : ℝ)) ∧
        T₃ (j + (n : ℝ)) =
          φ j • (-(Real.sin (θ j) : ℂ) • U₂ (j - (n : ℝ)) +
            (Real.cos (θ j) : ℂ) • U₂ (j + (n : ℝ))))
    (hwavex : ∀ j ∈ Jset, U₃ (x j) = U₃ (j + (n : ℝ))) :
    exteriorPower.ιMulti ℂ (A.card + 2 * n)
        (L ∘ Fin.append (fun i ↦ C (U₁ (A.orderEmbOfFin rfl i))) (fun k ↦ D₀ (U₃ (q k)))) =
      (∏ j ∈ Jset, φ j) • exteriorPower.ιMulti ℂ (A.card + 2 * n) Ŷ := by
  set Z : Fin (A.card + 2 * n) → F := L ∘ Fin.append
    (fun i ↦ C (U₁ (A.orderEmbOfFin rfl i))) (fun k ↦ D₀ (U₃ (q k))) with hZdef
  have hZc : ∀ i : Fin A.card, Z (Fin.castAdd (2 * n) i) =
      T (A.orderEmbOfFin rfl i) := fun i ↦ by
    rw [hT]
    simp only [hZdef, Function.comp_apply, Fin.append_left]
  have hZd : ∀ k : Fin (2 * n), Z (Fin.natAdd A.card k) = T₃ (q k) := fun k ↦ by
    rw [hT₃]
    simp only [hZdef, Function.comp_apply, Fin.append_right]
  set cslot : ℝ → Fin (A.card + 2 * n) := fun j ↦
    if h : j ∈ A then Fin.castAdd _ ((A.orderIsoOfFin rfl).symm ⟨j, h⟩)
    else ⟨0, by omega⟩ with hcslotdef
  set dslot : ℝ → Fin (A.card + 2 * n) := fun j ↦
    if h : x j ∈ W then Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨_, h⟩)
    else ⟨0, by omega⟩ with hdslotdef
  have hcslot_eq : ∀ {j : ℝ} (hjA : j ∈ A),
      cslot j = Fin.castAdd _ ((A.orderIsoOfFin rfl).symm ⟨j, hjA⟩) := by
    intro j hjA
    simp only [hcslotdef, dite_eq_left hjA]
  have hℓcslot : ∀ {j : ℝ} (hjA : j ∈ A),
      A.orderEmbOfFin rfl ((A.orderIsoOfFin rfl).symm ⟨j, hjA⟩) = j :=
    fun hjA ↦ Finset.orderEmbOfFin_orderIsoOfFin_symm_apply rfl hjA
  have hdslot_eq : ∀ {j : ℝ} (hj : j ∈ Jset),
      dslot j = Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨x j, hxmem j hj⟩) := by
    intro j hj
    have h1 : dslot j = if h : x j ∈ W then
        Fin.natAdd _ ((W.orderIsoOfFin hWcard).symm ⟨_, h⟩) else ⟨0, by omega⟩ := rfl
    rw [h1, dite_eq_left (hxmem j hj)]
  have hcslot_lt : ∀ j ∈ Jset, (cslot j : ℕ) < A.card := by
    intro j hj
    rw [hcslot_eq (hJmem.mp hj).1, Fin.val_castAdd]
    exact Fin.isLt _
  have hdslot_ge : ∀ j ∈ Jset, A.card ≤ (dslot j : ℕ) := by
    intro j hj
    rw [hdslot_eq hj, Fin.val_natAdd]
    exact Nat.le_add_right _ _
  have hdisj : ∀ j ∈ Jset, ∀ j' ∈ Jset, j ≠ j' →
      cslot j ≠ cslot j' ∧ dslot j ≠ dslot j' ∧ cslot j ≠ dslot j' := by
    intro j hj j' hj' hjne
    refine ⟨?_, ?_, fun hcon ↦ by
      have h1 := hcslot_lt j hj
      have h2 := hdslot_ge j' hj'
      have h3 := congrArg Fin.val hcon
      omega⟩
    · intro hcon
      apply hjne
      have hcon' : Fin.castAdd (2 * n)
            ((A.orderIsoOfFin rfl).symm ⟨j, (hJmem.mp hj).1⟩) =
          Fin.castAdd (2 * n)
            ((A.orderIsoOfFin rfl).symm ⟨j', (hJmem.mp hj').1⟩) := by
        rw [← hcslot_eq, ← hcslot_eq]
        exact hcon
      exact Finset.castAdd_orderIsoOfFin_symm_injective rfl _ _ hcon'
    · intro hcon
      apply hjne
      have hcon' : Fin.natAdd A.card ((W.orderIsoOfFin hWcard).symm ⟨x j, hxmem j hj⟩) =
          Fin.natAdd A.card ((W.orderIsoOfFin hWcard).symm ⟨x j', hxmem j' hj'⟩) := by
        rw [← hdslot_eq hj, ← hdslot_eq hj']
        exact hcon
      have hxeq : x j = x j' :=
        Finset.natAdd_orderIsoOfFin_symm_apply_eq hWcard _ _ hcon'
      rw [hxapply, hxapply] at hxeq
      exact sign_shift_injOn hwD (hJmem.mp hj).2 (hJmem.mp hj').2 hxeq
  have hhne : ∀ j ∈ Jset, cslot j ≠ dslot j := by
    intro j hj hcon
    have h1 := hcslot_lt j hj
    have h2 := hdslot_ge j hj
    have h3 := congrArg Fin.val hcon
    omega
  have hginj : ∀ {u v : ℝ}, -(n : ℝ) < u → u ≤ (n : ℝ) → -(n : ℝ) < v → v ≤ (n : ℝ) →
      g u = g v → u = v :=
    fun hu1 hu2 hv1 hv2 h ↦ threshold_rotate_inj hg hu1 hu2 hv1 hv2 h
  have hsingle : ∀ i, (∀ j ∈ Jset, i ≠ cslot j ∧ i ≠ dslot j) → Z i = Ŷ i := by
    intro i hi
    cases i using Fin.addCases with
    | left i =>
      set j := A.orderEmbOfFin rfl i with hjdef
      have hjA : j ∈ A := Finset.orderEmbOfFin_mem A rfl i
      have hjJ : j ∉ Jset := by
        intro hjJ
        refine (hi j hjJ).1 ?_
        rw [hcslot_eq hjA]
        congr 1
        refine (A.orderIsoOfFin rfl).injective ?_
        rw [OrderIso.apply_symm_apply]
        exact Subtype.ext (Finset.coe_orderIsoOfFin_apply A rfl i)
      have hjw : w ≤ |j| := by
        by_contra h
        exact hjJ (hJmem.mpr ⟨hjA, not_le.mp h⟩)
      rw [hZc i, hŶ, hμc]
      exact hroute j hjA hjw (habsA j hjA)
    | right k =>
      have hjJ : g (q k) - (n : ℝ) ∉ Jset := by
        intro hjJ
        refine (hi _ hjJ).2 ?_
        have hxq : x (g (q k) - (n : ℝ)) = q k := by
          refine hginj (hWbounds (hxmem _ hjJ)).1 (hWbounds (hxmem _ hjJ)).2
            (hWbounds (hqW k)).1 (hWbounds (hqW k)).2 ?_
          rw [hgx _ hjJ]
          ring
        have hsymm : (W.orderIsoOfFin hWcard).symm
            ⟨x (g (q k) - (n : ℝ)), hxmem _ hjJ⟩ = k :=
          hqinj (by rw [hqk, hxq])
        rw [hdslot_eq hjJ, hsymm]
      have hle : g (q k) ≤ (n : ℝ) - w := by
        by_contra hlt
        apply hjJ
        push Not at hlt
        exact hsub k hlt
      rw [hZd k, hŶ, hμd]
      exact hdet k hle
  have hpair : ∀ j ∈ Jset, ∃ c₁ c₂ d₁ d₂ : ℂ,
      Z (cslot j) = c₁ • Ŷ (cslot j) + c₂ • Ŷ (dslot j) ∧
        Z (dslot j) = d₁ • Ŷ (cslot j) + d₂ • Ŷ (dslot j) ∧
        φ j = c₁ * d₂ - c₂ * d₁ := by
    intro j hj
    have hjA := (hJmem.mp hj).1
    have hjabs := (hJmem.mp hj).2
    have hŶc : Ŷ (cslot j) = U₂ (j - (n : ℝ)) := by
      rw [hŶ, hcslot_eq hjA, hμc, Finset.orderEmbOfFin_orderIsoOfFin_symm_apply rfl hjA, hf,
        ite_eq_left (abs_lt.mp hjabs).2]
    have hŶd : Ŷ (dslot j) = U₂ (j + (n : ℝ)) := by
      rw [hŶ, hdslot_eq hj, hμd, hqk (hxmem j hj), hgx j hj]
    refine ⟨(Real.cos (θ j) : ℂ), (Real.sin (θ j) : ℂ),
      φ j * (-(Real.sin (θ j) : ℂ)), φ j * (Real.cos (θ j) : ℂ), ?_, ?_, ?_⟩
    · rw [hŶc, hŶd, hcslot_eq hjA, hZc,
        Finset.orderEmbOfFin_orderIsoOfFin_symm_apply rfl hjA]
      exact (hblocks j hj).1
    · rw [hŶc, hŶd, hdslot_eq hj, hZd, hqk (hxmem j hj), hT₃, hwavex j hj,
        ← hT₃ (j + (n : ℝ)), (hblocks j hj).2, smul_add, smul_smul, smul_smul]
    · have ht : ((Real.cos (θ j) : ℂ)) ^ 2 + ((Real.sin (θ j) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (θ j)
      have hcalc : (Real.cos (θ j) : ℂ) * (φ j * (Real.cos (θ j) : ℂ)) -
          (Real.sin (θ j) : ℂ) * (φ j * (-(Real.sin (θ j) : ℂ))) =
          φ j * (((Real.cos (θ j) : ℂ)) ^ 2 + ((Real.sin (θ j) : ℂ)) ^ 2) := by ring
      rw [hcalc, ht, mul_one]
  exact exteriorPower.ιMulti_eq_prod_smul_of_pairs Z Ŷ cslot dslot φ Jset hdisj hhne
    hsingle hpair

end exteriorPower
