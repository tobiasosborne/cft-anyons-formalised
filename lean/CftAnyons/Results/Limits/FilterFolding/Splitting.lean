/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FilteredDensity
public import CftAnyons.Defs.LatticeMode
public import CftAnyons.ForMathlib.ZModAddChar
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Splitting a filtered mode into the two fine momenta -/

@[expose] public section

open scoped LaurentPolynomial

namespace CftAnyons

open ZMod

variable {N : ℕ} [NeZero N] {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄]

local notation "χ" => stdAddChar (N := 2 * N)
local notation "ev" => LaurentPolynomial.eval₂ (algebraMap ℝ ℂ)
local notation "unitChar" => ((Circle.toUnits.compAddChar (toCircle (N := 2 * N))))

private theorem unitChar_zpow (q : ZMod (2 * N)) (l : ℤ) :
    ((unitChar q ^ l : ℂˣ) : ℂ) = χ ((l : ZMod (2 * N)) * q) := by
  rw [← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul]
  rfl

private theorem unitChar_add_half (q : ZMod (2 * N)) :
    unitChar (q + N) = -unitChar q := by
  apply Units.ext
  change χ (q + N) = -χ q
  simp [AddChar.map_add_eq_mul]

private def fineSites (l : ℤ) : ZMod N × Fin 2 ≃ ZMod (2 * N) :=
  (Equiv.prodCongr (ZMod.finEquiv N).symm.toEquiv (Equiv.refl _)).trans
    (finProdFinEquiv.trans ((finCongr (Nat.mul_comm N 2)).trans
      ((ZMod.finEquiv (2 * N)).toEquiv.trans (Equiv.addRight (l : ZMod (2 * N))))))

private theorem fineSites_apply (l : ℤ) (j : ZMod N) (b : Fin 2) :
    fineSites l (j, b) = 2 * (j.val : ZMod (2 * N)) + (b.val : ZMod (2 * N)) + l := by
  have h (n : ℕ) [NeZero n] (i : Fin n) : ZMod.finEquiv n i = (i.val : ZMod n) := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      apply ZMod.val_injective
      exact (ZMod.val_cast_of_lt i.isLt).symm
  have hj : ((ZMod.finEquiv N).symm j).val = j.val := by
    conv_rhs => rw [← (ZMod.finEquiv N).apply_symm_apply j, h]
    exact (ZMod.val_cast_of_lt ((ZMod.finEquiv N).symm j).isLt).symm
  change ZMod.finEquiv (2 * N)
      (Fin.cast (Nat.mul_comm N 2) (finProdFinEquiv ((ZMod.finEquiv N).symm j, b))) + _ = _
  rw [h]
  change ((b.val + 2 * ((ZMod.finEquiv N).symm j).val : ℕ) : ZMod (2 * N)) + _ = _
  push_cast
  rw [hj]
  abel

private theorem fold_character (k : ℤ) (j : ZMod N) (b : Fin 2) :
    let r : ZMod (2 * N) := 2 * (j.val : ZMod (2 * N)) + (b.val : ZMod (2 * N))
    χ (k * r) + χ ((k + N) * r) =
      if b = 0 then 2 * stdAddChar ((k : ZMod N) * j) else 0 := by
  dsimp only
  have h (j : ℕ) : χ ((k : ZMod (2 * N)) * (2 * (j : ZMod (2 * N)))) =
      stdAddChar (N := N) ((k : ZMod N) * (j : ZMod N)) := by
    have hh := stdAddChar_two_mul_intCast (N := N) (k * (j : ℤ))
    push_cast at hh
    simpa only [mul_comm (k : ZMod (2 * N)) 2, ← mul_assoc] using hh
  have hN : (N : ZMod (2 * N)) * 2 = 0 := by
    calc
      _ = ((2 * N : ℕ) : ZMod (2 * N)) := by push_cast; ring
      _ = 0 := ZMod.natCast_self _
  have he (v : ZMod (2 * N)) : (N : ZMod (2 * N)) * (2 * v) = 0 := by
    rw [← mul_assoc, hN, zero_mul]
  fin_cases b
  · change χ (k * (2 * (j.val : ZMod (2 * N)) + (0 : ℕ))) + _ = _
    simp only [Nat.cast_zero, add_zero, add_mul, he]
    rw [ite_eq_left (show (⟨0, by decide⟩ : Fin 2) = 0 from rfl)]
    rw [h, ZMod.natCast_zmod_val]
    ring
  · have hb : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
    simp only [Nat.cast_one, hb, ite_false]
    rw [add_mul, mul_add (N : ZMod (2 * N)), he, zero_add, mul_one,
      AddChar.map_add_eq_mul, stdAddChar_half]
    ring

private theorem fold_monomial (U : ZMod (2 * N) → 𝔄) (k l : ℤ) :
    ∑ r, (χ ((k : ZMod (2 * N)) * (r - l)) + χ ((k + N) * (r - l))) • U r =
      (2 : ℂ) • ∑ j : ZMod N,
        stdAddChar ((k : ZMod N) * j) • U (2 * (j.val : ZMod (2 * N)) + l) := by
  rw [← (fineSites (N := N) l).sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [fineSites_apply, add_sub_cancel_right]
  simp_rw [fold_character]
  simp [smul_smul]

private theorem filteredDensity_add (a : ℝ) (W V : LaurentPolynomial ℝ)
    (U : ZMod (2 * N) → 𝔄) (j : ZMod N) :
    filteredDensity N a (W + V) U j = filteredDensity N a W U j + filteredDensity N a V U j := by
  simp only [filteredDensity, AddMonoidAlgebra.coeff_add]
  rw [Finsupp.sum_add_index, smul_add]
  · simp
  · intro l b d
    simp [add_smul]

private theorem filteredDensity_monomial (a w : ℝ) (l : ℤ)
    (U : ZMod (2 * N) → 𝔄) (j : ZMod N) :
    filteredDensity N a (LaurentPolynomial.C w * LaurentPolynomial.T l) U j =
      ((a : ℂ) * (w : ℂ)) • U (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N))) := by
  rw [filteredDensity, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index, smul_smul]
  simp

/-- A coarse filtered mode splits into the smooth and staggered fine Fourier sums.
`module: filter-folding.splitting` -/
theorem filteredMode_eq_fold (U : ZMod (2 * N) → 𝔄) (a : ℝ)
    (W : LaurentPolynomial ℝ) (κ : ℂ) (k : ℤ) :
    let D : ZMod (2 * N) → 𝔄 := fun q ↦ ∑ r, χ (q * r) • U r
    let t := unitChar (-(k : ZMod (2 * N)))
    latticeMode (fun j ↦ κ • filteredDensity N a W U j) 1 0 k =
      (κ * a / 2) • (ev t W • D k + ev (-t) W • D (k + N)) := by
  dsimp only
  simp only [latticeMode, one_mul, Complex.ofReal_zero, zero_smul, ite_self, add_zero]
  induction W using LaurentPolynomial.induction_on' with
  | add W V hW hV =>
    simp only [filteredDensity_add, smul_add, Finset.sum_add_distrib, map_add, add_smul]
    rw [hW, hV]
    simp only [smul_add]
    abel
  | C_mul_T l w =>
    simp only [filteredDensity_monomial, LaurentPolynomial.eval₂_C_mul_T,
      ← unitChar_add_half, unitChar_zpow, smul_add,
      Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
    have hshift (r : ZMod (2 * N)) :
        χ ((l : ZMod (2 * N)) * (-k + N)) * χ ((k + N) * r) =
          χ ((k + N) * (r - l)) := by
      have hh : (N : ZMod (2 * N)) + N = 0 := by
        calc
          _ = ((2 * N : ℕ) : ZMod (2 * N)) := by push_cast; ring
          _ = 0 := ZMod.natCast_self _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      linear_combination (l : ZMod (2 * N)) * hh
    have hs (r : ZMod (2 * N)) :
        χ ((l : ZMod (2 * N)) * -k) * χ (k * r) = χ (k * (r - l)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    let s : ℂ := κ * a / 2 * w
    have hr (r : ZMod (2 * N)) :
        ((κ * a / 2) * ((w : ℂ) * χ ((l : ZMod (2 * N)) * -k) * χ (k * r))) • U r +
        ((κ * a / 2) * ((w : ℂ) * χ ((l : ZMod (2 * N)) * (-k + N)) *
          χ ((k + N) * r))) • U r =
        s • ((χ ((k : ZMod (2 * N)) * (r - l)) +
          χ ((k + N) * (r - l))) • U r) := by
      rw [smul_smul, ← add_smul, mul_add, ← hs, ← hshift]
      congr 1
      dsimp [s]
      ring_nf
    simp only [show ∀ x : ℝ, algebraMap ℝ ℂ x = (x : ℂ) from fun _ ↦ rfl] at *
    simp_rw [hr]
    rw [← Finset.smul_sum, fold_monomial (N := N), smul_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    dsimp [s]
    ring

end CftAnyons
