/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FilteredDensity
public import CftAnyons.Defs.LatticeMode
import CftAnyons.ForMathlib.ZModAddChar
import Mathlib.Tactic.NoncommRing

/-! # Exact current and flux identities for filtered lattice modes -/

@[expose] public section

open scoped LaurentPolynomial
open LaurentPolynomial

namespace CftAnyons

attribute [local instance] LieRing.ofAssociativeRing

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {N : ℕ} [NeZero N]

private noncomputable def coeffSum (p : ℝ[T;T⁻¹]) (f : ℤ → 𝔄) : 𝔄 :=
  p.coeff.sum fun l c ↦ (c : ℂ) • f l

private theorem coeffSum_add (p q : ℝ[T;T⁻¹]) (f : ℤ → 𝔄) :
    coeffSum (p + q) f = coeffSum p f + coeffSum q f := by
  simp only [coeffSum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun l ↦ by simp) (fun l a b ↦ by simp [add_smul])

private theorem coeffSum_sub (p q : ℝ[T;T⁻¹]) (f : ℤ → 𝔄) :
    coeffSum (p - q) f = coeffSum p f - coeffSum q f := by
  simp only [coeffSum, AddMonoidAlgebra.coeff_sub]
  exact Finsupp.sum_sub_index (fun l a b ↦ by simp [sub_smul])

private theorem coeffSum_T_mul (n : ℤ) (p : ℝ[T;T⁻¹]) (f : ℤ → 𝔄) :
    coeffSum (T n * p) f = coeffSum p (fun l ↦ f (n + l)) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coeffSum_add, coeffSum_add, hp, hq]
  | C_mul_T l c =>
    rw [mul_left_comm, ← T_add, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    simp only [coeffSum, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index,
      Complex.ofReal_zero, zero_smul]

private noncomputable def filteredSum (k : ℤ) (p : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄) : 𝔄 :=
  ∑ j : ZMod N, ZMod.stdAddChar ((k : ZMod N) * j) •
    coeffSum p (fun l ↦ X (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N))))

private theorem filteredSum_sub (k : ℤ) (p q : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄) :
    filteredSum k (p - q) X = filteredSum k p X - filteredSum k q X := by
  simp [filteredSum, coeffSum_sub, smul_sub, Finset.sum_sub_distrib]

private theorem two_mul_val_add_one (j : ZMod N) :
    (2 * ((j + 1).val : ZMod (2 * N))) = 2 * (j.val : ZMod (2 * N)) + 2 := by
  have hj : j.val + 1 ≤ N := j.val_lt
  have hv : ((j + 1).val) = (j.val + 1) % N := by
    rw [← Nat.cast_one, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  rcases hj.eq_or_lt with he | he
  · rw [hv, he, Nat.mod_self, Nat.cast_zero, mul_zero]
    calc
      _ = ((2 * N : ℕ) : ZMod (2 * N)) := (ZMod.natCast_self _).symm
      _ = ((2 * (j.val + 1) : ℕ) : ZMod (2 * N)) :=
        congrArg (fun n : ℕ ↦ ((2 * n : ℕ) : ZMod (2 * N))) he.symm
      _ = _ := by push_cast; ring
  · rw [hv, Nat.mod_eq_of_lt he, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

private theorem filteredSum_T_two (k : ℤ) (p : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄) :
    filteredSum k (T 2 * p) X =
      star (ZMod.stdAddChar (k : ZMod N)) • filteredSum k p X := by
  let f (j : ZMod N) : 𝔄 :=
    ZMod.stdAddChar ((k : ZMod N) * (j - 1)) •
      coeffSum p (fun l ↦ X (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N))))
  have h₁ : filteredSum k (T 2 * p) X = ∑ j, f (j + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [coeffSum_T_mul]
    simp only [f, add_sub_cancel_right, two_mul_val_add_one, Int.cast_add, Int.cast_ofNat]
    simp only [add_assoc]
  rw [h₁]
  change ∑ j, f (Equiv.addRight (1 : ZMod N) j) = _
  rw [Equiv.sum_comp, filteredSum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [f]
  rw [mul_sub, mul_one, sub_eq_add_neg, AddChar.map_add_eq_mul, ZMod.star_stdAddChar, smul_smul,
    mul_comm]

private theorem filteredSum_T_neg_two (k : ℤ) (p : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄) :
    filteredSum k (T (-2) * p) X =
      ZMod.stdAddChar (k : ZMod N) • filteredSum k p X := by
  have h := filteredSum_T_two k (T (-2) * p) X
  rw [← mul_assoc, ← T_add, show (2 + -2 : ℤ) = 0 by decide, T_zero, one_mul] at h
  have hm : ZMod.stdAddChar (k : ZMod N) * star (ZMod.stdAddChar (k : ZMod N)) = 1 := by
    rw [ZMod.star_stdAddChar, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [h, smul_smul, hm, one_smul]

private theorem filteredSum_pow (k : ℤ) (p : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄) :
    filteredSum k p X = ∑ j : ZMod N, (ZMod.stdAddChar (k : ZMod N)) ^ j.val •
      p.coeff.sum (fun l c ↦ (c : ℂ) • X (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N)))) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  rfl

private theorem lie_filteredSum (A : 𝔄) (k : ℤ) (p : ℝ[T;T⁻¹])
    (X : ZMod (2 * N) → 𝔄) :
    ⁅A, filteredSum k p X⁆ = filteredSum k p (fun s ↦ ⁅A, X s⁆) := by
  simp only [filteredSum, coeffSum, Finsupp.sum, lie_sum, lie_smul]

private theorem filteredSum_step (k : ℤ) (p : ℝ[T;T⁻¹]) (X : ZMod (2 * N) → 𝔄)
    (n m : ℤ) :
    filteredSum k p (fun s ↦ X (s + (n : ZMod (2 * N))) - X (s + (m : ZMod (2 * N)))) =
      filteredSum k ((T n - T m) * p) X := by
  rw [sub_mul, filteredSum_sub]
  simp only [filteredSum, coeffSum_T_mul]
  simp only [coeffSum, Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Int.cast_add,
    add_assoc, add_comm]

private theorem filteredSum_smul (b : ℂ) (k : ℤ) (p : ℝ[T;T⁻¹])
    (X : ZMod (2 * N) → 𝔄) :
    filteredSum k p (fun s ↦ b • X s) = b • filteredSum k p X := by
  simp only [filteredSum, coeffSum, Finsupp.sum, Finset.smul_sum, smul_comm _ b]

omit [NeZero N] in
private theorem near_sites (r s : ZMod (2 * N)) (h : (r - s).valMinAbs.natAbs ≤ 1) :
    r = s - 1 ∨ r = s ∨ r = s + 1 := by
  have hi : (r - s).valMinAbs = -1 ∨ (r - s).valMinAbs = 0 ∨ (r - s).valMinAbs = 1 := by
    omega
  have hc := (r - s).coe_valMinAbs
  rcases hi with h' | h' | h' <;> rw [h'] at hc <;> push_cast at hc
  · exact Or.inl (by simpa [sub_eq_add_neg, add_comm] using sub_eq_iff_eq_add.mp hc.symm)
  · exact Or.inr (Or.inl (sub_eq_zero.mp hc.symm))
  · exact Or.inr (Or.inr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp hc.symm))

omit [NeZero N] in
private theorem two_ne_zero_zmod (hN : 3 ≤ N) : (2 : ZMod (2 * N)) ≠ 0 := by
  intro ht
  have hv := congrArg ZMod.val ht
  rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

omit [Algebra ℂ 𝔄] in
private theorem lie_sum_sites (hN : 3 ≤ N) (U : ZMod (2 * N) → 𝔄)
    (hU : CommRange 1 U U) (s : ZMod (2 * N)) :
    ⁅∑ r, U r, U s⁆ = ⁅U (s - 1), U s⁆ + ⁅U (s + 1), U s⁆ := by
  classical
  have hne : s - 1 ≠ s + 1 := by
    intro h
    apply two_ne_zero_zmod hN
    linear_combination -h
  rw [sum_lie, ← Finset.sum_subset (Finset.subset_univ {s - 1, s + 1})]
  · simp [Finset.sum_insert, hne]
  · intro r _ hr
    by_cases h : 1 < (r - s).valMinAbs.natAbs
    · exact hU r s h
    · rcases near_sites r s (by omega) with rfl | rfl | rfl
      · simp at hr
      · exact lie_self _
      · simp at hr

private theorem lie_sum_sites_current (hN : 3 ≤ N) (U : ZMod (2 * N) → 𝔄)
    (hU : CommRange 1 U U) (s : ZMod (2 * N)) :
    ⁅∑ r, U r, U s⁆ =
      Complex.I • (Complex.I • ⁅U s, U (s + 1)⁆ -
        Complex.I • ⁅U (s - 1), U (s - 1 + 1)⁆) := by
  rw [lie_sum_sites hN U hU, sub_add_cancel, smul_sub, smul_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_one_smul, sub_neg_eq_add, add_comm]
  rw [lie_skew (U (s + 1)) (U s)]

/-- The commutator of the Hamiltonian with a filtered mode is the corresponding local current
mode times the lattice difference multiplier. `module: filter-current.current` -/
theorem lie_filteredMode_eq_current (hN : 3 ≤ N) (U : ZMod (2 * N) → 𝔄)
    (hU : CommRange 1 U U) (a : ℝ) (W Q : ℝ[T;T⁻¹])
    (hQ : (1 + T 1) * Q = T 1 * W) (κ : ℂ) (k : ℤ) :
    let h := filteredDensity N a W U
    let Cₛ (s : ZMod (2 * N)) := Complex.I • ⁅U s, U (s + 1)⁆
    let z := ZMod.stdAddChar (k : ZMod N)
    ⁅κ • ∑ r, (a : ℂ) • U r, latticeMode (fun j ↦ κ • h j) 1 0 k⁆ =
      (-Complex.I * κ * (z - 1)) • ((κ * (a : ℂ) ^ 2) •
        ∑ j : ZMod N, z ^ j.val • Q.coeff.sum fun l q ↦
          (q : ℂ) • Cₛ (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N)))) := by
  intro h Cₛ z
  have hmode : latticeMode (fun j ↦ κ • h j) 1 0 k =
      κ • (a : ℂ) • filteredSum k W U := by
    simp only [latticeMode, h, filteredDensity, filteredSum, coeffSum, one_mul, Complex.ofReal_zero,
      zero_smul, ite_self, add_zero, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm (ZMod.stdAddChar ((k : ZMod N) * j)) κ,
      smul_comm (ZMod.stdAddChar ((k : ZMod N) * j)) (a : ℂ)]
  have hpoly : (T 0 - T (-1)) * W = (T 0 - T (-2)) * Q := by
    calc
      _ = (T (-1) - T (-2)) * (T 1 * W) := by
        simp only [← mul_assoc, sub_mul, ← T_add, show (-1 + 1 : ℤ) = 0 by decide,
          show (-2 + 1 : ℤ) = -1 by decide]
      _ = _ := by
        rw [← hQ, ← mul_assoc, mul_add, mul_one, sub_mul, ← T_add, ← T_add]
        have h₁ : (-1 + 1 : ℤ) = 0 := by decide
        have h₂ : (-2 + 1 : ℤ) = -1 := by decide
        rw [h₁, h₂]
        abel_nf
  have hsum : ⁅∑ r, U r, filteredSum k W U⁆ =
      Complex.I • ((1 - z) • filteredSum k Q Cₛ) := by
    rw [lie_filteredSum]
    simp_rw [lie_sum_sites_current hN U hU]
    change filteredSum k W (fun s ↦ Complex.I • (Cₛ s - Cₛ (s - 1))) = _
    rw [filteredSum_smul]
    have hstep := filteredSum_step k W Cₛ 0 (-1)
    simp only [Int.cast_zero, add_zero, Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] at hstep
    rw [hstep, hpoly, sub_mul, filteredSum_sub, T_zero, one_mul, filteredSum_T_neg_two,
      sub_smul, one_smul]
  rw [hmode, ← filteredSum_pow, ← Finset.smul_sum, smul_lie, smul_lie, lie_smul, lie_smul, hsum]
  simp only [smul_smul]
  congr 1
  ring

private theorem lie_lie_self_of_tl (x y : 𝔄) (d : ℂ)
    (hx : x * x = d • x) (hxy : x * y * x = x) :
    ⁅x, ⁅x, y⁆⁆ = d • (x * y + y * x) - 2 • x := by
  calc
    _ = x * x * y + y * (x * x) - 2 • (x * y * x) := by
      simp only [Ring.lie_def, two_nsmul]
      noncomm_ring
    _ = _ := by rw [hx, hxy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]

private theorem lie_sum_sites_flux (hN : 3 ≤ N) (U : ZMod (2 * N) → 𝔄)
    (hU : CommRange 1 U U) (d : ℂ) (hd : ∀ s, U s * U s = d • U s)
    (hp : ∀ s, U s * U (s + 1) * U s = U s ∧ U s * U (s - 1) * U s = U s)
    (s : ZMod (2 * N)) :
    let B t := 2 • U t + ⁅U (t + 1), ⁅U (t - 1), U t⁆⁆
    ⁅∑ r, U r, Complex.I • ⁅U s, U (s + 1)⁆⁆ = Complex.I • (B (s + 1) - B s) := by
  intro B
  have hfar (t : ZMod (2 * N)) : ⁅U (t - 1), U (t + 1)⁆ = 0 := by
    apply hU
    rw [show t - 1 - (t + 1) = -(2 : ZMod (2 * N)) by ring, ZMod.natAbs_valMinAbs_neg]
    change 1 < ((2 : ℕ) : ZMod (2 * N)).valMinAbs.natAbs
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega : 2 ≤ 2 * N / 2)]
    decide
  have hout : ⁅U s, ⁅U (s + 1 + 1), U (s + 1)⁆⁆ =
      ⁅U (s + 1 + 1), ⁅U s, U (s + 1)⁆⁆ := by
    have hz := hfar (s + 1)
    rw [add_sub_cancel_right] at hz
    rw [leibniz_lie, hz, zero_lie, zero_add]
  have hleft := lie_lie_self_of_tl (U s) (U (s + 1)) d (hd s) (hp s).1
  have hright := lie_lie_self_of_tl (U (s + 1)) (U s) d (hd (s + 1))
    (by simpa only [add_sub_cancel_right] using (hp (s + 1)).2)
  rw [lie_smul, leibniz_lie, lie_sum_sites hN U hU s, lie_sum_sites hN U hU (s + 1),
    add_lie, lie_add, add_sub_cancel_right, hout,
    ← lie_skew (⁅U (s - 1), U s⁆) (U (s + 1)), ← lie_skew (⁅U (s + 1), U s⁆) (U (s + 1)),
    hleft, hright]
  dsimp only [B]
  rw [add_sub_cancel_right, add_comm (U s * U (s + 1))]
  congr 1
  abel

/-- Under the Temperley–Lieb relations the current has a local flux, whose filtered mode gives
its exact Hamiltonian commutator. `module: filter-current.current_flux` -/
theorem lie_current_eq_flux (hN : 3 ≤ N) (U : ZMod (2 * N) → 𝔄)
    (hU : CommRange 1 U U) (a : ℝ) (W Q : ℝ[T;T⁻¹])
    (_hQ : (1 + T 1) * Q = T 1 * W) (κ : ℂ) (k : ℤ)
    (d : ℂ) (hd : ∀ s, U s * U s = d • U s)
    (hp : ∀ s, U s * U (s + 1) * U s = U s ∧ U s * U (s - 1) * U s = U s) :
    let Cₛ (s : ZMod (2 * N)) := Complex.I • ⁅U s, U (s + 1)⁆
    let z := ZMod.stdAddChar (k : ZMod N)
    let P := (κ * (a : ℂ) ^ 2) • ∑ j : ZMod N, z ^ j.val • Q.coeff.sum fun l q ↦
      (q : ℂ) • Cₛ (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N)))
    let B (s : ZMod (2 * N)) := 2 • U s + ⁅U (s + 1), ⁅U (s - 1), U s⁆⁆
    (∀ s, ⁅∑ r, U r, Cₛ s⁆ = Complex.I • (B (s + 1) - B s)) ∧
      ∀ R : ℝ[T;T⁻¹], (1 + T 1) * R = Q →
        ⁅κ • ∑ r, (a : ℂ) • U r, P⁆ =
          (Complex.I * κ * (star z - 1)) • ((κ * (a : ℂ) ^ 3) •
            ∑ j : ZMod N, z ^ j.val • R.coeff.sum fun l c ↦
              (c : ℂ) • B (2 * (j.val : ZMod (2 * N)) + (l : ZMod (2 * N)))) := by
  intro Cₛ z P B
  have hB (s : ZMod (2 * N)) : ⁅∑ r, U r, Cₛ s⁆ = Complex.I • (B (s + 1) - B s) :=
    lie_sum_sites_flux hN U hU d hd hp s
  refine ⟨hB, fun R hR ↦ ?_⟩
  have hpoly : (T 1 - T 0) * Q = (T 2 - T 0) * R := by
    rw [← hR, ← mul_assoc, T_zero, sub_mul, one_mul, mul_add, mul_one, ← T_add]
    change (T 1 + T 2 - (1 + T 1)) * R = _
    congr 1
    abel
  have hsum : ⁅∑ r, U r, filteredSum k Q Cₛ⁆ =
      Complex.I • ((star z - 1) • filteredSum k R B) := by
    rw [lie_filteredSum]
    simp_rw [hB]
    rw [filteredSum_smul]
    have hstep := filteredSum_step k Q B 1 0
    simp only [Int.cast_one, Int.cast_zero, add_zero] at hstep
    rw [hstep, hpoly, sub_mul, filteredSum_sub, T_zero, one_mul, filteredSum_T_two, sub_smul,
      one_smul]
  dsimp only [P]
  rw [← filteredSum_pow, ← filteredSum_pow, ← Finset.smul_sum, smul_lie, smul_lie, lie_smul, hsum]
  simp only [smul_smul]
  congr 1
  ring

end CftAnyons
