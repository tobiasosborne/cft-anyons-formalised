/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FineChainMoment
public import CftAnyons.Defs.WordInvariant
public import CftAnyons.ForMathlib.NormedRingCommutator

/-! # The nearest-neighbour first moment -/

@[expose] public section

open scoped InnerProductSpace
open ContinuousLinearMap ZMod

namespace CftAnyons.FineChain

attribute [local instance] LieRing.ofAssociativeRing

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

local notation "χ" => stdAddChar (N := 2 * N)
local notation "Q" => ZMod (2 * N)

omit [NeZero N] in
private theorem eq_of_intCast_eq (hN : 3 ≤ N) {x y : ℤ}
    (hx : x ∈ Finset.Icc (-2 : ℤ) 2) (hy : y ∈ Finset.Icc (-2 : ℤ) 2)
    (h : (x : Q) = (y : Q)) : x = y := by
  rw [Finset.mem_Icc] at hx hy
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have he := Int.eq_zero_of_abs_lt_dvd h (by push_cast; rw [abs_lt]; omega)
  omega

omit [NeZero N] in
private theorem eq_zero_or_one_or_neg_one (r : Q) (h : r.valMinAbs.natAbs ≤ 1) :
    r = 0 ∨ r = 1 ∨ r = -1 := by
  have hh : r.valMinAbs = 0 ∨ r.valMinAbs = 1 ∨ r.valMinAbs = -1 := by omega
  rcases hh with hh | hh | hh
  · exact Or.inl (by simpa using congrArg (Int.cast : ℤ → Q) hh)
  · exact Or.inr (Or.inl (by simpa using congrArg (Int.cast : ℤ → Q) hh))
  · exact Or.inr (Or.inr (by simpa using congrArg (Int.cast : ℤ → Q) hh))

private theorem lie_U_eq_zero (r s : Q) (hpos : r ≠ s + 1) (hneg : r ≠ s - 1) :
    ⁅c.U r, c.U s⁆ = 0 := by
  by_cases h : r = s
  · simp [h]
  apply c.commRange
  by_contra! hsmall
  rcases eq_zero_or_one_or_neg_one (r - s) hsmall with hr | hr | hr
  · exact h (sub_eq_zero.mp hr)
  · exact hpos (by rw [add_comm]; exact sub_eq_iff_eq_add.mp hr)
  · exact hneg (by simpa [sub_eq_add_neg, add_comm] using sub_eq_iff_eq_add.mp hr)

private theorem lie_G_site (hN : 3 ≤ N) (s : Q) :
    ⁅c.G, c.U s⁆ = (c.a : ℂ) • ⁅c.U (s - 1) + c.U (s + 1), c.U s⁆ := by
  have hne : s - 1 ≠ s + 1 := by
    intro hs
    have hh : ((-1 : ℤ) : Q) = ((1 : ℤ) : Q) := by
      simpa [sub_eq_add_neg] using hs
    have := eq_of_intCast_eq hN (by decide) (by decide) hh
    omega
  rw [c.G_eq, sub_lie, smul_lie, smul_lie, show ⁅(1 : H →L[ℂ] H), c.U s⁆ = 0 by
    simp [Ring.lie_def], smul_zero, sub_zero, add_lie]
  congr 1
  rw [sum_lie, ← Finset.sum_subset (Finset.subset_univ ({s - 1, s + 1} : Finset Q))]
  · rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact c.lie_U_eq_zero r s hr.2 hr.1

private theorem inner_lie_G_shift (hN : 3 ≤ N) (hT : WordInvariant c.U c.Ω 3)
    (r s t : Q) :
    ⟪c.Ω, ⁅c.U (r + t), ⁅c.G, c.U (s + t)⁆⁆ c.Ω⟫_ℂ =
      ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U s⁆⁆ c.Ω⟫_ℂ := by
  have h (x y z : Q) :
      ⟪c.Ω, (c.U (x + t) * (c.U (y + t) * c.U (z + t))) c.Ω⟫_ℂ =
        ⟪c.Ω, (c.U x * (c.U y * c.U z)) c.Ω⟫_ℂ := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using
      hT.inner_shift_eq [x, y, z] (by simp) t
  rw [c.lie_G_site hN, c.lie_G_site hN]
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, add_mul, mul_add, mul_sub, sub_mul,
    mul_assoc, smul_apply, sub_apply, add_apply, inner_smul_right, inner_sub_right,
    inner_add_right, show s + t - 1 = s - 1 + t by abel,
    show s + t + 1 = s + 1 + t by abel, h]

private theorem inner_lie_G_support (hN : 3 ≤ N) (r : Q) (hr : 2 < r.valMinAbs.natAbs) :
    ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω⟫_ℂ = 0 := by
  have hz : ∀ s ∈ ({-1, 0, 1} : Finset Q), ⁅c.U r, c.U s⁆ = 0 := by
    intro s hs
    apply c.commRange
    have hs' : s.valMinAbs.natAbs ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      have h1 : (1 : Q).valMinAbs = 1 := by
        simpa only [Nat.cast_one, Int.natCast_one] using
          ZMod.valMinAbs_natCast_of_le_half (a := 1) (n := 2 * N) (by omega)
      rcases hs with rfl | rfl | rfl <;> simp [h1, natAbs_valMinAbs_neg]
    have hb := (ZMod.natAbs_valMinAbs_add_le (r - s) s).trans
      (Int.natAbs_add_le _ _)
    rw [sub_add_cancel] at hb
    omega
  rw [c.lie_G_site hN, lie_smul (c.a : ℂ) (c.U r), add_lie, lie_add,
    leibniz_lie (c.U r) (c.U (0 - 1)), leibniz_lie (c.U r) (c.U (0 + 1))]
  simp [hz (-1) (by simp), hz 0 (by simp), hz 1 (by simp)]

private theorem inner_lie_G_bound (hN : 3 ≤ N) (u : ℝ) (hu : ∀ r, ‖c.U r‖ ≤ u) (r : Q) :
    ‖⟪c.Ω, ⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω⟫_ℂ‖ ≤ 8 * |c.a| * u ^ 3 := by
  have hu0 := (norm_nonneg _).trans (hu 0)
  have hG : ‖⁅c.G, c.U 0⁆‖ ≤ |c.a| * (4 * u ^ 2) := by
    rw [c.lie_G_site hN, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    calc
      _ ≤ 2 * ‖c.U (0 - 1) + c.U (0 + 1)‖ * ‖c.U 0‖ := Ring.norm_lie_le _ _
      _ ≤ 2 * (u + u) * u := by
        gcongr
        · exact (norm_add_le _ _).trans (add_le_add (hu _) (hu _))
        · exact hu 0
      _ = _ := by ring
  calc
    _ ≤ ‖c.Ω‖ * ‖⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖c.Ω‖ * (‖⁅c.U r, ⁅c.G, c.U 0⁆⁆‖ * ‖c.Ω‖) := by gcongr; exact le_opNorm _ _
    _ ≤ 2 * u * (|c.a| * (4 * u ^ 2)) := by
      rw [c.norm_Ω, one_mul, mul_one]
      exact (Ring.norm_lie_le _ _).trans (by gcongr; exact hu r)
    _ = _ := by ring

private theorem moment_one_fourier (hN : 3 ≤ N) (hT : WordInvariant c.U c.Ω 3) (q : Q) :
    (c.moment 1 q : ℂ) =
      ∑ r : Q, χ (-(q * r)) * ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω⟫_ℂ := by
  rw [c.ofReal_moment_one_eq_inner_energy, star_fourier]
  simp only [fourier_eq, sum_lie, lie_sum, smul_lie, lie_smul,
    neg_mul, sum_apply, smul_apply, inner_sum, inner_smul_right]
  simp_rw [Finset.mul_sum]
  have hf (s : Q) :
      (∑ r : Q, χ (q * s) * (χ (-(q * r)) * ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U s⁆⁆ c.Ω⟫_ℂ)) =
        ∑ r : Q, χ (-(q * r)) * ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω⟫_ℂ := by
    let f (r : Q) :=
      χ (q * s) * (χ (-(q * r)) * ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U s⁆⁆ c.Ω⟫_ℂ)
    change ∑ r, f r = _
    rw [← Equiv.sum_comp (Equiv.addRight s) f]
    apply Finset.sum_congr rfl
    intro r _
    change χ (q * s) * (χ (-(q * (r + s))) * _) = _
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, show q * s + -(q * (r + s)) = -(q * r) by ring]
    simpa using congrArg (χ (-(q * r)) * ·) (c.inner_lie_G_shift hN hT r 0 s)
  simp only [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
  push_cast
  field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast NeZero.ne N]

/-- The first moment is a quadratic in the squared half-angle sine, with uniform coefficients.
`module: filter-folding.first_moment` -/
theorem moment_one_eq_quadratic (hN : 3 ≤ N) (hT : WordInvariant c.U c.Ω 3)
    (u : ℝ) (hu : ∀ r, ‖c.U r‖ ≤ u) :
    ∃ A B : ℝ, |A| ≤ 400 * |c.a| * u ^ 3 ∧ |B| ≤ 400 * |c.a| * u ^ 3 ∧
      ∀ q : Q, c.moment 1 q = Real.sin (Real.pi * q.val / (2 * N)) ^ 2 *
        (A + B * Real.sin (Real.pi * q.val / (2 * N)) ^ 2) := by
  let g (r : Q) := ⟪c.Ω, ⁅c.U r, ⁅c.G, c.U 0⁆⁆ c.Ω⟫_ℂ
  let b₀ := (g 0).re
  let b₁ := (g 1).re + (g (-1)).re
  let b₂ := (g 2).re + (g (-2)).re
  have hb (r : Q) : |(g r).re| ≤ 8 * |c.a| * u ^ 3 :=
    (Complex.abs_re_le_norm _).trans (c.inner_lie_G_bound hN u hu r)
  have hb₁ : |b₁| ≤ 16 * |c.a| * u ^ 3 := by
    calc
      _ ≤ |(g 1).re| + |(g (-1)).re| := abs_add_le _ _
      _ ≤ _ := by linarith [hb 1, hb (-1)]
  have hb₂ : |b₂| ≤ 16 * |c.a| * u ^ 3 := by
    calc
      _ ≤ |(g 2).re| + |(g (-2)).re| := abs_add_le _ _
      _ ≤ _ := by linarith [hb 2, hb (-2)]
  have hcos (q : Q) : c.moment 1 q =
      b₀ + b₁ * Real.cos (Real.pi * q.val / N) + b₂ * Real.cos (2 * (Real.pi * q.val / N)) := by
    have heven : c.moment 1 (-q) = c.moment 1 q := by
      simp only [moment, ← star_fourier c q, star_star, add_comm]
    have havg : c.moment 1 q = ∑ r : Q, (χ (q * r)).re * (g r).re := by
      have h1 := c.moment_one_fourier hN hT q
      have h2 := c.moment_one_fourier hN hT (-q)
      rw [heven] at h2
      have hh := congrArg Complex.re (congrArg₂ (· + ·) h1 h2)
      change _ = ((∑ r : Q, χ (-(q * r)) * g r) + ∑ r : Q, χ (-(-q * r)) * g r).re at hh
      rw [← Finset.sum_add_distrib] at hh
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum, neg_mul, neg_neg,
        ← star_stdAddChar, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im] at hh
      have hterm (r : Q) :
          (χ (q * r)).re * (g r).re - -((χ (q * r)).im * (g r).im) +
            ((χ (q * r)).re * (g r).re - (χ (q * r)).im * (g r).im) =
            2 * ((χ (q * r)).re * (g r).re) := by ring
      rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), ← Finset.mul_sum] at hh
      linarith
    rw [havg]
    let f : ℤ → Q := Int.cast
    let s := Finset.Icc (-2 : ℤ) 2
    have hi : Set.InjOn f ↑s := fun x hx y hy h ↦ eq_of_intCast_eq hN hx hy h
    rw [← Finset.sum_subset (Finset.subset_univ (s.image f)), Finset.sum_image hi]
    · have hset : s = {-2, -1, 0, 1, 2} := by decide
      rw [hset]
      simp only [f, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton,
        mul_comm q, re_stdAddChar_intCast_mul]
      dsimp [b₀, b₁, b₂]
      push_cast
      simp only [zero_mul, Real.cos_zero, one_mul, neg_mul, Real.cos_neg]
      ring_nf
    · intro r _ hr
      have hlarge : 2 < r.valMinAbs.natAbs := by
        by_contra! hs
        exact hr (Finset.mem_image.mpr ⟨r.valMinAbs, by simp [s]; omega,
          ZMod.coe_valMinAbs r⟩)
      simp [g, c.inner_lie_G_support hN r hlarge]
  have hz : c.moment 1 0 = 0 := by
    have hc : ⁅c.G, c.fourier 0⁆ = 0 := by
      simp only [G_eq, fourier_zero, Ring.lie_def, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
        one_mul, mul_one, sub_self]
    have h := c.ofReal_moment_one_eq_inner_energy 0
    rw [hc, lie_zero, zero_apply, inner_zero_right, zero_div] at h
    exact Complex.ofReal_eq_zero.mp h
  have hsum : b₀ + b₁ + b₂ = 0 := by simpa [hz] using (hcos 0).symm
  have hu0 := (norm_nonneg _).trans (hu 0)
  have hbound : 0 ≤ |c.a| * u ^ 3 := by positivity
  refine ⟨-2 * b₁ - 8 * b₂, 8 * b₂, ?_, ?_, fun q ↦ ?_⟩
  · calc
      _ ≤ |-2 * b₁| + |8 * b₂| := abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith
  · rw [abs_mul]; norm_num; linarith
  let x : ℝ := Real.pi * q.val / (2 * N)
  have hx : Real.pi * q.val / N = 2 * x := by dsimp [x]; ring
  change c.moment 1 q = _ * ((-2 * b₁ - 8 * b₂) + 8 * b₂ * Real.sin x ^ 2)
  rw [hcos, hx, Real.cos_two_mul (2 * x), Real.cos_two_mul_eq_one_sub x]
  linear_combination hsum

end CftAnyons.FineChain
