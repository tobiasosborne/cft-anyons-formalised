/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FineChainMoment
public import CftAnyons.Defs.WordInvariant
public import CftAnyons.ForMathlib.NormedRingCommutator
public import CftAnyons.ForMathlib.ZModCyclicDistance
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Locality of odd fine-chain moments and the zeroth-moment sum -/

@[expose] public section

open scoped InnerProductSpace Nat
open ContinuousLinearMap

namespace CftAnyons.FineChain

attribute [local instance] LieRing.ofAssociativeRing

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (c : FineChain N H)

local notation "Q" => ZMod (2 * N)
local notation "A" => H →L[ℂ] H
local notation "δ(" r "," s ")" => Int.natAbs (ZMod.valMinAbs ((r : Q) - s))
local notation "χ" => ZMod.stdAddChar (N := 2 * N)
local notation "adG" => (LieAlgebra.ad ℂ A c.G : Module.End ℂ A)
local notation "X" => fun m r ↦ (adG ^ m) (c.U r)

private theorem lie_G_eq_sum (Y : A) : ⁅c.G, Y⁆ = (c.a : ℂ) • ∑ v, ⁅c.U v, Y⁆ := by
  rw [c.G_eq, sub_lie, smul_lie, smul_lie, sum_lie]
  simp [Ring.lie_def]

private theorem X_succ (m : ℕ) (r : Q) : X (m + 1) r = ⁅c.G, X m r⁆ := by
  change (adG ^ (m + 1)) (c.U r) = _
  rw [pow_succ', mul_apply_eq_comp]
  rfl

private theorem lie_X_eq_zero (m : ℕ) (v r : Q) (h : m + 1 < δ(v,r)) :
    ⁅c.U v, X m r⁆ = 0 := by
  induction m generalizing v r with
  | zero => simpa using c.commRange v r h
  | succ m ih =>
    rw [c.X_succ, c.lie_G_eq_sum, lie_smul, lie_sum, Finset.sum_eq_zero, smul_zero]
    intro w _
    by_cases hw : δ(w,r) ≤ m + 1
    · have hvr := ih v r (by omega)
      have hd := ZMod.natAbs_valMinAbs_sub_triangle v w r
      rw [leibniz_lie, c.commRange v w (by omega), hvr, zero_lie, lie_zero, add_zero]
    · rw [ih w r (by omega), lie_zero]

private theorem X_succ_eq_local_sum (m : ℕ) (r : Q) :
    X (m + 1) r = (c.a : ℂ) • ∑ v ∈ Finset.univ.filter (fun v ↦ δ(v,r) ≤ m + 1),
      ⁅c.U v, X m r⁆ := by
  rw [c.X_succ, c.lie_G_eq_sum]
  congr 1
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  exact c.lie_X_eq_zero m v r (by simpa using hv)

private theorem lie_X_eq_zero_of_local (m : ℕ) (r : Q) (Y : A)
    (h : ∀ v, δ(v,r) ≤ m → ⁅Y, c.U v⁆ = 0) : ⁅Y, X m r⁆ = 0 := by
  induction m with
  | zero => simpa using h r (by simp)
  | succ m ih =>
    rw [c.X_succ_eq_local_sum, lie_smul, lie_sum, Finset.sum_eq_zero, smul_zero]
    intro v hv
    rw [leibniz_lie, h v (Finset.mem_filter.mp hv).2,
      ih (fun w hw ↦ h w (by omega)), zero_lie, lie_zero, add_zero]

private theorem lie_X_X_eq_zero (n : ℕ) (r s : Q) (h : 2 * n + 2 < δ(r,s)) :
    ⁅X n r, X (n + 1) s⁆ = 0 := by
  apply c.lie_X_eq_zero_of_local
  intro v hv
  have hd := ZMod.natAbs_valMinAbs_sub_triangle r v s
  rw [ZMod.natAbs_valMinAbs_sub_comm r v] at hd
  rw [← lie_skew, c.lie_X_eq_zero n v r (by omega), neg_zero]

private theorem norm_X_le (u : ℝ) (hu : ∀ r, ‖c.U r‖ ≤ u) (m : ℕ) (r : Q) :
    ‖X m r‖ ≤ 2 ^ m * |c.a| ^ m * u ^ (m + 1) * ((2 * m + 1)‼ : ℝ) := by
  have hu0 := (norm_nonneg _).trans (hu 0)
  induction m with
  | zero => simpa [Nat.doubleFactorial] using hu r
  | succ m ih =>
    have hterm (v : Q) : ‖⁅c.U v, X m r⁆‖ ≤ 2 * u * ‖X m r‖ :=
      (Ring.norm_lie_le _ _).trans (by gcongr; exact hu v)
    let s := Finset.univ.filter (fun v ↦ δ(v,r) ≤ m + 1)
    rw [c.X_succ_eq_local_sum, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ |c.a| * (s.card * (2 * u * ‖X m r‖)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa [nsmul_eq_mul] using norm_sum_le_of_le s (fun v _ ↦ hterm v)
      _ ≤ |c.a| * ((2 * (m + 1) + 1 : ℕ) * (2 * u *
          (2 ^ m * |c.a| ^ m * u ^ (m + 1) * ((2 * m + 1)‼ : ℝ)))) := by
        gcongr
        exact_mod_cast ZMod.card_filter_natAbs_valMinAbs_sub_le r (m + 1)
      _ = _ := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two]
        push_cast
        rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ u (m + 1),
          pow_succ (2 : ℝ) m, pow_succ |c.a| m]
        ring

private theorem exists_word_expansion (m : ℕ) :
    ∃ (ι : Type) (_I : Fintype ι) (b : ι → ℂ) (w : ι → List Q),
      (∀ i, (w i).length = m + 1) ∧
      ∀ r, X m r = ∑ i, b i • ((w i).map (fun v ↦ c.U (v + r))).prod := by
  induction m with
  | zero =>
    exact ⟨Unit, inferInstance, fun _ ↦ 1, fun _ ↦ [0], by simp, by simp⟩
  | succ m ih =>
    obtain ⟨ι, I, b, w, hw, hX⟩ := ih
    refine ⟨Q × (ι ⊕ ι), inferInstance,
      fun p ↦ Sum.elim (fun i ↦ (c.a : ℂ) * b i) (fun i ↦ -((c.a : ℂ) * b i)) p.2,
      fun p ↦ Sum.elim (fun i ↦ p.1 :: w i) (fun i ↦ w i ++ [p.1]) p.2, ?_, ?_⟩
    · rintro ⟨v, i | i⟩ <;> simp [hw]
    intro r
    rw [c.X_succ, c.lie_G_eq_sum, hX]
    rw [← Equiv.sum_comp (Equiv.addRight r) (fun v ↦ ⁅c.U v, ∑ i, b i •
      ((w i).map (fun v ↦ c.U (v + r))).prod⁆)]
    simp only [Equiv.coe_addRight, Fintype.sum_prod_type, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
      Ring.lie_def, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, List.map_nil,
      List.prod_nil, mul_one, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg,
      mul_smul, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem inner_X_mul_shift {m l L : ℕ} (hT : WordInvariant c.U c.Ω L)
    (hlen : m + l + 2 ≤ L) (r s t : Q) :
    ⟪c.Ω, (X m (r + t) * X l (s + t)) c.Ω⟫_ℂ =
      ⟪c.Ω, (X m r * X l s) c.Ω⟫_ℂ := by
  obtain ⟨ι, I, b, w, hw, hm⟩ := c.exists_word_expansion m
  obtain ⟨κ, J, d, z, hz, hl⟩ := c.exists_word_expansion l
  rw [hm, hl, hm, hl]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_apply,
    sum_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  simpa only [List.map_append, List.map_map, List.prod_append, Function.comp_def, add_assoc]
    using hT.inner_shift_eq ((w i).map (· + r) ++ (z j).map (· + s))
      (by simp only [List.length_append, List.length_map, hw, hz]; omega) t

private theorem inner_lie_X_shift {n : ℕ} (hT : WordInvariant c.U c.Ω (2 * n + 3)) (r s t : Q) :
    ⟪c.Ω, ⁅X n (r + t), X (n + 1) (s + t)⁆ c.Ω⟫_ℂ =
      ⟪c.Ω, ⁅X n r, X (n + 1) s⁆ c.Ω⟫_ℂ := by
  simp only [Ring.lie_def, sub_apply, inner_sub_right,
    c.inner_X_mul_shift hT (by omega : n + (n + 1) + 2 ≤ 2 * n + 3) r s t,
    c.inner_X_mul_shift hT (by omega : (n + 1) + n + 2 ≤ 2 * n + 3) s r t]

private theorem ad_pow_apply_Ω (m : ℕ) (Y : A) :
    ((adG ^ m) Y) c.Ω = (c.G ^ m) (Y c.Ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' adG, mul_apply_eq_comp, pow_succ' c.G, mul_apply_eq_comp]
    change ⁅c.G, (adG ^ m) Y⁆ c.Ω = _
    simp [Ring.lie_def, mul_apply_eq_comp, ih]

private theorem star_ad_pow (m : ℕ) (Y : A) :
    star ((adG ^ m) Y) = (-1 : ℂ) ^ m • (adG ^ m) (star Y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h (Z : A) : star ⁅c.G, Z⁆ = -⁅c.G, star Z⁆ := by
      simp only [Ring.lie_def, star_sub, star_mul, c.G_isSelfAdjoint.star_eq, neg_sub]
    rw [pow_succ' adG, mul_apply_eq_comp, mul_apply_eq_comp]
    change star ⁅c.G, (adG ^ m) Y⁆ = (-1 : ℂ) ^ (m + 1) • ⁅c.G, (adG ^ m) (star Y)⁆
    rw [h, ih, lie_smul, pow_succ, mul_neg_one, neg_smul]

private theorem inner_pow_odd (n : ℕ) (x : H) :
    ⟪x, (c.G ^ (2 * n + 1)) x⟫_ℂ = ⟪(c.G ^ n) x, c.G ((c.G ^ n) x)⟫_ℂ := by
  conv_rhs => rw [← (c.G_isSelfAdjoint.pow n).adjoint_eq, adjoint_inner_left]
  rw [(c.G_isSelfAdjoint.pow n).adjoint_eq]
  simp only [← mul_apply_eq_comp, ← pow_succ', ← pow_add]
  congr 3; omega

private theorem odd_moment_fourier (n : ℕ) (hT : WordInvariant c.U c.Ω (2 * n + 3)) (q : Q) :
    (c.moment (2 * n + 1) q : ℂ) =
      ∑ d : Q, χ (q * d) * ((-1 : ℂ) ^ n * ⟪c.Ω, ⁅X n 0, X (n + 1) d⁆ c.Ω⟫_ℂ) := by
  let Y := (adG ^ n) (c.fourier q)
  have hY (q : Q) (m : ℕ) :
      (adG ^ m) (c.fourier q) = ∑ r : Q, χ (q * r) • X m r := by
    simp [fourier_eq, map_sum, map_smul]
  have hstar : star Y = (-1 : ℂ) ^ n • ∑ r : Q, χ (-(q * r)) • X n r := by
    rw [star_ad_pow, star_fourier, hY]
    simp [neg_mul]
  have hlie : ⁅c.G, Y⁆ = ∑ s : Q, χ (q * s) • X (n + 1) s := by
    have hh := hY q (n + 1)
    rw [pow_succ' adG, mul_apply_eq_comp] at hh
    exact hh
  have henergy :
      ⟪c.Ω, ⁅star Y, ⁅c.G, Y⁆⁆ c.Ω⟫_ℂ =
        ⟪(c.G ^ n) (c.fourier q c.Ω), c.G ((c.G ^ n) (c.fourier q c.Ω))⟫_ℂ +
        ⟪(c.G ^ n) (star (c.fourier q) c.Ω), c.G ((c.G ^ n) (star (c.fourier q) c.Ω))⟫_ℂ := by
    rw [c.inner_energy]
    dsimp only [Y]
    rw [c.ad_pow_apply_Ω, c.star_ad_pow, smul_apply, c.ad_pow_apply_Ω, map_smul,
      inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.star_def, star_pow, star_neg,
      star_one, ← mul_pow]
    simp
  rw [c.ofReal_moment_eq_inner, c.inner_pow_odd, c.inner_pow_odd, ← henergy, hstar, hlie]
  simp only [smul_lie, sum_lie, lie_sum, lie_smul, smul_apply, sum_apply, inner_smul_right,
    inner_sum, Finset.mul_sum]
  have hs (r : Q) :
      (∑ s : Q, (-1 : ℂ) ^ n * (χ (-(q * r)) * (χ (q * s) *
        ⟪c.Ω, ⁅X n r, X (n + 1) s⁆ c.Ω⟫_ℂ))) =
        ∑ d : Q, χ (q * d) * ((-1 : ℂ) ^ n * ⟪c.Ω, ⁅X n 0, X (n + 1) d⁆ c.Ω⟫_ℂ) := by
    let f (s : Q) := (-1 : ℂ) ^ n * (χ (-(q * r)) * (χ (q * s) *
        ⟪c.Ω, ⁅X n r, X (n + 1) s⁆ c.Ω⟫_ℂ))
    change ∑ s, f s = _
    rw [← Equiv.sum_comp (Equiv.addRight r) f]
    apply Finset.sum_congr rfl
    intro d _
    have ht := c.inner_lie_X_shift hT 0 d r
    rw [zero_add] at ht
    dsimp [f]
    rw [ht, ← mul_assoc (χ (-(q * r))), ← AddChar.map_add_eq_mul,
      show -(q * r) + q * (d + r) = q * d by ring]
    ring
  rw [Finset.sum_comm]
  have hterm (r s : Q) :
      χ (q * s) * ((-1 : ℂ) ^ n * (χ (-(q * r)) *
        ⟪c.Ω, ⁅X n r, X (n + 1) s⁆ c.Ω⟫_ℂ)) =
        (-1 : ℂ) ^ n * (χ (-(q * r)) * (χ (q * s) *
          ⟪c.Ω, ⁅X n r, X (n + 1) s⁆ c.Ω⟫_ℂ)) := by ring
  simp_rw [hterm, hs]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ZMod.card]
  push_cast
  field_simp [show (N : ℂ) ≠ 0 by exact_mod_cast NeZero.ne N]
  exact Finset.sum_congr rfl fun d _ ↦ by ring

/-- Odd moments have a finite cosine expansion with coefficients bounded uniformly in the ring size.
`module: odd-moment-locality.trig` -/
theorem exists_moment_odd_eq_sum_cos (n : ℕ) (hT : WordInvariant c.U c.Ω (2 * n + 3))
    (u : ℝ) (hu : ∀ r, ‖c.U r‖ ≤ u) :
    ∃ b : ℕ → ℝ, (∀ d, |b d| ≤ 2 * 4 ^ (n + 1) * |c.a| ^ (2 * n + 1) *
        u ^ (2 * n + 3) * ((2 * n + 1)‼ : ℝ) * ((2 * n + 3)‼ : ℝ)) ∧
      ∀ q : Q, c.moment (2 * n + 1) q =
        ∑ d ∈ Finset.range (2 * n + 3), b d * Real.cos (d * (Real.pi * q.val / N)) := by
  let g (d : Q) := (-1 : ℂ) ^ n * ⟪c.Ω, ⁅X n 0, X (n + 1) d⁆ c.Ω⟫_ℂ
  let D (d : Q) := δ(d,0)
  let B : ℝ := 4 ^ (n + 1) * |c.a| ^ (2 * n + 1) * u ^ (2 * n + 3) *
    ((2 * n + 1)‼ : ℝ) * ((2 * n + 3)‼ : ℝ)
  let s (e : ℕ) := Finset.univ.filter (fun d : Q ↦ D d = e)
  have hu0 := (norm_nonneg _).trans (hu 0)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (d : Q) : |(g d).re| ≤ B := by
    refine (Complex.abs_re_le_norm _).trans ?_
    dsimp [g]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc
      _ ≤ ‖c.Ω‖ * (‖⁅X n 0, X (n + 1) d⁆‖ * ‖c.Ω‖) :=
        (norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _)
      _ ≤ 2 * ‖X n 0‖ * ‖X (n + 1) d‖ := by
        simpa [c.norm_Ω] using Ring.norm_lie_le (X n 0) (X (n + 1) d)
      _ ≤ 2 * (2 ^ n * |c.a| ^ n * u ^ (n + 1) * ((2 * n + 1)‼ : ℝ)) *
          (2 ^ (n + 1) * |c.a| ^ (n + 1) * u ^ (n + 1 + 1) * ((2 * (n + 1) + 1)‼ : ℝ)) := by
        gcongr <;> apply c.norm_X_le u hu
      _ = B := by
        dsimp [B]
        have hu' : u ^ (2 * n + 3) = u ^ (n + 1) * u ^ (n + 1 + 1) := by
          rw [← pow_add]; congr 1; omega
        have ha' : |c.a| ^ (2 * n + 1) = |c.a| ^ n * |c.a| ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        have hfour : (4 : ℝ) ^ (n + 1) = 2 * 2 ^ n * 2 ^ (n + 1) := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ (2 : ℝ) n]
          ring
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, hu', ha', hfour]
        simp only [Nat.doubleFactorial_add_two, Nat.cast_mul]
        ring
  have hdist (d : Q) : d = (D d : Q) ∨ d = -(D d : Q) := by
    have h : d.valMinAbs = (D d : ℤ) ∨ d.valMinAbs = -(D d : ℤ) := by
      change d.valMinAbs = ((d - 0).valMinAbs.natAbs : ℤ) ∨ _
      simp only [sub_zero, D]
      omega
    exact h.imp (fun hh ↦ by simpa using congrArg (Int.cast : ℤ → Q) hh)
      (fun hh ↦ by simpa using congrArg (Int.cast : ℤ → Q) hh)
  refine ⟨fun e ↦ ∑ d ∈ s e, (g d).re, fun e ↦ ?_, fun q ↦ ?_⟩
  · have hc : (s e).card ≤ 2 := by
      refine (Finset.card_le_card (t := {(e : Q), -(e : Q)}) ?_).trans Finset.card_le_two
      intro d hd
      have hh := hdist d
      rw [(Finset.mem_filter.mp hd).2] at hh
      simpa using hh
    calc
      _ ≤ ∑ d ∈ s e, |(g d).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (s e).card * B := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (s e) (fun d ↦ |(g d).re|) B
          (fun d _ ↦ hb d)
      _ ≤ 2 * B := by gcongr; exact_mod_cast hc
      _ = _ := by dsimp [B]; ring
  · have hcos (d : Q) :
        (χ (q * d)).re = Real.cos (D d * (Real.pi * q.val / N)) := by
      rcases hdist d with hd | hd
      · have hh : q * d = (((D d : ℤ) : Q)) * q := by
          exact (mul_comm q d).trans (congrArg (· * q) (by simpa using hd))
        rw [hh, ZMod.re_stdAddChar_intCast_mul]
        push_cast
        congr 1
        ring
      · have hh : q * d = ((-(D d : ℤ) : ℤ) : Q) * q := by
          exact (mul_comm q d).trans (congrArg (· * q) (by simpa using hd))
        rw [hh, ZMod.re_stdAddChar_intCast_mul]
        push_cast
        rw [neg_mul, Real.cos_neg]
        congr 1
        ring
    have heven : c.moment (2 * n + 1) (-q) = c.moment (2 * n + 1) q := by
      simp only [moment, ← star_fourier c q, star_star, add_comm]
    have hq := c.odd_moment_fourier n hT q
    have hnq := c.odd_moment_fourier n hT (-q)
    change (c.moment (2 * n + 1) q : ℂ) = ∑ d, χ (q * d) * g d at hq
    change (c.moment (2 * n + 1) (-q) : ℂ) = ∑ d, χ (-q * d) * g d at hnq
    rw [heven] at hnq
    have havg := congrArg Complex.re (congrArg₂ (· + ·) hq hnq)
    have hterm (d : Q) :
        (χ (q * d) * g d + χ (-q * d) * g d).re = 2 * ((g d).re * (χ (q * d)).re) := by
      simp only [neg_mul, ← ZMod.star_stdAddChar, Complex.star_def, Complex.add_re,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [← Finset.sum_add_distrib, Complex.re_sum] at havg
    simp only [Complex.add_re, Complex.ofReal_re, hterm, ← Finset.mul_sum] at havg
    have hsum : c.moment (2 * n + 1) q =
        ∑ d, (g d).re * Real.cos (D d * (Real.pi * q.val / N)) := by
      simpa only [hcos] using (show c.moment (2 * n + 1) q =
        ∑ d, (g d).re * (χ (q * d)).re by linarith)
    rw [hsum]
    simp_rw [Finset.sum_mul]
    symm
    calc
      _ = ∑ e ∈ Finset.range (2 * n + 3), ∑ d ∈ s e,
          (g d).re * Real.cos (D d * (Real.pi * q.val / N)) := by
        refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
        rw [(Finset.mem_filter.mp hd).2]
      _ = _ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d _ hd
        have hlarge : 2 * n + 2 < D d := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hd
          omega
        have hz := c.lie_X_X_eq_zero n 0 d (by rwa [ZMod.natAbs_valMinAbs_sub_comm])
        simp [g, hz]

private theorem sum_char (r s : Q) :
    ∑ q : Q, χ (q * (s - r)) = if r = s then (2 * N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · simp_rw [mul_comm _ (s - r)]
    exact AddChar.sum_eq_zero_of_ne_one
      (ZMod.isPrimitive_stdAddChar _ (sub_ne_zero.mpr (Ne.symm h)))

private theorem sum_norm_fourier_sq :
    ∑ q : Q, ‖c.fourier q c.Ω‖ ^ 2 = (2 * N : ℝ) * ∑ r : Q, ‖c.U r c.Ω‖ ^ 2 := by
  have he (x : H) : ⟪x, x⟫_ℂ = Complex.ofReal (‖x‖ ^ 2) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  have h (q : Q) :
      Complex.ofReal (‖c.fourier q c.Ω‖ ^ 2) =
        ∑ r : Q, ∑ s : Q, χ (q * (s - r)) * ⟪c.U r c.Ω, c.U s c.Ω⟫_ℂ := by
    rw [← he]
    simp only [fourier_eq, sum_apply, sum_inner, inner_sum, smul_apply, inner_smul_left,
      inner_smul_right, starRingEnd_apply, ZMod.star_stdAddChar]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul]
  simp only [Complex.ofReal_sum]
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_char, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, he]
  push_cast
  rfl

/-- The sum and the uniform mean bound for the zeroth moments.
`module: odd-moment-locality.parseval` -/
theorem sum_moment_zero (u : ℝ) (hu : ∀ r, ‖c.U r‖ ≤ u) :
    (∑ q, c.moment 0 q) = 2 * ∑ r, ‖c.U r c.Ω‖ ^ 2 ∧
      (2 * N : ℝ)⁻¹ * ∑ q, c.moment 0 q ≤ 2 * u ^ 2 := by
  have hN : (2 * N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (2 * N))
  have hs : (∑ q, c.moment 0 q) = 2 * ∑ r, ‖c.U r c.Ω‖ ^ 2 := by
    simp only [moment, pow_zero, one_apply_eq_self, star_fourier, Complex.add_re]
    have he (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    simp_rw [he]
    have hneg : (∑ q : Q, ‖c.fourier (-q) c.Ω‖ ^ 2) = ∑ q : Q, ‖c.fourier q c.Ω‖ ^ 2 :=
      Equiv.sum_comp (Equiv.neg Q) (fun q ↦ ‖c.fourier q c.Ω‖ ^ 2)
    rw [← Finset.sum_div, Finset.sum_add_distrib, hneg, c.sum_norm_fourier_sq]
    apply (div_eq_iff hN).2
    ring
  refine ⟨hs, ?_⟩
  have hnorm (r : Q) : ‖c.U r c.Ω‖ ≤ u := by
    simpa [c.norm_Ω] using (le_opNorm (c.U r) c.Ω).trans
      (mul_le_mul_of_nonneg_right (hu r) (norm_nonneg _))
  rw [hs]
  calc
    _ ≤ (2 * N : ℝ)⁻¹ * (2 * ((Finset.univ : Finset Q).card * u ^ 2)) := by
      gcongr
      simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
        (fun r : Q ↦ ‖c.U r c.Ω‖ ^ 2) (u ^ 2) (fun r _ ↦ by gcongr; exact hnorm r)
    _ = _ := by
      rw [Finset.card_univ, ZMod.card]
      push_cast
      field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast NeZero.ne N]

end CftAnyons.FineChain
