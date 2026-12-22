/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LabelCreation
public import CftAnyons.Defs.LabelSpread
import CftAnyons.Defs.BinCircuit
import Mathlib.Tactic.FieldSimp

/-! # The parent isometry of the cut circuit

The spread isometry sends the word of labels at given places to the uniform superposition of the
words with every label at one of the `M` fine places above its place; the labels that are new on the
finer ring are absent. The fine places are in bijection with the pairs of a coarse place and a
number below `M`. -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-! ### Child places -/

private theorem digits_inj {h a a' o o' : ℕ} (ho : o < h) (ho' : o' < h)
    (H : a * h + o = a' * h + o') : a = a' ∧ o = o' := by
  have h₁ := congrArg (· % h) H
  simp only [Nat.mul_add_mod', Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] at h₁
  subst h₁
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt ho) (Nat.add_right_cancel H), rfl⟩

/-- The child place of `(j, o)` and `c` lies in the child `s` of the bin `j` at the offset `o'`,
where `M o + c = s g' + o'`. -/
private theorem childPlace_split {n m g g' M : ℕ} (hg : 2 * g' = M * g) (p : ZMod n × Fin g)
    (c : Fin M) : ∃ s : Fin 2, (childPlace m hg p c).1 = 2 * (p.1.val : ZMod m) + (s.val : ZMod m) ∧
      (childPlace m hg p c).2.val + g' * s.val = M * p.2.val + c.val := by
  have hlt : M * p.2.val + c.val < 2 * g' := by
    have := Nat.mul_le_mul_left M p.2.isLt
    have := c.isLt
    rw [Nat.mul_succ] at *
    omega
  have hg' : 0 < g' := by omega
  have hP : M * (p.1.val * g + p.2.val) + c.val = (M * p.2.val + c.val) + g' * (2 * p.1.val) := by
    linear_combination -(p.1.val * hg)
  refine ⟨⟨(M * p.2.val + c.val) / g', Nat.div_lt_of_lt_mul (by omega)⟩, ?_, ?_⟩
  · simp only [childPlace, hP, Nat.add_mul_div_left _ _ hg']
    push_cast
    ring
  · simp only [childPlace, hP, Nat.add_mul_mod_self_left]
    exact Nat.mod_add_div _ _

/-- The child places are in bijection with the pairs of a place and a number below `M`.
`module: spread-isometry.children` -/
theorem childPlace_bijective {n m g g' M : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (hg : 2 * g' = M * g) [NeZero M] :
    Function.Bijective fun q : (ZMod n × Fin g) × Fin M ↦ childPlace m hg q.1 q.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨j, o⟩, c⟩ ⟨⟨j', o'⟩, c'⟩ h
    have h₁ := childPlace_number hm hg (j, o) c
    have h₂ := childPlace_number hm hg (j', o') c'
    simp only at h h₁ h₂
    rw [h, h₂, mul_comm M, mul_comm M] at h₁
    obtain ⟨h₃, h₄⟩ := digits_inj c'.isLt c.isLt h₁
    obtain ⟨h₅, h₆⟩ := digits_inj o'.isLt o.isLt h₃
    rw [ZMod.val_injective n h₅, Fin.ext h₆, Fin.ext h₄]
  · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    subst hm
    linear_combination -(n * hg)

/-- A child place of a place in the bin `j` lies in the bin `2 j` or `2 j + 1`.
`module: spread-isometry.bins` -/
theorem childPlace_fst {n m g g' M : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    (childPlace m hg p c).1 = 2 * (p.1.val : ZMod m) ∨
      (childPlace m hg p c).1 = 2 * (p.1.val : ZMod m) + 1 := by
  subst hm
  obtain ⟨s, hs, -⟩ := childPlace_split (m := 2 * n) hg p c
  rw [hs]
  fin_cases s <;> simp

/-- The point of the child place number `c` is `c / (m g')` turns further than the point of the
place. `module: spread-isometry.point` -/
theorem gridPoint_childPlace {n m g g' M : ℕ} [NeZero n] [NeZero m] (hm : m = 2 * n)
    (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    gridPoint (childPlace m hg p c) = gridPoint p + ((c.val / (m * g') : ℝ) : UnitAddCircle) := by
  have h := congrArg (Nat.cast (R := ℝ)) (childPlace_number hm hg p c)
  have hg₀ : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt p.2.isLt)
  have hg' : (g' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt (childPlace m hg p c).2.isLt)
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hgR : (2 * g' : ℝ) = M * g := mod_cast hg
  have hmR : (m : ℝ) = 2 * n := mod_cast hm
  simp only [gridPoint, ZMod.toAddCircle_apply, ← AddCircle.coe_add]
  congr 1
  push_cast at h
  rw [hmR]
  field_simp
  linear_combination g * h - (p.1.val * g + p.2.val : ℝ) * hgR

/-! ### The spread isometry -/

/-- The columns of the spread matrix are orthonormal. `module: spread-isometry.columns` -/
theorem hasSum_spreadMatrix {ι ι' J : Type*} [Fintype ι'] {g g' M : ℕ} [NeZero M]
    (hg : 2 * g' = M * g) (f : ι ↪ ι') (a a' : CutLetter ι g J) [Decidable (a = a')] :
    HasSum (fun x : CutLetter ι' g' J × CutLetter ι' g' J ↦
      starRingEnd ℂ (spreadMatrix M f a x) * spreadMatrix M f a' x) (if a = a' then 1 else 0) :=
  spreadMatrix_columns hg f a a'

/-- The matrix elements of the spread isometry in the word bases factor over the parent bins.
`module: spread-isometry.matrix` -/
theorem inner_spreadIsometry {ι ι' J 𝒟 𝒟' : Type*} [Fintype ι'] [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟']
    [CompleteSpace 𝒟'] {n m g g' M : ℕ} [NeZero n] [NeZero m] [NeZero M]
    (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter ι' g' J) ℂ 𝒟') (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (f : ι ↪ ι') (w : ZMod n → CutLetter ι g J) (w' : ZMod m → CutLetter ι' g' J) :
    ⟪B' w', spreadIsometry B B' hm hg f (B w)⟫_ℂ =
      ∏ p, spreadMatrix M f (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1)) :=
  (B'.repr_apply_apply _ _).symm.trans (repr_spreadIsometry B B' hm hg f w w')

section

variable {ι ι' J 𝒟 𝒟' : Type*} [Fintype ι'] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
  [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
  {n m g g' M : ℕ} [NeZero n] [NeZero m] [NeZero M]

/-- The placement of the old labels at child places; the new labels are absent. -/
private noncomputable def childPlacement (m : ℕ) (hg : 2 * g' = M * g) (f : ι ↪ ι')
    (x : ι → ZMod n × Fin g) (c : ι → Fin M) : ι' → Option (ZMod m × Fin g') :=
  Function.extend f (fun i ↦ some (childPlace m hg (x i) (c i))) fun _ ↦ none

omit [Fintype ι'] [NeZero M] in
private theorem partialWord_childPlacement_injective (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (f : ι ↪ ι') (x : ι → ZMod n × Fin g) (e' : ι' → J) :
    Function.Injective fun c ↦ partialWord (childPlacement m hg f x c) e' := by
  intro c d h
  funext i
  have hc (c : ι → Fin M) : childPlacement m hg f x c (f i) = some (childPlace m hg (x i) (c i)) :=
    f.injective.extend_apply _ _ i
  have h₁ := congrArg (Option.map Prod.fst)
    (congrFun (congrFun h (childPlace m hg (x i) (c i)).1) (f i))
  simp only [map_fst_partialWord (hc _), ite_true] at h₁
  split_ifs at h₁ with h₂
  have : NeZero M := ⟨Nat.ne_zero_of_lt (c i).isLt⟩
  exact congrArg Prod.snd ((childPlace_bijective hm hg).injective (a₁ := (x i, c i))
    (a₂ := (x i, d i)) (Prod.ext h₂ (Option.some.inj h₁)))

omit [Fintype ι'] [NeZero m] [NeZero M] in
/-- The spread amplitudes of an old label in all parent bins. -/
private theorem prod_spreadEntry_old [NeZero (2 * n)] (hg : 2 * g' = M * g) (q : ZMod n × Fin g)
    (r : Fin M) (h : J) (y : ZMod (2 * n) → Option (Fin g' × J))
    (hy : ∀ j, y j = if (childPlace (2 * n) hg q r).1 = j
      then some ((childPlace (2 * n) hg q r).2, h) else none) :
    ∏ p : ZMod n, spreadEntry M (if q.1 = p then some (q.2, h) else none)
      (y (2 * (p.val : ZMod (2 * n))), y (2 * (p.val : ZMod (2 * n)) + 1)) =
        ((√M : ℝ) : ℂ)⁻¹ := by
  obtain ⟨s, hs, ho⟩ := childPlace_split (m := 2 * n) hg q r
  have hM : 0 < M := Nat.zero_lt_of_lt r.isLt
  have hdiv : ((childPlace (2 * n) hg q r).2.val + g' * s.val) / M = q.2.val := by
    rw [ho, Nat.mul_add_div hM, Nat.div_eq_of_lt r.isLt, add_zero]
  have key (p : ZMod n) (t : Fin 2) : y (2 * (p.val : ZMod (2 * n)) + (t.val : ZMod (2 * n))) =
      if q.1 = p ∧ s = t then some ((childPlace (2 * n) hg q r).2, h) else none := by
    rw [hy, hs]
    congr 1
    exact propext (((binChildren_bijective n).injective.eq_iff (a := (q.1, s)) (b := (p, t))).trans
      Prod.mk_inj)
  have key₀ (p : ZMod n) := key p 0
  have key₁ (p : ZMod n) := key p 1
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero] at key₀ key₁
  simp only [key₀, key₁]
  rw [Fintype.prod_eq_single q.1 fun p hp ↦ by simp [hp.symm, spreadEntry]]
  fin_cases s <;> simp_all [spreadEntry, add_comm]

private theorem inner_child (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter ι' g' J) ℂ 𝒟') (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (f : ι ↪ ι') [Fintype ι] (x : ι → ZMod n × Fin g) (e : ι → J) (e' : ι' → J)
    (he : ∀ i, e' (f i) = e i) (c : ι → Fin M) :
    ⟪B' (partialWord (childPlacement m hg f x c) e'),
      spreadIsometry B B' hm hg f (B (placedWord x e))⟫_ℂ =
        (((√M : ℝ) : ℂ)⁻¹) ^ Fintype.card ι := by
  subst hm
  rw [← B'.repr_apply_apply, repr_spreadIsometry]
  simp only [spreadMatrix]
  rw [Finset.prod_comm, ← Finset.card_univ, ← Finset.prod_const]
  refine (Fintype.prod_of_injective f f.injective _ _ (fun l hl ↦ ?_) fun i ↦ ?_).symm
  · have h₁ : childPlacement (2 * n) hg f x c l = none := Function.extend_apply' _ _ _ hl
    refine Finset.prod_eq_one fun p _ ↦ ?_
    rw [Function.extend_apply' _ _ _ hl, partialWord_eq_none h₁, partialWord_eq_none h₁]
    rfl
  · have h₁ : childPlacement (2 * n) hg f x c (f i) = some (childPlace (2 * n) hg (x i) (c i)) :=
      f.injective.extend_apply _ _ i
    simp only [f.injective.extend_apply]
    refine (prod_spreadEntry_old hg (x i) (c i) (e i)
      (fun j ↦ partialWord (childPlacement (2 * n) hg f x c) e' j (f i)) fun j ↦ ?_).symm
    rw [partialWord, h₁, Option.bind_some, he]

end

/-- The spread isometry sends the word of labels at given places to the uniform superposition of the
words with every label at one of the child places of its place, with the same letter; the new labels
are absent. `module: spread-isometry.action` -/
theorem spreadIsometry_placedWord {ι ι' J 𝒟 𝒟' : Type*} [Fintype ι'] [NormedAddCommGroup 𝒟]
    [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟']
    [CompleteSpace 𝒟'] {n m g g' M : ℕ} [NeZero n] [NeZero m] [NeZero M]
    (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod m → CutLetter ι' g' J) ℂ 𝒟') (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (f : ι ↪ ι') [Fintype ι] [DecidableEq ι]
    (x : ι → ZMod n × Fin g) (e : ι → J) (e' : ι' → J) (he : ∀ i, e' (f i) = e i) :
    spreadIsometry B B' hm hg f (B (placedWord x e)) = (((√M : ℝ) : ℂ)⁻¹) ^ Fintype.card ι •
      ∑ c : ι → Fin M, B' (partialWord
        (Function.extend f (fun i ↦ some (childPlace m hg (x i) (c i))) fun _ ↦ none) e') := by
  set z : ℂ := ((√M : ℝ) : ℂ)⁻¹ with hz
  have hstar : starRingEnd ℂ z = z := by rw [hz, map_inv₀, Complex.conj_ofReal]
  have hsq : z * z = (M : ℂ)⁻¹ := by
    rw [hz, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M),
      Complex.ofReal_natCast]
  have hcard : ∑ _c : ι → Fin M, z ^ Fintype.card ι * z ^ Fintype.card ι = 1 := by
    rw [← mul_pow, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow, mul_inv_cancel₀ (NeZero.ne _), one_pow]
  have ho := B'.orthonormal.comp _ (partialWord_childPlacement_injective hm hg f x e')
  -- Both sides are unit vectors, and their inner product is one.
  let v := ∑ c : ι → Fin M, z ^ Fintype.card ι • B' (partialWord (childPlacement m hg f x c) e')
  have hv : ‖v‖ = 1 := by
    have : ⟪v, v⟫_ℂ = 1 := by
      refine (ho.inner_sum _ _ Finset.univ).trans ?_
      simpa only [map_pow, hstar] using hcard
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), this, RCLike.one_re, Real.sqrt_one]
  have hV : ‖spreadIsometry B B' hm hg f (B (placedWord x e))‖ = 1 := by
    rw [LinearIsometry.norm_map]
    exact B.orthonormal.1 _
  rw [Finset.smul_sum]
  refine ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℂ) hv hV).1 ?_).symm
  simp only [v, sum_inner, inner_smul_left, inner_child B B' hm hg f x e e' he, map_pow, hstar]
  exact hcard

end CftAnyons
