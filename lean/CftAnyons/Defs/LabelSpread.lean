/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutLetters
import CftAnyons.Defs.BinCircuit
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.OrthonormalColumns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Labels on a finer grid

A ring of `n` bins with `g` places in each bin is refined to a ring of `m = 2 n` bins with `g'`
places each. If `2 g' = M g`, every coarse place has `M` fine places. The spread isometry sends
every label to the uniform superposition of the fine places above its place; it keeps the letter of
the label, and labels that are new on the finer ring are absent. -/

@[expose] public section

open scoped InnerProductSpace

namespace CftAnyons

/-! ### Places -/

/-- The fine place number `c` above the coarse place `(j, o)`. The coarse place has the number
`j g + o`, the fine place the number `M (j g + o) + c`, and bin and offset are read off by division
with remainder by `g'`. `db: child-place` -/
def childPlace {n g g' M : ℕ} (m : ℕ) (hg : 2 * g' = M * g) (p : ZMod n × Fin g) (c : Fin M) :
    ZMod m × Fin g' :=
  (((M * (p.1.val * g + p.2.val) + c.val) / g' : ℕ),
    ⟨(M * (p.1.val * g + p.2.val) + c.val) % g', Nat.mod_lt _ (by
      have := Nat.mul_pos (Fin.pos c) (Fin.pos p.2)
      omega)⟩)

/-- The number of a child place among all fine places. It determines the child place.
`db: child-place` -/
theorem childPlace_number {n m g g' M : ℕ} [NeZero n] (hm : m = 2 * n) (hg : 2 * g' = M * g)
    (p : ZMod n × Fin g) (c : Fin M) :
    (childPlace m hg p c).1.val * g' + (childPlace m hg p c).2.val =
      M * (p.1.val * g + p.2.val) + c.val := by
  have hc := c.isLt
  have ho := p.2.isLt
  have hj := p.1.val_lt
  have h₁ : p.1.val * g + p.2.val + 1 ≤ n * g := by nlinarith
  have h₂ : M * (p.1.val * g + p.2.val) + c.val < m * g' := by
    have h₃ : m * g' = M * (n * g) := by
      rw [hm, mul_right_comm, hg]
      ring
    rw [h₃]
    nlinarith
  rw [childPlace, ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (h₂.trans_eq (mul_comm _ _)))]
  exact Nat.div_add_mod' _ _

/-- Example: two bins with two places each, refined to four bins with three places each. The place 1
of bin 1 has the three fine places of bin 3. -/
example : ∀ c : Fin 3, childPlace (n := 2) (g := 2) (g' := 3) 4 rfl (1, 1) c = (3, c) := by
  decide

/-! ### The matrix of one parent bin -/

section matrix

variable {ι ι' J : Type*} {g g' M : ℕ}

open scoped Classical in
/-- The spread amplitude of one label: from its entry in a parent bin to its entries in the two
child bins. An absent label stays absent. A label at the offset `o` goes to each of the `M` fine
offsets above `o` with the amplitude `M ^ (-1/2)` and keeps its letter. `db: spread-entry` -/
noncomputable def spreadEntry (M : ℕ) :
    Option (Fin g × J) → Option (Fin g' × J) × Option (Fin g' × J) → ℂ
  | none, (none, none) => 1
  | some (o, e), (some (o', e'), none) =>
    if o'.val / M = o.val ∧ e' = e then ((√M : ℝ) : ℂ)⁻¹ else 0
  | some (o, e), (none, some (o', e')) =>
    if (g' + o'.val) / M = o.val ∧ e' = e then ((√M : ℝ) : ℂ)⁻¹ else 0
  | _, _ => 0

/-- The entry of the parent can be read off the entries of the children. `db: spread-entry` -/
theorem eq_of_spreadEntry_ne_zero {a a' : Option (Fin g × J)}
    {y : Option (Fin g' × J) × Option (Fin g' × J)} (h : spreadEntry M a y ≠ 0)
    (h' : spreadEntry M a' y ≠ 0) : a = a' := by
  obtain ⟨_ | ⟨o₀, e₀⟩, _ | ⟨o₁, e₁⟩⟩ := y <;> obtain _ | ⟨o, e⟩ := a <;>
    obtain _ | ⟨o', e'⟩ := a' <;>
    simp only [spreadEntry, ne_eq, not_true_eq_false, ite_eq_right_iff, Classical.not_imp] at h h' ⊢
  all_goals
    obtain ⟨⟨h₁, h₂⟩, -⟩ := h
    obtain ⟨⟨h₃, h₄⟩, -⟩ := h'
    rw [Option.some.injEq, Prod.mk.injEq]
    exact ⟨Fin.ext (h₁.symm.trans h₃), h₂.symm.trans h₄⟩

/-- The children entries that carry the letter `e` in the child `s` at the offset `o'`. -/
private def childEntry (e : J) (q : Fin 2 × Fin g') : Option (Fin g' × J) × Option (Fin g' × J) :=
  if q.1 = 0 then (some (q.2, e), none) else (none, some (q.2, e))

private theorem childEntry_injective (e : J) : Function.Injective (childEntry (g' := g') e) := by
  rintro ⟨s, o⟩ ⟨s', o'⟩ h
  fin_cases s <;> fin_cases s' <;> simp_all [childEntry]

open scoped Classical in
private theorem spreadEntry_childEntry (o : Fin g) (e : J) (q : Fin 2 × Fin g') :
    spreadEntry M (some (o, e)) (childEntry e q) =
      if (q.2.val + g' * q.1.val) / M = o.val then ((√M : ℝ) : ℂ)⁻¹ else 0 := by
  obtain ⟨s, o'⟩ := q
  fin_cases s <;> simp [childEntry, spreadEntry, add_comm]

private theorem spreadEntry_eq_zero (o : Fin g) (e : J)
    (y : Option (Fin g' × J) × Option (Fin g' × J)) (hy : y ∉ Set.range (childEntry (g' := g') e)) :
    spreadEntry M (some (o, e)) y = 0 := by
  by_contra h
  apply hy
  obtain ⟨_ | ⟨o₀, e₀⟩, _ | ⟨o₁, e₁⟩⟩ := y <;>
    simp only [spreadEntry, not_true_eq_false, ite_eq_right_iff, Classical.not_imp] at h
  · exact ⟨(1, o₁), by simp [childEntry, h.1.2]⟩
  · exact ⟨(0, o₀), by simp [childEntry, h.1.2]⟩

/-- An entry of the parent has finitely many children entries, for every alphabet.
`db: spread-entry` -/
theorem finite_support_spreadEntry (a : Option (Fin g × J)) :
    (spreadEntry (g' := g') M a).support.Finite := by
  obtain _ | ⟨o, e⟩ := a
  · refine (Set.finite_singleton (none, none)).subset fun y hy ↦ ?_
    obtain ⟨_ | _, _ | _⟩ := y <;> simp_all [spreadEntry]
  · refine (Set.finite_range (childEntry e)).subset fun y hy ↦ ?_
    by_contra h
    exact hy (spreadEntry_eq_zero o e y h)

/-- The columns of the spread amplitudes of one label are orthonormal. `db: spread-entry` -/
theorem hasSum_spreadEntry [NeZero M] (hg : 2 * g' = M * g) (a a' : Option (Fin g × J))
    [Decidable (a = a')] :
    HasSum (fun y : Option (Fin g' × J) × Option (Fin g' × J) ↦
      starRingEnd ℂ (spreadEntry M a y) * spreadEntry M a' y) (if a = a' then 1 else 0) := by
  split_ifs with h
  · subst h
    obtain _ | ⟨o, e⟩ := a
    · convert hasSum_single (none, none) fun y hy ↦ ?_ using 1
      · simp [spreadEntry]
      · obtain ⟨_ | _, _ | _⟩ := y <;> simp_all [spreadEntry]
    · refine ((childEntry_injective e).hasSum_iff fun y hy ↦ ?_).1 ?_
      · rw [spreadEntry_eq_zero o e y hy, mul_zero]
      · let q : Fin 2 × Fin g' ≃ Fin g × Fin M :=
          finProdFinEquiv.trans ((finCongr (hg.trans (mul_comm M g))).trans finProdFinEquiv.symm)
        have hq (p : Fin 2 × Fin g') : (p.2.val + g' * p.1.val) / M = (q p).1.val := rfl
        have hM : (M : ℂ) ≠ 0 := NeZero.ne _
        have hsq : (((√M : ℝ) : ℂ)⁻¹) * ((√M : ℝ) : ℂ)⁻¹ = (M : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M),
            Complex.ofReal_natCast]
        have key : ∑ p : Fin 2 × Fin g', (if (q p).1 = o then (M : ℂ)⁻¹ else 0) = 1 := by
          rw [q.sum_comp fun r ↦ if r.1 = o then (M : ℂ)⁻¹ else 0, Fintype.sum_prod_type,
            Finset.sum_comm]
          simp [hM]
        rw [← key]
        convert hasSum_fintype _ using 2 with p
        simp only [Function.comp_apply, spreadEntry_childEntry, hq, Fin.val_inj]
        split_ifs <;> simp [hsq]
  · convert hasSum_zero with y
    by_contra hy
    rw [← ne_eq, mul_ne_zero_iff, map_ne_zero] at hy
    exact h (eq_of_spreadEntry_ne_zero hy.1 hy.2)

/-- Example: the offset 1 of 2 has three fine places, all in the second child; the first one has the
amplitude `3 ^ (-1/2)`. A child at an offset above 0 gets nothing. -/
example : spreadEntry (g := 2) (g' := 3) 3 (some (1, true)) (none, some (0, true)) =
      ((√(3 : ℕ) : ℝ) : ℂ)⁻¹ ∧
    spreadEntry (g := 2) (g' := 3) 3 (some (1, true)) (some (2, true), none) = 0 := by
  constructor <;> simp [spreadEntry]

variable [Fintype ι']

/-- The matrix of the parent isometry: the product over all labels of the spread amplitudes. The old
label `l` is the label `f l` on the finer ring; the other labels are absent in the parent.
`db: spread-matrix` -/
noncomputable def spreadMatrix (M : ℕ) (f : ι ↪ ι') (a : CutLetter ι g J)
    (x : CutLetter ι' g' J × CutLetter ι' g' J) : ℂ :=
  ∏ l, spreadEntry M (Function.extend f a (fun _ ↦ none) l) (x.1 l, x.2 l)

/-- Every column of the spread matrix has finitely many entries, for every alphabet.
`db: spread-matrix` -/
theorem finite_support_spreadMatrix (f : ι ↪ ι') (a : CutLetter ι g J) :
    (spreadMatrix (g' := g') M f a).support.Finite := by
  refine ((Set.Finite.pi' fun l ↦ finite_support_spreadEntry (g' := g') (M := M)
    (Function.extend f a (fun _ ↦ none) l)).preimage
      (Equiv.arrowProdEquivProdArrow ι' _ _).symm.injective.injOn).subset fun x hx l ↦ ?_
  exact Finset.prod_ne_zero_iff.1 hx l (Finset.mem_univ l)

/-- The columns of the spread matrix are orthonormal. `db: spread-matrix` -/
theorem spreadMatrix_columns [NeZero M] (hg : 2 * g' = M * g) (f : ι ↪ ι')
    (a a' : CutLetter ι g J) [Decidable (a = a')] :
    HasSum (fun x : CutLetter ι' g' J × CutLetter ι' g' J ↦
      starRingEnd ℂ (spreadMatrix M f a x) * spreadMatrix M f a' x) (if a = a' then 1 else 0) := by
  classical
  let F (b : CutLetter ι g J) : ι' → Option (Fin g × J) := Function.extend f b fun _ ↦ none
  have h := hasSum_pi_prod_of_finite_support
    (fun l ↦ (finite_support_spreadEntry (g' := g') (M := M) (F a' l)).subset
      (Function.support_mul_subset_right (fun y ↦ starRingEnd ℂ (spreadEntry M (F a l) y)) _))
    fun l ↦ hasSum_spreadEntry hg (F a l) (F a' l)
  convert (Equiv.arrowProdEquivProdArrow ι' _ _).symm.hasSum_iff.2 h using 1
  · funext x
    simp only [spreadMatrix, map_prod, ← Finset.prod_mul_distrib]
    rfl
  · have hF : a = a' ↔ ∀ l, F a l = F a' l := by
      refine ⟨fun h _ ↦ by rw [h], fun h ↦ funext fun l ↦ ?_⟩
      simpa [F, f.injective.extend_apply] using h (f l)
    rw [Fintype.prod_ite_zero]
    simp [hF]

/-- Example: if there is only one label, the matrix is the spread amplitude of this label. -/
example (a : CutLetter (Fin 1) g J) (x : CutLetter (Fin 1) g' J × CutLetter (Fin 1) g' J) :
    spreadMatrix M (.refl _) a x = spreadEntry M (a 0) (x.1 0, x.2 0) := by
  have h : Function.extend (Function.Embedding.refl (Fin 1)) a (fun _ ↦ none) 0 = a 0 :=
    Function.injective_id.extend_apply a _ 0
  simp [spreadMatrix, h]

end matrix

/-! ### The spread isometry -/

section isometry

variable {ι ι' J 𝒟 𝒟' : Type*} [Fintype ι'] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
  [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟'] {n m g g' M : ℕ}
  [NeZero n] [NeZero m] [NeZero M] (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
  (B' : HilbertBasis (ZMod m → CutLetter ι' g' J) ℂ 𝒟') (hm : m = 2 * n) (hg : 2 * g' = M * g)
  (f : ι ↪ ι')

/-- A word on the children is a family of pairs of letters, one for each parent. -/
private theorem exists_childWords (β : Type*) (hm : m = 2 * n) :
    ∃ E : (ZMod m → β) ≃ (ZMod n → β × β),
      ∀ w p, E w p = (w (2 * (p.val : ZMod m)), w (2 * (p.val : ZMod m) + 1)) := by
  subst hm
  refine ⟨((Equiv.ofBijective _ (binChildren_bijective n)).symm.arrowCongr (.refl β)).trans
    ((Equiv.curry _ _ _).trans (.piCongrRight fun _ ↦ finTwoArrowEquiv β)), fun w p ↦ ?_⟩
  simp [finTwoArrowEquiv]

include hm hg in
private theorem exists_spread : ∃ V : 𝒟 →ₗᵢ[ℂ] 𝒟', ∀ w w', B'.repr (V (B w)) w' =
    ∏ p, spreadMatrix M f (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1)) := by
  classical
  obtain ⟨E, hE⟩ := exists_childWords (CutLetter ι' g' J) hm
  refine B.exists_isometry_of_columns B' _ fun v w ↦ ?_
  have h := hasSum_pi_prod_of_finite_support
    (fun p ↦ (finite_support_spreadMatrix (g' := g') (M := M) f (w p)).subset
      (Function.support_mul_subset_right (fun x ↦ starRingEnd ℂ (spreadMatrix M f (v p) x)) _))
    fun p ↦ spreadMatrix_columns hg f (v p) (w p)
  convert E.hasSum_iff.2 h using 1
  · funext w'
    simp only [map_prod, ← Finset.prod_mul_distrib, Function.comp_apply, hE]
  · rw [Fintype.prod_ite_zero]
    simp [funext_iff]

/-- The isometry that spreads every label over the fine places above its place: the product over the
parent bins of the isometries with the matrix `spreadMatrix`. `db: spread-operator` -/
@[no_expose] noncomputable def spreadIsometry : 𝒟 →ₗᵢ[ℂ] 𝒟' := (exists_spread B B' hm hg f).choose

/-- The coordinates of the image of a word factor over the parent bins. `db: spread-operator` -/
theorem repr_spreadIsometry (w : ZMod n → CutLetter ι g J) (w' : ZMod m → CutLetter ι' g' J) :
    B'.repr (spreadIsometry B B' hm hg f (B w)) w' =
      ∏ p, spreadMatrix M f (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1)) :=
  (exists_spread B B' hm hg f).choose_spec w w'

/-- The coordinates determine the isometry. `db: spread-operator` -/
theorem eq_spreadIsometry {V : 𝒟 →ₗᵢ[ℂ] 𝒟'} (hV : ∀ w w', ⟪B' w', V (B w)⟫_ℂ =
    ∏ p, spreadMatrix M f (w p) (w' (2 * (p.val : ZMod m)), w' (2 * (p.val : ZMod m) + 1))) :
    V = spreadIsometry B B' hm hg f := by
  have h : V.toContinuousLinearMap = (spreadIsometry B B' hm hg f).toContinuousLinearMap :=
    B.ext_clm fun w ↦ B'.repr.injective <| lp.ext <| funext fun w' ↦ by
      rw [B'.repr_apply_apply]
      exact (hV w w').trans (repr_spreadIsometry B B' hm hg f w w').symm
  exact LinearIsometry.ext fun x ↦ congrArg (· x) h

open scoped Classical in
/-- Example: the spread isometry is the parent operator of a refinement circuit without gates, with
the same matrix for every parent. -/
noncomputable example [CompleteSpace 𝒟] : BinCircuit n m hm B B' 0 0 where
  pair _ := spreadMatrix M f
  hasSum_pair _ a a' := spreadMatrix_columns hg f a a'
  pairOp := (spreadIsometry B B' hm hg f).toContinuousLinearMap
  inner_pairOp w w' := (B'.repr_apply_apply _ _).symm.trans (repr_spreadIsometry B B' hm hg f w w')
  layers := []
  length_layers_le := by simp
  pairwise_disjoint := by simp

end isometry

end CftAnyons
