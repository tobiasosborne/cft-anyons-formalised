/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutLetters
public import CftAnyons.Defs.RunOperator
import CftAnyons.ForMathlib.OrthonormalExchange

/-! # Creation of a label

The gate that writes a new label `t` into the words on a set `A` of bins, in a superposition of
places. In the code the amplitudes depend on the places of two neighbouring labels, and the gate
acts only under two conditions: (R1) the left label lies in the first two bins of the run, so that
only one window acts, and (R2) both labels occur exactly once, at a distance in the prescribed
range. -/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace CftAnyons

open scoped InnerProductSpace

/-! ### Words in which labels may be absent -/

/-- The word of a placement in which labels may be absent. `db: partial-placement-word` -/
def partialWord {ι J : Type*} {n g : ℕ} (x : ι → Option (ZMod n × Fin g)) (e : ι → J) :
    ZMod n → CutLetter ι g J :=
  fun j l ↦ (x l).bind fun p ↦ if p.1 = j then some (p.2, e l) else none

/-- If no label is absent, this is the word of the places. `db: partial-placement-word` -/
@[simp] theorem partialWord_some {ι J : Type*} {n g : ℕ} (x : ι → ZMod n × Fin g) (e : ι → J) :
    partialWord (fun l ↦ some (x l)) e = placedWord x e := rfl

/-- What the word shows of a label that is present. `db: partial-placement-word` -/
theorem map_fst_partialWord {ι J : Type*} {n g : ℕ} {x : ι → Option (ZMod n × Fin g)} {e : ι → J}
    {l : ι} {p : ZMod n × Fin g} (h : x l = some p) (j : ZMod n) :
    (partialWord x e j l).map Prod.fst = if j = p.1 then some p.2 else none := by
  simp only [partialWord, h, Option.bind_some, eq_comm (a := j)]
  split_ifs <;> rfl

/-- An absent label occurs in no bin. `db: partial-placement-word` -/
theorem partialWord_eq_none {ι J : Type*} {n g : ℕ} {x : ι → Option (ZMod n × Fin g)} {e : ι → J}
    {l : ι} (h : x l = none) (j : ZMod n) : partialWord x e j l = none := by
  rw [partialWord, h, Option.bind_none]

/-- Example: the second of two labels is absent. -/
example : partialWord (n := 2) (g := 3) ![some (1, 2), none] ![true, true] 1 =
    ![some (2, true), none] := by
  funext l; fin_cases l <;> rfl

/-! ### The creation operator -/

section creation

open Classical in
private def putLabel {ι J : Type*} {n g : ℕ} {A : Set (ZMod n)} (t : ι) (j₀ : J) (y : A × Fin g)
    (u : A → CutLetter ι g J) : A → CutLetter ι g J :=
  fun j ↦ Function.update (u j) t (if j = y.1 then some (y.2, j₀) else none)

private theorem putLabel_eq {ι J : Type*} {n g : ℕ} {A : Set (ZMod n)} {t : ι} {j₀ : J}
    {y y' : A × Fin g} {u u' : A → CutLetter ι g J} (hu : ∀ j, u j t = none)
    (hu' : ∀ j, u' j t = none)
    (h : putLabel t j₀ y u = putLabel t j₀ y' u') : u = u' ∧ y = y' := by
  constructor
  · funext j l
    by_cases hl : l = t
    · rw [hl, hu, hu']
    · simpa [putLabel, hl] using congrFun (congrFun h j) l
  · have := congrFun (congrFun h y.1) t
    simp only [putLabel, Function.update_self, ite_true] at this
    split_ifs at this with h₁
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    exact Prod.ext h₁ this

variable {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] {n g : ℕ}
  {A : Set (ZMod n)} [Fintype A] (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟) (t : ι) (j₀ : J)
  (a : (A → CutLetter ι g J) → A × Fin g → ℂ)

private abbrev CreationDomain :=
  {u : A → CutLetter ι g J // (∀ j, u j t = none) ∧ ∑ y, ‖a u y‖ ^ 2 = 1}

private def createdVector (u : A → CutLetter ι g J) : lp (fun _ : A → CutLetter ι g J ↦ ℂ) 2 :=
  ∑ y, a u y • ell2Basis _ (putLabel t j₀ y u)

private theorem exists_creation :
    ∃ G ∈ unitary (lp (fun _ : A → CutLetter ι g J ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : A → CutLetter ι g J ↦ ℂ) 2),
      (∀ u, (∀ j, u j t = none) → ∑ y, ‖a u y‖ ^ 2 = 1 →
        G (ell2Basis _ u) = createdVector t j₀ a u ∧
          G (createdVector t j₀ a u) = ell2Basis _ u) ∧
      ∀ ζ, (∀ u, (∀ j, u j t = none) → ∑ y, ‖a u y‖ ^ 2 = 1 →
        ⟪ell2Basis _ u, ζ⟫_ℂ = 0 ∧ ⟪createdVector t j₀ a u, ζ⟫_ℂ = 0) → G ζ = ζ := by
  classical
  let e := ell2Basis (A → CutLetter ι g J)
  have he : ∀ u v, ⟪e u, e v⟫_ℂ = if u = v then 1 else 0 := inner_ell2Basis
  have hvw (u v : A → CutLetter ι g J) (hv : ∀ j, v j t = none) :
      ⟪createdVector t j₀ a u, e v⟫_ℂ = 0 := by
    rw [createdVector, sum_inner]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [inner_smul_left]
    refine mul_eq_zero_of_right _ ((he _ _).trans (ite_eq_right fun h ↦ ?_))
    have := congrFun (congrFun h y.1) t
    simp [putLabel, hv] at this
  have hw : Orthonormal ℂ fun u : CreationDomain t a ↦ createdVector t j₀ a u.1 := by
    rw [orthonormal_iff_ite]
    intro u v
    simp only [createdVector, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    have hE (y y') : ⟪e (putLabel t j₀ y u.1), e (putLabel t j₀ y' v.1)⟫_ℂ =
        if u = v ∧ y = y' then 1 else 0 := by
      rw [he]
      congr 1
      refine propext ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
      have := putLabel_eq u.2.1 v.2.1 h
      exact ⟨Subtype.ext this.1, this.2⟩
    change ∑ y' : A × Fin g, a v.1 y' * ∑ y : A × Fin g, starRingEnd ℂ (a u.1 y) *
      ⟪e (putLabel t j₀ y u.1), e (putLabel t j₀ y' v.1)⟫_ℂ = _
    simp only [hE]
    by_cases huv : u = v
    · subst huv
      have := congrArg (fun r : ℝ ↦ (r : ℂ)) u.2.2
      simp only [true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]
      push_cast at this
      rw [← this]
      exact Finset.sum_congr rfl fun y _ ↦ Complex.mul_conj' _
    · simp [huv]
  obtain ⟨G, hG, -, h₁, h₂, h₃⟩ := exists_exchange (v := fun u : CreationDomain t a ↦ e u.1)
    (e.orthonormal.comp _ Subtype.val_injective) hw
    fun u v ↦ inner_eq_zero_symm.1 (hvw v.1 u.1 u.2.1)
  refine ⟨G, hG, fun u hu ha ↦ ⟨h₁ ⟨u, hu, ha⟩, h₂ ⟨u, hu, ha⟩⟩, fun ζ hζ ↦ h₃ ζ fun u ↦ ?_⟩
  obtain ⟨h, h'⟩ := hζ u.1 u.2.1 u.2.2
  rw [inner_sub_left, h', sub_zero]
  exact h

/-- Creation of the label `t` in the words on `A`. If `t` is absent from the word `u` and the
amplitudes `a u` have total square one, then `u` is exchanged with the superposition of the words
with `t` written at the place `y` with the letter `j₀`. On the orthogonal complement of all these
vectors the operator is the identity. In the code the amplitudes are those of `pairAmplitude` with a
relation that contains (R1) and (R2); without them the gate is wrong. `db: label-creation` -/
@[no_expose] def createOp : 𝒟 →L[ℂ] 𝒟 := onRun B A (exists_creation t j₀ a).choose

open Classical in
/-- The creation operator is the run operator of the unitary `G` that exchanges `u` with the
superposition of the words with `t` written at `y`, for all words `u` without `t` whose amplitudes
have total square one, and is the identity on the orthogonal complement. This determines `G`.
`db: label-creation` -/
theorem exists_createOp :
    ∃ G ∈ unitary (lp (fun _ : A → CutLetter ι g J ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : A → CutLetter ι g J ↦ ℂ) 2),
      createOp B t j₀ a = onRun B A G ∧
      (∀ u, (∀ j, u j t = none) → ∑ y, ‖a u y‖ ^ 2 = 1 →
        G (ell2Basis _ u) = ∑ y, a u y • ell2Basis _ (fun j ↦
          Function.update (u j) t (if j = y.1 then some (y.2, j₀) else none)) ∧
        G (∑ y, a u y • ell2Basis _ (fun j ↦
          Function.update (u j) t (if j = y.1 then some (y.2, j₀) else none))) = ell2Basis _ u) ∧
      ∀ ζ, (∀ u, (∀ j, u j t = none) → ∑ y, ‖a u y‖ ^ 2 = 1 →
        ⟪ell2Basis _ u, ζ⟫_ℂ = 0 ∧
        ⟪∑ y, a u y • ell2Basis _ (fun j ↦
          Function.update (u j) t (if j = y.1 then some (y.2, j₀) else none)), ζ⟫_ℂ = 0) →
        G ζ = ζ :=
  ⟨(exists_creation t j₀ a).choose, (exists_creation t j₀ a).choose_spec.1, rfl,
    (exists_creation t j₀ a).choose_spec.2.1, (exists_creation t j₀ a).choose_spec.2.2⟩

/-- Example: if all amplitudes vanish, the creation operator is the identity. -/
example : createOp B t j₀ (fun (_ : A → CutLetter ι g J) _ ↦ 0) = 1 := by
  obtain ⟨G, -, h, -, h₁⟩ := exists_createOp B t j₀ fun (_ : A → CutLetter ι g J) _ ↦ 0
  have hG : G = 1 := ContinuousLinearMap.ext fun ζ ↦ h₁ ζ fun u _ hu ↦ by simp at hu
  rw [h, hG, onRun_one]

open Classical in
/-- Example: if the only amplitude is one at the place `y₀`, a word without `t` becomes the word
with `t` at `y₀`. -/
example (y₀ : A × Fin g) (u : A → CutLetter ι g J) (hu : ∀ j, u j t = none) :
    ∃ G, createOp B t j₀ (fun (_ : A → CutLetter ι g J) y ↦ if y = y₀ then 1 else 0) =
        onRun B A G ∧
      G (ell2Basis _ u) = ell2Basis _ fun j ↦
        Function.update (u j) t (if j = y₀.1 then some (y₀.2, j₀) else none) := by
  obtain ⟨G, -, h, h₁, -⟩ := exists_createOp B t j₀
    fun (_ : A → CutLetter ι g J) y ↦ if y = y₀ then 1 else 0
  exact ⟨G, h, (h₁ u hu (by simp [apply_ite])).1.trans (by simp)⟩

end creation

/-! ### Amplitudes for two labels -/

section pair

variable {ι J : Type*} {n g : ℕ} {A : Set (ZMod n)}

open Classical in
/-- The amplitudes `a p p'` if the labels `s` and `s'` occur exactly once in the word, at places `p`
and `p'` with `cond p p'`, and zero otherwise. `db: pair-amplitude` -/
def pairAmplitude (s s' : ι) (cond : A × Fin g → A × Fin g → Prop)
    (a : A × Fin g → A × Fin g → A × Fin g → ℂ) (u : A → CutLetter ι g J) (y : A × Fin g) : ℂ :=
  if h : ∃ q : (A × Fin g) × (A × Fin g),
      (∀ j, (u j s).map Prod.fst = if j = q.1.1 then some q.1.2 else none) ∧
      (∀ j, (u j s').map Prod.fst = if j = q.2.1 then some q.2.2 else none) ∧ cond q.1 q.2
  then a h.choose.1 h.choose.2 y else 0

open Classical in
private theorem place_unique {u : A → CutLetter ι g J} {l : ι} {p q : A × Fin g}
    (hp : ∀ j, (u j l).map Prod.fst = if j = p.1 then some p.2 else none)
    (hq : ∀ j, (u j l).map Prod.fst = if j = q.1 then some q.2 else none) : p = q := by
  have h := (hp p.1).symm.trans (hq p.1)
  rw [ite_eq_left rfl] at h
  split_ifs at h with h₁
  exact Prod.ext h₁ (Option.some.inj h)

variable {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
  {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {u : A → CutLetter ι g J}

open Classical in
/-- The amplitudes of a word in which both labels occur exactly once. `db: pair-amplitude` -/
theorem pairAmplitude_eq {p p' : A × Fin g}
    (h : ∀ j, (u j s).map Prod.fst = if j = p.1 then some p.2 else none)
    (h' : ∀ j, (u j s').map Prod.fst = if j = p'.1 then some p'.2 else none) (hc : cond p p') :
    pairAmplitude s s' cond a u = a p p' := by
  have hx : ∃ q : (A × Fin g) × (A × Fin g),
      (∀ j, (u j s).map Prod.fst = if j = q.1.1 then some q.1.2 else none) ∧
      (∀ j, (u j s').map Prod.fst = if j = q.2.1 then some q.2.2 else none) ∧ cond q.1 q.2 :=
    ⟨(p, p'), h, h', hc⟩
  funext y
  rw [pairAmplitude, dite_eq_left hx, place_unique hx.choose_spec.1 h,
    place_unique hx.choose_spec.2.1 h']

open Classical in
/-- The amplitudes vanish unless both labels occur exactly once, at places that satisfy the
condition. `db: pair-amplitude` -/
theorem pairAmplitude_eq_zero (h : ∀ p p' : A × Fin g,
      (∀ j, (u j s).map Prod.fst = if j = p.1 then some p.2 else none) →
      (∀ j, (u j s').map Prod.fst = if j = p'.1 then some p'.2 else none) → ¬ cond p p') :
    pairAmplitude s s' cond a u = 0 := by
  funext y
  exact dite_eq_right fun ⟨q, h₁, h₂, h₃⟩ ↦ h _ _ h₁ h₂ h₃

/-- Example: in the empty word the amplitudes vanish. -/
example : pairAmplitude s s' cond a (fun _ _ ↦ none : A → CutLetter ι g J) = 0 :=
  pairAmplitude_eq_zero fun p _ h _ _ ↦ by simpa using h p.1

end pair

end CftAnyons
