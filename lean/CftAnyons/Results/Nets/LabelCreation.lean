/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.LabelCreation
import CftAnyons.Results.Nets.RunOperators

/-! # Creation of a label between two labels in one window

The creation operator is unitary and supported on its window. With the amplitudes of a pair of
labels it writes the new label next to them in a superposition of places. A window in which no pair of
places satisfies the condition leaves the word alone, also if the new label is already there. -/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- The creation operator is unitary for every family of amplitudes. -/
theorem createOp_mem_unitary {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {n g : ℕ} (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    {A : Set (ZMod n)} [Fintype A] (t : ι) (j₀ : J)
    (a : (A → CutLetter ι g J) → A × Fin g → ℂ) :
    createOp B t j₀ a ∈ unitary (𝒟 →L[ℂ] 𝒟) := by
  obtain ⟨G, hG, h, -⟩ := exists_createOp B t j₀ a
  rw [h]
  exact onRun_mem_unitary B A hG

/-- The creation operator is supported on its window. -/
theorem isBinSupportedOn_createOp {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {n g : ℕ} (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    {A : Set (ZMod n)} [Fintype A] (t : ι) (j₀ : J)
    (a : (A → CutLetter ι g J) → A × Fin g → ℂ) : IsBinSupportedOn B A (createOp B t j₀ a) := by
  obtain ⟨G, -, h, -⟩ := exists_createOp B t j₀ a
  rw [h]
  exact isBinSupportedOn_onRun B A G

open Classical in
/-- The gate writes the label `t` at the places `y` with the amplitudes `a p p' y`, if the labels `s`
and `s'` lie in the window at places that satisfy the condition. -/
theorem createOp_partialWord {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {n g : ℕ} (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    {A : Set (ZMod n)} [Fintype A] (t : ι) (j₀ : J)
    {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → J)
    {p p' : ZMod n × Fin g}
    (ht : x t = none) (h : x s = some p) (h' : x s' = some p') (hp : p.1 ∈ A) (hp' : p'.1 ∈ A)
    (hc : cond (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2))
    (ha : ∑ y, ‖a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y‖ ^ 2 = 1) :
    createOp B t j₀ (pairAmplitude s s' cond a) (B (partialWord x e)) =
      ∑ y : A × Fin g, a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) y •
        B (partialWord (Function.update x t (some (y.1.1, y.2))) (Function.update e t j₀)) := by
  obtain ⟨G, -, hG, h₁, -⟩ := exists_createOp B t j₀ (pairAmplitude s s' cond a)
  obtain ⟨f, hf, hO⟩ := exists_isometry_onRun_ell2Basis B A (partialWord x e)
  have hamp : pairAmplitude s s' cond a (fun j : A ↦ partialWord x e j) =
      a (⟨p.1, hp⟩, p.2) (⟨p'.1, hp'⟩, p'.2) := by
    refine pairAmplitude_eq (fun j ↦ ?_) (fun j ↦ ?_) hc
    · simp only [map_fst_partialWord h, Subtype.ext_iff]
    · simp only [map_fst_partialWord h', Subtype.ext_iff]
  have hG₁ := (h₁ (fun j : A ↦ partialWord x e j) (fun j ↦ partialWord_eq_none ht j)
    (by rw [hamp]; exact ha)).1
  rw [hG, ← hf _ fun _ _ ↦ rfl, hO, hG₁, map_sum, hamp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, ← hf (partialWord (Function.update x t (some (y.1.1, y.2)))
    (Function.update e t j₀)) fun j hj ↦ ?_]
  · congr 3
    funext j l
    by_cases hl : l = t
    · subst hl
      simp [partialWord, Subtype.ext_iff, eq_comm (a := (j : ZMod n))]
    · simp [partialWord, hl]
  · funext l
    by_cases hl : l = t
    · subst hl
      have : y.1.1 ≠ j := fun h ↦ hj (h ▸ y.1.2)
      simp [partialWord, ht, this]
    · simp [partialWord, hl]

/-- If the window shows no pair of places of `s` and `s'` that satisfies the condition, the gate
leaves the word alone, whether or not the label `t` is present. -/
theorem createOp_partialWord_of_not {𝒟 ι J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟]
    [CompleteSpace 𝒟] {n g : ℕ} (B : HilbertBasis (ZMod n → CutLetter ι g J) ℂ 𝒟)
    {A : Set (ZMod n)} [Fintype A] (t : ι) (j₀ : J)
    {s s' : ι} {cond : A × Fin g → A × Fin g → Prop}
    {a : A × Fin g → A × Fin g → A × Fin g → ℂ} {x : ι → Option (ZMod n × Fin g)} (e : ι → J)
    (hs : s ≠ t) (hs' : s' ≠ t)
    (hc : ∀ q q' : A × Fin g, x s = some (q.1.1, q.2) → x s' = some (q'.1.1, q'.2) → ¬ cond q q') :
    createOp B t j₀ (pairAmplitude s s' cond a) (B (partialWord x e)) = B (partialWord x e) := by
  classical
  obtain ⟨G, -, hG, -, h₂⟩ := exists_createOp B t j₀ (pairAmplitude s s' cond a)
  obtain ⟨f, hf, hO⟩ := exists_isometry_onRun_ell2Basis B A (partialWord x e)
  -- a label that occurs once in the word on `A` has that place
  have hocc {l : ι} {q : A × Fin g} (h : ∀ j : A, (partialWord x e j l).map Prod.fst =
      if j = q.1 then some q.2 else none) : x l = some (q.1.1, q.2) := by
    have := h q.1
    rw [ite_eq_left rfl] at this
    cases hx : x l with
    | none => simp [partialWord, hx] at this
    | some r =>
      by_cases hr : r.1 = q.1.1
      · simp only [partialWord, hx, Option.bind_some, hr, ite_true, Option.map_some,
          Option.some.injEq] at this
        rw [Option.some.injEq]
        exact Prod.ext hr this
      · simp [partialWord, hx, hr] at this
  -- a word with nonzero amplitudes shows a pair that satisfies the condition
  have hu (u : A → CutLetter ι g J) (h : ∑ y, ‖pairAmplitude s s' cond a u y‖ ^ 2 = 1)
      (h₁ : ∀ j, (u j s).map Prod.fst = (partialWord x e j s).map Prod.fst)
      (h₁' : ∀ j, (u j s').map Prod.fst = (partialWord x e j s').map Prod.fst) : False := by
    rw [pairAmplitude_eq_zero fun p p' hp hp' ↦ hc p p' (hocc fun j ↦ (h₁ j).symm.trans (hp j))
      (hocc fun j ↦ (h₁' j).symm.trans (hp' j))] at h
    simp at h
  rw [hG, ← hf _ fun _ _ ↦ rfl, hO, h₂ _ fun u _ h ↦ ⟨?_, ?_⟩]
  · rw [inner_ell2Basis, ite_eq_right]
    rintro rfl
    exact hu _ h (fun _ ↦ rfl) fun _ ↦ rfl
  · rw [sum_inner]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [inner_smul_left, inner_ell2Basis, ite_eq_right, mul_zero]
    intro hy
    refine hu u h (fun j ↦ ?_) fun j ↦ ?_
    · rw [← congrFun (congrFun hy j) s, Function.update_of_ne hs]
    · rw [← congrFun (congrFun hy j) s', Function.update_of_ne hs']

end CftAnyons
