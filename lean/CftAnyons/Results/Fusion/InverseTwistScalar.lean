/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BendFullTurn
public import CftAnyons.Results.Fusion.BendUnitary
public import CftAnyons.Results.Fusion.StandardDuals

/-!
# The inverse twist is a unitary endomorphism in the centre

Module `inverse-twist-scalar`. Let `z = (a, e)` be an object of the centre with unitary
half-braiding and `t` its inverse twist. Precomposition with `t` is a bend map, hence unitary for
the trace form, and so is `t`. To see that `t` commutes with the half-braiding at `B`, bend the
whole target of `(e_B ⊗ 1) (1 ⊗ R'_B) : a ⟶ B ⊗ a ⊗ B'`, once in one step and once strand by
strand.

## Main results

* `CategoryTheory.Center.exists_hom_f_eq_inverseTwist`: the inverse twist is a morphism of the
  centre.
* `CategoryTheory.Center.inverseTwist_unitary`: it is unitary.
* `CategoryTheory.Center.exists_smul_inverseTwist_eq`: it is a phase if `z` has only scalar
  endomorphisms.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Unitary

/-- Precomposition with the inverse twist is surjective and preserves the trace form. -/
private theorem inverseTwist_comp_unitary (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] :
    Function.Surjective (fun f : z.1 ⟶ z.1 ↦ inverseTwist z a' ≫ f) ∧ ∀ f g : z.1 ⟶ z.1,
      traceForm a' (inverseTwist z a' ≫ f) (inverseTwist z a' ≫ g) = traceForm a' f g := by
  obtain ⟨h₁, h₂⟩ := bend_unitary z hz a' z.1 a' (𝟙_ C)
  constructor
  · intro g
    obtain ⟨f, hf⟩ := h₁.2 (g ≫ (λ_ z.1).inv)
    refine ⟨f ≫ (ρ_ z.1).hom, ?_⟩
    simp only [← bend_tensorUnit z hz a' z.1 a', Category.assoc, Iso.hom_inv_id, Category.comp_id,
      hf, Iso.inv_hom_id]
  · intro f g
    simp only [← bend_tensorUnit z hz a' z.1 a']
    rw [traceForm_comp_hom a' (DaggerMonoidal.leftUnitor_isUnitary z.1), h₂]
    exact traceForm_comp_hom a' (DaggerMonoidal.rightUnitor_isUnitary z.1).symm f g

private theorem trace_sub (X X' : C) [ExactPairing X X'] (f g : X ⟶ X) :
    trace X X' (f - g) = trace X X' f - trace X X' g := by
  have h : X' ◁ (f - g) = X' ◁ f - X' ◁ g := (tensorLeft X').map_sub
  simp [trace, h]

/-- The inverse twist is unitary. `module: inverse-twist-scalar.unitary` -/
theorem inverseTwist_unitary (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] : inverseTwist z a' ≫ (inverseTwist z a')† = 𝟙 z.1 ∧
      (inverseTwist z a')† ≫ inverseTwist z a' = 𝟙 z.1 := by
  obtain ⟨hs, hi⟩ := inverseTwist_comp_unitary z hz a'
  generalize inverseTwist z a' = t at hs hi ⊢
  have htr (g : z.1 ⟶ z.1) : trace z.1 a' ((t† ≫ t) ≫ g) = trace z.1 a' g := by
    have h := unitScalar_injective (hi (𝟙 _) g)
    simp only [Category.comp_id, DaggerCategory.dagger_id] at h
    rw [← h, Category.assoc, trace_comp_comm (X' := a') (Y' := a')]
  have h₂ : t† ≫ t = 𝟙 z.1 := by
    rw [← sub_eq_zero, ← trace_comp_dagger_eq_zero_iff a', Preadditive.sub_comp, trace_sub, htr,
      Category.id_comp, sub_self]
  obtain ⟨s, hs⟩ := hs (𝟙 _)
  have : s = t† := by
    calc
      s = (t† ≫ t) ≫ s := by rw [h₂, Category.id_comp]
      _ = t† := by rw [Category.assoc]; exact (congrArg (t† ≫ ·) hs).trans (Category.comp_id _)
  exact ⟨this ▸ hs, h₂⟩

end Unitary

section Central

/-- The morphism `(e_B ⊗ 1) (1 ⊗ R'_B)`, whose target is bent in the proof. -/
private def loop (z : Center C) (B B' : C) [ExactPairing B B'] : z.1 ⟶ B ⊗ z.1 ⊗ B' :=
  𝟙 z.1 ⊗≫ z.1 ◁ η_ B B' ⊗≫ (z.2.β B).hom ▷ B' ⊗≫ 𝟙 _

/-- First bend, of the strand `B`. -/
private theorem bend_loop (z : Center C) (B B' : C) [ExactPairing B B'] :
    bend ℂ z B B' (z.1 ⊗ B') (loop z B B') = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ B B')† ⊗≫ 𝟙 _ := by
  have h : loop z B B' = 𝟙 z.1 ⊗≫ η_ B B' ▷ z.1 ⊗≫ B ◁ (z.2.β B').inv := by
    calc
      _ = (ρ_ z.1).inv ≫ (z.1 ◁ η_ B B' ≫ (α_ _ _ _).inv ≫ (z.2.β B).hom ▷ B') ≫
            (α_ _ _ _).hom := by rw [loop]; monoidal
      _ = _ := by rw [HalfBraiding.whiskerLeft_comp_β_whiskerRight]; monoidal
  change 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ B B')† ⊗≫ ((z.2.β B').hom ≫ bendLeft B' (loop z B B')) ▷ B = _
  rw [h, bendLeft_coevaluation, Iso.hom_inv_id, id_whiskerRight]

/-- Second bend, of the strand `a`. It creates the inverse twist. -/
private theorem bend_whiskerLeft (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] {V : C} (q : 𝟙_ C ⟶ V) :
    bend ℂ z z.1 a' V ((ρ_ z.1).inv ≫ z.1 ◁ q) = inverseTwist z a' ≫ (λ_ z.1).inv ≫ q ▷ z.1 := by
  have h := bend_tensorUnit z hz a' z.1 a' (𝟙 z.1)
  rw [Category.id_comp, Category.comp_id, ← Iso.eq_comp_inv] at h
  rw [bend_comp_whiskerLeft, h, Category.assoc]

/-- Third bend, of the strand `B'` with the adjoint pairing. -/
private theorem bend_daggerSwap (z : Center C) (B B' : C) [ExactPairing B B'] (t : z.1 ⟶ z.1) :
    letI := daggerSwap B B'
    bend ℂ z B' B (B ⊗ z.1) (t ≫ 𝟙 z.1 ⊗≫ (ε_ B B')† ▷ z.1 ⊗≫ 𝟙 _) =
      loop z B B' ⊗≫ (B ◁ t) ▷ B' := by
  let := daggerSwap B B'
  have h : (t ≫ 𝟙 z.1 ⊗≫ (ε_ B B')† ▷ z.1 ⊗≫ 𝟙 (B' ⊗ B ⊗ z.1)) =
      (𝟙 z.1 ⊗≫ η_ B' B ▷ z.1 ⊗≫ B' ◁ 𝟙 (B ⊗ z.1)) ≫ B' ◁ (B ◁ t) := by
    change _ = (𝟙 z.1 ⊗≫ (ε_ B B')† ▷ z.1 ⊗≫ B' ◁ 𝟙 (B ⊗ z.1)) ≫ B' ◁ (B ◁ t)
    calc
      _ = 𝟙 z.1 ⊗≫ (𝟙_ C ◁ t ≫ (ε_ B B')† ▷ z.1) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [h, bend_comp_whiskerLeft]
  change (𝟙 z.1 ⊗≫ z.1 ◁ ((η_ B B')†)† ⊗≫ ((z.2.β B).hom ≫ bendLeft B _) ▷ B') ≫ _ = _
  rw [bendLeft_coevaluation, DaggerCategory.dagger_dagger, loop]
  monoidal

/-- Comparison of the three bends with the bend of the whole target. -/
private theorem inverseTwist_comp_loop (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (B B' : C) [ExactPairing B B'] [IsStandard B B'] :
    inverseTwist z a' ≫ loop z B B' = loop z B B' ≫ B ◁ inverseTwist z a' ▷ B' := by
  let := daggerSwap B B'
  have := isStandard_daggerSwap B B'
  have h₁ := bend_bend z hz B B' z.1 a' (B' ⊗ 𝟙_ C) (loop z B B' ≫ B ◁ z.1 ◁ (ρ_ B').inv)
  have h₂ := bend_bend z hz (B ⊗ z.1) (a' ⊗ B') B' B (𝟙_ C)
    ((loop z B B' ≫ B ◁ z.1 ◁ (ρ_ B').inv) ≫ (α_ _ _ _).inv)
  have h₃ := bend_tensorUnit z hz a' ((B ⊗ z.1) ⊗ B') (B ⊗ a' ⊗ B') (loop z B B' ≫ (α_ _ _ _).inv)
  have e₁ : bend ℂ z B B' (z.1 ⊗ B' ⊗ 𝟙_ C) (loop z B B' ≫ B ◁ z.1 ◁ (ρ_ B').inv) ≫
      (α_ _ _ _).hom = (ρ_ z.1).inv ≫ z.1 ◁ ((ε_ B B')† ≫ (ρ_ B').inv ▷ B) := by
    rw [bend_comp_whiskerLeft, bend_loop]; monoidal
  have e₂ : (inverseTwist z a' ≫ (λ_ z.1).inv ≫ ((ε_ B B')† ≫ (ρ_ B').inv ▷ B) ▷ z.1) ≫
      (α_ _ _ _).hom ≫ (α_ _ _ _).hom =
      (inverseTwist z a' ≫ 𝟙 z.1 ⊗≫ (ε_ B B')† ▷ z.1 ⊗≫ 𝟙 _) ≫ B' ◁ (λ_ (B ⊗ z.1)).inv := by
    monoidal
  have e₃ : ((loop z B B' ≫ B ◁ z.1 ◁ (ρ_ B').inv) ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv =
      (loop z B B' ≫ (α_ _ _ _).inv) ≫ (ρ_ _).inv := by monoidal
  rw [e₁, bend_whiskerLeft z hz] at h₁
  rw [← h₁, e₃, Category.assoc, e₂, bend_comp_whiskerLeft, bend_daggerSwap] at h₂
  rw [← h₂] at h₃
  rw [← cancel_mono (α_ _ _ _).inv, Category.assoc, ← h₃]
  monoidal

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A morphism from `a ⊗ B` is determined by its composite with the coevaluation of `B`. -/
private theorem coevaluation_comp_whiskerRight_injective {a B V : C} (B' : C) [ExactPairing B B'] :
    Function.Injective fun k : a ⊗ B ⟶ V ↦ 𝟙 a ⊗≫ a ◁ η_ B B' ⊗≫ k ▷ B' := by
  have key (k : a ⊗ B ⟶ V) : (𝟙 a ⊗≫ a ◁ η_ B B' ⊗≫ k ▷ B') ▷ B ⊗≫ V ◁ ε_ B B' ⊗≫ 𝟙 V = k := by
    calc
      _ = 𝟙 _ ⊗≫ a ◁ η_ B B' ▷ B ⊗≫ (k ▷ (B' ⊗ B) ≫ V ◁ ε_ B B') ⊗≫ 𝟙 V := by monoidal
      _ = 𝟙 _ ⊗≫ a ◁ (η_ B B' ▷ B ⊗≫ B ◁ ε_ B B') ⊗≫ k := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [evaluation_coevaluation'']; monoidal
  intro k l h
  rw [← key k, ← key l]
  exact congrArg (fun m ↦ m ▷ B ⊗≫ V ◁ ε_ B B' ⊗≫ 𝟙 V) h

/-- The inverse twist is an endomorphism of `z` in the centre.
`module: inverse-twist-scalar.central` -/
theorem exists_hom_f_eq_inverseTwist (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] : ∃ t : z ⟶ z, t.f = inverseTwist z a' := by
  refine ⟨⟨inverseTwist z a', fun B ↦ ?_⟩, rfl⟩
  obtain ⟨B', _, _⟩ := hasStandardDuals C B
  refine coevaluation_comp_whiskerRight_injective B' ?_
  have h := inverseTwist_comp_loop z hz a' B B'
  rw [← cancel_mono (α_ _ _ _).inv] at h
  calc
    _ = 𝟙 z.1 ⊗≫ (z.1 ◁ η_ B B' ≫ inverseTwist z a' ▷ (B ⊗ B')) ⊗≫ (z.2.β B).hom ▷ B' := by
      monoidal
    _ = (inverseTwist z a' ≫ loop z B B') ≫ (α_ _ _ _).inv := by
      rw [whisker_exchange, loop]; monoidal
    _ = _ := by rw [h, loop]; monoidal

end Central

/-- If `z` has only scalar endomorphisms in the centre, the inverse twist is a phase.
`module: inverse-twist-scalar.scalar` -/
theorem exists_smul_inverseTwist_eq (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (h : ∀ h : z ⟶ z, ∃ c : ℂ, h.f = c • 𝟙 z.1) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ω • inverseTwist z a' = 𝟙 z.1 := by
  by_cases h₀ : 𝟙 z.1 = 0
  · exact ⟨1, norm_one, by
      rw [← Category.comp_id (inverseTwist z a'), h₀, Limits.comp_zero, smul_zero]⟩
  obtain ⟨t, ht⟩ := exists_hom_f_eq_inverseTwist z hz a'
  obtain ⟨c, hc⟩ := h t
  rw [ht] at hc
  have hcc : star c * c = 1 := by
    refine smul_left_injective ℂ h₀ ?_
    simpa [hc, smul_smul] using (inverseTwist_unitary z hz a').1
  refine ⟨star c, ?_, by rw [hc, smul_smul, hcc, one_smul]⟩
  have hn := congrArg norm hcc
  rw [norm_mul, norm_star, norm_one] at hn
  rw [norm_star]
  nlinarith [norm_nonneg c]

end CategoryTheory.Center
