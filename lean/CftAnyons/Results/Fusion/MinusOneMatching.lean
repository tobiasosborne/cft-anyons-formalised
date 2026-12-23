/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Fusion.BendFullTurn

/-!
# A simple puncture of twist minus one and the unit

Module `minus-one-matching`. The inverse twist is natural for morphisms of the centre, so punctures
with different scalar twists have no morphisms between them. A simple puncture with inverse twist
`-1` and the unit puncture therefore match the spins `1/2` and `0`. Nothing is said about the
existence of such a puncture.

## Main results

* `CategoryTheory.Center.f_eq_zero_of_inverseTwist`: no morphisms between different scalar twists.
* `CategoryTheory.Center.IsTwistMatching.option`: the unit puncture as a further member of a family.
* `CategoryTheory.Center.isTwistMatching_unit_of_inverseTwist_eq_neg`: the spins `0` and `1/2`.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The inverse twist is natural for morphisms of the centre. -/
private theorem inverseTwist_comp_f {z w : Center C} (hz : z.2.IsUnitary) (a' b' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing w.1 b'] [IsStandard w.1 b']
    (f : z ⟶ w) : inverseTwist z a' ≫ f.f = f.f ≫ inverseTwist w b' := by
  rw [← bend_tensorUnit z hz a' w.1 b' f.f]
  calc
    _ = 𝟙 z.1 ⊗≫ z.1 ◁ (ε_ w.1 b')† ⊗≫ ((z.2.β b').hom ≫ b' ◁ f.f ≫ ε_ w.1 b') ▷ w.1 ⊗≫
          𝟙 w.1 := by rw [bend_apply]; monoidal
    _ = 𝟙 z.1 ⊗≫ (z.1 ◁ (ε_ w.1 b')† ≫ f.f ▷ (b' ⊗ w.1)) ⊗≫
          ((w.2.β b').hom ≫ ε_ w.1 b') ▷ w.1 ⊗≫ 𝟙 w.1 := by
      rw [← Hom.comm_assoc]; monoidal
    _ = _ := by rw [whisker_exchange, inverseTwist]; monoidal

/-- Every morphism of the centre between punctures with different scalar inverse twists is zero.
`module: minus-one-matching.disjoint` -/
theorem f_eq_zero_of_inverseTwist {z z' : Puncture C} {α β : ℂ} (hαβ : α ≠ β)
    (hz : inverseTwist z.obj.obj z.dual = α • 𝟙 z.obj.obj.1)
    (hz' : inverseTwist z'.obj.obj z'.dual = β • 𝟙 z'.obj.obj.1)
    (f : z.obj.obj ⟶ z'.obj.obj) : f.f = 0 := by
  have h := inverseTwist_comp_f z.obj.property z.dual z'.dual f
  rw [hz, hz', Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id,
    ← sub_eq_zero, ← sub_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hαβ)

/-- The inverse twist of the unit puncture is the identity. -/
private theorem inverseTwist_unit :
    inverseTwist (Puncture.unit : Puncture C).obj.obj (Puncture.unit : Puncture C).dual =
      𝟙 (Puncture.unit : Puncture C).obj.obj.1 := by
  rw [inverseTwist_def]
  change (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (𝟙_ C)).hom† ≫ (α_ _ _ _).inv ≫
    ((λ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv) ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
  rw [DaggerCategory.dagger_rightUnitor_hom]
  monoidal

/-- If a family of punctures matches given spins and has no morphisms from the unit puncture, then
the family with the unit puncture added matches the spins with `0` added.
`module: minus-one-matching.option` -/
theorem IsTwistMatching.option {ι : Type*} {ζ : ι → Puncture C} {spin : ι → ℝ}
    (h : IsTwistMatching ζ spin)
    (h0 : ∀ s, ∀ f : (Puncture.unit : Puncture C).obj.obj ⟶ (ζ s).obj.obj, f.f = 0) :
    IsTwistMatching (fun s : Option ι ↦ s.elim Puncture.unit ζ) (fun s ↦ s.elim 0 spin) where
  simple
    | none => fun f ↦ ⟨unitScalar f.f, (unitScalar_smul_id f.f).symm⟩
    | some s => h.simple s
  ne_zero
    | none => id_ne_zero (𝟙_ C)
    | some s => h.ne_zero s
  disjoint
    | none, none => fun hst ↦ absurd rfl hst
    | none, some t => fun _ ↦ h0 t
    | some s, none => fun _ f ↦ by
      have hf : f.f† = 0 :=
        h0 s (daggerHom (ζ s).obj.property (Puncture.unit : Puncture C).obj.property f)
      rw [← DaggerCategory.dagger_dagger f.f, hf]
      exact DaggerCategory.dagger_zero
    | some s, some t => fun hst ↦ h.disjoint s t fun e ↦ hst (congrArg some e)
  twist
    | none => by
      change Complex.exp (2 * Real.pi * (0 : ℝ) * Complex.I) •
        inverseTwist (Puncture.unit : Puncture C).obj.obj (Puncture.unit : Puncture C).dual = 𝟙 _
      rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, inverseTwist_unit]
    | some s => h.twist s

/-- The unit puncture and a simple puncture of inverse twist `-1` match the spins `0` and `1/2`.
`module: minus-one-matching.matching` -/
theorem isTwistMatching_unit_of_inverseTwist_eq_neg {z : Puncture C}
    (hz : ∀ f : z.obj.obj ⟶ z.obj.obj, ∃ a : ℂ, f.f = a • 𝟙 z.obj.obj.1)
    (h0 : 𝟙 z.obj.obj.1 ≠ 0) (ht : inverseTwist z.obj.obj z.dual = -𝟙 z.obj.obj.1) :
    IsTwistMatching (fun s : Option Unit ↦ s.elim Puncture.unit fun _ ↦ z)
      (fun s ↦ s.elim 0 fun _ ↦ 1 / 2) := by
  have h : IsTwistMatching (fun _ : Unit ↦ z) fun _ ↦ 1 / 2 :=
    { simple := fun _ ↦ hz
      ne_zero := fun _ ↦ h0
      disjoint := fun s t hst ↦ absurd (Subsingleton.elim s t) hst
      twist := fun _ ↦ by
        have he : 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
          push_cast; ring
        rw [he, Complex.exp_pi_mul_I, ht, neg_smul, one_smul, neg_neg] }
  refine h.option fun _ f ↦ f_eq_zero_of_inverseTwist (α := 1) (β := -1) (by norm_num) ?_ ?_ f
  · rw [one_smul, inverseTwist_unit]
  · rw [ht, neg_smul, one_smul]

end CategoryTheory.Center
