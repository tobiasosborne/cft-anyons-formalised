/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RingRotation
public import CftAnyons.Results.Fusion.BendFullTurn
public import CftAnyons.Results.Fusion.BendUnitary

/-!
# The rotation of the punctured ring

Module `ring-rotation-power`. Let `z = (a, e)` be an object of the centre with unitary half-braiding
and `Y` a site with a standard dual. The inverse of the rotation `U` of `M` cells bends one cell
round the puncture. So its power `U⁻ᵐ` bends the block `Y^m` of the first `m` cells, by induction on
`m` and the composition law of the bend map, with the nested dual of `Y^m`. For `m = M` the whole
target is bent, which is precomposition with the inverse twist.

## Main results

* `CategoryTheory.Center.traceForm_ringRotation`: the rotation preserves the trace form.
* `CategoryTheory.Center.inverseTwist_comp_ringRotation_pow`: the full turn `U^M` is inverse to
  precomposition with the inverse twist.
* `CategoryTheory.Center.ringRotation_centre_comp`: the rotation commutes with endomorphisms of `z`
  in the centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The regrouping `Y^n ⊗ Y ≅ Y^(n+1)` in the rotation. -/
private def snocIso (Y : C) (n : ℕ) : tensorPow Y n ⊗ Y ≅ tensorPow Y (n + 1) :=
  whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl

private theorem snocIso_isUnitary (Y : C) (n : ℕ) : (snocIso Y n).IsUnitary :=
  ((DaggerMonoidal.rightUnitor_isUnitary Y).symm.whiskerLeft _).trans
    (tensorPowIso_isUnitary Y (n := 1) rfl)

private theorem ringRotation_symm_eq (z : Center C) (Y Y' : C) [ExactPairing Y Y'] (n : ℕ)
    (f : z.1 ⟶ tensorPow Y (n + 1)) : (ringRotation z Y Y' (n + 1)).symm f =
      bend ℂ z Y Y' (tensorPow Y n) f ≫ (snocIso Y n).hom :=
  ringRotation_succ_symm_apply z Y Y' n f

/-- The rotation preserves the trace form. `module: ring-rotation-power.isometry` -/
theorem traceForm_ringRotation (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
    (f g : z.1 ⟶ tensorPow Y M) :
    traceForm a' (ringRotation z Y Y' M f) (ringRotation z Y Y' M g) = traceForm a' f g := by
  cases M with
  | zero => rfl
  | succ n =>
    have h (f g : z.1 ⟶ tensorPow Y (n + 1)) : traceForm a' ((ringRotation z Y Y' (n + 1)).symm f)
        ((ringRotation z Y Y' (n + 1)).symm g) = traceForm a' f g := by
      rw [ringRotation_symm_eq, ringRotation_symm_eq, traceForm_comp_hom a' (snocIso_isUnitary Y n)]
      exact (bend_unitary z hz a' Y Y' (tensorPow Y n)).2 f g
    simpa using (h (ringRotation z Y Y' (n + 1) f) (ringRotation z Y Y' (n + 1) g)).symm

/-- The rotation commutes with endomorphisms of `z` in the centre.
`module: ring-rotation-power.source` -/
theorem ringRotation_centre_comp (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C) [ExactPairing Y Y']
    [IsStandard Y Y'] (M : ℕ) (h : z ⟶ z) (f : z.1 ⟶ tensorPow Y M) :
    ringRotation z Y Y' M (h.f ≫ f) = h.f ≫ ringRotation z Y Y' M f := by
  cases M with
  | zero => rfl
  | succ n =>
    rw [← LinearEquiv.eq_symm_apply, ringRotation_symm_eq]
    have e := bend_centre_comp z hz Y Y' (tensorPow Y n) (ringRotation z Y Y' (n + 1) f) h
    refine Eq.trans ?_ (congrArg (· ≫ _) e).symm
    rw [Category.assoc, ← ringRotation_symm_eq, LinearEquiv.symm_apply_apply]

section Power

/-- The conjugate of `Y^n` in the nested pairing. -/
private def dualPow (Y' : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => dualPow Y' n ⊗ Y'

/-- The nested pairing of `Y^n`. -/
@[implicit_reducible]
private def pairingPow (Y Y' : C) [ExactPairing Y Y'] :
    (n : ℕ) → ExactPairing (tensorPow Y n) (dualPow Y' n)
  | 0 => exactPairingUnit
  | n + 1 => letI := pairingPow Y Y' n; ExactPairing.tensor (X₁ := Y) (X₂ := tensorPow Y n)

attribute [local instance] pairingPow

/-- The nested pairing of `Y^n` is standard when the pairing of `Y` is standard. -/
private theorem isStandard_pairingPow (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] :
    (n : ℕ) → IsStandard (tensorPow Y n) (dualPow Y' n)
  | 0 => isStandard_tensorUnit
  | n + 1 => letI := isStandard_pairingPow Y Y' n; isStandard_tensor (X := Y) (Y := tensorPow Y n)

attribute [local instance] isStandard_pairingPow

/-- The bend map of the first `m` of `M` cells, between the two regroupings of `Y^M`. -/
private def blockBend (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {m n M : ℕ} (h : m + n = M)
    (h' : n + m = M) (f : z.1 ⟶ tensorPow Y M) : z.1 ⟶ tensorPow Y M :=
  bend ℂ z (tensorPow Y m) (dualPow Y' m) (tensorPow Y n) (f ≫ (tensorPowIso Y h).inv) ≫
    (tensorPowIso Y h').hom

/-- Bending no cell does nothing. -/
private theorem blockBend_zero (z : Center C) (Y Y' : C) [ExactPairing Y Y'] {M : ℕ}
    (h : 0 + M = M) (h' : M + 0 = M) (f : z.1 ⟶ tensorPow Y M) : blockBend z Y Y' h h' f = f := by
  have key (V : C) (f : z.1 ⟶ V) :
      bend ℂ z (𝟙_ C) (𝟙_ C) V (f ≫ (λ_ V).inv) ≫ (ρ_ V).hom = f := by
    have e : (ε_ (𝟙_ C) (𝟙_ C) : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    rw [bend_apply, HalfBraiding.β_tensorUnit_hom, e, DaggerCategory.dagger_rightUnitor_hom]
    monoidal
  rw [blockBend, tensorPowIso_zero, tensorPowIso_zero_right]
  exact key _ f

section Regroup

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Append a cell to the second of two blocks. -/
private theorem tensorPowIso_comp_snocIso (Y : C) {m n N : ℕ} (h : m + n = N)
    (h' : m + (n + 1) = N + 1) :
    (tensorPowIso Y h).hom ▷ Y ≫ (snocIso Y N).hom =
      (α_ _ _ _).hom ≫ tensorPow Y m ◁ (snocIso Y n).hom ≫ (tensorPowIso Y h').hom := by
  have key {A B T P Q M : C} (u : Y ⟶ T) {r₁ : A ⊗ B ⟶ P} {r₂ : P ⊗ T ⟶ M} {r₃ : B ⊗ T ⟶ Q}
      {r₄ : A ⊗ Q ⟶ M} (e : r₁ ▷ T ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ r₃ ≫ r₄) :
      r₁ ▷ Y ≫ P ◁ u ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ (B ◁ u ≫ r₃) ≫ r₄ := by
    rw [← whisker_exchange_assoc, e]; simp
  exact key (T := tensorPow Y 1) (ρ_ Y).inv
    (tensorPowIso_assoc Y h (rfl : N + 1 = N + 1) (rfl : n + 1 = n + 1) h')

/-- Move a cell from the end of the first of two blocks to the start of the second. -/
private theorem snocIso_comp_tensorPowIso (Y : C) {m n M : ℕ} (h : n + 1 + m = M)
    (h' : n + (m + 1) = M) :
    (snocIso Y n).hom ▷ tensorPow Y m ≫ (tensorPowIso Y h).hom =
      (α_ (tensorPow Y n) Y (tensorPow Y m)).hom ≫ (tensorPowIso Y h').hom := by
  have key {A B T P M : C} (u : Y ⟶ T) {r₁ : A ⊗ T ⟶ P} {r₂ : P ⊗ B ⟶ M} {r₃ : T ⊗ B ⟶ Y ⊗ B}
      {r₄ : A ⊗ Y ⊗ B ⟶ M} (e : r₁ ▷ B ≫ r₂ = (α_ _ _ _).hom ≫ A ◁ r₃ ≫ r₄)
      (e' : u ▷ B ≫ r₃ = 𝟙 _) : (A ◁ u ≫ r₁) ▷ B ≫ r₂ = (α_ _ _ _).hom ≫ r₄ := by
    calc
      _ = (α_ _ _ _).hom ≫ A ◁ (u ▷ B ≫ r₃) ≫ r₄ := by rw [comp_whiskerRight_assoc, e]; simp
      _ = _ := by rw [e']; simp
  refine key (T := tensorPow Y 1) (ρ_ Y).inv
    (tensorPowIso_assoc Y (rfl : n + 1 = n + 1) h (Nat.add_comm 1 m) h') ?_
  rw [tensorPowIso_succ_hom Y (Nat.add_comm 1 m) (Nat.zero_add m), tensorPowIso_zero]
  change (ρ_ Y).inv ▷ tensorPow Y m ≫ (α_ Y (𝟙_ C) (tensorPow Y m)).hom ≫ Y ◁ (λ_ _).hom = _
  monoidal

end Regroup

/-- Bending one cell and then `m` cells is bending `m + 1` cells. -/
private theorem blockBend_ringRotation_symm (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m n N : ℕ} (h : m + (n + 1) = N + 1)
    (h' : n + 1 + m = N + 1) (k : m + 1 + n = N + 1) (k' : n + (m + 1) = N + 1)
    (f : z.1 ⟶ tensorPow Y (N + 1)) :
    blockBend z Y Y' h h' ((ringRotation z Y Y' (N + 1)).symm f) = blockBend z Y Y' k k' f := by
  have hN : m + n = N := by lia
  let g : z.1 ⟶ Y ⊗ tensorPow Y m ⊗ tensorPow Y n := f ≫ Y ◁ (tensorPowIso Y hN).inv
  have hg : f = g ≫ Y ◁ (tensorPowIso Y hN).hom :=
    (Iso.comp_inv_eq (whiskerLeftIso Y (tensorPowIso Y hN))).1 rfl
  have e₁ : (ringRotation z Y Y' (N + 1)).symm f ≫ (tensorPowIso Y h).inv =
      (bend ℂ z Y Y' (tensorPow Y m ⊗ tensorPow Y n) g ≫ (α_ _ _ _).hom) ≫
        tensorPow Y m ◁ (snocIso Y n).hom := by
    rw [Iso.comp_inv_eq, ringRotation_symm_eq]
    conv_lhs => rw [hg]
    rw [bend_comp_whiskerLeft]
    simp only [Category.assoc]
    rw [tensorPowIso_comp_snocIso Y hN h]
  have e₂ := bend_bend z hz Y Y' (tensorPow Y m) (dualPow Y' m) (tensorPow Y n) g
  rw [blockBend, e₁, bend_comp_whiskerLeft, Category.assoc, snocIso_comp_tensorPowIso Y h' k']
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tensorPowIso Y k').hom) e₂).trans ?_)
  exact congrArg (fun u ↦ bend ℂ z (Y ⊗ tensorPow Y m) (dualPow Y' m ⊗ Y') (tensorPow Y n) u ≫
    (tensorPowIso Y k').hom) (Category.assoc _ _ _)

/-- The `m`-th power of the inverse rotation bends the first `m` cells. -/
private theorem ringRotation_symm_pow (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ} (h : m + n = M) (h' : n + m = M)
    (f : z.1 ⟶ tensorPow Y M) : ((ringRotation z Y Y' M).symm ^ m) f = blockBend z Y Y' h h' f := by
  induction m generalizing n f with
  | zero =>
    obtain rfl : n = M := by lia
    rw [blockBend_zero]; rfl
  | succ m ih =>
    obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨m + n, by lia⟩
    rw [pow_succ, mul_apply_eq_comp, ih (n := n + 1) (by lia) (by lia),
      blockBend_ringRotation_symm z hz]

/-- The full turn `U^M` is inverse to precomposition with the inverse twist: `(U^M f) τ_z = f`.
`module: ring-rotation-power.power` -/
theorem inverseTwist_comp_ringRotation_pow (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ)
    (_hM : 0 < M) (f : z.1 ⟶ tensorPow Y M) :
    inverseTwist z a' ≫ (ringRotation z Y Y' M ^ M) f = f := by
  have h := ringRotation_symm_pow z hz Y Y' (Nat.add_zero M) (Nat.zero_add M)
    ((ringRotation z Y Y' M ^ M) f)
  have e : (tensorPowIso Y (Nat.add_zero M)) = ρ_ (tensorPow Y M) :=
    Iso.ext (tensorPowIso_zero_right Y _)
  rw [blockBend, tensorPowIso_zero, e] at h
  have h₁ : ((ringRotation z Y Y' M).symm ^ M) ((ringRotation z Y Y' M ^ M) f) = f := by
    change ((ringRotation z Y Y' M)⁻¹ ^ M) ((ringRotation z Y Y' M ^ M) f) = f
    rw [← mul_apply_eq_comp, inv_pow, inv_mul_cancel, one_apply_eq_self]
  exact (bend_tensorUnit z hz a' (tensorPow Y M) (dualPow Y' M) _).symm.trans (h.symm.trans h₁)

end Power

end CategoryTheory.Center
