/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.VacuumIntertwiner

/-! # Intertwiners between two families of maps of one net

A bounded operator intertwines two families of maps of one net on the circle if it does so for the
algebra of every proper arc. It need not be an isometry, so that differences of intertwiners are
intertwiners. The intertwiners from the vacuum are the case in which every observable of the first
family acts as itself. -/

@[expose] public section

namespace CftAnyons

variable {H K K' K'' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
  [NormedAddCommGroup K''] [InnerProductSpace ℂ K'']

/-- `S` intertwines the families `ρ` and `π` of maps of the net `A`. `db: net-intertwiner` -/
def CircleNet.IsNetIntertwiner (A : CircleNet H) (ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')) (S : K →L[ℂ] K') : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a

namespace CircleNet

variable {A : CircleNet H} {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} {σ : ProperArc → (H →L[ℂ] H) → (K'' →L[ℂ] K'')}

/-- The intertwiners from the vacuum are those from the family in which every observable acts as
itself. `db: net-intertwiner` -/
theorem isNetIntertwiner_id_iff {S : H →L[ℂ] K'} :
    A.IsNetIntertwiner (fun _ a ↦ a) π S ↔ A.IsVacuumIntertwiner π S := Iff.rfl

/-- Intertwiners compose. `db: net-intertwiner` -/
theorem IsNetIntertwiner.comp {T : K' →L[ℂ] K''} {S : K →L[ℂ] K'} (hT : A.IsNetIntertwiner π σ T)
    (hS : A.IsNetIntertwiner ρ π S) : A.IsNetIntertwiner ρ σ (T ∘L S) := fun I a ha ↦ by
  rw [← ContinuousLinearMap.comp_assoc, hT I a ha, ContinuousLinearMap.comp_assoc, hS I a ha,
    ContinuousLinearMap.comp_assoc]

/-- The identity intertwines every family with itself. -/
example : A.IsNetIntertwiner ρ ρ (.id ℂ K) := fun _ _ _ ↦ rfl

end CircleNet

end CftAnyons
