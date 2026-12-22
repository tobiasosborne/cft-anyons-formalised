/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism

/-! # Charge cancellation on the line restriction of a circle net -/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace CircleNet

/-- Charge cancellation on the line restriction: every transportable endomorphism `ρ` localised in
a bounded arc has a transportable `η`, localised in some bounded arc `C`, such that `ρη` contains
the vacuum through an isometry `T`. The arc `C` may depend on `ρ`, and nothing is said about `ηρ`.
`db: circle-net-charge-cancellation` -/
def HasChargeCancellation (A : CircleNet H) : Prop :=
  ∀ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (I : ProperArc), A.IsLocalisedIn ρ I → A.IsTransportable ρ →
    ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (C : ProperArc) (T : H →L[ℂ] H),
      A.IsLocalisedIn η C ∧ A.IsTransportable η ∧ star T * T = 1 ∧
        ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η a) * T = T * a

end CircleNet

/-- The trivial net has charge cancellation: every localised endomorphism fixes the scalars.
`db: circle-net-charge-cancellation` -/
theorem trivialCircleNet_hasChargeCancellation : trivialCircleNet.HasChargeCancellation := by
  intro ρ I hρ _
  refine ⟨id, I, 1, CircleNet.isLocalisedIn_id _ I hρ.bounded, CircleNet.isTransportable_id _,
    by simp, fun J hJ a _ ↦ ?_⟩
  have ha : a = a 1 • (1 : ℂ →L[ℂ] ℂ) := by ext; simp
  rw [id_eq, mul_one, one_mul, ha, hρ.rep.map_smul J hJ (a 1) 1 (one_mem _), hρ.rep.map_one]

end CftAnyons
