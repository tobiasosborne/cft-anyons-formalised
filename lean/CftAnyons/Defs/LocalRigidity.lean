/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism

/-! # Local rigidity of the line restriction of a circle net -/

@[expose] public section

open Set OnePoint
open ContinuousLinearMap

namespace CftAnyons
namespace CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Local rigidity of the line restriction, the hypothesis that replaces complete rationality:
every locally normal representation `π` of the line restriction on the vacuum space `H` that is
unitarily equivalent to the identity on the algebras of the bounded arcs disjoint from each bounded
arc contains a transportable localised endomorphism `ρ`, and `ρ` has, in every bounded arc `C`, a
transportable conjugate `η` localised in `C` with an isometry `R ∈ (id, ρη)`. A representation on
another space with the same criterion reduces to this case by one criterion unitary
(`HasLocalRigidity.exists_of_criterion`). `db: circle-net-local-rigidity` -/
def HasLocalRigidity (A : CircleNet H) : Prop :=
  ∀ π : (H →L[ℂ] H) → (H →L[ℂ] H),
    A.IsLocallyNormalRep {J | J.IsBounded} π →
    (∀ I : ProperArc, I.IsBounded → ∃ V : H →L[ℂ] H, V ∈ unitary (H →L[ℂ] H) ∧
      ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
        ∀ a ∈ A.algebras J, π a = V * a * star V) →
    ∃ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (I₀ : ProperArc) (S : H →L[ℂ] H),
      A.IsLocalisedIn ρ I₀ ∧ A.IsTransportable ρ ∧ star S * S = 1 ∧
      (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, π a * S = S * ρ a) ∧
      ∀ C : ProperArc, C.IsBounded → ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (R : H →L[ℂ] H),
        A.IsLocalisedIn η C ∧ A.IsTransportable η ∧ star R * R = 1 ∧
          ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η a) * R = R * a

/-- The derived rule: local rigidity applies to a locally normal representation on any Hilbert
space `K` with the criterion. `db: circle-net-local-rigidity` -/
theorem HasLocalRigidity.exists_of_criterion {A : CircleNet H} (hA : A.HasLocalRigidity)
    (π : (H →L[ℂ] H) → (K →L[ℂ] K)) (hπ : A.IsLocallyNormalRep {J | J.IsBounded} π)
    (hcrit : ∀ I : ProperArc, I.IsBounded → ∃ V : H ≃ₗᵢ[ℂ] K, ∀ J : ProperArc, J.IsBounded →
      Disjoint (J : Set (OnePoint ℝ)) I → ∀ a ∈ A.algebras J,
        π a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H)) :
    ∃ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (I₀ : ProperArc) (S : H →L[ℂ] K),
      A.IsLocalisedIn ρ I₀ ∧ A.IsTransportable ρ ∧ S.adjoint ∘L S = 1 ∧
      (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, π a ∘L S = S ∘L ρ a) ∧
      ∀ C : ProperArc, C.IsBounded → ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (R : H →L[ℂ] H),
        A.IsLocalisedIn η C ∧ A.IsTransportable η ∧ R.adjoint ∘L R = 1 ∧
          ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ρ (η a) * R = R * a := by
  obtain ⟨V, _⟩ := hcrit (ProperArc.ofIoo 0 1 zero_lt_one) (ProperArc.isBounded_ofIoo 0 1 _)
  let q := V.symm.conjStarAlgEquiv ∘ π
  have hq : A.IsLocallyNormalRep {J | J.IsBounded} q :=
    { map_one := by simp [q, hπ.map_one]
      map_add := fun J hJ a ha b hb ↦ by simp [q, hπ.map_add J hJ a ha b hb]
      map_smul := fun J hJ z a ha ↦ by simp [q, hπ.map_smul J hJ z a ha]
      map_mul := fun J hJ a ha b hb ↦ by simp [q, hπ.map_mul J hJ a ha b hb]
      map_star := fun J hJ a ha ↦ by
        simp only [q, Function.comp_apply, hπ.map_star J hJ a ha, map_star]
      normal := fun J hJ ↦ (hπ.normal J hJ).comp_clm (V.symm : K →L[ℂ] H) (V : H →L[ℂ] K) }
  have hqcrit (I : ProperArc) (hI : I.IsBounded) :
      ∃ W : H →L[ℂ] H, W ∈ unitary (H →L[ℂ] H) ∧
        ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
          ∀ a ∈ A.algebras J, q a = W * a * star W := by
    obtain ⟨U, hU⟩ := hcrit I hI
    let W := U.trans V.symm
    let w := Unitary.linearIsometryEquiv.symm W
    refine ⟨w, w.property, fun J hJ hd a ha ↦ ?_⟩
    change q a = (W : H →L[ℂ] H) * a * star (W : H →L[ℂ] H)
    rw [star_eq_adjoint, W.adjoint_eq_symm, mul_def, mul_def]
    ext x
    simp [q, W, hU J hJ hd a ha]
  obtain ⟨ρ, I₀, S, hρ, ht, hS, hinter, hconj⟩ := hA q hq hqcrit
  have hS' : Isometry S := S.isometry_iff_adjoint_comp_self.mpr hS
  refine ⟨ρ, I₀, (V : H →L[ℂ] K) ∘L S, hρ, ht,
    ((V : H →L[ℂ] K) ∘L S).isometry_iff_adjoint_comp_self.mp (V.isometry.comp hS'), ?_, hconj⟩
  intro J hJ a ha
  ext x
  have hx := congrArg (fun T : H →L[ℂ] H ↦ V (T x)) (hinter J hJ a ha)
  simpa [q] using hx

end CircleNet

/-- The identity is localised in every bounded arc of the trivial net.
`db: localised-endomorphism` -/
theorem trivialCircleNet_isLocalisedIn_id (I : ProperArc) (hI : I.IsBounded) :
    trivialCircleNet.IsLocalisedIn id I :=
  CircleNet.isLocalisedIn_id _ I hI

/-- The identity is transportable in the trivial net. `db: transportable-endomorphism` -/
theorem trivialCircleNet_isTransportable_id : trivialCircleNet.IsTransportable id :=
  CircleNet.isTransportable_id _

/-- The trivial net has local rigidity. `db: circle-net-local-rigidity` -/
theorem trivialCircleNet_hasLocalRigidity : trivialCircleNet.HasLocalRigidity := by
  intro π hπ hcrit
  let I₀ := ProperArc.ofIoo 0 1 zero_lt_one
  have hI₀ : I₀.IsBounded := ProperArc.isBounded_ofIoo 0 1 _
  obtain ⟨V, hV, _⟩ := hcrit I₀ hI₀
  refine ⟨id, I₀, V, trivialCircleNet_isLocalisedIn_id I₀ hI₀,
    trivialCircleNet_isTransportable_id, Unitary.star_mul_self_of_mem hV, ?_, ?_⟩
  · intro J hJ a _
    have ha : a = a 1 • (1 : ℂ →L[ℂ] ℂ) := by
      ext
      simp
    rw [ha, hπ.map_smul J hJ (a 1) 1 (one_mem _), hπ.map_one, id_eq, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
  · intro C hC
    exact ⟨id, 1, trivialCircleNet_isLocalisedIn_id C hC, trivialCircleNet_isTransportable_id,
      by simp, by intros; simp⟩

end CftAnyons
