/- Goal G19, sectors of the line. Definitions and output types of the modules line-intertwiners,
sector-subobject and sector-conjugate, with `sorry` as every proof.
Not part of the library: nothing imports this file. It was checked on 2026-12-23 with
`cd lean && CFTAF_ORCH=1 scripts/lake.sh env lean ../briefs/g19-types.lean`.
Plan, state and next steps: audits/2026-12-23-sector-category-plan.md. -/
import CftAnyons.Defs.CompletelyRationalMobiusNet
import CftAnyons.Defs.LocalisedEndomorphism
import CftAnyons.Defs.ChargeCancellation
import CftAnyons.Defs.DiffeomorphismCovariantNet
open Set
namespace CftAnyons
namespace CircleNet
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T` intertwines `ρ` and `σ` on the line. -/
def IsIntertwiner (A : CircleNet H) (ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (T : H →L[ℂ] H) : Prop :=
  ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, T * ρ a = σ a * T

/-- Haag duality on the line. -/
class HasLineDuality (A : CircleNet H) : Prop where
  mem_of_commute : ∀ J : ProperArc, J.IsBounded → ∀ c : H →L[ℂ] H,
    (∀ M : ProperArc, M.IsBounded → Disjoint (M : Set (OnePoint ℝ)) J →
      ∀ b ∈ A.algebras M, Commute b c) → c ∈ A.algebras J

theorem IsHaagDual.hasLineDuality {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) : A.HasLineDuality := sorry

theorem IsIntertwiner.mem_algebras {A : CircleNet H} [A.HasLineDuality]
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {T : H →L[ℂ] H} (hT : A.IsIntertwiner ρ σ T) {I K J : ProperArc}
    (hρ : A.IsLocalisedIn ρ I) (hσ : A.IsLocalisedIn σ K) (hJ : J.IsBounded) (hI : I ≤ J)
    (hK : K ≤ J) : T ∈ A.algebras J := sorry

theorem IsStronglyAdditive.comp_comm_of_disjoint {A : CircleNet H} (hadd : A.IsStronglyAdditive)
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I K J : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (hσ : A.IsLocalisedIn σ K) (hd : Disjoint (I : Set (OnePoint ℝ)) K) (hJ : J.IsBounded)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras J) : ρ (σ a) = σ (ρ a) := sorry

theorem IsIrreducible.exists_eq_smul_one_of_isIntertwiner_id {A : CircleNet H} (hirr : A.IsIrreducible)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) {T : H →L[ℂ] H}
    (hT : A.IsIntertwiner id id T) : ∃ c : ℂ, T = c • 1 := sorry

theorem IsTransportable.of_isIntertwiner {A : CircleNet H} {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : A.IsTransportable ρ) {u : H →L[ℂ] H} (hu : u ∈ unitary (H →L[ℂ] H))
    (hi : A.IsIntertwiner ρ σ u) : A.IsTransportable σ := sorry


theorem IsTransportable.comp {A : CircleNet H} [A.HasLineDuality]
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I K : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (hσ : A.IsLocalisedIn σ K) (hρt : A.IsTransportable ρ) (hσt : A.IsTransportable σ) :
    A.IsTransportable (ρ ∘ σ) := sorry

/-! sector-subobject -/
theorem HasSplitProperty.exists_isometry_of_isStarProjection [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hs : A.HasSplitProperty) (hH : A.IsHaagDual)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) {I₀ I : ProperArc}
    (h : I₀.CompactlyInside I) {p : H →L[ℂ] H} (hp : IsStarProjection p) (hp₀ : p ≠ 0)
    (hpI : p ∈ A.algebras I₀) : ∃ w ∈ A.algebras I, star w * w = 1 ∧ w * star w = p := sorry

theorem IsTransportable.exists_subobject [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hs : A.HasSplitProperty) (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous)
    {η : (H →L[ℂ] H) → (H →L[ℂ] H)} (ht : A.IsTransportable η) {I₀ I : ProperArc}
    (hη : A.IsLocalisedIn η I₀) (hI : I.IsBounded) (h : I₀.CompactlyInside I)
    {p : H →L[ℂ] H} (hp : IsStarProjection p) (hp₀ : p ≠ 0) (hpη : A.IsIntertwiner η η p) :
    ∃ w ∈ A.algebras I, star w * w = 1 ∧ w * star w = p ∧
      A.IsLocalisedIn (fun a ↦ star w * η a * w) I ∧
      A.IsTransportable (fun a ↦ star w * η a * w) := sorry

/-! sector-conjugate -/
theorem IsTransportable.exists_conjugate_of_isometry {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous)
    {ρ η : (H →L[ℂ] H) → (H →L[ℂ] H)} {I K : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (ht : A.IsTransportable ρ) (hirr : ∀ T, A.IsIntertwiner ρ ρ T → ∃ c : ℂ, T = c • 1)
    (hη : A.IsLocalisedIn η K) (hηt : A.IsTransportable η) {T : H →L[ℂ] H} (hT : star T * T = 1)
    (hTi : A.IsIntertwiner id (ρ ∘ η) T) {C : ProperArc} (hC : C.IsBounded) :
    ∃ (σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (R R' : H →L[ℂ] H),
      A.IsLocalisedIn σ C ∧ A.IsTransportable σ ∧
      (∀ T, A.IsIntertwiner σ σ T → ∃ c : ℂ, T = c • 1) ∧
      A.IsIntertwiner id (σ ∘ ρ) R ∧ A.IsIntertwiner id (ρ ∘ σ) R' ∧
      star R' * ρ R = 1 ∧ star R * σ R' = 1 := sorry

theorem HasChargeCancellation.exists_conjugate {A : CircleNet H} (hc : A.HasChargeCancellation)
    (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous)
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I : ProperArc} (hρ : A.IsLocalisedIn ρ I)
    (ht : A.IsTransportable ρ) (hirr : ∀ T, A.IsIntertwiner ρ ρ T → ∃ c : ℂ, T = c • 1)
    {C : ProperArc} (hC : C.IsBounded) :
    ∃ (σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (R R' : H →L[ℂ] H),
      A.IsLocalisedIn σ C ∧ A.IsTransportable σ ∧
      (∀ T, A.IsIntertwiner σ σ T → ∃ c : ℂ, T = c • 1) ∧
      A.IsIntertwiner id (σ ∘ ρ) R ∧ A.IsIntertwiner id (ρ ∘ σ) R' ∧
      star R' * ρ R = 1 ∧ star R * σ R' = 1 := sorry

theorem _root_.CftAnyons.LocalMobiusNet.IsCompletelyRational.exists_conjugate
    [TopologicalSpace.SeparableSpace H] {A : LocalMobiusNet H} (hA : A.IsCompletelyRational)
    (hd : A.IsDiffeomorphismCovariant) {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I : ProperArc}
    (hρ : A.toCircleNet.IsLocalisedIn ρ I) (ht : A.toCircleNet.IsTransportable ρ)
    (hirr : ∀ T, A.toCircleNet.IsIntertwiner ρ ρ T → ∃ c : ℂ, T = c • 1)
    {C : ProperArc} (hC : C.IsBounded) :
    ∃ (σ : (H →L[ℂ] H) → (H →L[ℂ] H)) (R R' : H →L[ℂ] H),
      A.toCircleNet.IsLocalisedIn σ C ∧ A.toCircleNet.IsTransportable σ ∧
      (∀ T, A.toCircleNet.IsIntertwiner σ σ T → ∃ c : ℂ, T = c • 1) ∧
      A.toCircleNet.IsIntertwiner id (σ ∘ ρ) R ∧ A.toCircleNet.IsIntertwiner id (ρ ∘ σ) R' ∧
      star R' * ρ R = 1 ∧ star R * σ R' = 1 := sorry
end CircleNet
end CftAnyons
