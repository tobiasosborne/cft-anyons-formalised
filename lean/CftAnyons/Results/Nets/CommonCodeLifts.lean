/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.MovingSector
import CftAnyons.Results.Nets.CutCodeLifts
import CftAnyons.Results.Nets.MovingSector
import CftAnyons.Results.Nets.MovingVacuum

/-! # One choice of local lifts for the vacuum and every sector

The lifts of the observables of an arc to the words are built from the pasted representations at the
cuts. They act on every fibre as a pasted representation acts on the tensor power. By the
intertwining property the same lifts are exact on the code of the vacuum and on the code of every
moving sector over the same data. -/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

open scoped HilbertTensor InnerProduct
open HilbertTensorPow

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

/-- **Exact local lifts, without a source.** If `I` is compactly inside `K`, then at every late
stage there is a run of bins with its arc compactly inside `K` such that the observables of `I` lift
to operators supported on the run, with the same bound and compatible with adjoints. On the fibre of
every configuration in the support of the law the lift acts as a pasted representation at the cuts
acts on the whole tensor power. `module: common-code-lifts.pasted` -/
theorem exists_pasted_lifts (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive)
    {I K : ProperArc} (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n), (cellArc n r j hr hrn).CompactlyInside K ∧
        ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
          (b : HilbertBasis J ℂ H)
          (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
        ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
          IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
          ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
          ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
            cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
            ∃ (y : Fin (cutCount D.m k) → ℝ) (π : ProperArc → (H →L[ℂ] H) →
                (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k))),
              (∀ i, (y i : UnitAddCircle) = gridPoint (x i)) ∧
              IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
              A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (gridPoint (x i))) π ∧
              Λ a ∘L movingFibre D.rotation.onCircle b B x =
                movingFibre D.rotation.onCircle b B x ∘L π I a := by
  obtain ⟨k₀, hk₀⟩ := h.exists_run
  refine ⟨k₀, fun k hk n _ hnk ↦ ?_⟩
  obtain ⟨j, r, hr, hrn, hrun, hfar⟩ := hk₀ k hk hnk
  exact ⟨j, r, hr, hrn, hrun, fun b B ↦ D.exists_lifts_of_run hA hnk hfar b B⟩

/-- An operator that acts on every fibre as a pasted representation at the cuts is exact on the code
of every sector. -/
private theorem comp_cutCode_eq {D : MovingVacuumData A R} (hA : A.IsStronglyAdditive)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {ρ : ProperArc → (H →L[ℂ] H) → (L →L[ℂ] L)} (E : MovingSectorData D ρ) {k n g : ℕ} [NeZero n]
    {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
    (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) {T : 𝒟 →L[ℂ] 𝒟}
    {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I)
    (hT : ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
      ∃ (y : Fin (cutCount D.m k) → ℝ) (π : ProperArc → (H →L[ℂ] H) →
          (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k))),
        (∀ i, (y i : UnitAddCircle) = gridPoint (x i)) ∧
        IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
        A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (gridPoint (x i))) π ∧
        T ∘L movingFibre D.rotation.onCircle b B x =
          movingFibre D.rotation.onCircle b B x ∘L π I a) :
    T ∘L E.cutCode k b B = E.cutCode k b B ∘L ρ I a := by
  rw [MovingSectorData.cutCode, comp_finsetSum, finsetSum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [comp_smul, smul_comp]
  by_cases hx : cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) = 0
  · simp [hx]
  obtain ⟨y, π, hy, hc, hπ, h⟩ := hT x hx
  rw [← comp_assoc, h, comp_assoc, E.isNetIntertwiner k hA hx hy hc hπ I a ha, comp_assoc]

/-- **Common local lifts.** If `I` is compactly inside `K`, then at every late stage the observables
of `I` have lifts supported on a run of bins with its arc compactly inside `K`, with the same bound
and compatible with adjoints, which are exact on the code of the vacuum and on the code of every
moving sector over the same data. The stage depends on the data and the arcs only, and the lifts do
not depend on the sector. `module: common-code-lifts.exists` -/
theorem exists_common_lifts (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive)
    {I K : ProperArc} (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, (∀ a,
        (∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
          (cellArc n r j hr hrn).CompactlyInside K ∧
            IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a)) ∧
        ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
        Λ a ∘L D.cutCode k b B = D.cutCode k b B ∘L (a : H →L[ℂ] H)) ∧
        ∀ {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          {π : ProperArc → (H →L[ℂ] H) → (L →L[ℂ] L)} (E : MovingSectorData D π) (a : A.algebras I),
          Λ a ∘L E.cutCode k b B = E.cutCode k b B ∘L π I (a : H →L[ℂ] H) := by
  obtain ⟨k₀, hk₀⟩ := D.exists_pasted_lifts hA h
  refine ⟨k₀, fun k hk n _ hn g J 𝒟 _ _ _ b B ↦ ?_⟩
  obtain ⟨j, r, hr, hrn, hK, hΛ⟩ := hk₀ k hk hn
  obtain ⟨Λ, hΛ⟩ := hΛ b B
  refine ⟨Λ, fun a ↦ ⟨⟨j, r, hr, hrn, hK, (hΛ a).1⟩, (hΛ a).2.1, (hΛ a).2.2.1, ?_⟩,
    fun E a ↦ comp_cutCode_eq hA E b B a.2 (hΛ a).2.2.2⟩
  rw [← D.cutCode_vacuumSector]
  exact comp_cutCode_eq hA D.vacuumSector b B a.2 (hΛ a).2.2.2

end MovingVacuumData

end CftAnyons
