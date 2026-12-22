/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CutCode
public import CftAnyons.Results.Nets.CutCodeLifts.Pasted
import CftAnyons.Results.Nets.MovingVacuum

/-! # Exact local lifts of the local observables to the code of the cuts

An observable of an arc `I` acts on the moving vacuum of a configuration through the pasted
representation. Only the slots of the labels near `I` take part, and only their places matter. So
the observables of `I` lift to operators on the words over a run of bins around `I`, exactly and for
all configurations at once. The run and the stage from which this holds depend on the data of the
moving vacuum and the arcs only. -/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

open scoped HilbertTensor InnerProduct
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)

/-- **Exact local lifts.** If `I` is compactly inside `K`, then at every late stage there is a run
of bins with its arc compactly inside `K` such that the observables of `I` lift to operators
supported on the run, with the same bound, compatible with adjoints, and exact on every
configuration in the support of the law of the cuts. The stage and the run depend on the data and
the arcs only, not on the grid, the bases or the observable. `module: cut-code-lifts.exists` -/
theorem exists_cutCode_lifts (hA : A.IsStronglyAdditive) {I K : ProperArc}
    (h : I.CompactlyInside K) :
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
              Λ a ∘L (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) =
              (movingFibre D.rotation.onCircle b B x ∘L
                (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap) ∘L
                  (a : H →L[ℂ] H) := by
  obtain ⟨k₀, hk₀⟩ := h.exists_run
  refine ⟨k₀, fun k hk n _ hnk ↦ ?_⟩
  obtain ⟨j, r, hr, hrn, hrun, hfar⟩ := hk₀ k hk hnk
  refine ⟨j, r, hr, hrn, hrun, fun b B ↦ ?_⟩
  obtain ⟨Λ, hΛ⟩ := D.exists_lifts_of_run hA hnk hfar b B
  refine ⟨Λ, fun a ↦ ⟨(hΛ a).1, (hΛ a).2.1, (hΛ a).2.2.1, fun x hx ↦ ?_⟩⟩
  obtain ⟨y, π, hy, hc, hπ, h⟩ := (hΛ a).2.2.2 x hx
  rw [← comp_assoc, h, comp_assoc, (D.isVacuumIntertwiner hA k hx hy hc).2 π hπ I a a.2, comp_assoc]

end MovingVacuumData

end CftAnyons
