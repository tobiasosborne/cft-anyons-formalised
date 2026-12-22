/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExteriorComparison

/-!
# The code of the vacuum has the exterior comparison with itself

Module `exterior-example`. The identity operators are supported on any single bin, and one bin lies
compactly inside the complement of the given arc once the ring is fine enough. Their limit is the
identity, which intertwines every algebra and reaches every vector.
-/

@[expose] public section

open scoped InnerProductSpace Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The code of the vacuum has the exterior comparison with itself up to every length, by the
identity operators. `module: exterior-example.vacuum` -/
theorem CircleNet.hasExteriorComparison_vacuum (A : CircleNet H)
    {n : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop) {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T : ∀ k, H →L[ℂ] E k)
    (hT : ∀ ξ η, Tendsto (fun k ↦ ⟪T k η, T k ξ⟫_ℂ) atTop (𝓝 ⟪η, ξ⟫_ℂ)) (ℓ : ℝ) :
    A.HasExteriorComparison (fun _ a ↦ a) b T T ℓ := by
  intro I _
  have h : (Submodule.span ℂ {ζ : H | ∃ (W : H →L[ℂ] H) (ξ : H), IsExteriorLimit b T T I W ∧
      (∀ a ∈ A.algebras I, a ∘L W = W ∘L a) ∧ W ξ = ζ}) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun ξ ↦ Submodule.subset_span ⟨1, ξ, ?_, fun a _ ↦ rfl, rfl⟩
    refine ⟨fun _ ↦ 1, fun _ ↦ norm_id_le, ?_, fun ξ η ↦ hT ξ η⟩
    filter_upwards [exists_cellArc_compactlyInside I.compl hn] with k hk
    obtain ⟨j, r, hr, hrn, h⟩ := hk
    exact ⟨j, r, hr, hrn, h, IsBinSupportedOn.one⟩
  rw [h]
  exact dense_univ

end CftAnyons
