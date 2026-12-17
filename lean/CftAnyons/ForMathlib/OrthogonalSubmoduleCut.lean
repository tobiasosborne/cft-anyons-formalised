/-
Copyright (c) 2026 Tobias J. Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias J. Osborne
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Isometries between subspaces in a common orthogonal window -/

@[expose] public section

open Module

namespace Submodule

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H]

private theorem finrank_cut (P E Z : Submodule 𝕜 H) (hPE : P ≤ Eᗮ)
    (hP : P ≤ Z) (hZ : Z ≤ P ⊔ E) :
    finrank 𝕜 Z = finrank 𝕜 P + finrank 𝕜 (Z.comap E.subtype) := by
  have he : P ⊔ E ⊓ Z = Z := by rw [← sup_inf_assoc_of_le E hP, inf_eq_right.mpr hZ]
  have hd : Disjoint P (E ⊓ Z) :=
    (orthogonal_disjoint E).symm.mono hPE inf_le_left
  have hr := finrank_sup_add_finrank_inf_eq P (E ⊓ Z)
  rw [he, hd.eq_bot, finrank_bot, add_zero, ← map_comap_subtype,
    finrank_map_subtype_eq] at hr
  exact hr

/-- Subspaces of equal dimension between `P` and `P ⊔ E`, with `P` orthogonal to `E`,
can be aligned by an isometry on `E`. Auxiliary to `module: banded-factorisation.two_layers`. -/
theorem exists_isometry_align_cut (P E F G : Submodule 𝕜 H) (hPE : P ≤ Eᗮ)
    (hPF : P ≤ F) (hF : F ≤ P ⊔ E) (hPG : P ≤ G) (hG : G ≤ P ⊔ E)
    (hdim : finrank 𝕜 F = finrank 𝕜 G) :
    ∃ V : E →ₗᵢ[𝕜] E,
      (∀ x : E, (x : H) ∈ G → (V x : H) ∈ F) ∧
      (∀ x : E, (x : H) ∈ Gᗮ → (V x : H) ∈ Fᗮ) := by
  let X := F.comap E.subtype
  let Y := G.comap E.subtype
  have hrX := finrank_cut P E F hPE hPF hF
  have hrY := finrank_cut P E G hPE hPG hG
  have heq : finrank 𝕜 X = finrank 𝕜 Y := by dsimp [X, Y]; omega
  let I : Y ≃ₗᵢ[𝕜] X :=
    (stdOrthonormalBasis 𝕜 Y).repr.trans
      ((stdOrthonormalBasis 𝕜 X).reindex (finCongr heq)).repr.symm
  let L : Y →ₗᵢ[𝕜] E := X.subtypeₗᵢ.comp I.toLinearIsometry
  refine ⟨L.extend, ?_, ?_⟩
  · intro x hx
    have H := L.extend_apply (⟨x, hx⟩ : Y)
    exact H.symm ▸ (I (⟨x, hx⟩ : Y)).property
  · intro x hx
    have hsplit : F = P ⊔ E ⊓ F := by
      rw [← sup_inf_assoc_of_le E hPF, inf_eq_right.mpr hF]
    rw [hsplit, ← inf_orthogonal, mem_inf]
    constructor
    · exact (mem_orthogonal _ _).mpr fun p hp =>
          inner_eq_zero_symm.mp ((mem_orthogonal _ _).mp (hPE hp) _ (L.extend x).property)
    · apply (mem_orthogonal _ _).mpr
      intro z hz
      let z' : X := ⟨⟨z, hz.1⟩, hz.2⟩
      let y : Y := I.symm z'
      have hy : L.extend (y : E) = (z' : E) := by
        rw [L.extend_apply]
        change (I (I.symm z') : E) = z'
        simp
      change inner 𝕜 (z' : E) (L.extend x) = 0
      rw [← hy, LinearIsometry.inner_map_map]
      exact (mem_orthogonal _ _).mp hx _ y.property

end Submodule
