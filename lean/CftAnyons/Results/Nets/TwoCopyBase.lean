/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.CircleDilations
import CftAnyons.Results.Nets.TwoCopyTransition

/-!
# A two-copy transition at the reference arcs

The construction of a two-copy transition from two extension diffeomorphisms, at centre `0` and
radius `1 / 128`.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

private theorem ofTurnIoo_congr {a b a' b' : ℝ} {h₁ : a < b} {h₂ : b < a + 1} (ha : a = a')
    (hb : b = b') : ProperArc.ofTurnIoo a b h₁ h₂ =
      ProperArc.ofTurnIoo a' b' (ha ▸ hb ▸ h₁) (ha ▸ hb ▸ h₂) := by
  subst ha hb
  rfl

private theorem disjoint_closure_ofTurnIoo {a b c : ℝ} (hab : a < b) (hb : b < a + 1) (hbc : b < c)
    (hc : c < b + 1) (hca : c = a + 1) :
    Disjoint (closure (ProperArc.ofTurnIoo a b hab hb : Set (OnePoint ℝ)))
      (ProperArc.ofTurnIoo b c hbc hc) := by
  subst hca
  rw [← ProperArc.compl_ofTurnIoo hab hb, ProperArc.coe_compl, interior_compl]
  exact disjoint_compl_right

private theorem ofTurnIoo_le {a b c d : ℝ} {h₁ : a < b} {h₂ : b < a + 1} {h₃ : c < d}
    {h₄ : d < c + 1} (hca : c ≤ a) (hbd : b ≤ d) :
    ProperArc.ofTurnIoo a b h₁ h₂ ≤ ProperArc.ofTurnIoo c d h₃ h₄ :=
  image_mono (Ioo_subset_Ioo hca hbd)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A Haag dual, spatially split net with projective local implementers and tensor commutation at
the arc of radius `1 / 128` has a two-copy transition at centre `0` and this radius.
`module: two-copy-base.base` -/
theorem exists_twoCopyTransition (A : CircleNet H) (hHD : A.IsHaagDual) (hS : A.HasSpatialSplit)
    (hT : A.HasTomitaAt (.ofTurnIoo (-(1 / 128)) (1 / 128) (by norm_num) (by norm_num)))
    (U : circleDiffeoGroup → unitary (H →L[ℂ] H)) (hU : LocalImplementers A circleDiffeoGroup U) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, A.IsTwoCopyTransition 0 (1 / 128) (by norm_num) (by norm_num) W := by
  obtain ⟨g₁, h₁, hB₁⟩ := exists_circleDiffeo_left_extension
  obtain ⟨g₂, h₂, hB₂⟩ := exists_circleDiffeo_right_extension
  -- the arc complementary to `K₁` contains `J` and the closure of `K₂`
  have hK₁ := disjoint_closure_ofTurnIoo (a := -(1 / 4)) (b := -(1 / 128)) (c := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ := disjoint_closure_ofTurnIoo (a := -(1 / 128)) (b := 1 / 128) (c := 127 / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨W, hl, hr, hm⟩ := exists_twoCopy_of_extensions A hHD hS U hU _ _ _
    (.ofTurnIoo (-(1 / 8)) (-(1 / 128)) (by norm_num) (by norm_num))
    (.ofTurnIoo (1 / 128) (1 / 8) (by norm_num) (by norm_num)) _ _ hT
    (hK₁.mono_right (by
      rw [ProperArc.closure_ofTurnIoo, ProperArc.coe_ofTurnIoo]
      exact image_mono (Icc_subset_Ioo (by norm_num) (by norm_num))))
    ((hK₁.mono subset_closure (ofTurnIoo_le le_rfl (by norm_num))).symm)
    (hJ.mono subset_closure (ofTurnIoo_le le_rfl (by norm_num)))
    (ofTurnIoo_le (by norm_num) le_rfl) (ofTurnIoo_le le_rfl (by norm_num)) g₁ g₂ h₁ h₂ hB₁ hB₂
    ((disjoint_closure_ofTurnIoo _ _ _ _ (by norm_num)).mono_left subset_closure).symm
    ((disjoint_closure_ofTurnIoo _ _ _ _ (by norm_num)).mono_left subset_closure)
  refine ⟨W, fun a ha ↦ hl a ?_, fun a ha ↦ hr a ?_, fun a ha ↦ ?_⟩
  · rwa [ofTurnIoo_congr (zero_sub _) (zero_sub _)] at ha
  · rwa [ofTurnIoo_congr (zero_add _) (zero_add _)] at ha
  · rw [ofTurnIoo_congr (zero_sub _) (zero_add _)] at ha ⊢
    exact hm a ha

end CftAnyons
