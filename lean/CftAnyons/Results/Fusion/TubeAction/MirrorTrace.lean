/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BendMap
public import CftAnyons.Results.Fusion.SeamMove

/-!
# The mirror fusion trace

Part of the module `tube-action`. Let `X` be a simple object. An isometric fusion basis of `X ⟶ A`
is a finite family `γ` with `γ k ≫ (γ l)† = δ` that expands every morphism `X ⟶ A`. Up to the factor
`√(dim X)` it is an orthonormal basis for the trace form.

Fuse the strand `c` with the simple objects `S i` into `S j`. The sum over all isometric fusion
bases, with the weights `dᵢ / dⱼ`, closes the strand `c` on the right and leaves `S j` alone.

## Main results

* `CategoryTheory.sum_stdOrthonormalBasis_eq_smul_sum`: the sum of a sesquilinear map over an
  orthonormal basis, written with an isometric fusion basis.
* `CategoryTheory.sum_bendLeft_comp_dagger`: completeness of the bent fusion bases.
* `CategoryTheory.sum_mirror_fusion_trace`: the mirror fusion trace.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing Center
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Basis

variable {X A : C} (X' : C) [ExactPairing X X']

/-- The trace of a multiple of the identity. -/
theorem unitScalar_trace_smul_id (c : ℂ) :
    unitScalar (trace X X' (c • 𝟙 X)) = c * (objDim X X' : ℂ) := by
  rw [← traceForm_id]
  simp [traceForm, trace]

variable [Simple X]

/-- The sum of a sesquilinear map over the standard orthonormal basis of the trace form is its sum
over any isometric fusion basis, divided by the dimension. -/
theorem sum_stdOrthonormalBasis_eq_smul_sum {W : Type*} [AddCommGroup W] [Module ℂ W] {κ : Type*}
    [Fintype κ] [DecidableEq κ] (γ : κ → (X ⟶ A))
    (hγ : ∀ k l, γ k ≫ (γ l)† = if k = l then 𝟙 X else 0)
    (hγ' : ∀ x : X ⟶ A, ∑ k, (x ≫ (γ k)†) ≫ γ k = x)
    (Φ : HomSpace X X' A →ₗ⋆[ℂ] HomSpace X X' A →ₗ[ℂ] W) :
    ∑ k, Φ (stdOrthonormalBasis ℂ (HomSpace X X' A) k)
        (stdOrthonormalBasis ℂ (HomSpace X X' A) k) =
      (objDim X X' : ℂ)⁻¹ • ∑ k, Φ (γ k) (γ k) := by
  have hd := objDim_pos_of_simple (X := X) X'
  have hs₀ : ((√(objDim X X') : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have hs : ((√(objDim X X') : ℝ) : ℂ) * ((√(objDim X X') : ℝ) : ℂ) = objDim X X' := by
    exact_mod_cast Real.mul_self_sqrt hd.le
  obtain ⟨w, rfl, hw, hw'⟩ : ∃ w : κ → HomSpace X X' A, w = γ ∧
      (∀ k l, inner ℂ (w k) (w l) = if k = l then (objDim X X' : ℂ) else 0) ∧
      ∀ x, ∑ k, (inner ℂ (w k) x / (objDim X X' : ℂ)) • w k = x := by
    refine ⟨γ, rfl, fun k l ↦ ?_, fun x ↦ ?_⟩
    · change unitScalar (trace X X' (γ l ≫ (γ k)†)) = _
      rw [hγ]
      by_cases hkl : k = l
      · simpa [hkl] using unitScalar_trace_smul_id (X := X) X' 1
      · simp [hkl, Ne.symm hkl, trace]
    · refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (hγ' x)
      exact (((congrArg (· ≫ γ k) (comp_dagger_eq_smul_id X' (γ k) x)).trans
        (Linear.smul_comp _ _ _ _ _ _)).trans (congrArg _ (Category.id_comp _))).symm
  have hv : Orthonormal ℂ fun k ↦ ((√(objDim X X') : ℝ) : ℂ)⁻¹ • w k := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [inner_smul_left, inner_smul_right, hw, map_inv₀, Complex.conj_ofReal]
    split_ifs
    · rw [← hs]; field_simp
    · simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun k ↦ ((√(objDim X X') : ℝ) : ℂ)⁻¹ • w k) := by
    rintro x -
    rw [← hw' x]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    rw [← one_smul ℂ (w k), ← mul_inv_cancel₀ hs₀, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [(stdOrthonormalBasis ℂ (HomSpace X X' A)).sum_sesquilinear_eq (OrthonormalBasis.mk hv hsp) Φ,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [OrthonormalBasis.coe_mk]
  simp only [map_smulₛₗ, LinearMap.smul_apply, smul_smul, map_inv₀, Complex.conj_ofReal,
    RingHom.id_apply]
  rw [← mul_inv, hs]

end Basis

section Trace

variable {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)] {c c' : C} [ExactPairing c c']

section Bend

variable [IsStandard c c'] [∀ i, IsStandard (S i) (S' i)]

/-- Bending the strand `c` multiplies the inner product by a ratio of dimensions. -/
theorem dagger_bendLeft_comp_bendLeft (hS : ∀ i, Simple (S i)) {j l : Fin n}
    (g x : S j ⟶ c ⊗ S l) :
    (bendLeft c' g)† ≫ bendLeft c' x =
      (traceForm (S' j) g x / (objDim (S l) (S' l) : ℂ)) • 𝟙 (S l) := by
  have := hS l
  obtain ⟨b, hb⟩ := endomorphism_simple_eq_smul_id ℂ ((bendLeft c' g)† ≫ bendLeft c' x)
  have h : (objDim (S l) (S' l) : ℂ) ≠ 0 := by
    exact_mod_cast (objDim_pos_of_simple (X := S l) (S' l)).ne'
  have ht : trace (S l) (S' l) ((bendLeft c' g)† ≫ bendLeft c' x) =
      trace (S j) (S' j) (x ≫ g†) := by
    rw [← trace_comp_comm (X' := S' j) (Y' := S' l ⊗ c') x g†, trace_tensor]
    congr 1
    simp [bendLeft, monoidalComp]
  rw [traceForm, ← ht, ← hb, unitScalar_trace_smul_id, mul_div_cancel_right₀ _ h]

/-- **Completeness of the bent fusion bases.** Let `γ i` expand every morphism `S j ⟶ c ⊗ S i`. The
bent morphisms `c' ⊗ S j ⟶ S i` with the weights `dᵢ / dⱼ` are complete. -/
theorem sum_bendLeft_comp_dagger (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (j : Fin n) {K : Fin n → Type*}
    [∀ i, Fintype (K i)] (γ : ∀ i, K i → (S j ⟶ c ⊗ S i))
    (hγ : ∀ i (x : S j ⟶ c ⊗ S i), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x) :
    ∑ i, ∑ k, ((objDim (S i) (S' i) / objDim (S j) (S' j) : ℝ) : ℂ) •
      (bendLeft c' (γ i k) ≫ (bendLeft c' (γ i k))†) = 𝟙 (c' ⊗ S j) := by
  obtain ⟨m, l, β, -, -, hβ⟩ := exists_frame hS hall (c' ⊗ S j)
  refine eq_of_forall_comp_left hβ fun a ↦ ?_
  generalize l a = l, β a = x
  obtain ⟨g, hg⟩ : ∃ g : S j ⟶ c ⊗ S l, bendLeft c' g = x† := ⟨_, bendLeft_coevaluation c' _⟩
  obtain rfl : (bendLeft c' g)† = x := by rw [hg, DaggerCategory.dagger_dagger]
  have := hS j
  have hl : (objDim (S l) (S' l) : ℂ) ≠ 0 := by
    have := hS l
    exact_mod_cast (objDim_pos_of_simple (X := S l) (S' l)).ne'
  rw [Category.comp_id, Preadditive.comp_sum, Finset.sum_eq_single l]
  · have hg' : bendLeft c' g = ∑ k, (traceForm (S' j) (γ l k) g / (objDim (S j) (S' j) : ℂ)) •
        bendLeft c' (γ l k) := by
      conv_lhs => rw [← hγ l g]
      simp [comp_dagger_eq_smul_id (S' j), bendLeft, monoidalComp, whiskerLeft_sum,
        Preadditive.sum_comp]
    conv_rhs => rw [hg']
    rw [Preadditive.comp_sum, DaggerCategory.dagger_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, dagger_bendLeft_comp_bendLeft (S' := S') hS,
      Linear.smul_comp, Category.id_comp, smul_smul, DaggerLinear.dagger_smul, star_div₀,
      star_traceForm]
    congr 1
    simp only [RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_div]
    field_simp
  · intro i _ hi
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc,
      eq_zero_of_ne_label hS hinj hi.symm ((bendLeft c' g)† ≫ bendLeft c' (γ i k)),
      Limits.zero_comp, smul_zero]
  · simp

end Bend

/-- A fusion vertex and its adjoint round `m`, with the strand `c` bent down. -/
private theorem vertex_eq {a b W W' : C} (m : W ⊗ c ⟶ W' ⊗ c) (γ : a ⟶ c ⊗ b) :
    W ◁ γ ⊗≫ m ▷ b ⊗≫ W' ◁ γ† =
      (𝟙 _ ⊗≫ W ◁ η_ c c' ▷ a ⊗≫ m ▷ (c' ⊗ a)) ≫
        (W' ⊗ c) ◁ (bendLeft c' γ ≫ (bendLeft c' γ)†) ≫ (𝟙 _ ⊗≫ W' ◁ (η_ c c')† ▷ a ⊗≫ 𝟙 _) := by
  have h := coevaluation_bendLeft c' γ
  have h' : c ◁ (bendLeft c' γ)† ⊗≫ (η_ c c')† ▷ a ⊗≫ 𝟙 a = γ† := by
    conv_rhs => rw [← h]
    simp [monoidalComp]
  generalize (bendLeft c' γ)† = q at h' ⊢
  generalize bendLeft c' γ = p at h ⊢
  rw [← h', ← h]
  calc
    _ = 𝟙 _ ⊗≫ W ◁ η_ c c' ▷ a ⊗≫ ((W ⊗ c) ◁ p ≫ m ▷ b) ⊗≫ W' ◁ c ◁ q ⊗≫
          W' ◁ (η_ c c')† ▷ a ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- **The mirror fusion trace.** The strand `c` next to `S j` is resolved into the simple objects
`S i`, with the weights `dᵢ / dⱼ`. The sum is the right partial trace over `c`. -/
theorem sum_mirror_fusion_trace [IsStandard c c'] [∀ i, IsStandard (S i) (S' i)]
    (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) (j : Fin n) {K : Fin n → Type*}
    [∀ i, Fintype (K i)] (γ : ∀ i, K i → (S j ⟶ c ⊗ S i))
    (hγ : ∀ i (x : S j ⟶ c ⊗ S i), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x) {W W' : C}
    (m : W ⊗ c ⟶ W' ⊗ c) :
    ∑ i, ∑ k, ((objDim (S i) (S' i) / objDim (S j) (S' j) : ℝ) : ℂ) •
        (W ◁ γ i k ⊗≫ m ▷ S i ⊗≫ W' ◁ (γ i k)†) =
      (𝟙 W ⊗≫ W ◁ η_ c c' ⊗≫ m ▷ c' ⊗≫ W' ◁ (η_ c c')† ⊗≫ 𝟙 W') ▷ S j := by
  have h : (𝟙 W ⊗≫ W ◁ η_ c c' ⊗≫ m ▷ c' ⊗≫ W' ◁ (η_ c c')† ⊗≫ 𝟙 W') ▷ S j =
      (𝟙 _ ⊗≫ W ◁ η_ c c' ▷ S j ⊗≫ m ▷ (c' ⊗ S j)) ≫ (W' ⊗ c) ◁ 𝟙 (c' ⊗ S j) ≫
        (𝟙 _ ⊗≫ W' ◁ (η_ c c')† ▷ S j ⊗≫ 𝟙 _) := by
    rw [whiskerLeft_id, Category.id_comp]; monoidal
  rw [h, ← sum_bendLeft_comp_dagger (S' := S') (c' := c') hS hinj hall j γ hγ]
  simp only [vertex_eq (c' := c') m, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]

end Trace

end CategoryTheory
