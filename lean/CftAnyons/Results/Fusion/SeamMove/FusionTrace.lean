/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SeamSpace
public import CftAnyons.ForMathlib.CategoryTheory.HalfBraidingUnit
public import CftAnyons.Results.Carrier.InducedHalfBraiding.Frames

/-!
# The fusion trace

Part of the module `seam-move`. Let `S i` represent the simple objects and let `γ` run over
isometric fusion bases `S j ⟶ S i ⊗ Y`. The sum over `i` and `γ`, with the weights `dᵢ / dⱼ`, of a
morphism `m : Y ⊗ W ⟶ Y ⊗ W'` next to `S i` between `γ` and its adjoint is the partial trace of `m`
over `Y` next to `S j`. The proof bends the strand `Y` of `γ` down and shows that the bent bases are
complete. For `m` the half-braiding of a puncture followed by `k`, the partial trace is the bend map
of `k`.

## Main results

* `CategoryTheory.comp_dagger_eq_smul_id`: the trace form on the morphisms out of a simple object.
* `CategoryTheory.exists_isometric_basis`: every object has an isometric basis.
* `CategoryTheory.sum_capRight_comp_dagger`: completeness of the bent fusion bases.
* `CategoryTheory.sum_fusion_trace`: the fusion trace.
* `CategoryTheory.Center.partialTrace_braid`: the partial trace that is the bend map.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

section Cap

variable {X A Y : C} (Y' : C) [ExactPairing Y Y']

/-- The morphism `(1 ⊗ R'_Y†) (g ⊗ 1)` from `X ⊗ Y'` to `A`: the strand `Y` of `g` is bent down on
the right. -/
private def capRight (g : X ⟶ A ⊗ Y) : X ⊗ Y' ⟶ A :=
  g ▷ Y' ⊗≫ A ◁ (η_ Y Y')† ⊗≫ 𝟙 A

variable [DaggerMonoidal C]

/-- The strand `Y` can be bent back up. -/
private theorem cup_capRight (g : X ⟶ A ⊗ Y) :
    𝟙 X ⊗≫ X ◁ (ε_ Y Y')† ⊗≫ capRight Y' g ▷ Y = g := by
  simpa [capRight, tensorRightHomEquiv, monoidalComp] using!
    (@tensorRightHomEquiv C _ _ X Y' Y A (ExactPairing.daggerSwap Y Y')).right_inv g

private theorem capRight_surjective :
    Function.Surjective (capRight Y' : (X ⟶ A ⊗ Y) → _) := by
  intro q
  refine ⟨𝟙 X ⊗≫ X ◁ (ε_ Y Y')† ⊗≫ q ▷ Y, ?_⟩
  simpa [capRight, tensorRightHomEquiv, monoidalComp] using!
    (@tensorRightHomEquiv C _ _ X Y' Y A (ExactPairing.daggerSwap Y Y')).left_inv q

private theorem dagger_capRight (g : X ⟶ A ⊗ Y) :
    (capRight Y' g)† = 𝟙 A ⊗≫ A ◁ η_ Y Y' ⊗≫ g† ▷ Y' := by
  simp [capRight, monoidalComp]

/-- The adjoint of `cup_capRight`. -/
private theorem dagger_capRight_cap (g : X ⟶ A ⊗ Y) :
    (capRight Y' g)† ▷ Y ⊗≫ X ◁ ε_ Y Y' ⊗≫ 𝟙 X = g† := by
  conv_rhs => rw [← cup_capRight Y' g]
  simp [monoidalComp]

end Cap

variable [Preadditive C] [Linear ℂ C] [IsUnitaryFusionCategory C]

section Simple

variable (X X' : C) [ExactPairing X X']

/-- The trace of the identity is the dimension. -/
theorem trace_id_eq_objDim : trace X X' (𝟙 X) = (objDim X X' : ℂ) • 𝟙 (𝟙_ C) := by
  have h : (objDim X X' : ℂ) = traceForm X' (𝟙 X) (𝟙 X) :=
    (Complex.nonneg_iff.1 (traceForm_self_nonneg X' (𝟙 X))).elim fun _ h ↦
      Complex.ext (by simp [objDim]) (by simpa using h)
  rw [h, traceForm, unitScalar_smul_id]
  simp

/-- The dimension of a simple object is positive. -/
theorem objDim_pos [Simple X] : 0 < objDim X X' := by
  obtain ⟨h₀, h₁⟩ := traceForm_pos X' (𝟙 X)
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 h₀
  refine lt_of_le_of_ne hr fun h ↦ id_ne_zero X (h₁.1 (Complex.ext h.symm hi.symm))

variable {X}

/-- The trace form on the morphisms out of a simple object: `x† y = (⟨x, y⟩ / d) 1`. -/
theorem comp_dagger_eq_smul_id [Simple X] {A : C} (x y : X ⟶ A) :
    y ≫ x† = (traceForm X' x y / objDim X X') • 𝟙 X := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (y ≫ x†)
  have hd : (objDim X X' : ℂ) ≠ 0 := by exact_mod_cast (objDim_pos X X').ne'
  have h : traceForm X' x y = c * objDim X X' := by
    have e : trace X X' (c • 𝟙 X) = c • trace X X' (𝟙 X) := by simp [trace]
    rw [traceForm, ← hc, e, trace_id_eq_objDim]
    simp
  rw [h, mul_div_cancel_right₀ _ hd, hc]

/-- The morphisms from a simple object to `A` have a basis of isometries with orthogonal ranges. -/
theorem exists_isometric_basis {X : C} (X' : C) [ExactPairing X X'] [Simple X] (A : C) :
    ∃ (m : ℕ) (γ : Fin m → (X ⟶ A)), (∀ k l, γ k ≫ (γ l)† = if k = l then 𝟙 X else 0) ∧
      ∀ x : X ⟶ A, ∑ k, (x ≫ (γ k)†) ≫ γ k = x := by
  let b := stdOrthonormalBasis ℂ (HomSpace X X' A)
  let e (k) : X ⟶ A := b k
  have hd := objDim_pos X X'
  have hd' : (objDim X X' : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hs : ((√(objDim X X') : ℝ) : ℂ) * (√(objDim X X') : ℝ) = objDim X X' := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd.le]
  have he (k l) : traceForm X' (e k) (e l) = if k = l then 1 else 0 := b.inner_eq_ite k l
  have hx (x : X ⟶ A) : ∑ k, traceForm X' (e k) x • e k = x :=
    b.sum_repr' (x : HomSpace X X' A)
  refine ⟨_, fun k ↦ ((√(objDim X X') : ℝ) : ℂ) • e k, fun k l ↦ ?_, fun x ↦ ?_⟩
  · simp only [DaggerLinear.dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_eq_smul_id X' (e l) (e k), he, Complex.star_def, Complex.conj_ofReal]
    by_cases h : k = l
    · rw [ite_eq_left h, ite_eq_left h.symm, ← mul_assoc, hs, mul_one_div_cancel hd', one_smul]
    · simp [h, Ne.symm h]
  · conv_rhs => rw [← hx x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [DaggerLinear.dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      comp_dagger_eq_smul_id X' (e k) x, Category.id_comp, Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [← mul_assoc, hs, mul_div_cancel₀ _ hd']

end Simple

/-- Bending the strand `Y` preserves the trace. -/
private theorem trace_dagger_capRight_comp {X X' A A' Y : C} (Y' : C) [ExactPairing X X']
    [ExactPairing A A'] [ExactPairing Y Y'] [IsStandard X X'] [IsStandard A A'] [IsStandard Y Y']
    (γ g : X ⟶ A ⊗ Y) :
    trace A A' ((capRight Y' g)† ≫ capRight Y' γ) = trace X X' (γ ≫ g†) := by
  rw [← trace_comp_comm (Y' := Y' ⊗ A') γ g†, trace_tensor', dagger_capRight, capRight]
  congr 1
  monoidal

private theorem capRight_sum_smul {X A Y : C} (Y' : C) [ExactPairing Y Y'] {K : Type*} [Fintype K]
    (s : K → ℂ) (γ : K → (X ⟶ A ⊗ Y)) :
    capRight Y' (∑ k, s k • γ k) = ∑ k, s k • capRight Y' (γ k) := by
  simp [capRight, monoidalComp, sum_whiskerRight, Preadditive.sum_comp]

variable {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))
  {Y : C} (Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
  (j : Fin n) {K : Fin n → Type} [∀ i, Fintype (K i)] (γ : ∀ i, K i → (S j ⟶ S i ⊗ Y))
  (hγ : ∀ i (x : S j ⟶ S i ⊗ Y), ∑ k, (x ≫ (γ i k)†) ≫ γ i k = x)

include hS hinj hall hγ

/-- **Completeness of the bent fusion bases.** The morphisms `S j ⊗ Y' ⟶ S i` that arise from the
fusion bases by bending the strand `Y` are complete with the weights `dᵢ / dⱼ`. -/
private theorem sum_capRight_comp_dagger :
    ∑ i, ∑ k, ((objDim (S i) (S' i) / objDim (S j) (S' j) : ℝ) : ℂ) •
      (capRight Y' (γ i k) ≫ (capRight Y' (γ i k))†) = 𝟙 (S j ⊗ Y') := by
  obtain ⟨m, c, β, -, -, hβ⟩ := exists_frame hS hall (S j ⊗ Y')
  refine eq_of_forall_comp_left hβ fun a ↦ ?_
  generalize c a = l, β a = x
  obtain ⟨g, hg⟩ := capRight_surjective (A := S l) (Y := Y) Y' x†
  obtain rfl : (capRight Y' g)† = x := by rw [hg, DaggerCategory.dagger_dagger]
  have := hS j
  have := hS l
  have hj : (objDim (S j) (S' j) : ℂ) ≠ 0 := by exact_mod_cast (objDim_pos (S j) (S' j)).ne'
  choose s hs using fun k ↦ endomorphism_simple_eq_smul_id ℂ (g ≫ (γ l k)†)
  choose t ht using fun k ↦
    endomorphism_simple_eq_smul_id ℂ ((capRight Y' g)† ≫ capRight Y' (γ l k))
  have hst (k : K l) : t k * objDim (S l) (S' l) = star (s k) * objDim (S j) (S' j) := by
    have h := trace_dagger_capRight_comp (X' := S' j) (A' := S' l) Y' (γ l k) g
    have h' : γ l k ≫ g† = star (s k) • 𝟙 (S j) := by
      have := congrArg DaggerCategory.dagger (hs k)
      simpa using this.symm
    have e {X X' : C} [ExactPairing X X'] (r : ℂ) :
        trace X X' (r • 𝟙 X) = (r * objDim X X') • 𝟙 (𝟙_ C) := by
      rw [mul_smul, ← trace_id_eq_objDim]; simp [trace]
    rw [h', ← ht k, e, e] at h
    simpa using congrArg unitScalar h
  have hx : ∑ k, star (s k) • (capRight Y' (γ l k))† = (capRight Y' g)† := by
    conv_rhs => rw [← hγ l g]
    simp only [← hs, Linear.smul_comp, Category.id_comp, capRight_sum_smul,
      DaggerCategory.dagger_sum, DaggerLinear.dagger_smul]
  simp only [Preadditive.comp_sum, Linear.comp_smul, Category.comp_id]
  rw [Finset.sum_eq_single l]
  · conv_rhs => rw [← hx]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Category.assoc, ← ht k, Linear.smul_comp, Category.id_comp, smul_smul]
    congr 1
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hj, mul_comm, hst k]
  · intro i _ hi
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Category.assoc, eq_zero_of_ne_label hS hinj hi.symm
      ((capRight Y' g)† ≫ capRight Y' (γ i k)), Limits.zero_comp, smul_zero]
  · simp

/-- **The fusion trace.** The sum over the simple objects and isometric fusion bases, with the
weights `dᵢ / dⱼ`, closes the strand `Y` of `m` to its partial trace. -/
theorem sum_fusion_trace {W W' : C} (m : Y ⊗ W ⟶ Y ⊗ W') :
    ∑ i, ∑ k, ((objDim (S i) (S' i) / objDim (S j) (S' j) : ℝ) : ℂ) •
      (γ i k ▷ W ⊗≫ S i ◁ m ⊗≫ (γ i k)† ▷ W') =
      S j ◁ (𝟙 W ⊗≫ (ε_ Y Y')† ▷ W ⊗≫ Y' ◁ m ⊗≫ ε_ Y Y' ▷ W' ⊗≫ 𝟙 W') := by
  let F (p : S j ⊗ Y' ⟶ S j ⊗ Y') : S j ⊗ W ⟶ S j ⊗ W' :=
    𝟙 _ ⊗≫ S j ◁ (ε_ Y Y')† ▷ W ⊗≫ (S j ⊗ Y') ◁ m ⊗≫ p ▷ (Y ⊗ W') ⊗≫ S j ◁ ε_ Y Y' ▷ W' ⊗≫ 𝟙 _
  have hF (i) (k : K i) : γ i k ▷ W ⊗≫ S i ◁ m ⊗≫ (γ i k)† ▷ W' =
      F (capRight Y' (γ i k) ≫ (capRight Y' (γ i k))†) := by
    calc
      _ = (𝟙 _ ⊗≫ S j ◁ (ε_ Y Y')† ⊗≫ capRight Y' (γ i k) ▷ Y) ▷ W ⊗≫ S i ◁ m ⊗≫
            ((capRight Y' (γ i k))† ▷ Y ⊗≫ S j ◁ ε_ Y Y' ⊗≫ 𝟙 _) ▷ W' := by
        rw [cup_capRight, dagger_capRight_cap]
      _ = 𝟙 _ ⊗≫ S j ◁ (ε_ Y Y')† ▷ W ⊗≫ (capRight Y' (γ i k) ▷ (Y ⊗ W) ≫ S i ◁ m) ⊗≫
            (capRight Y' (γ i k))† ▷ (Y ⊗ W') ⊗≫ S j ◁ ε_ Y Y' ▷ W' ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [F]; monoidal
  have hsum : ∑ i, ∑ k, ((objDim (S i) (S' i) / objDim (S j) (S' j) : ℝ) : ℂ) •
      F (capRight Y' (γ i k) ≫ (capRight Y' (γ i k))†) = F (𝟙 _) := by
    rw [← sum_capRight_comp_dagger (S' := S') hS hinj hall Y' j γ hγ]
    simp only [F, monoidalComp, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  simp only [hF, hsum, F]
  monoidal

end CategoryTheory

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The partial trace over `Y` of the inverse half-braiding of the puncture followed by `k` is the
bend map of `k`. -/
theorem partialTrace_braid (z : Center C) (Y Y' V : C) [ExactPairing Y Y'] (k : z.1 ⟶ Y ⊗ V) :
    𝟙 z.1 ⊗≫ (ε_ Y Y')† ▷ z.1 ⊗≫ Y' ◁ ((z.2.β Y).inv ≫ k ▷ Y ≫ (α_ Y V Y).hom) ⊗≫
      ε_ Y Y' ▷ (V ⊗ Y) ⊗≫ 𝟙 (V ⊗ Y) = bend ℂ z Y Y' V k := by
  have h : (λ_ z.1).inv ≫ (ε_ Y Y')† ▷ z.1 = (ρ_ z.1).inv ≫ z.1 ◁ (ε_ Y Y')† ≫
      (α_ _ _ _).inv ≫ (z.2.β Y').hom ▷ Y ≫ (α_ _ _ _).hom ≫ Y' ◁ (z.2.β Y).hom ≫
        (α_ _ _ _).inv := by
    rw [← HalfBraiding.monoidal, z.2.naturality, HalfBraiding.β_tensorUnit_hom]
    simp
  calc
    _ = ((λ_ z.1).inv ≫ (ε_ Y Y')† ▷ z.1) ⊗≫ Y' ◁ (z.2.β Y).inv ⊗≫ Y' ◁ k ▷ Y ⊗≫
          ε_ Y Y' ▷ (V ⊗ Y) ⊗≫ 𝟙 (V ⊗ Y) := by monoidal
    _ = 𝟙 _ ⊗≫ z.1 ◁ (ε_ Y Y')† ⊗≫ (z.2.β Y').hom ▷ Y ⊗≫
          Y' ◁ ((z.2.β Y).hom ≫ (z.2.β Y).inv) ⊗≫ Y' ◁ k ▷ Y ⊗≫
          ε_ Y Y' ▷ (V ⊗ Y) ⊗≫ 𝟙 (V ⊗ Y) := by rw [h]; monoidal
    _ = _ := by rw [Iso.hom_inv_id, bend_apply]; monoidal

end CategoryTheory.Center
