/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SeamSpace
public import CftAnyons.Results.Carrier.CentreAveraging
public import CftAnyons.Results.Fusion.CentreFusion

/-!
# The centre average round the simple objects

Part of the module `seam-path-unitary`. The centre average of the probe on the sum of the duals
`S' i` carries a morphism round the simple objects `S i`, with the weights `dᵢ / ∑ⱼ dⱼ²`. Between
simple objects of the unitary centre it is the trace or zero.

## Main results

* `CategoryTheory.trace_id`: the trace of the identity is the dimension.
* `CategoryTheory.objDim_pos`: the dimension of a nonzero object is positive.
* `CategoryTheory.Center.exists_centreAverage_eq`: the centre average of the probe on the sum of the
  duals.
* `CategoryTheory.Center.sum_slab_eq_zero`, `CategoryTheory.Center.sum_slab_self`: the average
  between simple objects of the unitary centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Dimension

variable (X X' : C) [ExactPairing X X']

/-- The trace form of the identity is the dimension. -/
theorem traceForm_id : traceForm X' (𝟙 X) (𝟙 X) = (objDim X X' : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.1 (traceForm_self_nonneg X' (𝟙 X))).2.symm

/-- The trace of the identity is the dimension. -/
theorem trace_id : trace X X' (𝟙 X) = (objDim X X' : ℂ) • 𝟙 (𝟙_ C) := by
  rw [← traceForm_id, traceForm, DaggerCategory.dagger_id, Category.comp_id, unitScalar_smul_id]

/-- The dimension of a nonzero object is positive. -/
theorem objDim_pos {X : C} (X' : C) [ExactPairing X X'] (h : 𝟙 X ≠ 0) : 0 < objDim X X' := by
  refine (Complex.nonneg_iff.1 (traceForm_self_nonneg X' (𝟙 X))).1.lt_of_ne fun h₀ ↦ h ?_
  rw [← traceForm_self_eq_zero_iff X', traceForm_id, objDim, ← h₀, Complex.ofReal_zero]

end Dimension

namespace Center

variable {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)]
  (hS : ∀ i, Simple (S i)) (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
  (hall : ∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i))

include hS hall in
omit [∀ i, IsStandard (S i) (S' i)] in
/-- The sum of the squared dimensions of the simple objects is positive. -/
theorem sum_objDim_sq_pos : 0 < ∑ i, objDim (S i) (S' i) ^ 2 := by
  obtain ⟨i₀, -⟩ := hall (𝟙_ C) inferInstance
  exact Finset.sum_pos (fun i _ ↦ pow_pos (objDim_pos (S' i) (have := hS i; id_ne_zero _)) 2)
    ⟨i₀, Finset.mem_univ _⟩

include hS hinj hall in
/-- The centre average of the probe on the sum of the duals `S' i` carries a morphism round the
simple objects `S i`, with the weights `dᵢ / ∑ⱼ dⱼ²`. -/
theorem exists_centreAverage_eq :
    ∃ (c c' : C) (_ : ExactPairing c c') (_ : IsStandard c c') (κ : c ⟶ c),
      IsDimensionWeightedProbe c c' κ ∧
      ∀ (z q : Center C) (_ : z.2.IsUnitary) (g : z.1 ⟶ q.1), centreAverage z q c c' κ g =
        ∑ i, ((objDim (S i) (S' i) / ∑ j, objDim (S j) (S' j) ^ 2 : ℝ) : ℂ) • (ρ_ _).inv ≫
          slab g (η_ (S i) (S' i)) (η_ (S i) (S' i))† ≫ (ρ_ _).hom := by
  obtain ⟨hT, hTinj, hTall⟩ := dual_representatives (S' := S') hS hinj hall
  obtain ⟨c, v, hv, hv', hv₁⟩ := exists_orthogonal_biproduct n S'
  obtain ⟨c', p, hp⟩ := hasStandardDuals C c
  let (i : Fin n) : ExactPairing (S' i) (S i) := daggerSwap (S i) (S' i)
  have (i : Fin n) : IsStandard (S' i) (S i) := isStandard_daggerSwap (S i) (S' i)
  have hη (i : Fin n) : ε_ (S' i) (S i) = (η_ (S i) (S' i))† := rfl
  have hsq (i : Fin n) : ((v i)† ≫ v i) ≫ (v i)† ≫ v i = (v i)† ≫ v i := by
    simp [reassoc_of% hv i]
  have hd (i : Fin n) : (traceForm c' ((v i)† ≫ v i) ((v i)† ≫ v i)).re =
      objDim (S i) (S' i) := by
    have h : trace c c' ((v i)† ≫ v i) = (objDim (S i) (S' i) : ℂ) • 𝟙 (𝟙_ C) := by
      rw [trace_comp_comm (X' := S i), hv i, ← trace_id, IsStandard.trace_eq (X := S i), trace, hη]
      simp
    have h' : ((v i)† ≫ v i) ≫ ((v i)† ≫ v i)† = (v i)† ≫ v i := by simp [reassoc_of% hv i]
    rw [traceForm, h', h, map_smul, unitScalar_id, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hpos := sum_objDim_sq_pos S S' hS hall
  let w (i : Fin n) : ℝ := objDim (S i) (S' i) / ∑ j, objDim (S j) (S' j) ^ 2
  have hw (i : Fin n) : 0 ≤ w i :=
    div_nonneg (objDim_pos (S' i) (have := hS i; id_ne_zero _)).le hpos.le
  let κ : c ⟶ c := ∑ i, ((√(w i) : ℝ) : ℂ) • ((v i)† ≫ v i)
  refine ⟨c, c', p, hp, κ, ⟨n, S', v, hT, hTinj, hTall, hv, hv', hv₁, ?_⟩, fun z q hz g ↦ ?_⟩
  · simp only [hd, κ, w]
  · have hκ : κ† = κ := by simp [κ, -Complex.coe_smul]
    have hκ₂ : κ ≫ κ = ∑ i, (w i : ℂ) • (v i)† ≫ v i := by
      simp only [κ, Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [Linear.smul_comp, Linear.comp_smul, hsq, smul_smul, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hw i)]
      · intro j _ hj
        simp [reassoc_of% hv' j i hj, -Complex.coe_smul]
      · simp
    rw [centreAverage_eq_sum (S := S') (S' := S) hz hκ hv hκ₂]
    simp only [hη, DaggerCategory.dagger_dagger, w]

variable {z q : (Center.isUnitary C).FullSubcategory}

omit [∀ i, ExactPairing (S i) (S' i)] [∀ i, IsStandard (S i) (S' i)] in
/-- The object of the category under a simple object of the unitary centre is not zero. -/
theorem id_ne_zero_of_simple (hz : Simple z) : 𝟙 z.obj.1 ≠ 0 := fun h ↦
  (((exists_simple_objects C).2.2 z).1 hz).1 (ObjectProperty.hom_ext _ (Center.ext _ _ h))

include hS hinj hall in
/-- The average of a morphism between simple objects of the unitary centre that are not isomorphic
is zero. -/
theorem sum_slab_eq_zero (hz : Simple z) (hq : Simple q) (h : ¬ Nonempty (z ≅ q))
    (g : z.obj.1 ⟶ q.obj.1) :
    ∑ i, ((objDim (S i) (S' i) / ∑ j, objDim (S j) (S' j) ^ 2 : ℝ) : ℂ) • (ρ_ _).inv ≫
      slab g (η_ (S i) (S' i)) (η_ (S i) (S' i))† ≫ (ρ_ _).hom = 0 := by
  obtain ⟨c, c', _, _, κ, hκ, hP⟩ := exists_centreAverage_eq S S' hS hinj hall
  rw [← hP z.obj q.obj z.property]
  obtain ⟨f, hf⟩ := (centreAverage_projection z.obj q.obj z.property q.property c c' hκ).1 g
  have := Center.isUnitaryFusionCategory C
  have h₀ : (ObjectProperty.homMk f : z ⟶ q) = 0 := by
    by_contra h₁
    have := isIso_of_hom_simple h₁
    exact h ⟨asIso (ObjectProperty.homMk f : z ⟶ q)⟩
  rw [← hf]
  exact congrArg (fun k : z ⟶ q ↦ k.hom.f) h₀

include hS hinj hall in
/-- The average of an endomorphism `g` of a simple object `z` of the unitary centre is its trace
divided by the dimension of `z`. -/
theorem sum_slab_self (hz : Simple z) (z' : C) [ExactPairing z.obj.1 z'] [IsStandard z.obj.1 z']
    (g : z.obj.1 ⟶ z.obj.1) :
    ∑ i, ((objDim (S i) (S' i) / ∑ j, objDim (S j) (S' j) ^ 2 : ℝ) : ℂ) • (ρ_ _).inv ≫
      slab (z := z.obj) (q := z.obj) g (η_ (S i) (S' i)) (η_ (S i) (S' i))† ≫ (ρ_ _).hom =
        ((objDim z.obj.1 z' : ℂ)⁻¹ * traceForm z' (𝟙 _) g) • 𝟙 z.obj.1 := by
  obtain ⟨c, c', _, _, κ, hκ, hP⟩ := exists_centreAverage_eq S S' hS hinj hall
  rw [← hP z.obj z.obj z.property]
  obtain ⟨hmem, hfix, hadj⟩ :=
    centreAverage_projection z.obj z.obj z.property z.property c c' hκ
  obtain ⟨f, hf⟩ := hmem g
  obtain ⟨s, hs⟩ := (((exists_simple_objects C).2.2 z).1 hz).2 (ObjectProperty.homMk f)
  replace hs : f.f = s • 𝟙 z.obj.1 := congrArg (fun k : z ⟶ z ↦ k.hom.f) hs
  have hd : (objDim z.obj.1 z' : ℂ) ≠ 0 := by
    exact_mod_cast (objDim_pos z' (id_ne_zero_of_simple hz)).ne'
  have key := hadj z' (𝟙 z.obj.1) g
  rw [show centreAverage z.obj z.obj c c' κ (𝟙 z.obj.1) = 𝟙 z.obj.1 from hfix (𝟙 z.obj), ← hf, hs]
    at key
  have hr : traceForm z' (𝟙 z.obj.1) (s • 𝟙 z.obj.1) = s * objDim z.obj.1 z' := by
    rw [← traceForm_id]; simp [traceForm, trace]
  rw [← hf, hs, key, hr, mul_comm s, inv_mul_cancel_left₀ hd]

end Center

end CategoryTheory
