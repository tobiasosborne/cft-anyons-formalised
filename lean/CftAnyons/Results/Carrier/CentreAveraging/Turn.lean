/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentreProbe
public import CftAnyons.ForMathlib.CategoryTheory.CenterCarry
public import CftAnyons.Results.Carrier.InducedHalfBraiding
public import CftAnyons.Results.Fusion.BendUnitary

/-!
# The return map and the centre average as sums over the simple objects

Part of the module `centre-averaging`. The return map of the probe carries a morphism round the
dual `c'` of the probe. So the centre average is a weighted sum over the simple objects `S i` of
the morphism carried round their duals.

## Main results

* `CategoryTheory.IsDimensionWeightedProbe.exists_weights`: the weights of a dimension-weighted
  probe in terms of the norms of standard evaluations.
* `CategoryTheory.Center.probeReturn_apply`: the return map in terms of the carried morphism.
* `CategoryTheory.Center.centreAverage_eq_sum`: the centre average as a sum over simple objects.
* `CategoryTheory.Center.traceForm_slab`: the inner product of a carried morphism with a morphism of
  the centre.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A dimension-weighted probe `κ` is self-adjoint. Its square is the sum of the projections `p i`
onto the simple summands `S i` with the weights `r i ^ 2 / ∑ j, r j ^ 4`, where `r i ^ 2` is the
trace of `p i` and the squared norm of the evaluation and of the coevaluation of a standard pairing
of `S i`. -/
theorem IsDimensionWeightedProbe.exists_weights {c c' : C} [ExactPairing c c'] [IsStandard c c']
    {κ : c ⟶ c} (hκ : IsDimensionWeightedProbe c c' κ) :
    ∃ (n : ℕ) (S S' : Fin n → C) (p : ∀ i, ExactPairing (S i) (S' i)) (v : ∀ i, S i ⟶ c)
      (r : Fin n → ℝ) (d : ℝ), (∀ i, @IsStandard C _ _ _ (S i) (S' i) (p i)) ∧
      (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      (∀ s : C, Simple s → ∃ i, Nonempty (s ≅ S i)) ∧ (∀ i, v i ≫ (v i)† = 𝟙 _) ∧
      (∀ i, 0 < r i) ∧ d ≠ 0 ∧ ∑ i, r i ^ 4 = d ∧
      (∀ i, (ε_ (S i) (S' i))† ≫ ε_ (S i) (S' i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) ∧
      (∀ i, η_ (S i) (S' i) ≫ (η_ (S i) (S' i))† = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) ∧
      (∀ i, trace c c' ((v i)† ≫ v i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C)) ∧
      κ† = κ ∧ κ ≫ κ = ∑ i, ((r i : ℂ) ^ 2 / d) • (v i)† ≫ v i := by
  obtain ⟨n, S, v, hS, hinj, hall, hv, hv', hv₁, hκ⟩ := hκ
  choose S' p hp using fun i ↦ hasStandardDuals C (S i)
  obtain ⟨r, hr, hε, hη⟩ := exists_evaluation_norm (S' := S') hS
  have ht (i : Fin n) : trace c c' ((v i)† ≫ v i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C) := by
    rw [trace_comp_comm (X' := S' i), hv i, trace]
    simp [hε i]
  have hd (i : Fin n) : (traceForm c' ((v i)† ≫ v i) ((v i)† ≫ v i)).re = r i ^ 2 := by
    have h' : ((v i)† ≫ v i) ≫ ((v i)† ≫ v i)† = (v i)† ≫ v i := by simp [reassoc_of% hv i]
    rw [traceForm, h', ht, map_smul, unitScalar_id, smul_eq_mul, mul_one]
    norm_cast
  obtain ⟨i₀, -⟩ := hall (𝟙_ C) inferInstance
  have hpos : 0 < ∑ i, r i ^ 4 :=
    Finset.sum_pos (fun i _ ↦ pow_pos (hr i) 4) ⟨i₀, Finset.mem_univ _⟩
  have hsq : ∑ i, (r i ^ 2) ^ 2 = ∑ i, r i ^ 4 := Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [hd, hsq] at hκ
  refine ⟨n, S, S', p, v, r, _, hp, hS, hinj, hall, hv, hr, hpos.ne', rfl, hε, hη, ht, ?_, ?_⟩
  · simp [hκ, -Complex.coe_smul]
  · rw [hκ]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have h : ((v i)† ≫ v i) ≫ (v i)† ≫ v i = (v i)† ≫ v i := by simp [reassoc_of% hv i]
      rw [Linear.smul_comp, Linear.comp_smul, h, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (sq_nonneg _) hpos.le)]
      push_cast
      rfl
    · intro j _ hj
      simp [reassoc_of% hv' j i hj, -Complex.coe_smul]
    · simp

namespace Center

variable {z q : Center C}

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- The left bend of the unweighted cup before the mark is the inverse half-braiding. -/
private theorem bendLeft_cup (q : Center C) (c c' : C) [ExactPairing c c'] :
    bendLeft c' ((ρ_ q.1).inv ≫ q.1 ◁ η_ c c' ≫ (α_ q.1 c c').inv ≫ (q.2.β c).hom ▷ c' ≫
      (α_ c q.1 c').hom) = (q.2.β c').inv := by
  rw [← cancel_epi (q.2.β c').hom, Iso.hom_inv_id]
  have h := q.2.naturality (ε_ c c')
  rw [q.2.monoidal, q.2.β_tensorUnit_hom] at h
  calc
    _ = 𝟙 _ ⊗≫ ((q.2.β c').hom ▷ 𝟙_ C ≫ (c' ⊗ q.1) ◁ η_ c c') ⊗≫ c' ◁ (q.2.β c).hom ▷ c' ⊗≫
          ε_ c c' ▷ (q.1 ⊗ c') ⊗≫ 𝟙 _ := by rw [bendLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (q.1 ⊗ c') ◁ η_ c c' ⊗≫ (((α_ _ _ _).inv ≫ (q.2.β c').hom ▷ c ≫ (α_ _ _ _).hom ≫
          c' ◁ (q.2.β c).hom ≫ (α_ _ _ _).inv) ≫ ε_ c c' ▷ q.1) ▷ c' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ q.1 ◁ (c' ◁ η_ c c' ⊗≫ ε_ c c' ▷ c') ⊗≫ 𝟙 _ := by rw [← h]; monoidal
    _ = _ := by rw [coevaluation_evaluation'']; monoidal

/-- The return map creates `c'` and `c`, carries the morphism round `c'` and puts the weight on
`c`. -/
theorem probeReturn_apply (hz : z.2.IsUnitary) (c c' : C) [ExactPairing c c'] [IsStandard c c']
    (κ : c ⟶ c) (g : z.1 ⟶ q.1) :
    probeReturn z q c c' κ g = (ρ_ z.1).inv ≫ z.1 ◁ (ε_ c c')† ≫ (α_ _ _ _).inv ≫
      carry c' g ▷ c ≫ (q.1 ⊗ c') ◁ κ := by
  have h : g ≫ probeBefore q c c' κ = (g ≫ (ρ_ q.1).inv ≫ q.1 ◁ η_ c c' ≫ (α_ q.1 c c').inv ≫
      (q.2.β c).hom ▷ c' ≫ (α_ c q.1 c').hom) ≫ (κ ⊗ₘ 𝟙 (q.1 ⊗ c')) := by
    have : (q.1 ◁ κ) ▷ c' ≫ (q.2.β c).hom ▷ c' = (q.2.β c).hom ▷ c' ≫ (κ ▷ q.1) ▷ c' := by
      rw [← comp_whiskerRight, q.2.naturality, comp_whiskerRight]
    simp only [probeBefore, tensorHom_id, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_middle_assoc, reassoc_of% this, associator_naturality_left]
  change bend ℂ z c c' (q.1 ⊗ c') (g ≫ probeBefore q c c' κ) = _
  rw [h, bend_comp_tensorHom z hz]
  change (𝟙 z.1 ⊗≫ z.1 ◁ (ε_ c c')† ⊗≫ ((z.2.β c').hom ≫ bendLeft c' (g ≫ _)) ▷ c) ≫ _ = _
  rw [bendLeft_comp, bendLeft_cup]
  simp [carry, monoidalComp]

/-- The centre average carries the morphism round `c'`, with the weight on `c`. -/
private theorem centreAverage_apply (hz : z.2.IsUnitary) (c c' : C) [ExactPairing c c']
    [IsStandard c c'] {κ : c ⟶ c} (hκ : κ† = κ) (g : z.1 ⟶ q.1) :
    centreAverage z q c c' κ g =
      (ρ_ _).inv ≫ slab g (ε_ c c')† (c' ◁ (κ ≫ κ) ≫ ε_ c c') ≫ (ρ_ _).hom := by
  change probeReturn z q c c' κ g ≫ (probeAfter q c c' κ)† = _
  rw [probeReturn_apply hz]
  simp [probeAfter, slab, hκ]

/-- A summand `v† ≫ v` of the weight may be replaced by the source of the isometry `v`. -/
private theorem slab_isometry {S S' c c' : C} [ExactPairing S S'] [ExactPairing c c']
    [IsStandard S S'] [IsStandard c c'] {v : S ⟶ c} (hv : v ≫ v† = 𝟙 S) (g : z.1 ⟶ q.1) :
    slab g (ε_ c c')† (c' ◁ (v† ≫ v) ≫ ε_ c c') = slab g (ε_ S S')† (ε_ S S') := by
  calc
    _ = slab g (ε_ c c')† (transpose S' c' v ▷ c ≫ S' ◁ v† ≫ ε_ S S') := by
      rw [whiskerLeft_comp_assoc, ← transpose_comp_evaluation S' c' v, whisker_exchange_assoc]
    _ = slab g ((ε_ S S')† ≫ S' ◁ v) (S' ◁ v† ≫ ε_ S S') := by
      rw [← slab_comp_whiskerRight, dagger_evaluation_comp_transpose]
    _ = _ := by rw [slab_comp_whiskerLeft, ← whiskerLeft_comp_assoc, hv]; simp

/-- The centre average is a weighted sum of the morphism carried round the duals of the simple
objects. -/
theorem centreAverage_eq_sum (hz : z.2.IsUnitary) {c c' : C} [ExactPairing c c'] [IsStandard c c']
    {κ : c ⟶ c} (hκ : κ† = κ) {n : ℕ} {S S' : Fin n → C} [∀ i, ExactPairing (S i) (S' i)]
    [∀ i, IsStandard (S i) (S' i)] {v : ∀ i, S i ⟶ c} (hv : ∀ i, v i ≫ (v i)† = 𝟙 _)
    {w : Fin n → ℂ} (hw : κ ≫ κ = ∑ i, w i • (v i)† ≫ v i) (g : z.1 ⟶ q.1) :
    centreAverage z q c c' κ g = ∑ i, w i • (ρ_ _).inv ≫
      slab g (ε_ (S i) (S' i))† (ε_ (S i) (S' i)) ≫ (ρ_ _).hom := by
  rw [centreAverage_apply hz c c' hκ, hw]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Linear.smul_comp, slab_sum_right, slab_smul_right, Preadditive.comp_sum, Linear.comp_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [slab_isometry (S' := S' i) (hv i)]

/-- A morphism of the centre is multiplied by the squared norm of the evaluation if it is carried
round a pair. -/
theorem slab_hom (h : z ⟶ q) {S S' : C} [ExactPairing S S'] {s : ℂ}
    (hε : (ε_ S S')† ≫ ε_ S S' = s • 𝟙 (𝟙_ C)) :
    (ρ_ _).inv ≫ slab h.f (ε_ S S')† (ε_ S S') ≫ (ρ_ _).hom = s • h.f := by
  calc
    _ = 𝟙 _ ⊗≫ (z.1 ◁ (ε_ S S')† ≫ h.f ▷ (S' ⊗ S)) ⊗≫ q.1 ◁ ε_ S S' ⊗≫ 𝟙 _ := by
      rw [slab, carry_hom]; monoidal
    _ = h.f ⊗≫ q.1 ◁ ((ε_ S S')† ≫ ε_ S S') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hε]; simp [monoidalComp]

/-- The inner product of a morphism of the centre with the morphism `g` carried round a pair is a
multiple of its inner product with `g`. -/
theorem traceForm_slab (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] {S S' : C} [ExactPairing S S'] [IsStandard S S'] {s : ℂ}
    (hη : η_ S S' ≫ (η_ S S')† = s • 𝟙 (𝟙_ C)) (h : z ⟶ q) (g : z.1 ⟶ q.1) :
    traceForm a' h.f ((ρ_ _).inv ≫ slab g (ε_ S S')† (ε_ S S') ≫ (ρ_ _).hom) =
      s * traceForm a' h.f g := by
  let := daggerSwap S S'
  have := isStandard_daggerSwap S S'
  let m : z.1 ⟶ z.1 := g ≫ h.f†
  have hm : carry S' m = carry S' g ≫ h.f† ▷ S' :=
    (carry_comp S' g h.f†).trans (congrArg (_ ≫ ·) (carry_hom S' (daggerHom hz hq h)))
  have h₁ : ((ρ_ _).inv ≫ slab g (ε_ S S')† (ε_ S S') ≫ (ρ_ _).hom) ≫ h.f† =
      𝟙 _ ⊗≫ z.1 ◁ (ε_ S S')† ⊗≫ carry S' m ▷ S ⊗≫ z.1 ◁ ε_ S S' ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ z.1 ◁ (ε_ S S')† ⊗≫ carry S' g ▷ S ⊗≫ (q.1 ◁ ε_ S S' ≫ h.f† ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [slab]; monoidal
      _ = _ := by rw [whisker_exchange, hm]; monoidal
  have h₂ : trace z.1 a' (((ρ_ _).inv ≫ slab g (ε_ S S')† (ε_ S S') ≫ (ρ_ _).hom) ≫ h.f†) =
      s • trace z.1 a' m := by
    rw [h₁, ← trace_tensor_dual (X' := S') (W' := a')]
    calc
      _ = trace (S' ⊗ z.1) (a' ⊗ S) (S' ◁ m) := by
        have := trace_comp_comm (X' := a' ⊗ S) (Y' := S ⊗ a') ((z.2.β S').inv)
          ((z.2.β S').hom ≫ S' ◁ m)
        simpa [carry] using this
      _ = trace z.1 a' (𝟙 _ ⊗≫ (η_ S S' ≫ (η_ S S')†) ▷ z.1 ⊗≫ m) := by
        rw [trace_tensor]
        congr 1
        change 𝟙 z.1 ⊗≫ ((η_ S S')†)† ▷ z.1 ⊗≫ S ◁ (S' ◁ m) ⊗≫ (η_ S S')† ▷ z.1 ⊗≫ 𝟙 z.1 = _
        rw [DaggerCategory.dagger_dagger]
        calc
          _ = 𝟙 _ ⊗≫ η_ S S' ▷ z.1 ⊗≫ ((S ⊗ S') ◁ m ≫ (η_ S S')† ▷ z.1) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
      _ = _ := by rw [hη]; simp [monoidalComp, trace]
  rw [traceForm, h₂, map_smul, smul_eq_mul, traceForm]

end Center

end CategoryTheory
