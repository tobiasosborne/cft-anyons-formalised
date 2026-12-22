/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CentreProbe
public import CftAnyons.Results.Carrier.CentreAveraging.HandleSlide
public import CftAnyons.Results.Carrier.CentreAveraging.Turn
public import CftAnyons.Results.Carrier.InducedHalfBraiding
public import CftAnyons.Results.Fusion.BendUnitary

/-!
# The dimension-weighted probe projects onto the morphisms of the centre

Module `centre-averaging`. Let `z = (a, e)` and `q = (b, e')` be objects of the unitary centre of a
unitary fusion category, not necessarily simple, and `κ` a dimension-weighted probe on `c`. The
centre average `P` on `a ⟶ b` is the orthogonal projection onto the morphisms `z ⟶ q` of the centre.
The start map `i` and the return map `j` of the probe are isometries with `⟨i f, j g⟩ = ⟨f, P g⟩`.
So `i f = j g` tests whether `f = g` is a morphism of the centre, with the constant one.

The average passes every object unchanged by the handle slide, in the part `HandleSlide`. The part
`Turn` writes it as a sum over the simple objects. The rest is algebra of the trace form.

## Main results

* `CategoryTheory.exists_isDimensionWeightedProbe`: a dimension-weighted probe exists.
* `CategoryTheory.Center.centreAverage_projection`: the centre average is the orthogonal projection
  onto the morphisms of the centre.
* `CategoryTheory.Center.probe_cup_isometry`: both probe cups are isometries.
* `CategoryTheory.Center.probe_isometric`: the start and the return map preserve the trace form, and
  their mixed inner product is the centre average.
* `CategoryTheory.Center.traceForm_probe_sub`: the squared distance of `i f` and `j g`.
* `CategoryTheory.Center.probe_test`: the test and its constant.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory ComplexOrder

/-- Every unitary fusion category has an object `c` with a standard dual and a dimension-weighted
probe on `c`. `module: centre-averaging.exists` -/
theorem exists_isDimensionWeightedProbe (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (c c' : C) (p : ExactPairing c c') (_ : @IsStandard C _ _ _ c c' p) (κ : c ⟶ c),
      IsDimensionWeightedProbe c c' κ := by
  obtain ⟨n, S, -, -, hS, -, hinj, hall⟩ := exists_standard_representatives C
  obtain ⟨c, v, hv, hv', hv₁⟩ := exists_orthogonal_biproduct n S
  obtain ⟨c', p, hp⟩ := hasStandardDuals C c
  exact ⟨c, c', p, hp, _, n, S, v, hS, hinj, hall, hv, hv', hv₁, rfl⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Algebra

variable {X Y M : C} (X' : C) [ExactPairing X X'] {i j : (X ⟶ Y) →ₗ[ℂ] (X ⟶ M)}
  {P : (X ⟶ Y) →ₗ[ℂ] (X ⟶ Y)}

private theorem traceForm_add_right (f g k : X ⟶ Y) :
    traceForm X' f (g + k) = traceForm X' f g + traceForm X' f k := by
  simp [traceForm, trace]

private theorem traceForm_smul_right (c : ℂ) (f g : X ⟶ Y) :
    traceForm X' f (c • g) = c * traceForm X' f g := by
  simp [traceForm, trace]

private theorem traceForm_sum_right {ι : Type*} (s : Finset ι) (f : X ⟶ Y) (g : ι → (X ⟶ Y)) :
    traceForm X' f (∑ i ∈ s, g i) = ∑ i ∈ s, traceForm X' f (g i) := by
  simp [traceForm, trace, Preadditive.sum_comp, Preadditive.comp_sum, whiskerLeft_sum]

private theorem traceForm_sub_sub (f g : X ⟶ Y) :
    traceForm X' (f - g) (f - g) =
      traceForm X' f f - traceForm X' f g - traceForm X' g f + traceForm X' g g := by
  have h : f - g = f + (-1 : ℂ) • g := by simp [sub_eq_add_neg]
  rw [h]
  simp only [traceForm_add_left, traceForm_add_right, traceForm_smul_left, traceForm_smul_right,
    star_neg, star_one]
  ring

/-- Two isometries whose mixed inner product is a projection. -/
private theorem traceForm_sub_of_isometric
    (hi : ∀ f g, traceForm X' (i f) (i g) = traceForm X' f g)
    (hj : ∀ f g, traceForm X' (j f) (j g) = traceForm X' f g)
    (hij : ∀ f g, traceForm X' (i f) (j g) = traceForm X' f (P g))
    (hP : ∀ f, P (P f) = P f) (hP' : ∀ f g, traceForm X' (P f) g = traceForm X' f (P g))
    (f g : X ⟶ Y) :
    traceForm X' (i f - j g) (i f - j g) =
      traceForm X' (f - P f) (f - P f) + traceForm X' (g - P g) (g - P g) +
        traceForm X' (P f - P g) (P f - P g) := by
  have hji : traceForm X' (j g) (i f) = traceForm X' g (P f) := by
    rw [← star_traceForm, hij, star_traceForm, hP']
  simp only [traceForm_sub_sub, hi, hj, hij, hji, hP', hP]
  ring

private theorem eq_iff_of_isometric
    (hd : ∀ f g, traceForm X' (i f - j g) (i f - j g) =
      traceForm X' (f - P f) (f - P f) + traceForm X' (g - P g) (g - P g) +
        traceForm X' (P f - P g) (P f - P g)) (f g : X ⟶ Y) :
    i f = j g ↔ f = g ∧ P f = f := by
  have h₀ {Z : C} (k : X ⟶ Z) := traceForm_self_nonneg X' k
  rw [← sub_eq_zero, ← traceForm_self_eq_zero_iff X', hd,
    add_eq_zero_iff_of_nonneg (add_nonneg (h₀ _) (h₀ _)) (h₀ _),
    add_eq_zero_iff_of_nonneg (h₀ _) (h₀ _)]
  simp only [traceForm_self_eq_zero_iff, sub_eq_zero]
  refine ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨h₁.trans (h₃.trans h₂.symm), h₁.symm⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simp [h]

private theorem re_midpoint_le
    (hd : ∀ f g, traceForm X' (i f - j g) (i f - j g) =
      traceForm X' (f - P f) (f - P f) + traceForm X' (g - P g) (g - P g) +
        traceForm X' (P f - P g) (P f - P g))
    (hP : ∀ f, P (P f) = P f) (hP' : ∀ f g, traceForm X' (P f) g = traceForm X' f (P g))
    (f g : X ⟶ Y) :
    let h := P ((2⁻¹ : ℂ) • (f + g))
    (traceForm X' (f - h) (f - h)).re + (traceForm X' (g - h) (g - h)).re ≤
      (traceForm X' (i f - j g) (i f - j g)).re := by
  intro h
  have key : traceForm X' (f - h) (f - h) + traceForm X' (g - h) (g - h) +
      2⁻¹ * traceForm X' (P f - P g) (P f - P g) = traceForm X' (i f - j g) (i f - j g) := by
    have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
    simp only [hd, traceForm_sub_sub, h, map_smul, map_add, traceForm_add_left,
      traceForm_add_right, traceForm_smul_left, traceForm_smul_right, hP', hP, h2]
    ring
  have h₀ := (Complex.nonneg_iff.1 (traceForm_self_nonneg X' (P f - P g))).1
  rw [← key]
  simp only [Complex.add_re, Complex.mul_re]
  norm_num
  exact h₀

end Algebra

namespace Center

section Average

variable {z q : Center C} {c c' : C} [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}

/-- The centre average passes every object unchanged. -/
private theorem carry_centreAverage (hz : z.2.IsUnitary) (hκ : IsDimensionWeightedProbe c c' κ)
    (g : z.1 ⟶ q.1) (W : C) :
    carry W (centreAverage z q c c' κ g) = centreAverage z q c c' κ g ▷ W := by
  obtain ⟨n, S, S', p, v, r, d, hp, hS, hinj, hall, hv, hr, -, -, -, hη, hκ₁, hκ₂⟩ :=
    hκ.exists_weights
  obtain ⟨hS', hinj', hall'⟩ := dual_representatives (S' := S') hS hinj hall
  let (i : Fin n) : ExactPairing (S' i) (S i) := daggerSwap (S i) (S' i)
  have key := carry_sum_slab (T := S') (T' := S) hS' hinj' hall' hr (fun i ↦ by
    change ((η_ (S i) (S' i))†)† ≫ (η_ (S i) (S' i))† = _
    rw [DaggerCategory.dagger_dagger, hη]) g W
  have hP : centreAverage z q c c' κ g = (d : ℂ)⁻¹ • ∑ i, ((r i : ℂ) ^ 2) • (ρ_ _).inv ≫
      slab g (η_ (S' i) (S i)) (η_ (S' i) (S i))† ≫ (ρ_ _).hom := by
    rw [centreAverage_eq_sum (S' := S') hz hκ₁ hv hκ₂, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_eq_inv_mul]
    change _ = _ • (ρ_ _).inv ≫ slab g (ε_ (S i) (S' i))† ((ε_ (S i) (S' i))†)† ≫ (ρ_ _).hom
    rw [DaggerCategory.dagger_dagger]
  rw [hP, carry_smul, key, MonoidalLinear.smul_whiskerRight]

private theorem sum_weights {n : ℕ} {r : Fin n → ℝ} {d : ℝ} (hd : d ≠ 0) (hr : ∑ i, r i ^ 4 = d) :
    ∑ i, (r i : ℂ) ^ 2 / d * (r i : ℂ) ^ 2 = 1 := by
  have h : ∑ i, (r i : ℂ) ^ 2 / d * (r i : ℂ) ^ 2 = (∑ i, (r i : ℂ) ^ 4) / d := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h, div_eq_one_iff_eq (by exact_mod_cast hd)]
  exact_mod_cast hr

/-- The centre average fixes the morphisms of the centre. -/
private theorem centreAverage_hom (hz : z.2.IsUnitary) (hκ : IsDimensionWeightedProbe c c' κ)
    (h : z ⟶ q) : centreAverage z q c c' κ h.f = h.f := by
  obtain ⟨n, S, S', p, v, r, d, hp, -, -, -, hv, -, hd, hrd, hε, -, hκ₁, hκ₂⟩ := hκ.exists_weights
  rw [centreAverage_eq_sum (S' := S') hz hκ₁ hv hκ₂]
  simp only [slab_hom h (hε _), smul_smul, ← Finset.sum_smul, sum_weights hd hrd, one_smul]

/-- The centre average does not change the inner product with a morphism of the centre. -/
private theorem traceForm_hom_centreAverage (hz : z.2.IsUnitary) (hq : q.2.IsUnitary)
    (hκ : IsDimensionWeightedProbe c c' κ) (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    (h : z ⟶ q) (g : z.1 ⟶ q.1) :
    traceForm a' h.f (centreAverage z q c c' κ g) = traceForm a' h.f g := by
  obtain ⟨n, S, S', p, v, r, d, hp, -, -, -, hv, -, hd, hrd, -, hη, hκ₁, hκ₂⟩ := hκ.exists_weights
  rw [centreAverage_eq_sum (S' := S') hz hκ₁ hv hκ₂]
  simp only [traceForm_sum_right, traceForm_smul_right, traceForm_slab hz hq a' (hη _), ← mul_assoc,
    ← Finset.sum_mul, sum_weights hd hrd, one_mul]

/-- The weight of a dimension-weighted probe has unit trace on both sides. -/
private theorem trace_weight (hκ : IsDimensionWeightedProbe c c' κ) :
    κ† = κ ∧ trace c c' (κ ≫ κ) = 𝟙 _ := by
  obtain ⟨n, S, S', p, v, r, d, hp, -, -, -, hv, -, hd, hrd, hε, -, hκ₁, hκ₂⟩ := hκ.exists_weights
  refine ⟨hκ₁, ?_⟩
  have h (i : Fin n) : trace c c' ((v i)† ≫ v i) = ((r i : ℂ) ^ 2) • 𝟙 (𝟙_ C) := by
    rw [trace_comp_comm (X' := S' i), hv i, trace]
    simp [hε i]
  have h' : trace c c' (κ ≫ κ) = ∑ i, ((r i : ℂ) ^ 2 / d) • trace c c' ((v i)† ≫ v i) := by
    simp only [hκ₂, trace, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
  simp only [h', h, smul_smul, ← Finset.sum_smul, sum_weights hd hrd, one_smul]

end Average

/-- **The centre average is the orthogonal projection onto the morphisms of the centre.** Its values
are morphisms `z ⟶ q` of the centre, it fixes each of them, and it is self-adjoint for the trace
form of every standard pairing of `z.1`. `module: centre-averaging.projection` -/
theorem centreAverage_projection {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (c c' : C)
    [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c} (hκ : IsDimensionWeightedProbe c c' κ) :
    (∀ g, ∃ h : z ⟶ q, h.f = centreAverage z q c c' κ g) ∧
    (∀ h : z ⟶ q, centreAverage z q c c' κ h.f = h.f) ∧
    ∀ (a' : C) [ExactPairing z.1 a'] [IsStandard z.1 a'] (f g : z.1 ⟶ q.1),
      traceForm a' (centreAverage z q c c' κ f) g =
        traceForm a' f (centreAverage z q c c' κ g) := by
  have hmem (g : z.1 ⟶ q.1) : ∃ h : z ⟶ q, h.f = centreAverage z q c c' κ g :=
    (exists_hom_iff_carry _).2 (carry_centreAverage hz hκ g)
  refine ⟨hmem, centreAverage_hom hz hκ, fun a' _ _ f g ↦ ?_⟩
  have key (f g : z.1 ⟶ q.1) : traceForm a' (centreAverage z q c c' κ f) g =
      traceForm a' (centreAverage z q c c' κ f) (centreAverage z q c c' κ g) := by
    obtain ⟨h, hh⟩ := hmem f
    rw [← hh, traceForm_hom_centreAverage hz hq hκ]
  rw [key, ← star_traceForm, ← key, star_traceForm]

/-- The probe cups after and before the mark are isometries.
`module: centre-averaging.cup_isometry` -/
theorem probe_cup_isometry {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (q : Center C) (hq : q.2.IsUnitary) (c c' : C) [ExactPairing c c'] [IsStandard c c']
    {κ : c ⟶ c} (hκ : IsDimensionWeightedProbe c c' κ) :
    probeAfter q c c' κ ≫ (probeAfter q c c' κ)† = 𝟙 q.1 ∧
    probeBefore q c c' κ ≫ (probeBefore q c c' κ)† = 𝟙 q.1 := by
  obtain ⟨hκ₁, hκ₂⟩ := trace_weight hκ
  constructor
  · calc
      _ = (ρ_ q.1).inv ≫ q.1 ◁ trace c c' (κ ≫ κ) ≫ (ρ_ q.1).hom := by
        simp [probeAfter, trace, hκ₁]
      _ = _ := by simp [hκ₂]
  · have h : (q.2.β c).hom ▷ c' ≫ (q.2.β c).inv ▷ c' = 𝟙 _ := by
      rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
    calc
      _ = (ρ_ q.1).inv ≫ q.1 ◁ trace c c' (κ ≫ κ) ≫ (ρ_ q.1).hom := by
        rw [IsStandard.trace_eq]
        simp [probeBefore, hκ₁, (hq c).dagger_hom, reassoc_of% h]
      _ = _ := by simp [hκ₂]

/-- The start map `i` and the return map `j` of the probe preserve the trace form, and
`⟨i f, j g⟩ = ⟨f, P g⟩` with the centre average `P`. `module: centre-averaging.isometric` -/
theorem probe_isometric {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    traceForm a' (probeStart z q c c' κ f) (probeStart z q c c' κ g) = traceForm a' f g ∧
    traceForm a' (probeReturn z q c c' κ f) (probeReturn z q c c' κ g) = traceForm a' f g ∧
    traceForm a' (probeStart z q c c' κ f) (probeReturn z q c c' κ g) =
      traceForm a' f (centreAverage z q c c' κ g) := by
  obtain ⟨hA, hB⟩ := probe_cup_isometry q hq c c' hκ
  refine ⟨?_, ?_, ?_⟩
  · change traceForm a' (f ≫ probeAfter q c c' κ) (g ≫ probeAfter q c c' κ) = _
    simp [traceForm, reassoc_of% hA]
  · change traceForm a' (bend ℂ z c c' _ (f ≫ probeBefore q c c' κ))
      (bend ℂ z c c' _ (g ≫ probeBefore q c c' κ)) = _
    rw [(bend_unitary z hz a' c c' _).2]
    simp [traceForm, reassoc_of% hB]
  · change traceForm a' (f ≫ probeAfter q c c' κ) (probeReturn z q c c' κ g) =
      traceForm a' f (probeReturn z q c c' κ g ≫ (probeAfter q c c' κ)†)
    simp [traceForm]

/-- The squared distance of `i f` and `j g` is
`‖f - P f‖ ^ 2 + ‖g - P g‖ ^ 2 + ‖P f - P g‖ ^ 2`, for the start map `i`, the return map `j` and the
centre average `P`. `module: centre-averaging.defect` -/
theorem traceForm_probe_sub {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    traceForm a' (probeStart z q c c' κ f - probeReturn z q c c' κ g)
        (probeStart z q c c' κ f - probeReturn z q c c' κ g) =
      traceForm a' (f - centreAverage z q c c' κ f) (f - centreAverage z q c c' κ f) +
      traceForm a' (g - centreAverage z q c c' κ g) (g - centreAverage z q c c' κ g) +
      traceForm a' (centreAverage z q c c' κ f - centreAverage z q c c' κ g)
        (centreAverage z q c c' κ f - centreAverage z q c c' κ g) := by
  obtain ⟨hmem, hfix, hadj⟩ := centreAverage_projection z q hz hq c c' hκ
  have h := probe_isometric z q hz hq a' c c' hκ
  exact traceForm_sub_of_isometric a' (fun f g ↦ (h f g).1) (fun f g ↦ (h f g).2.1)
    (fun f g ↦ (h f g).2.2) (fun f ↦ by obtain ⟨k, hk⟩ := hmem f; rw [← hk, hfix]) (hadj a') f g

/-- **The test for a morphism of the centre.** The start map of `f` agrees with the return map of
`g` exactly if `f = g` is a morphism of the centre. In general there is a morphism `h` of the centre
with `‖f - h‖ ^ 2 + ‖g - h‖ ^ 2` at most the squared distance of the two. The constant is one.
`module: centre-averaging.test` -/
theorem probe_test {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z q : Center C) (hz : z.2.IsUnitary) (hq : q.2.IsUnitary) (a' c c' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing c c'] [IsStandard c c'] {κ : c ⟶ c}
    (hκ : IsDimensionWeightedProbe c c' κ) (f g : z.1 ⟶ q.1) :
    (probeStart z q c c' κ f = probeReturn z q c c' κ g ↔ f = g ∧ ∃ h : z ⟶ q, h.f = f) ∧
    ∃ h : z ⟶ q, probeStart z q c c' κ h.f = probeReturn z q c c' κ h.f ∧
      (traceForm a' (f - h.f) (f - h.f)).re + (traceForm a' (g - h.f) (g - h.f)).re ≤
        (traceForm a' (probeStart z q c c' κ f - probeReturn z q c c' κ g)
          (probeStart z q c c' κ f - probeReturn z q c c' κ g)).re := by
  obtain ⟨hmem, hfix, hadj⟩ := centreAverage_projection z q hz hq c c' hκ
  have hd := traceForm_probe_sub z q hz hq a' c c' hκ
  have hP (f : z.1 ⟶ q.1) : centreAverage z q c c' κ f = f ↔ ∃ h : z ⟶ q, h.f = f :=
    ⟨fun h ↦ h ▸ hmem f, by rintro ⟨h, rfl⟩; exact hfix h⟩
  have htest (f g : z.1 ⟶ q.1) := (eq_iff_of_isometric a' hd f g).trans (and_congr_right' (hP f))
  obtain ⟨h, hh⟩ := hmem ((2⁻¹ : ℂ) • (f + g))
  refine ⟨htest f g, h, (htest _ _).2 ⟨rfl, h, rfl⟩, ?_⟩
  rw [hh]
  exact re_midpoint_le a' hd (fun f ↦ (hP _).2 (hmem f)) (hadj a') f g

end Center

end CategoryTheory
