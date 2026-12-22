/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.MarkWord
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.UnitaryFusion.Trace
import CftAnyons.Defs.TraceFormCore
import CftAnyons.Results.Carrier.OneMarkRotation
import CftAnyons.Results.Fusion.RingOfBlocks

/-!
# The transfer of a mark at the cut

A part of the module `mark-transfer`. The object of the ring is cut into the object `P` of a run and
the object `Q` of its complement. For an object `b` that is unitarily the unit, orthonormal copies
of `b` in `P` are replaced by orthonormal copies of another object `a`. The operator is a partial
isometry on `P`, so its norm is at most one however many copies there are, and it does not touch
`Q`.

## Main results

* `CategoryTheory.Center.exists_cutTransfer`: the operator.
* `CategoryTheory.Center.isObjectCopies_markWord`: the words with one mark are orthonormal copies.
* `CategoryTheory.Center.markWord_cut_mark`, `CategoryTheory.Center.markWord_cut_unit`: a word of
  groups, cut in two and regrouped to sites.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap
open scoped InnerProductSpace DaggerCategory ComplexOrder

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

section Transport

variable [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]

/-- Orthonormal copies `A p` of an object are carried to orthonormal copies `S p`, with phases, by
one partial isometry that vanishes on the complement of the `A p`. -/
private theorem exists_partialIsometry {κ : Type*} [Finite κ] {V P Q : C} {A : κ → (V ⟶ P)}
    {S : κ → (V ⟶ Q)} (hA : IsObjectCopies A) (hS : IsObjectCopies S) {c : κ → ℂ}
    (hc : ∀ p, star (c p) * c p = 1) :
    ∃ θ : P ⟶ Q, (∀ p, A p ≫ θ = c p • S p) ∧
      (∀ {Z : C} (B : Z ⟶ P), (∀ p, B ≫ (A p)† = 0) → B ≫ θ = 0) ∧ θ ≫ θ† ≫ θ = θ := by
  classical
  have := Fintype.ofFinite κ
  let θ : P ⟶ Q := ∑ p, c p • (A p)† ≫ S p
  have h₁ (p) : A p ≫ θ = c p • S p := by
    simp only [θ, Preadditive.comp_sum, Linear.comp_smul]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by
      rw [← Category.assoc, hA.2 p q hq.symm, Limits.zero_comp, smul_zero]) (by simp),
      ← Category.assoc, hA.1, Category.id_comp]
  have h₂ (p) : S p ≫ θ† = star (c p) • A p := by
    simp only [θ, DaggerCategory.dagger_sum, DaggerLinear.dagger_smul, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_dagger, Preadditive.comp_sum, Linear.comp_smul]
    rw [Finset.sum_eq_single p (fun q _ hq ↦ by
      rw [← Category.assoc, hS.2 p q hq.symm, Limits.zero_comp, smul_zero]) (by simp),
      ← Category.assoc, hS.1, Category.id_comp]
  refine ⟨θ, h₁, fun B hB ↦ ?_, ?_⟩
  · simp only [θ, Preadditive.comp_sum, Linear.comp_smul]
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [← Category.assoc, hB, Limits.zero_comp, smul_zero]
  · conv_lhs => enter [1]; simp only [θ]
    conv_rhs => simp only [θ]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Category.assoc (S p), h₂, Linear.smul_comp, h₁, smul_smul, hc, one_smul]

end Transport

variable [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

section Cut

/-- A partial isometry after a morphism does not increase the norm of the trace form. -/
private theorem traceForm_comp_le {a P Q : C} (a' : C) [ExactPairing a a'] {E : P ⟶ Q}
    (hE : E ≫ E† ≫ E = E) (f : a ⟶ P) : traceForm a' (f ≫ E) (f ≫ E) ≤ traceForm a' f f := by
  have h' {Z : C} (g : Q ⟶ Z) : E ≫ E† ≫ E ≫ g = E ≫ g := by
    simpa only [Category.assoc] using congrArg (· ≫ g) hE
  have key : f ≫ f† = (f ≫ E) ≫ (f ≫ E)† + (f - f ≫ E ≫ E†) ≫ (f - f ≫ E ≫ E†)† := by
    simp [h']
  have h : traceForm a' f f = traceForm a' (f ≫ E) (f ≫ E) +
      traceForm a' (f - f ≫ E ≫ E†) (f - f ≫ E ≫ E†) := by
    rw [traceForm, key]
    simp only [traceForm, trace, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add,
      Preadditive.add_comp, map_add]
  rw [h]
  exact le_add_of_nonneg_right (traceForm_self_nonneg a' _)

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem whisker_unit_word {a P Q Z : C} (θ : a ⊗ P ⟶ Z) (v : 𝟙_ C ⟶ P) (u : 𝟙_ C ⟶ Q) :
    (ρ_ a).inv ≫ a ◁ ((λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ u)) ≫ (α_ a P Q).inv ≫ θ ▷ Q =
      (ρ_ a).inv ≫ (((ρ_ a).inv ≫ a ◁ v ≫ θ) ⊗ₘ u) := by
  rw [tensorHom_def' ((ρ_ a).inv ≫ a ◁ v ≫ θ), tensorHom_def']
  monoidal

/-- The trace form of `f` is that of `𝟙` times the scalar of `f ≫ f†`, for a source that is
unitarily the unit. The same scalar occurs behind another object `a`. -/
private theorem traceForm_unit_source {a b M : C} (a' b' : C) [ExactPairing a a']
    [ExactPairing b b'] (w : 𝟙_ C ≅ b) (hw : w.IsUnitary) (f : b ⟶ M) :
    traceForm b' f f = unitScalar ((w.hom ≫ f) ≫ (w.hom ≫ f)†) * traceForm b' (𝟙 b) (𝟙 b) ∧
      traceForm a' ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) =
        unitScalar ((w.hom ≫ f) ≫ (w.hom ≫ f)†) * traceForm a' (𝟙 a) (𝟙 a) := by
  set c := unitScalar ((w.hom ≫ f) ≫ (w.hom ≫ f)†) with hc
  have h : (w.hom ≫ f) ≫ (w.hom ≫ f)† = c • 𝟙 (𝟙_ C) := (unitScalar_smul_id _).symm
  have h₁ : f ≫ f† = c • 𝟙 b := by
    calc f ≫ f† = w.inv ≫ ((w.hom ≫ f) ≫ (w.hom ≫ f)†) ≫ w.hom := by simp [hw.dagger_hom]
      _ = _ := by rw [h]; simp
  have h₂ : ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) ≫ ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f))† = c • 𝟙 a := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc (a ◁ _),
      DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp, h]
    simp
  have h₃ {d : C} (d' : C) [ExactPairing d d'] : unitScalar (trace d d' (c • 𝟙 d)) =
      c * traceForm d' (𝟙 d) (𝟙 d) := by
    simp [trace, traceForm]
  exact ⟨by rw [traceForm, h₁, h₃], by rw [traceForm, h₂, h₃]⟩

/-- The transfer at the cut. The object `M` of the ring is the product `P ⊗ Q` of the run and its
complement. An operator from `b ⟶ M` to `a ⟶ M`, with `b` unitarily the unit, replaces each copy
`A p` of `b` in `P` by a copy `S p` of `a`, vanishes if there is no copy of `b` in `P`, and does not
touch `Q`. Auxiliary to `module: mark-transfer.exists`. -/
theorem exists_cutTransfer {a b M P Q : C} (a' b' : C) [ExactPairing a a']
    [ExactPairing b b'] (w : 𝟙_ C ≅ b) (hw : w.IsUnitary) (γ : P ⊗ Q ≅ M) (hγ : γ.IsUnitary)
    {κ : Type*} [Finite κ] {A : κ → (b ⟶ P)} {S : κ → (a ⟶ P)} (hA : IsObjectCopies A)
    (hS : IsObjectCopies S) {c : κ → ℂ} (hc : ∀ p, star (c p) * c p = 1) {μ ν : ℝ} (hμ : 0 < μ)
    (hν : 0 < ν) (hb : traceForm b' (𝟙 b) (𝟙 b) = (μ ^ 2 : ℝ))
    (ha : traceForm a' (𝟙 a) (𝟙 a) = (ν ^ 2 : ℝ)) :
    ∃ T : (b ⟶ M) →ₗ[ℂ] (a ⟶ M),
      (∀ f, traceForm a' (T f) (T f) ≤ traceForm b' f f) ∧
      (∀ (W : Q ⟶ Q) (f), T (f ≫ γ.inv ≫ P ◁ W ≫ γ.hom) = T f ≫ γ.inv ≫ P ◁ W ≫ γ.hom) ∧
      (∀ p (u : 𝟙_ C ⟶ Q), T ((ρ_ b).inv ≫ (A p ⊗ₘ u) ≫ γ.hom) =
        ((μ / ν : ℝ) : ℂ) • c p • ((ρ_ a).inv ≫ (S p ⊗ₘ u) ≫ γ.hom)) ∧
      ∀ v : 𝟙_ C ⟶ P, (∀ p, v ≫ (A p)† = 0) →
        ∀ t : b ⟶ Q, T ((λ_ b).inv ≫ (v ⊗ₘ t) ≫ γ.hom) = 0 := by
  have hA' : IsObjectCopies fun p ↦ a ◁ (w.hom ≫ A p) := by
    have h (p q) : a ◁ (w.hom ≫ A p) ≫ (a ◁ (w.hom ≫ A q))† =
        a ◁ (w.hom ≫ (A p ≫ (A q)†) ≫ w.inv) := by
      simp only [DaggerMonoidal.dagger_whiskerLeft, DaggerCategory.dagger_comp, hw.dagger_hom,
        ← whiskerLeft_comp, Category.assoc]
    exact ⟨fun p ↦ by rw [h, hA.1]; simp, fun p q hpq ↦ by rw [h, hA.2 p q hpq]; simp⟩
  have hS' : IsObjectCopies fun p ↦ (ρ_ a).hom ≫ S p := by
    have h (p q) : ((ρ_ a).hom ≫ S p) ≫ ((ρ_ a).hom ≫ S q)† =
        (ρ_ a).hom ≫ (S p ≫ (S q)†) ≫ (ρ_ a).inv := by simp
    exact ⟨fun p ↦ by rw [h, hS.1]; simp, fun p q hpq ↦ by rw [h, hS.2 p q hpq]; simp⟩
  obtain ⟨θ, h₁, h₂, h₃⟩ := exists_partialIsometry hA' hS' hc
  let E : a ⊗ M ⟶ M := a ◁ γ.inv ≫ (α_ a P Q).inv ≫ θ ▷ Q ≫ γ.hom
  have hE : E ≫ E† ≫ E = E := by
    have h : θ ▷ Q ≫ θ† ▷ Q ≫ θ ▷ Q = θ ▷ Q := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, h₃]
    simp [E, hγ.dagger_hom, hγ.dagger_inv, reassoc_of% h]
  let T : (b ⟶ M) →ₗ[ℂ] (a ⟶ M) :=
    { toFun f := ((μ / ν : ℝ) : ℂ) • (((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) ≫ E)
      map_add' f g := by simp
      map_smul' r f := by
        simp only [Linear.comp_smul, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
          RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hT (f) : T f = ((μ / ν : ℝ) : ℂ) • (((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) ≫ E) := rfl
  have hw' (v : 𝟙_ C ⟶ P) (u : 𝟙_ C ⟶ Q) (f : b ⟶ M)
      (hf : w.hom ≫ f = (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ u) ≫ γ.hom) :
      T f = ((μ / ν : ℝ) : ℂ) • ((ρ_ a).inv ≫ (((ρ_ a).inv ≫ a ◁ v ≫ θ) ⊗ₘ u) ≫ γ.hom) := by
    rw [hT, hf]
    have := congrArg (· ≫ γ.hom) (whisker_unit_word θ v u)
    simp only [Category.assoc] at this
    rw [← this]
    simp [E]
  refine ⟨T, fun f ↦ ?_, fun W f ↦ ?_, fun p u ↦ ?_, fun v hv t ↦ ?_⟩
  · obtain ⟨hf, hf'⟩ := traceForm_unit_source (a := a) a' b' w hw f
    have h := traceForm_comp_le a' hE ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f))
    have hs (r : ℝ) (g : a ⟶ M) : traceForm a' ((r : ℂ) • g) ((r : ℂ) • g) =
        ((r ^ 2 : ℝ) : ℂ) * traceForm a' g g := by
      rw [traceForm_smul_left a']
      simp only [traceForm, trace, Linear.smul_comp, Linear.comp_smul,
        MonoidalLinear.whiskerLeft_smul, map_smul, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_pow]
      ring
    calc traceForm a' (T f) (T f) ≤ (((μ / ν) ^ 2 : ℝ) : ℂ) *
          traceForm a' ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) ((ρ_ a).inv ≫ a ◁ (w.hom ≫ f)) := by
          rw [hT, hs]
          exact mul_le_mul_of_nonneg_left h (Complex.zero_le_real.2 (sq_nonneg _))
      _ = traceForm b' f f := by
          have : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
          rw [hf', hf, ha, hb]
          push_cast
          field_simp
  · have h : a ◁ (γ.inv ≫ P ◁ W ≫ γ.hom) ≫ E = E ≫ γ.inv ≫ P ◁ W ≫ γ.hom := by
      simp only [E, whiskerLeft_comp, Category.assoc, ← whiskerLeft_comp_assoc a γ.hom,
        Iso.hom_inv_id, Iso.hom_inv_id_assoc, whiskerLeft_id, Category.id_comp]
      rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    rw [hT, hT, Linear.smul_comp, Category.assoc _ E, ← h]
    simp only [Category.assoc, whiskerLeft_comp]
  · refine (hw' (w.hom ≫ A p) u _ ?_).trans ?_
    · rw [unitors_inv_equal, rightUnitor_inv_naturality_assoc, whiskerRight_comp_tensorHom_assoc]
    · rw [h₁]
      simp [tensorHom_def]
  · refine (hw' v (w.hom ≫ t) _ ?_).trans ?_
    · rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom_assoc]
    · rw [h₂]
      · simp
      · intro p
        rw [DaggerMonoidal.dagger_whiskerLeft, ← whiskerLeft_comp, DaggerCategory.dagger_comp,
          ← Category.assoc, hv]
        simp

end Cut

section Words

variable {b X : C} {α β : Type*} {v : α → (𝟙_ C ⟶ X)}

/-- A word of unit letters is orthogonal to a word with a mark if the unit letters are orthogonal to
the mark. Auxiliary to `module: mark-transfer.exists`. -/
theorem unitWord_comp_markWord_dagger {c : b ⟶ X} (hc : ∀ x, v x ≫ c† = 0) {M : ℕ}
    (j : Fin M) (u w : Fin M → α) : unitWord v M u ≫ (markWord c v M j w)† = 0 := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    change ((λ_ (𝟙_ C)).inv ≫ (v (u 0) ⊗ₘ unitWord v M (Fin.tail u))) ≫ _ = 0
    cases j using Fin.cases with
    | zero =>
      change _ ≫ ((ρ_ b).inv ≫ (c ⊗ₘ unitWord v M (Fin.tail w)))† = 0
      simp [hc]
    | succ j =>
      change _ ≫ ((λ_ b).inv ≫ (v (w 0) ⊗ₘ markWord c v M j (Fin.tail w)))† = 0
      simp [ih]

/-- The words with one mark, for all positions and labels of the mark and all unit letters, are
orthonormal copies of the object of the mark. Auxiliary to `module: mark-transfer.exists`. -/
theorem isObjectCopies_markWord (hv : IsUnitCopies v) {c : α × β → (b ⟶ X)}
    (hc : IsObjectCopies c) (h₀ : ∀ x p, v x ≫ (c p)† = 0) (M : ℕ) :
    IsObjectCopies fun p : (Fin M → α) × Fin M × β ↦
      markWord (c (p.1 p.2.1, p.2.2)) v M p.2.1 p.1 := by
  classical
  have h₁ (p x) : c p ≫ (v x)† = 0 := by simpa using congrArg DaggerCategory.dagger (h₀ x p)
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [markWord_comp_dagger _ _ hv (h₁ _) fun x ↦ h₀ x _, ite_eq_left ⟨rfl, fun _ _ ↦ rfl⟩, hc.1]
  · obtain ⟨u, j, i⟩ := p
    obtain ⟨u', j', i'⟩ := q
    rw [markWord_comp_dagger _ _ hv (h₁ _) fun x ↦ h₀ x _]
    refine ite_eq_right_iff.2 fun ⟨hj, hu⟩ ↦ hc.2 _ _ fun h ↦ hpq ?_
    obtain rfl : j = j' := hj
    obtain ⟨hx, rfl⟩ := Prod.ext_iff.1 h
    obtain rfl : u = u' := funext fun l ↦ by
      obtain rfl | hl := eq_or_ne l j
      exacts [hx, hu l hl]
    rfl

omit [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsUnitaryFusionCategory C] in
/-- A unitary behind two morphisms drops out of their product. Auxiliary to
`module: mark-transfer.exists`. -/
theorem comp_iso_dagger {A A' Z Z' : C} {i : Z ≅ Z'} (hi : i.IsUnitary) (f : A ⟶ Z)
    (g : A' ⟶ Z) : (f ≫ i.hom) ≫ (g ≫ i.hom)† = f ≫ g† := by
  simp [hi.dagger_hom]

omit [Linear ℂ C] [MonoidalCategory C] [IsUnitaryFusionCategory C] in
/-- Orthonormal copies followed by a unitary are orthonormal copies. Auxiliary to
`module: mark-transfer.exists`. -/
theorem isObjectCopies_comp_iso {κ : Type*} {A : κ → C} {Z Z' : C} {i : Z ≅ Z'}
    (hi : i.IsUnitary) {f : ∀ p, A p ⟶ Z} (hf : IsObjectCopies f) :
    IsObjectCopies fun p ↦ f p ≫ i.hom :=
  ⟨fun p ↦ (comp_iso_dagger hi _ _).trans (hf.1 p),
    fun p q hpq ↦ (comp_iso_dagger hi _ _).trans (hf.2 p q hpq)⟩

end Words

section Word

variable {b Y : C} {α : Type*}

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A word of groups with the mark in the first `r` groups, regrouped to sites, and cut after these
groups. Auxiliary to `module: mark-transfer.exists`. -/
theorem markWord_cut_mark {q r k n : ℕ} (h₁ : r + k = n) (h : r * q + k * q = n * q)
    (c : b ⟶ tensorPow Y q) (v : α → (𝟙_ C ⟶ tensorPow Y q)) (y : Fin n → α) (x : Fin r) :
    markWord c v n (Fin.cast h₁ (Fin.castAdd k x)) y ≫ (blockPowerIso Y q n).hom =
      (ρ_ b).inv ≫
        ((markWord c v r x (fun i ↦ y (Fin.cast h₁ (Fin.castAdd k i))) ≫
            (blockPowerIso Y q r).hom) ⊗ₘ
          (unitWord v k (fun i ↦ y (Fin.cast h₁ (Fin.natAdd r i))) ≫
            (blockPowerIso Y q k).hom)) ≫ (tensorPowIso Y h).hom := by
  subst h₁
  have hy : y = Fin.append (fun i ↦ y (Fin.castAdd k i)) (fun i ↦ y (Fin.natAdd r i)) ∘
      Fin.cast rfl := (Fin.append_castAdd_natAdd (f := y)).symm
  conv_lhs => rw [hy, ← markWord_append_mark c v rfl]
  simp only [Category.assoc]
  rw [tensorPowIso_comp_blockPowerIso Y q rfl h]
  simp only [tensorHom_comp_tensorHom_assoc]
  rfl

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
/-- A word of groups with the mark behind the first `r` groups, regrouped to sites, and cut after
these groups. Auxiliary to `module: mark-transfer.exists`. -/
theorem markWord_cut_unit {q r k n : ℕ} (h₁ : r + k = n) (h : r * q + k * q = n * q)
    (c : b ⟶ tensorPow Y q) (v : α → (𝟙_ C ⟶ tensorPow Y q)) (y : Fin n → α) (x : Fin k) :
    markWord c v n (Fin.cast h₁ (Fin.natAdd r x)) y ≫ (blockPowerIso Y q n).hom =
      (λ_ b).inv ≫
        ((unitWord v r (fun i ↦ y (Fin.cast h₁ (Fin.castAdd k i))) ≫
            (blockPowerIso Y q r).hom) ⊗ₘ
          (markWord c v k x (fun i ↦ y (Fin.cast h₁ (Fin.natAdd r i))) ≫
            (blockPowerIso Y q k).hom)) ≫ (tensorPowIso Y h).hom := by
  subst h₁
  have hy : y = Fin.append (fun i ↦ y (Fin.castAdd k i)) (fun i ↦ y (Fin.natAdd r i)) ∘
      Fin.cast rfl := (Fin.append_castAdd_natAdd (f := y)).symm
  conv_lhs => rw [hy, ← markWord_append_unit c v rfl]
  simp only [Category.assoc]
  rw [tensorPowIso_comp_blockPowerIso Y q rfl h]
  simp only [tensorHom_comp_tensorHom_assoc]
  rfl

end Word

end CategoryTheory.Center
