/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BankGathering
public import CftAnyons.Results.Fusion.NaturalFamilyRules
public import CftAnyons.Results.Fusion.RingRotation

/-! # Transport at a cut of a periodic bank -/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem detailBend_bijective (a X E E' : C) [ExactPairing E E'] :
    Function.Bijective (detailBend a X E E') :=
  (@tensorRightHomEquiv C _ _ a E' E X (daggerSwap E E')).symm.bijective

private theorem bankTransportAt_apply (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (w : List Bool) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) (p : ℕ) (z : Center C)
    (f : z.1 ⟶ tensorPow D.obj.1 M) :
    bankTransportAt D D' w hM hN hK p z f =
      (ringRotation (z ⊗ (dualPow D' K).obj) D.obj.1 D'.obj.1 N ^
        ((p / M * N + (w.take (p % M)).count true : ℕ) : ℤ))
        (bankTransport D D' (w.rotate p) (by rwa [List.length_rotate])
          (by rwa [(List.rotate_perm w p).count_eq]) (by rwa [(List.rotate_perm w p).count_eq])
          z ((ringRotation z D.obj.1 D'.obj.1 M ^ (-(p : ℤ))) f)) := rfl

/-- The transport at every cut is bijective. `module: bank-cut-independence.bijective` -/
theorem bankTransportAt_bijective
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    (w : List Bool) {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N)
    (hK : w.count false = K) (p : ℕ) (z : Center C) :
    Function.Bijective (bankTransportAt D D' w hM hN hK p z) := by
  let := tensorPowPairing D D' K
  let u := w.rotate p
  let g := gather D u (by simpa [u] using hM)
    (by simpa only [u, (List.rotate_perm w p).count_eq] using hN)
    (by simpa only [u, (List.rotate_perm w p).count_eq] using hK)
  have hg := gather_unitary D u (by simpa [u] using hM)
    (by simpa only [u, (List.rotate_perm w p).count_eq] using hN)
    (by simpa only [u, (List.rotate_perm w p).count_eq] using hK)
  let e : _ ≅ _ := ⟨g, g†, hg.1, hg.2⟩
  have he : Function.Bijective (fun f : z.1 ⟶ _ ↦ f ≫ g) := by
    simpa [e, Linear.homCongr, Linear.leftComp_apply, Linear.rightComp_apply, Function.comp_def]
      using (Linear.homCongr ℂ (Iso.refl z.1) e).bijective
  let U := ringRotation z D.obj.1 D'.obj.1 M
  let V := ringRotation (z ⊗ (dualPow D' K).obj) D.obj.1 D'.obj.1 N
  exact (V ^ ((p / M * N + (w.take (p % M)).count true : ℕ) : ℤ)).bijective.comp
    ((detailBend_bijective _ _ _ _).comp (he.comp (U ^ (-(p : ℤ))).bijective))

private theorem bend_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' V : C)
    [ExactPairing Y Y'] (f : z₂.1 ⟶ Y ⊗ V) :
    bend ℂ z₁ Y Y' V (h.f ≫ f) = h.f ≫ bend ℂ z₂ Y Y' V f := by
  calc
    _ = 𝟙 z₁.1 ⊗≫ z₁.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₁.2.β Y').hom ≫ Y' ◁ h.f ≫ bendLeft Y' f) ▷ Y := by
      rw [← bendLeft_comp]
      rfl
    _ = 𝟙 z₁.1 ⊗≫ (z₁.1 ◁ (ε_ Y Y')† ≫ h.f ▷ (Y' ⊗ Y)) ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y := by
      rw [← h.comm_assoc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      change _ = h.f ≫ (𝟙 z₂.1 ⊗≫ z₂.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y)
      monoidal

private theorem ringRotation_symm_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    (ringRotation z₁ Y Y' M).symm (h.f ≫ f) = h.f ≫ (ringRotation z₂ Y Y' M).symm f := by
  cases M with
  | zero => rfl
  | succ m =>
    rw [ringRotation_succ_symm_apply, ringRotation_succ_symm_apply]
    exact (congrArg (· ≫ _) (bend_source h Y Y' (tensorPow Y m) f)).trans (Category.assoc ..)

private theorem ringRotation_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (f : z₂.1 ⟶ tensorPow Y M) :
    ringRotation z₁ Y Y' M (h.f ≫ f) = h.f ≫ ringRotation z₂ Y Y' M f := by
  apply (ringRotation z₁ Y Y' M).symm.injective
  rw [LinearEquiv.symm_apply_apply, ringRotation_symm_source, LinearEquiv.symm_apply_apply]

private theorem pow_intertwines {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (e : A ≃ₗ[ℂ] A) (d : B ≃ₗ[ℂ] B)
    (s : B → A) (h : ∀ b, e (s b) = s (d b)) (n : ℕ) (b : B) :
    (e ^ n) (s b) = s ((d ^ n) b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]

private theorem ringRotation_zpow_source {z₁ z₂ : Center C} (h : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (p : ℤ) (f : z₂.1 ⟶ tensorPow Y M) :
    (ringRotation z₁ Y Y' M ^ p) (h.f ≫ f) = h.f ≫ (ringRotation z₂ Y Y' M ^ p) f := by
  cases p with
  | ofNat n => exact pow_intertwines _ _ _ (ringRotation_source h Y Y' M) n f
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow]
    exact pow_intertwines _ _ _ (ringRotation_symm_source h Y Y' M) (n + 1) f

private theorem bankTransport_source (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (u : List Bool) {M N K : ℕ} (hM : u.length = M)
    (hN : u.count true = N) (hK : u.count false = K) {z₁ z₂ : Center C} (h : z₁ ⟶ z₂)
    (f : z₂.1 ⟶ tensorPow D.obj.1 M) :
    bankTransport D D' u hM hN hK z₁ (h.f ≫ f) =
      h.f ▷ (dualPow D' K).obj.1 ≫ bankTransport D D' u hM hN hK z₂ f := by
  simp only [bankTransport, LinearMap.comp_apply, Linear.rightComp_apply, detailBend,
    LinearMap.coe_mk, AddHom.coe_mk, comp_whiskerRight, Category.assoc]

/-- Transport is natural in morphisms of the puncture. `module: bank-cut-independence.natural` -/
theorem bankTransportAt_comp
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (w : List Bool) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) (p : ℕ) (z₁ z₂ : Center C)
    (_hz₁ : z₁.2.IsUnitary) (_hz₂ : z₂.2.IsUnitary) (h : z₁ ⟶ z₂)
    (f : z₂.1 ⟶ tensorPow D.obj.1 M) :
    bankTransportAt D D' w hM hN hK p z₁ (h.f ≫ f) =
      h.f ▷ (dualPow D' K).obj.1 ≫ bankTransportAt D D' w hM hN hK p z₂ f := by
  rw [bankTransportAt_apply, bankTransportAt_apply, ringRotation_zpow_source h,
    bankTransport_source D D']
  exact ringRotation_zpow_source (h ▷ (dualPow D' K).obj) D.obj.1 D'.obj.1 N _ _

private theorem traceForm_detailBend {a X E E' : C} (a' : C)
    [ExactPairing a a'] [ExactPairing E E'] [IsStandard E E'] (f g : a ⟶ X ⊗ E) :
    letI := daggerSwap E E'
    traceForm (E ⊗ a') (detailBend a X E E' f) (detailBend a X E E' g) =
      traceForm a' f g := by
  let := daggerSwap E E'
  apply congrArg unitScalar
  rw [trace_tensor_dual]
  congr 1
  have undo (k : a ⟶ X ⊗ E) :
      (ρ_ a).inv ≫ a ◁ (ε_ E E')† ≫ (α_ a E' E).inv ≫ (detailBend a X E E' k) ▷ E
        = k :=
    (@tensorRightHomEquiv C _ _ a E' E X (daggerSwap E E')).right_inv k
  conv_rhs => rw [← undo g, ← undo f]
  simp [monoidalComp]

private theorem traceForm_bankTransport
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (w : List Bool) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) (z : Center C)
    (a' : C) [ExactPairing z.1 a'] :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ∀ f g, traceForm ((tensorPow D K).obj.1 ⊗ a') (bankTransport D D' w hM hN hK z f)
      (bankTransport D D' w hM hN hK z g) = traceForm a' f g := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  have := isStandard_tensorPowPairing D D' K
  intro f g
  simp only [bankTransport, LinearMap.comp_apply, Linear.rightComp_apply, traceForm_detailBend]
  apply congrArg unitScalar
  congr 1
  simp only [DaggerCategory.dagger_comp, Category.assoc,
    reassoc_of% (gather_unitary D w hM hN hK).1]

private theorem isometry_zpow {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    (e : A ≃ₗ[ℂ] A) (b : A → A → B) (h : ∀ f g, b (e f) (e g) = b f g)
    (p : ℤ) (f g : A) : b ((e ^ p) f) ((e ^ p) g) = b f g := by
  have pow (d : A ≃ₗ[ℂ] A) (hd : ∀ f g, b (d f) (d g) = b f g) (n : ℕ) :
      b ((d ^ n) f) ((d ^ n) g) = b f g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hd, ih]
  cases p with
  | ofNat n => exact pow e h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow e⁻¹ (fun f g ↦ by
      simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using
        (h (e.symm f) (e.symm g)).symm) (n + 1)

/-- The bank transport at any cut preserves the trace form.
`module: bank-cut-independence.isometry` -/
theorem traceForm_bankTransportAt
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (_hc : IsCentralPairing D D') (w : List Bool)
    {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (p : ℕ) (z : Center C) (hz : z.2.IsUnitary) (a' : C) [ExactPairing z.1 a']
    [IsStandard z.1 a'] :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ∀ f g, traceForm ((tensorPow D K).obj.1 ⊗ a') (bankTransportAt D D' w hM hN hK p z f)
      (bankTransportAt D D' w hM hN hK p z g) = traceForm a' f g := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  have := isStandard_tensorPowPairing D D' K
  have := isStandard_daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  let zᵤ : (Center.isUnitary C).FullSubcategory := ⟨z, hz⟩
  have hq : (z ⊗ (dualPow D' K).obj).2.IsUnitary := (zᵤ ⊗ dualPow D' K).property
  intro f g
  rw [bankTransportAt_apply, bankTransportAt_apply]
  let q := z ⊗ (dualPow D' K).obj
  let A' := (tensorPow D K).obj.1 ⊗ a'
  let pq : ExactPairing q.1 A' := ExactPairing.tensor (X₁ := z.1) (X₂ := (dualPow D' K).obj.1)
  have hs : IsStandard q.1 A' :=
    isStandard_tensor (X := z.1) (X' := a') (Y := (dualPow D' K).obj.1)
      (Y' := (tensorPow D K).obj.1)
  let U := ringRotation q D.obj.1 D'.obj.1 N
  let V := ringRotation z D.obj.1 D'.obj.1 M
  let k := ((p / M * N + (w.take (p % M)).count true : ℕ) : ℤ)
  let t := bankTransport D D' (w.rotate p) (M := M) (N := N) (K := K) (by rwa [List.length_rotate])
    (by rwa [(List.rotate_perm w p).count_eq]) (by rwa [(List.rotate_perm w p).count_eq]) z
  exact (isometry_zpow U (traceForm A') (traceForm_ringRotation q hq A' D.obj.1 D'.obj.1 N)
      k (t ((V ^ (-(p : ℤ))) f)) (t ((V ^ (-(p : ℤ))) g))).trans
    ((traceForm_bankTransport D D' (w.rotate p) _ _ _ z a' _ _).trans
      (isometry_zpow V (traceForm a') (traceForm_ringRotation z hz a' D.obj.1 D'.obj.1 M) _ f g))

section Cut

private theorem traceForm_bendForCut (z : Center C) (hz : z.2.IsUnitary) (a' Y B V : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y B] [IsStandard Y B]
    (f g : z.1 ⟶ Y ⊗ V) :
    traceForm a' (bend ℂ z Y B V f) (bend ℂ z Y B V g) = traceForm a' f g := by
  let swap := daggerSwap Y B
  have := isStandard_daggerSwap Y B
  let t (j : z.1 ⟶ Y ⊗ V) := (z.2.β B).hom ≫ bendLeft B j
  have undo (j : z.1 ⟶ Y ⊗ V) : detailBend z.1 V Y B (bend ℂ z Y B V j) = t j := by
    have h := (@tensorRightHomEquiv C _ _ z.1 B Y V (daggerSwap Y B)).left_inv (t j)
    change detailBend z.1 V Y B
      ((ρ_ z.1).inv ≫ z.1 ◁ (ε_ Y B)† ≫ (α_ z.1 B Y).inv ≫ t j ▷ Y) = t j at h
    simpa [bend, monoidalComp, t] using h
  rw [← traceForm_detailBend (E' := B), undo, undo]
  apply congrArg unitScalar
  simp only [t, DaggerCategory.dagger_comp, (hz B).dagger_hom, Category.assoc]
  have ha :
      (z.2.β B).hom ≫ bendLeft B g ≫ (bendLeft B f)† ≫ (z.2.β B).inv =
        ((z.2.β B).hom ≫ bendLeft B g ≫ (bendLeft B f)†) ≫ (z.2.β B).inv := by
    simp only [Category.assoc]
  refine (congrArg (trace (z.1 ⊗ B) (Y ⊗ a')) ha).trans ?_
  refine (trace_comp_comm (X' := a' ⊗ Y) (Y' := Y ⊗ a') (z.2.β B).inv _).trans ?_
  rw [Iso.inv_hom_id_assoc, trace_tensor]
  congr 1
  change 𝟙 z.1 ⊗≫ ((η_ Y B)†)† ▷ z.1 ⊗≫
    Y ◁ (bendLeft B g ≫ (bendLeft B f)†) ⊗≫ (η_ Y B)† ▷ z.1 ⊗≫ 𝟙 z.1 = _
  have hf := congrArg DaggerCategory.dagger (coevaluation_bendLeft B f)
  simp only [monoidalComp, DaggerCategory.dagger_comp, DaggerMonoidal.dagger_whiskerLeft,
    DaggerMonoidal.dagger_whiskerRight] at hf
  conv_rhs => rw [← coevaluation_bendLeft B g, ← hf]
  simp [monoidalComp]

private theorem unitary_of_tracePrecomp {A A' : C} [ExactPairing A A'] [IsStandard A A']
    (t : A ⟶ A) (hs : Function.Surjective (fun f : A ⟶ A ↦ t ≫ f))
    (ht : ∀ f g : A ⟶ A, traceForm A' (t ≫ f) (t ≫ g) = traceForm A' f g) :
    t ≫ t† = 𝟙 A ∧ t† ≫ t = 𝟙 A := by
  have htr (g : A ⟶ A) : trace A A' (t ≫ g ≫ t†) = trace A A' g := by
    simpa [traceForm, DaggerCategory.dagger_comp, Category.assoc] using
      unitScalar_injective (ht (𝟙 _) g)
  have he : t† ≫ t = 𝟙 A := by
    let d := t† ≫ t - 𝟙 A
    have h : trace A A' (d ≫ d†) = 0 := by
      change trace A A' ((t† ≫ t - 𝟙 A) ≫ d†) = 0
      rw [Preadditive.sub_comp, Category.id_comp]
      have hsub (x y : A ⟶ A) : trace A A' (x - y) = trace A A' x - trace A A' y := by
        have hxy : A' ◁ (x - y) = A' ◁ x - A' ◁ y := (tensorLeft A').map_sub
        simp [trace, hxy]
      rw [hsub, Category.assoc, trace_comp_comm (X' := A') (Y' := A') (t ≫ d†) t†, Category.assoc,
        htr, sub_self]
    exact sub_eq_zero.mp ((trace_comp_dagger_eq_zero_iff A').mp h)
  obtain ⟨s, hs⟩ := hs (𝟙 A)
  change t ≫ s = 𝟙 A at hs
  have hsd : s = t† := by
    calc
      s = (t† ≫ t) ≫ s := by rw [he, Category.id_comp]
      _ = t† := by rw [Category.assoc, hs, Category.comp_id]
  exact ⟨hsd ▸ hs, he⟩

private theorem cap_pow_central (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (hc : IsCentralPairing D D') (k : ℕ) :
    letI := tensorPowPairing D D' k
    ∃ c : (tensorPow D k).obj ⊗ (dualPow D' k).obj ⟶ 𝟙_ (Center C),
      c.f = (η_ (tensorPow D k).obj.1 (dualPow D' k).obj.1)† := by
  induction k with
  | zero => exact ⟨(ρ_ _).hom, (DaggerMonoidal.rightUnitor_isUnitary (𝟙_ C)).dagger_inv.symm⟩
  | succ k ih =>
    let := tensorPowPairing D D' k
    obtain ⟨c, hc'⟩ := ih
    obtain ⟨r, hr⟩ := hc.1
    let hD : (D.obj ⊗ D'.obj).2.IsUnitary := (D ⊗ D').property
    let r' := daggerHom (𝟙_ (isUnitary C).FullSubcategory).property hD r
    let E := (tensorPow D k).obj
    let Q := (dualPow D' k).obj
    let cnew : (D.obj ⊗ E) ⊗ (Q ⊗ D'.obj) ⟶ 𝟙_ (Center C) :=
      (α_ (D.obj ⊗ E) Q D'.obj).inv ≫ (α_ D.obj E Q).hom ▷ D'.obj ≫
        (D.obj ◁ c) ▷ D'.obj ≫ (ρ_ D.obj).hom ▷ D'.obj ≫ r'
    refine ⟨cnew, ?_⟩
    change cnew.f = (η_ (D.obj.1 ⊗ E.1) (Q.1 ⊗ D'.obj.1))†
    erw [tensor_coevaluation_eq]
    have hr' : r'.f = (η_ D.obj.1 D'.obj.1)† := congrArg DaggerCategory.dagger hr
    simp only [cnew, hc', hr', tensor_fst, comp_f, whiskerLeft_f, whiskerRight_f,
      associator_hom_f, associator_inv_f, rightUnitor_hom_f, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_associator_hom, DaggerCategory.dagger_associator_inv,
      DaggerCategory.dagger_leftUnitor_inv, DaggerMonoidal.dagger_whiskerLeft,
      DaggerMonoidal.dagger_whiskerRight]
    monoidal

private def snocIso (Y : C) (n : ℕ) : tensorPow Y n ⊗ Y ≅ tensorPow Y (n + 1) :=
  whiskerLeftIso (tensorPow Y n) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl

private noncomputable def detailSnoc (D : (isUnitary C).FullSubcategory) (k : ℕ) :
    (tensorPow D k).obj.1 ⊗ D.obj.1 ≅ (tensorPow D (k + 1)).obj.1 :=
  ((isUnitary C).ι ⋙ forget C).mapIso
    (whiskerLeftIso (tensorPow D k) (ρ_ D).symm ≪≫ tensorPowIso D (n := 1) rfl)

private theorem cup_pow_central (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (hc : IsCentralPairing D D') (k : ℕ) :
    letI := tensorPowPairing D D' k
    ∃ c : 𝟙_ (Center C) ⟶ (dualPow D' k).obj ⊗ (tensorPow D k).obj,
      c.f = (ε_ (tensorPow D k).obj.1 (dualPow D' k).obj.1)† := by
  induction k with
  | zero =>
    refine ⟨(ρ_ _).inv, ?_⟩
    rw [rightUnitor_inv_f]
    exact (DaggerMonoidal.rightUnitor_isUnitary (𝟙_ C)).dagger_hom.symm
  | succ k ih =>
    let := tensorPowPairing D D' k
    obtain ⟨c, hc'⟩ := ih
    obtain ⟨r, hr⟩ := hc.2
    let hD : (D'.obj ⊗ D.obj).2.IsUnitary := (D' ⊗ D).property
    let r' := daggerHom hD (𝟙_ (isUnitary C).FullSubcategory).property r
    let E := (tensorPow D k).obj
    let Q := (dualPow D' k).obj
    -- Insert the site cup between the two powers.
    let cnew' : 𝟙_ (Center C) ⟶ (Q ⊗ D'.obj) ⊗ (D.obj ⊗ E) :=
      c ≫ (ρ_ Q).inv ▷ E ≫ (Q ◁ r') ▷ E ≫
        (α_ Q D'.obj D.obj).inv ▷ E ≫ (α_ (Q ⊗ D'.obj) D.obj E).hom
    refine ⟨cnew', ?_⟩
    change cnew'.f = (ε_ (D.obj.1 ⊗ E.1) (Q.1 ⊗ D'.obj.1))†
    erw [tensor_evaluation_eq]
    have hr' : r'.f = (ε_ D.obj.1 D'.obj.1)† := congrArg DaggerCategory.dagger hr
    simp only [cnew', hc', hr', tensor_fst, comp_f, whiskerLeft_f, whiskerRight_f,
      associator_hom_f, associator_inv_f, rightUnitor_inv_f, DaggerCategory.dagger_comp,
      DaggerCategory.dagger_associator_hom, DaggerCategory.dagger_associator_inv,
      DaggerCategory.dagger_leftUnitor_hom, DaggerMonoidal.dagger_whiskerLeft,
      DaggerMonoidal.dagger_whiskerRight]
    monoidal

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem cap_slide {E Q : Center C} (c : E ⊗ Q ⟶ 𝟙_ (Center C)) (Y : C) :
    let t : E.1 ⊗ Q.1 ⟶ 𝟙_ C := c.f
    (E.2.β Y).hom ▷ Q.1 ⊗≫ Y ◁ t ⊗≫ 𝟙 Y =
      𝟙 ((E.1 ⊗ Y) ⊗ Q.1) ⊗≫ E.1 ◁ (Q.2.β Y).inv ⊗≫ t ▷ Y ⊗≫ 𝟙 Y := by
  let t : E.1 ⊗ Q.1 ⟶ 𝟙_ C := c.f
  change (E.2.β Y).hom ▷ Q.1 ⊗≫ Y ◁ t ⊗≫ 𝟙 Y =
    𝟙 ((E.1 ⊗ Y) ⊗ Q.1) ⊗≫ E.1 ◁ (Q.2.β Y).inv ⊗≫ t ▷ Y ⊗≫ 𝟙 Y
  have hc : t ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv =
      ((α_ E.1 Q.1 Y).hom ≫ E.1 ◁ (Q.2.β Y).hom ≫ (α_ E.1 Y Q.1).inv ≫
        (E.2.β Y).hom ▷ Q.1 ≫ (α_ Y E.1 Q.1).hom) ≫ Y ◁ t := by
    have h := c.comm Y
    simp only [tensorUnit_β, tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom] at h
    exact h
  calc
    _ = 𝟙 ((E.1 ⊗ Y) ⊗ Q.1) ⊗≫ E.1 ◁ ((Q.2.β Y).inv ≫ (Q.2.β Y).hom) ⊗≫
        (E.2.β Y).hom ▷ Q.1 ⊗≫ Y ◁ t ⊗≫ 𝟙 Y := by
      simp only [Iso.inv_hom_id, whiskerLeft_id]
      monoidal
    _ = 𝟙 ((E.1 ⊗ Y) ⊗ Q.1) ⊗≫ E.1 ◁ (Q.2.β Y).inv ⊗≫
        (((α_ E.1 Q.1 Y).hom ≫ E.1 ◁ (Q.2.β Y).hom ≫ (α_ E.1 Y Q.1).inv ≫
          (E.2.β Y).hom ▷ Q.1 ≫ (α_ Y E.1 Q.1).hom) ≫ Y ◁ t) ⊗≫ 𝟙 Y := by monoidal
    _ = _ := by rw [← hc]; monoidal

private theorem retained_bend (z E Q : Center C) (Y B X : C)
    [ExactPairing Y B] [ExactPairing E.1 Q.1]
    (c : E ⊗ Q ⟶ 𝟙_ (Center C)) (hc : c.f = (η_ E.1 Q.1)†)
    (f : z.1 ⟶ Y ⊗ (X ⊗ E.1)) :
    detailBend z.1 (X ⊗ Y) E.1 Q.1
      (bend ℂ z Y B (X ⊗ E.1) f ⊗≫ X ◁ (E.2.β Y).hom ⊗≫
        𝟙 ((X ⊗ Y) ⊗ E.1)) =
    bend ℂ (z ⊗ Q) Y B X
      (detailBend z.1 (Y ⊗ X) E.1 Q.1 (f ≫ (α_ Y X E.1).inv)) := by
  let a := z.1
  let P := E.1
  let S := Q.1
  let cup := (ε_ Y B)†
  let φ : a ⊗ B ⟶ X ⊗ P := (z.2.β B).hom ≫ bendLeft B f
  let t : P ⊗ S ⟶ 𝟙_ C := c.f
  have sl : (E.2.β Y).hom ▷ S ⊗≫ Y ◁ t ⊗≫ 𝟙 Y =
      𝟙 ((P ⊗ Y) ⊗ S) ⊗≫ P ◁ (Q.2.β Y).inv ⊗≫ t ▷ Y ⊗≫ 𝟙 Y := cap_slide c Y
  have nat : 𝟙 S ⊗≫ cup ▷ S ⊗≫ B ◁ (Q.2.β Y).inv ⊗≫ 𝟙 (B ⊗ (S ⊗ Y)) =
      𝟙 S ⊗≫ S ◁ cup ⊗≫ (Q.2.β B).hom ▷ Y ⊗≫ 𝟙 (B ⊗ (S ⊗ Y)) := by
    have h := HalfBraiding.whiskerLeft_comp_β_whiskerRight Q.2 cup
    calc
      _ = (ρ_ S).inv ≫
          ((ρ_ S).hom ≫ (λ_ S).inv ≫ cup ▷ S ≫ (α_ B Y S).hom ≫
            B ◁ (Q.2.β Y).inv ≫ (α_ B S Y).inv) ≫ (α_ B S Y).hom := by monoidal
      _ = _ := by rw [← h]; monoidal
  calc
    _ = 𝟙 (a ⊗ S) ⊗≫ (a ◁ cup) ▷ S ⊗≫ φ ▷ (Y ⊗ S) ⊗≫
        X ◁ ((E.2.β Y).hom ▷ S ⊗≫ Y ◁ t ⊗≫ 𝟙 Y) ⊗≫ 𝟙 (X ⊗ Y) := by
      have ht : t = (η_ E.1 Q.1)† := hc
      simp only [detailBend, LinearMap.coe_mk, AddHom.coe_mk, ← ht, bend_apply, φ, cup, bendLeft]
      monoidal
    _ = 𝟙 (a ⊗ S) ⊗≫ a ◁ (𝟙 S ⊗≫ cup ▷ S ⊗≫ B ◁ (Q.2.β Y).inv ⊗≫ 𝟙 (B ⊗ (S ⊗ Y))) ⊗≫
        φ ▷ (S ⊗ Y) ⊗≫ (X ◁ t) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by
      rw [sl]
      calc
        _ = 𝟙 (a ⊗ S) ⊗≫ (a ◁ cup) ▷ S ⊗≫
            (φ ▷ (Y ⊗ S) ≫ (X ⊗ P) ◁ (Q.2.β Y).inv) ⊗≫
              (X ◁ t) ▷ Y ⊗≫ 𝟙 (X ⊗ Y) := by monoidal
        _ = _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [nat]
      erw [bend_apply, tensor_β]
      simp only [detailBend, LinearMap.coe_mk, AddHom.coe_mk, ← hc, φ, bendLeft, a, P, S, cup, t]
      simp only [tensor_fst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      let cap : E.1 ⊗ Q.1 ⟶ 𝟙_ C := c.f
      let h : z.1 ⊗ Q.1 ⟶ (z.1 ⊗ B) ⊗ (Q.1 ⊗ Y) :=
        𝟙 _ ⊗≫ z.1 ◁ (Q.1 ◁ (ε_ Y B)†) ⊗≫ (z.1 ◁ (Q.2.β B).hom) ▷ Y ⊗≫ 𝟙 _
      calc
        _ = h ⊗≫ (z.2.β B).hom ▷ (Q.1 ⊗ Y) ⊗≫ (B ◁ f) ▷ (Q.1 ⊗ Y) ⊗≫
            ((ε_ Y B ▷ (X ⊗ (E.1 ⊗ Q.1))) ≫ (𝟙_ C) ◁ (X ◁ cap)) ▷ Y ⊗≫
            𝟙 (X ⊗ Y) := by
          dsimp only [h, cap]
          monoidal
        _ = _ := by
          rw [← whisker_exchange (ε_ Y B) (X ◁ cap)]
          dsimp only [h, cap]
          monoidal

/-- The change of transport when a detail factor moves to the end of a word. The
retained output here can be any object, so this construction has a Yoneda representative. -/
private noncomputable def detailMove (z D E Q : Center C) (B : C)
    [ExactPairing D.1 B] [ExactPairing (D.1 ⊗ E.1) Q.1]
    (r : E.1 ⊗ D.1 ≅ D.1 ⊗ E.1) (X : C) :
    (z.1 ⊗ Q.1 ⟶ X) ≃ (z.1 ⊗ Q.1 ⟶ X) :=
  let a := z.1
  let Y := D.1
  let P := Y ⊗ E.1
  let b (V : C) := @tensorRightHomEquiv C _ _ a Q.1 P V (daggerSwap P Q.1)
  (b X).trans <|
    (Linear.homCongr ℂ (Iso.refl a)
      ((α_ X Y E.1).symm ≪≫ whiskerRightIso (D.2.β X).symm E.1 ≪≫ α_ Y X E.1)).toEquiv.trans <|
    (bendEquiv z Y B (X ⊗ E.1)).toEquiv.trans <|
    (Linear.homCongr ℂ (Iso.refl a)
      (α_ X E.1 Y ≪≫ whiskerLeftIso X r)).toEquiv.trans (b X).symm

private theorem detailMove_apply (z D E Q : Center C) (B : C)
    [ExactPairing D.1 B] [ExactPairing (D.1 ⊗ E.1) Q.1]
    (r : E.1 ⊗ D.1 ≅ D.1 ⊗ E.1) (X : C) (j : z.1 ⊗ Q.1 ⟶ X) :
    detailMove z D E Q B r X j =
      detailBend z.1 X (D.1 ⊗ E.1) Q.1
        (bend ℂ z D.1 B (X ⊗ E.1)
          ((ρ_ z.1).inv ≫ z.1 ◁ (ε_ (D.1 ⊗ E.1) Q.1)† ≫ (α_ z.1 Q.1 (D.1 ⊗ E.1)).inv ≫
            j ▷ (D.1 ⊗ E.1) ≫ (α_ X D.1 E.1).inv ≫ (D.2.β X).inv ▷ E.1 ≫
              (α_ D.1 X E.1).hom) ≫ (α_ X E.1 D.1).hom ≫ X ◁ r.hom) := by
  let b := daggerSwap (D.1 ⊗ E.1) Q.1
  have he : η_ Q.1 (D.1 ⊗ E.1) = (ε_ (D.1 ⊗ E.1) Q.1)† := rfl
  have hc : ε_ Q.1 (D.1 ⊗ E.1) = (η_ (D.1 ⊗ E.1) Q.1)† := rfl
  simp [detailMove, tensorRightHomEquiv, detailBend, Linear.homCongr, he, hc, b]

private theorem detailBend_output {a X X' P Q : C} [ExactPairing P Q]
    (k : a ⟶ X ⊗ P) (v : X ⟶ X') :
    detailBend a X' P Q (k ≫ v ▷ P) = detailBend a X P Q k ≫ v := by
  simp only [detailBend, LinearMap.coe_mk, AddHom.coe_mk]
  calc
    _ = k ▷ Q ⊗≫ (v ▷ (P ⊗ Q) ≫ X' ◁ (η_ P Q)†) ⊗≫ 𝟙 X' := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem detailMove_factor (z D E Q : Center C) (B : C)
    [ExactPairing D.1 B] [ExactPairing (D.1 ⊗ E.1) Q.1]
    (r : E.1 ⊗ D.1 ≅ D.1 ⊗ E.1) (X : C) (f : z.1 ⊗ Q.1 ⟶ X) :
    let b := @tensorRightHomEquiv C _ _ z.1 Q.1 (D.1 ⊗ E.1) X (daggerSwap _ _)
    let i := (α_ X D.1 E.1).symm ≪≫ whiskerRightIso (D.2.β X).symm E.1 ≪≫ α_ D.1 X E.1
    let j := α_ X E.1 D.1 ≪≫ whiskerLeftIso X r
    detailMove z D E Q B r X f =
      detailBend z.1 X (D.1 ⊗ E.1) Q.1
        (bend ℂ z D.1 B (X ⊗ E.1) (b f ≫ i.hom) ≫ j.hom) := by
  let := daggerSwap (D.1 ⊗ E.1) Q.1
  have hc : ε_ Q.1 (D.1 ⊗ E.1) = (η_ (D.1 ⊗ E.1) Q.1)† := rfl
  simp [detailMove, tensorRightHomEquiv, detailBend, Linear.homCongr, hc]

private theorem detailMove_natural (z D E Q : Center C) (B : C)
    [ExactPairing D.1 B] [ExactPairing (D.1 ⊗ E.1) Q.1]
    (r : E.1 ⊗ D.1 ≅ D.1 ⊗ E.1) {X X' : C}
    (j : z.1 ⊗ Q.1 ⟶ X) (v : X ⟶ X') :
    detailMove z D E Q B r X' (j ≫ v) = detailMove z D E Q B r X j ≫ v := by
  rw [detailMove_apply, detailMove_apply]
  have hβ : (D.2.β X).inv ≫ D.1 ◁ v = v ▷ D.1 ≫ (D.2.β X').inv := by
    apply (cancel_mono (D.2.β X').hom).mp
    simp only [Category.assoc, D.2.naturality, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  have h (u : z.1 ⟶ X ⊗ (D.1 ⊗ E.1)) :
      (u ≫ (v ▷ (D.1 ⊗ E.1)) ≫ (α_ X' D.1 E.1).inv ≫ (D.2.β X').inv ▷ E.1 ≫
        (α_ D.1 X' E.1).hom) =
      (u ≫ (α_ X D.1 E.1).inv ≫ (D.2.β X).inv ▷ E.1 ≫
        (α_ D.1 X E.1).hom) ≫ D.1 ◁ (v ▷ E.1) := by
    calc
      _ = u ⊗≫ ((v ▷ D.1) ≫ (D.2.β X').inv) ▷ E.1 ⊗≫ 𝟙 (D.1 ⊗ (X' ⊗ E.1)) := by
        monoidal
      _ = _ := by rw [← hβ]; monoidal
  let a := z.1
  let P := D.1 ⊗ E.1
  let u : a ⟶ X ⊗ P := (ρ_ a).inv ≫ a ◁ (ε_ P Q.1)† ≫ (α_ a Q.1 P).inv ≫ j ▷ P
  let k := u ≫ (α_ X D.1 E.1).inv ≫ (D.2.β X).inv ▷ E.1 ≫ (α_ D.1 X E.1).hom
  have hu : (ρ_ a).inv ≫ a ◁ (ε_ P Q.1)† ≫ (α_ a Q.1 P).inv ≫ (j ≫ v) ▷ P ≫
      (α_ X' D.1 E.1).inv ≫ (D.2.β X').inv ▷ E.1 ≫ (α_ D.1 X' E.1).hom =
      k ≫ D.1 ◁ (v ▷ E.1) := by
    simpa only [u, k, comp_whiskerRight, Category.assoc] using h u
  erw [hu, bend_comp_whiskerLeft]
  have hv : (v ▷ E.1) ▷ D.1 ≫ (α_ X' E.1 D.1).hom ≫ X' ◁ r.hom =
      (α_ X E.1 D.1).hom ≫ X ◁ r.hom ≫ v ▷ P := by
    calc
      _ = 𝟙 ((X ⊗ E.1) ⊗ D.1) ⊗≫ (v ▷ (E.1 ⊗ D.1) ≫ X' ◁ r.hom) ⊗≫ 𝟙 (X' ⊗ P) := by
        monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [Category.assoc, hv, ← Category.assoc (α_ X E.1 D.1).hom, ← Category.assoc,
    detailBend_output]
  simp only [k, u, a, P, Category.assoc]

private theorem detailMove_isometry (z D E Q : Center C) (B a' : C)
    [ExactPairing D.1 B] [IsStandard D.1 B] [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing (D.1 ⊗ E.1) Q.1] [hP : IsStandard (D.1 ⊗ E.1) Q.1]
    (hz : z.2.IsUnitary) (hD : D.2.IsUnitary)
    (r : E.1 ⊗ D.1 ≅ D.1 ⊗ E.1) (hr : r.IsUnitary) (X : C) :
    letI := daggerSwap (D.1 ⊗ E.1) Q.1
    ∀ f g, traceForm ((D.1 ⊗ E.1) ⊗ a') (detailMove z D E Q B r X f)
      (detailMove z D E Q B r X g) = traceForm ((D.1 ⊗ E.1) ⊗ a') f g := by
  let := daggerSwap (D.1 ⊗ E.1) Q.1
  intro f g
  let b := @tensorRightHomEquiv C _ _ z.1 Q.1 (D.1 ⊗ E.1) X (daggerSwap _ _)
  let i := (α_ X D.1 E.1).symm ≪≫ whiskerRightIso (D.2.β X).symm E.1 ≪≫ α_ D.1 X E.1
  let j := α_ X E.1 D.1 ≪≫ whiskerLeftIso X r
  have hi : i.IsUnitary :=
    (DaggerMonoidal.associator_isUnitary ..).symm.trans (((hD X).symm.whiskerRight _).trans
      (DaggerMonoidal.associator_isUnitary ..))
  have hj : j.IsUnitary := (DaggerMonoidal.associator_isUnitary ..).trans (hr.whiskerLeft X)
  have hb (x : z.1 ⊗ Q.1 ⟶ X) : detailBend z.1 X (D.1 ⊗ E.1) Q.1 (b x) = x :=
    b.left_inv x
  have h (x : z.1 ⊗ Q.1 ⟶ X) : detailMove z D E Q B r X x =
      detailBend z.1 X (D.1 ⊗ E.1) Q.1
        (bend ℂ z D.1 B (X ⊗ E.1) (b x ≫ i.hom) ≫ j.hom) :=
    detailMove_factor z D E Q B r X x
  rw [h, h]
  rw [traceForm_detailBend a', traceForm_comp_hom a' hj, traceForm_bendForCut z hz a',
    traceForm_comp_hom a' hi]
  exact (traceForm_detailBend (E := D.1 ⊗ E.1) (E' := Q.1) a'
    (b f) (b g)).symm.trans (congrArg₂ (traceForm ((D.1 ⊗ E.1) ⊗ a')) (hb f) (hb g))

omit [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem cutExponent_succ (w : List Bool) (hw : 0 < w.length) (p : ℕ)
    (b : Bool) (u : List Bool) (h : w.rotate p = b :: u) :
    (p + 1) / w.length * w.count true + (w.take ((p + 1) % w.length)).count true =
      p / w.length * w.count true + (w.take (p % w.length)).count true + [b].count true := by
  let m := w.length
  let q := p / m
  let r := p % m
  have hr : r < m := Nat.mod_lt _ hw
  have hp : p + 1 = m * q + (r + 1) := by
    rw [← Nat.add_assoc]
    exact congrArg (· + 1) (Nat.div_add_mod p m).symm
  have hb : w[r] = b := by
    have hh : (w.rotate r).head? = some b :=
      congrArg List.head? ((List.rotate_mod w p).trans h)
    rw [List.head?_rotate hr, List.getElem?_eq_getElem hr, Option.some.injEq] at hh
    exact hh
  have ht : (w.take (r + 1)).count true = (w.take r).count true + [b].count true := by
    rw [List.take_succ_eq_append_getElem hr, hb, List.count_append]
  change (p + 1) / m * w.count true + (w.take ((p + 1) % m)).count true =
    q * w.count true + (w.take r).count true + [b].count true
  rw [hp, Nat.mul_add_div hw, Nat.mul_add_mod]
  by_cases hlt : r + 1 < m
  · rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.add_zero, ht, Nat.add_assoc]
  · have he : r + 1 = m := by omega
    rw [he, Nat.div_self (by omega), Nat.mod_self, List.take_zero, List.count_nil, Nat.add_zero,
      Nat.add_mul, Nat.one_mul, Nat.add_assoc, ← ht, he, List.take_length]

-- Morphism types in the unitary centre reduce to their underlying centre objects.
set_option backward.isDefEq.respectTransparency.types false

private theorem gather_eq_aux (D : (isUnitary C).FullSubcategory) (u : List Bool) :
    gather D u rfl rfl rfl = gatherAux D u := by
  simp [gather]

private theorem gather_cons_retained (D : (isUnitary C).FullSubcategory) (u : List Bool)
    {M N K : ℕ} (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    gather D (true :: u) (M := M + 1) (N := N + 1) (K := K)
      (by simp [hM]) (by simp [hN]) (by simp [hK]) =
      D.obj.1 ◁ gather D u hM hN hK ≫ (α_ _ _ _).inv := by
  subst M N K
  simp only [gather, gatherAux, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [Category.assoc, eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]
  rfl

private theorem gather_cons_detail (D : (isUnitary C).FullSubcategory) (u : List Bool)
    {M N K : ℕ} (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    gather D (false :: u) (M := M + 1) (N := N) (K := K + 1)
      (by simp [hM]) (by simp [hN]) (by simp [hK]) =
      D.obj.1 ◁ gather D u hM hN hK ≫ (α_ _ _ _).inv ≫ (D.obj.2.β _).hom ▷ _ ≫
        (α_ _ _ _).hom := by
  subst M N K
  simp only [gather, gatherAux, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp only [Category.assoc, eqToHom_trans]
  erw [eqToHom_refl, Category.comp_id]
  rfl

private theorem gather_nil (D : (isUnitary C).FullSubcategory) :
    gather D [] rfl rfl rfl = (λ_ (𝟙_ C)).inv :=
  (gather_eq_aux D []).trans rfl

private theorem gather_snoc_retained (D : (isUnitary C).FullSubcategory) (u : List Bool) :
    (snocIso D.obj.1 u.length).hom ≫
      gather D (u ++ [true]) (M := u.length + 1) (N := u.count true + 1) (K := u.count false)
        (by simp) (by simp) (by simp) =
    (gather D u rfl rfl rfl ▷ D.obj.1) ⊗≫
      tensorPow D.obj.1 (u.count true) ◁
        ((tensorPow D (u.count false)).obj.2.β D.obj.1).hom ⊗≫
      (snocIso D.obj.1 (u.count true)).hom ▷ (tensorPow D (u.count false)).obj.1 := by
  erw [gather_append D u [true] rfl rfl (by simp)]
  have hl (m : ℕ) : (snocIso D.obj.1 m).hom =
      tensorPow D.obj.1 m ◁ (ρ_ D.obj.1).inv ≫ (tensorPowIso D.obj.1 (n := 1) rfl).hom := rfl
  erw [hl, hl, Category.assoc, Iso.hom_inv_id_assoc]
  have hd : (tensorPowIso D (m := u.count false) (n := 0) rfl).hom.hom.f =
      (ρ_ (tensorPow D (u.count false)).obj.1).hom := by
    exact congrArg (fun f ↦ f.hom.f)
      (tensorPowIso_zero_right D (rfl : u.count false + 0 = u.count false))
  erw [hd, Category.id_comp]
  have hg : gather D [true] rfl rfl rfl =
      (D.obj.1 ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ D.obj.1 (𝟙_ C) (𝟙_ C)).inv := by
    erw [gather_cons_retained D [] rfl rfl rfl, gather_nil]
    rfl
  rw [hg]
  let X := tensorPow D.obj.1 (u.count true)
  let E := (tensorPow D (u.count false)).obj
  let Y := D.obj.1
  let r : X ⊗ (Y ⊗ 𝟙_ C) ⟶ tensorPow Y (u.count true + 1) :=
    (tensorPowIso Y (n := 1) rfl).hom
  let g := gather D u rfl rfl rfl
  change _ = _
  have hb := E.2.naturality (ρ_ Y).inv
  simp only [tensorHom_def', comp_whiskerRight]
  -- Use naturality to move the singleton's right unitor through the crossing.
  calc
    _ = (g ▷ Y) ⊗≫ X ◁ (E.1 ◁ (ρ_ Y).inv ≫ (E.2.β (Y ⊗ 𝟙_ C)).hom) ⊗≫ r ▷ E.1 := by
      dsimp only [g, Y, X, E, r]
      monoidal
    _ = _ := by
      erw [hb]
      dsimp only [g, Y, X, E, r]
      monoidal

private theorem gather_snoc_detail (D : (isUnitary C).FullSubcategory) (u : List Bool) :
    (snocIso D.obj.1 u.length).hom ≫
      gather D (u ++ [false]) (M := u.length + 1) (N := u.count true) (K := u.count false + 1)
        (by simp) (by simp) (by simp) =
    (gather D u rfl rfl rfl ▷ D.obj.1) ≫
      (α_ (tensorPow D.obj.1 (u.count true)) (tensorPow D (u.count false)).obj.1 D.obj.1).hom ≫
      tensorPow D.obj.1 (u.count true) ◁ (detailSnoc D (u.count false)).hom := by
  erw [gather_append D u [false] rfl (by simp) rfl]
  have hl : (snocIso D.obj.1 u.length).hom =
      tensorPow D.obj.1 u.length ◁ (ρ_ D.obj.1).inv ≫
        (tensorPowIso D.obj.1 (n := 1) rfl).hom := rfl
  erw [hl, Category.assoc, Iso.hom_inv_id_assoc, tensorPowIso_zero_right, Category.id_comp]
  have hg : gather D [false] rfl rfl rfl = (λ_ (D.obj.1 ⊗ 𝟙_ C)).inv := by
    have hg := gather_cons_detail D [] rfl rfl rfl
    rw [gather_nil] at hg
    change gather D [false] rfl rfl rfl =
      D.obj.1 ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv ≫ (D.obj.2.β (𝟙_ C)).hom ▷ (𝟙_ C) ≫
        (α_ _ _ _).hom at hg
    erw [hg, HalfBraiding.β_tensorUnit_hom]
    monoidal
  erw [hg, HalfBraiding.β_tensorUnit_hom]
  have hr : (detailSnoc D (u.count false)).hom =
      (tensorPow D (u.count false)).obj.1 ◁ (ρ_ D.obj.1).inv ≫
        (tensorPowIso D (m := u.count false) (n := 1) rfl).hom.hom.f := by
    simp only [detailSnoc, Functor.mapIso_hom, Functor.comp_map, ObjectProperty.ι_map, forget_map,
      Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, ObjectProperty.FullSubcategory.comp_hom,
      comp_f]
    erw [whiskerLeft_f, rightUnitor_inv_f]
    rfl
  erw [hr]
  simp only [tensorHom_def']
  monoidal

private theorem bankTransport_apply
    (D D' : (isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    (w : List Bool) {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N)
    (hK : w.count false = K) (z : Center C) (f : z.1 ⟶ tensorPow D.obj.1 M) :
    bankTransport D D' w hM hN hK z f =
      letI := tensorPowPairing D D' K
      detailBend z.1 (tensorPow D.obj.1 N) (tensorPow D K).obj.1 (dualPow D' K).obj.1
        (f ≫ gather D w hM hN hK) := rfl

private theorem bankTransport_retained (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (hc : IsCentralPairing D D') (u : List Bool)
    (z : Center C) (f : z.1 ⟶ tensorPow D.obj.1 (u.length + 1)) :
    bankTransport D D' (u ++ [true]) (M := u.length + 1) (N := u.count true + 1)
      (K := u.count false) (by simp) (by simp) (by simp) z
      ((ringRotation z D.obj.1 D'.obj.1 (u.length + 1)).symm f) =
    (ringRotation (z ⊗ (dualPow D' (u.count false)).obj) D.obj.1 D'.obj.1
      (u.count true + 1)).symm
      (bankTransport D D' (true :: u) (M := u.length + 1) (N := u.count true + 1)
        (K := u.count false) rfl (by simp) (by simp) z f) := by
  let k := u.count false
  let E := (tensorPow D k).obj
  let Q := (dualPow D' k).obj
  let Y := D.obj.1
  let B := D'.obj.1
  let X := tensorPow Y (u.count true)
  let g := gather D u rfl rfl rfl
  let F : z.1 ⟶ Y ⊗ (X ⊗ E.1) := f ≫ Y ◁ g
  let G := bend ℂ z Y B (X ⊗ E.1) F
  let L : (X ⊗ E.1) ⊗ Y ⟶ (X ⊗ Y) ⊗ E.1 :=
    𝟙 _ ⊗≫ X ◁ (E.2.β Y).hom ⊗≫ 𝟙 _
  let r := snocIso Y (u.count true)
  let := tensorPowPairing D D' k
  obtain ⟨c, hc'⟩ := cap_pow_central D D' hc k
  have h₁ :
      (ringRotation z Y B (u.length + 1)).symm f ≫
        gather D (u ++ [true]) (M := u.length + 1) (N := u.count true + 1) (K := k)
          (by simp) (by simp) (by simp [k]) =
        (G ≫ L) ≫ r.hom ▷ E.1 := by
    erw [ringRotation_succ_symm_apply, Category.assoc, gather_snoc_retained]
    have hG := bend_comp_whiskerLeft ℂ z Y B f g
    change _ = (bend ℂ z Y B (X ⊗ E.1) (f ≫ Y ◁ g) ≫ L) ≫ r.hom ▷ E.1
    erw [hG]
    dsimp only [L, X, E, k, Y, r, g]
    monoidal
  have h₂ : f ≫ gather D (true :: u) (M := u.length + 1) (N := u.count true + 1) (K := k)
      rfl (by simp) (by simp [k]) = F ≫ (α_ Y X E.1).inv := by
    erw [gather_cons_retained D u rfl rfl rfl, Category.assoc]
    rfl
  erw [bankTransport_apply D D' (u ++ [true]), bankTransport_apply D D' (true :: u),
    h₁, h₂, detailBend_output,
    ringRotation_succ_symm_apply]
  apply congrArg (· ≫ r.hom)
  exact (congrArg (detailBend z.1 (X ⊗ Y) E.1 Q.1) (by dsimp only [G, L]; monoidal)).trans
    (retained_bend z E Q Y B X c hc' F)

private theorem bankTransport_detail (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (u : List Bool) (z : Center C)
    (f : z.1 ⟶ tensorPow D.obj.1 (u.length + 1)) :
    letI : ExactPairing (D.obj.1 ⊗ (tensorPow D (u.count false)).obj.1)
        (dualPow D' (u.count false + 1)).obj.1 := tensorPowPairing D D' (u.count false + 1)
    bankTransport D D' (u ++ [false]) (M := u.length + 1) (N := u.count true)
      (K := u.count false + 1) (by simp) (by simp) (by simp) z
      ((ringRotation z D.obj.1 D'.obj.1 (u.length + 1)).symm f) =
    detailMove z D.obj (tensorPow D (u.count false)).obj (dualPow D' (u.count false + 1)).obj
      D'.obj.1 (detailSnoc D (u.count false)) (tensorPow D.obj.1 (u.count true))
      (bankTransport D D' (false :: u) (M := u.length + 1) (N := u.count true)
        (K := u.count false + 1) rfl (by simp) (by simp) z f) := by
  let k := u.count false
  let E := (tensorPow D k).obj
  let Q := (dualPow D' (k + 1)).obj
  let Y := D.obj.1
  let B := D'.obj.1
  let X := tensorPow Y (u.count true)
  let g := gather D u rfl rfl rfl
  let F : z.1 ⟶ Y ⊗ (X ⊗ E.1) := f ≫ Y ◁ g
  let i := (α_ X Y E.1).symm ≪≫ whiskerRightIso (D.obj.2.β X).symm E.1 ≪≫ α_ Y X E.1
  let r := detailSnoc D k
  let j := α_ X E.1 Y ≪≫ whiskerLeftIso X r
  let p : ExactPairing (Y ⊗ E.1) Q.1 := tensorPowPairing D D' (k + 1)
  have he : f ≫ gather D (false :: u) (M := u.length + 1) (N := u.count true) (K := k + 1)
      rfl (by simp) (by simp [k]) = F ≫ i.inv := by
    erw [gather_cons_detail D u rfl rfl rfl]
    dsimp only [F, i, Y, E, X, k, g]
    simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, Category.assoc]
    rfl
  have hg :
      (ringRotation z Y B (u.length + 1)).symm f ≫
        gather D (u ++ [false]) (M := u.length + 1) (N := u.count true) (K := k + 1)
          (by simp) (by simp) (by simp [k]) =
      bend ℂ z Y B (X ⊗ E.1) F ≫ j.hom := by
    erw [ringRotation_succ_symm_apply, Category.assoc, gather_snoc_detail,
      bend_comp_whiskerLeft]
    exact (Category.assoc ..).symm.trans (by rfl)
  erw [bankTransport_apply D D' (u ++ [false]), bankTransport_apply D D' (false :: u), he, hg]
  let b := @tensorRightHomEquiv C _ _ z.1 Q.1 (Y ⊗ E.1) X (daggerSwap _ _)
  have hb : b (detailBend z.1 X (Y ⊗ E.1) Q.1 (F ≫ i.inv)) = F ≫ i.inv := b.right_inv _
  erw [detailMove_factor, hb]
  change detailBend z.1 X (Y ⊗ E.1) Q.1 (bend ℂ z Y B (X ⊗ E.1) F ≫ j.hom) =
    detailBend z.1 X (Y ⊗ E.1) Q.1
      (bend ℂ z Y B (X ⊗ E.1) ((F ≫ i.inv) ≫ i.hom) ≫ j.hom)
  rw [Category.assoc F, Iso.inv_hom_id, Category.comp_id]

private theorem detailMove_representative
    (z D E Q B : Center C) [ExactPairing D.1 B.1] [ExactPairing (D.1 ⊗ E.1) Q.1]
    (r : E ⊗ D ≅ D ⊗ E)
    (cup : 𝟙_ (Center C) ⟶ Q ⊗ (D ⊗ E)) (hc : cup.f = (ε_ (D.1 ⊗ E.1) Q.1)†)
    (cap : (D ⊗ E) ⊗ Q ⟶ 𝟙_ (Center C)) (ht : cap.f = (η_ (D.1 ⊗ E.1) Q.1)†)
    (siteCup : 𝟙_ (Center C) ⟶ B ⊗ D) (hs : siteCup.f = (ε_ D.1 B.1)†)
    (siteCap : B ⊗ D ⟶ 𝟙_ (Center C)) (he : siteCap.f = ε_ D.1 B.1) :
    ∃ χ : z ⊗ Q ⟶ z ⊗ Q, ∀ (X : C) (f : z.1 ⊗ Q.1 ⟶ X),
      detailMove z D E Q B.1 ((forget C).mapIso r) X f = χ.f ≫ f := by
  let A := z ⊗ Q
  let P := D ⊗ E
  let F : z ⟶ D ⊗ (A ⊗ E) :=
    (ρ_ z).inv ≫ z ◁ cup ≫ (α_ z Q P).inv ≫
      (α_ A D E).inv ≫ (braiding D A).inv ▷ E ≫ (α_ D A E).hom
  let G : z ⟶ (A ⊗ E) ⊗ D :=
    (ρ_ z).inv ≫ z ◁ siteCup ≫ (α_ z B D).inv ≫ (braiding z B).hom ▷ D ≫
      (B ◁ F) ▷ D ≫ (α_ B D (A ⊗ E)).inv ▷ D ≫ (siteCap ▷ (A ⊗ E)) ▷ D ≫
      (λ_ (A ⊗ E)).hom ▷ D
  let χ : A ⟶ A := (G ≫ (α_ A E D).hom ≫ A ◁ r.hom) ▷ Q ≫
    (α_ A P Q).hom ≫ A ◁ cap ≫ (ρ_ A).hom
  have hχ : detailMove z D E Q B.1 ((forget C).mapIso r) A.1 (𝟙 A.1) = χ.f := by
    erw [detailMove_apply, bend_apply]
    have hb (V W : Center C) : (braiding V W).inv.f = (V.2.β W.1).inv := by
      have hh : (braiding V W).hom.f = (V.2.β W.1).hom := rfl
      apply (cancel_mono (V.2.β W.1).hom).mp
      erw [Iso.inv_hom_id, ← hh, ← comp_f, Iso.inv_hom_id, id_f]
    simp only [χ, F, G, P, A, comp_f,
      whiskerLeft_f, whiskerRight_f, tensor_fst, associator_hom_f, associator_inv_f,
      rightUnitor_hom_f, rightUnitor_inv_f, leftUnitor_hom_f, braiding_hom_f, hb, hc, ht, hs, he,
      Functor.mapIso_hom, forget_map]
    erw [id_whiskerRight, Category.id_comp]
    rfl
  refine ⟨χ, fun X f ↦ ?_⟩
  have hn := detailMove_natural z D E Q B.1 ((forget C).mapIso r) (𝟙 A.1) f
  change _ = _ at hn
  erw [Category.id_comp, hχ] at hn
  exact hn

private theorem detailSnoc_lift (D : (isUnitary C).FullSubcategory) (k : ℕ) :
    ∃ r : (tensorPow D k).obj ⊗ D.obj ≅ (D ⊗ tensorPow D k).obj,
      (forget C).mapIso r = detailSnoc D k ∧ (detailSnoc D k).IsUnitary := by
  let t := whiskerLeftIso (tensorPow D k) (ρ_ D).symm ≪≫ tensorPowIso D (n := 1) rfl
  have ht : t.IsUnitary :=
    ((DaggerMonoidal.rightUnitor_isUnitary D).symm.whiskerLeft _).trans
      (tensorPowIso_isUnitary D (n := 1) rfl)
  let r := (isUnitary C).ι.mapIso t
  refine ⟨r, rfl, ?_⟩
  have hh := congrArg (fun f ↦ f.hom.f) ht.dagger_hom
  exact hh

private theorem unitary_detailMove (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (k : ℕ) (z : Center C) (hz : z.2.IsUnitary) :
    letI : ExactPairing (D.obj.1 ⊗ (tensorPow D k).obj.1) (dualPow D' (k + 1)).obj.1 :=
      tensorPowPairing D D' (k + 1)
    ∃ χ : z ⊗ (dualPow D' (k + 1)).obj ⟶ z ⊗ (dualPow D' (k + 1)).obj,
      χ.f ≫ χ.f† = 𝟙 _ ∧ χ.f† ≫ χ.f = 𝟙 _ ∧
        ∀ (X : C) (f : z.1 ⊗ (dualPow D' (k + 1)).obj.1 ⟶ X),
          detailMove z D.obj (tensorPow D k).obj (dualPow D' (k + 1)).obj D'.obj.1
            (detailSnoc D k) X f = χ.f ≫ f := by
  let E := (tensorPow D k).obj
  let Q := (dualPow D' (k + 1)).obj
  let P := D.obj.1 ⊗ E.1
  let A : C := z.1 ⊗ Q.1
  let : ExactPairing P Q.1 := tensorPowPairing D D' (k + 1)
  have : IsStandard P Q.1 := isStandard_tensorPowPairing D D' (k + 1)
  obtain ⟨r, hr, hru⟩ := detailSnoc_lift D k
  obtain ⟨cup, hcup⟩ := cup_pow_central D D' hc (k + 1)
  obtain ⟨cap, hcap⟩ := cap_pow_central D D' hc (k + 1)
  obtain ⟨siteCap, hsiteCap⟩ := hc.2
  let siteCup := daggerHom (D' ⊗ D).property (𝟙_ (isUnitary C).FullSubcategory).property siteCap
  have hsiteCup : siteCup.f = (ε_ D.obj.1 D'.obj.1)† := congrArg DaggerCategory.dagger hsiteCap
  obtain ⟨χ, hχ⟩ :=
    detailMove_representative z D.obj E Q D'.obj r cup hcup cap hcap
      siteCup hsiteCup siteCap hsiteCap
  have hχ' (X : C) (f : A ⟶ X) :
      detailMove z D.obj E Q D'.obj.1 (detailSnoc D k) X f = χ.f ≫ f :=
    (congrArg (fun r' ↦ detailMove z D.obj E Q D'.obj.1 r' X f) hr.symm).trans (hχ X f)
  obtain ⟨a', pa, ha⟩ := hasStandardDuals C z.1
  let := daggerSwap P Q.1
  have := isStandard_daggerSwap P Q.1
  let t : A ⟶ A := χ.f
  have hs : Function.Surjective (fun f : A ⟶ A ↦ t ≫ f) := by
    intro g
    obtain ⟨f, hf⟩ := (detailMove z D.obj E Q D'.obj.1 (detailSnoc D k) A).surjective g
    exact ⟨f, (hχ' A f).symm.trans hf⟩
  have hi := detailMove_isometry z D.obj E Q D'.obj.1 a' hz D.property
    (detailSnoc D k) hru A
  let : ExactPairing A (P ⊗ a') := ExactPairing.tensor (X₁ := z.1) (X₂ := Q.1)
  have : IsStandard A (P ⊗ a') :=
    isStandard_tensor (X := z.1) (X' := a') (Y := Q.1) (Y' := P)
  have hu := unitary_of_tracePrecomp (A := A) (A' := P ⊗ a') t hs (fun f g ↦ by
    exact (congrArg₂ (traceForm (X := A) (P ⊗ a')) (hχ' A f).symm (hχ' A g).symm).trans (hi f g))
  exact ⟨χ, hu.1, hu.2, hχ'⟩

private theorem bankTransport_move (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (b : Bool) (u : List Bool) {M N K : ℕ}
    (hM : (b :: u).length = M) (hN : (b :: u).count true = N)
    (hK : (b :: u).count false = K) (z : Center C) (hz : z.2.IsUnitary) :
    let q := z ⊗ (dualPow D' K).obj
    ∃ χ : q ⟶ q, χ.f ≫ χ.f† = 𝟙 _ ∧ χ.f† ≫ χ.f = 𝟙 _ ∧
      ∀ f, (ringRotation q D.obj.1 D'.obj.1 N ^ (([b].count true : ℕ) : ℤ))
          (bankTransport D D' (u ++ [b]) (by simpa using hM)
            (by simpa [List.count_cons, Nat.add_comm] using hN)
            (by simpa [List.count_cons, Nat.add_comm] using hK) z
            ((ringRotation z D.obj.1 D'.obj.1 M).symm f)) =
        χ.f ≫ bankTransport D D' (b :: u) hM hN hK z f := by
  cases b
  · obtain rfl : u.length + 1 = M := hM
    obtain rfl : u.count true = N := by simpa using hN
    obtain rfl : u.count false + 1 = K := by simpa using hK
    obtain ⟨χ, hχ, hχ', h⟩ := unitary_detailMove D D' hc (u.count false) z hz
    refine ⟨χ, hχ, hχ', fun f ↦ ?_⟩
    change (ringRotation _ D.obj.1 D'.obj.1 _ ^ (0 : ℤ)) _ = _
    rw [zpow_zero, one_apply_eq_self]
    exact (bankTransport_detail D D' u z f).trans (h _ _)
  · obtain rfl : u.length + 1 = M := hM
    obtain rfl : u.count true + 1 = N := by simpa using hN
    obtain rfl : u.count false = K := by simpa using hK
    refine ⟨𝟙 _, by simp, by simp, fun f ↦ ?_⟩
    change (ringRotation _ D.obj.1 D'.obj.1 _ ^ (1 : ℤ)) _ = _
    rw [zpow_one, bankTransport_retained D D' hc, LinearEquiv.apply_symm_apply]
    exact (Category.id_comp _).symm

private theorem bankTransportAt_zero (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) (z : Center C)
    (f : z.1 ⟶ tensorPow D.obj.1 M) :
    bankTransportAt D D' w hM hN hK 0 z f = bankTransport D D' w hM hN hK z f := by
  rw [bankTransportAt_apply]
  simp only [Nat.zero_div, Nat.zero_mul, Nat.zero_mod, List.take_zero, List.count_nil,
    Nat.zero_add, Int.natCast_zero, zpow_zero, neg_zero, one_apply_eq_self]
  have hbank (v : List Bool) (h : v = w) (hm : v.length = M) (hn : v.count true = N)
      (hk : v.count false = K) : bankTransport D D' v hm hn hk z f =
        bankTransport D D' w hM hN hK z f := by subst v; rfl
  exact hbank _ (List.rotate_zero _) _ _ _

private theorem bankTransportAt_succ (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) (hw : 0 < w.length) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (p : ℕ) (z : Center C) (hz : z.2.IsUnitary) :
    ∃ χ : z ⊗ (dualPow D' K).obj ⟶ z ⊗ (dualPow D' K).obj,
      χ.f ≫ χ.f† = 𝟙 _ ∧ χ.f† ≫ χ.f = 𝟙 _ ∧
        ∀ f, bankTransportAt D D' w hM hN hK (p + 1) z f =
          χ.f ≫ bankTransportAt D D' w hM hN hK p z f := by
  have hn : w.rotate p ≠ [] := by
    intro hn
    have hl := List.length_rotate w p
    rw [hn] at hl
    exact hw.ne' hl.symm
  obtain ⟨b, u, hu⟩ := List.exists_cons_of_ne_nil hn
  have hv : w.rotate (p + 1) = u ++ [b] := by
    rw [← List.rotate_rotate, hu, List.rotate_cons_succ, List.rotate_zero]
  have hm' : (b :: u).length = M := hu ▸ (List.length_rotate w p).trans hM
  have hn' : (b :: u).count true = N := hu ▸ ((List.rotate_perm w p).count_eq true).trans hN
  have hk' : (b :: u).count false = K := hu ▸ ((List.rotate_perm w p).count_eq false).trans hK
  obtain ⟨χ, hχ, hχ', hh⟩ := bankTransport_move D D' hc b u hm' hn' hk' z hz
  have hex : (p + 1) / M * N + (w.take ((p + 1) % M)).count true =
      p / M * N + (w.take (p % M)).count true + [b].count true := by
    rw [← hM, ← hN]
    exact cutExponent_succ w hw p b u hu
  refine ⟨χ, hχ, hχ', fun f ↦ ?_⟩
  let V := ringRotation z D.obj.1 D'.obj.1 M
  let q := z ⊗ (dualPow D' K).obj
  let U := ringRotation q D.obj.1 D'.obj.1 N
  let k := ((p / M * N + (w.take (p % M)).count true : ℕ) : ℤ)
  let δ := (([b].count true : ℕ) : ℤ)
  have he : (-(↑(p + 1) : ℤ)) = -1 + -(p : ℤ) := by omega
  rw [bankTransportAt_apply, bankTransportAt_apply, hex, Nat.cast_add, he, zpow_add, zpow_add,
    mul_apply_eq_comp, mul_apply_eq_comp, zpow_neg_one]
  have hbank (v v' : List Bool) (h : v = v') (hm : v.length = M) (hn : v.count true = N)
      (hk : v.count false = K) :
      bankTransport D D' v hm hn hk z =
        bankTransport D D' v' (h ▸ hm) (h ▸ hn) (h ▸ hk) z := by subst v'; rfl
  rw [hbank _ _ hv, hbank _ _ hu]
  change (U ^ k) ((U ^ δ) (bankTransport D D' (u ++ [b]) _ _ _ z
    (V.symm ((V ^ (-(p : ℤ))) f)))) =
      χ.f ≫ (U ^ k) (bankTransport D D' (b :: u) _ _ _ z ((V ^ (-(p : ℤ))) f))
  rw [hh]
  exact ringRotation_zpow_source χ D.obj.1 D'.obj.1 N k _

private theorem ringRotation_zpow_zero_apply (z : Center C) (Y B : C)
    [ExactPairing Y B] (p : ℤ) (f : z.1 ⟶ tensorPow Y 0) :
    (ringRotation z Y B 0 ^ p) f = f := by
  change ((1 : (z.1 ⟶ tensorPow Y 0) ≃ₗ[ℂ] _) ^ p) f = f
  rw [one_zpow, one_apply_eq_self]

/-- Transports at different cuts differ by a unitary centre automorphism of the coarse puncture.
`module: bank-cut-independence.cut` -/
theorem exists_bankTransportAt_eq_comp (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (p : ℕ) (z : Center C) (hz : z.2.IsUnitary) :
    ∃ χ : z ⊗ (dualPow D' K).obj ⟶ z ⊗ (dualPow D' K).obj, χ.f ≫ χ.f† = 𝟙 _ ∧
      χ.f† ≫ χ.f = 𝟙 _ ∧
        ∀ f, bankTransportAt D D' w hM hN hK p z f =
          χ.f ≫ bankTransportAt D D' w hM hN hK 0 z f := by
  by_cases hw : 0 < w.length
  · induction p with
    | zero => exact ⟨𝟙 _, by simp, by simp, by simp⟩
    | succ p ih =>
      obtain ⟨χ, hχ, hχ', h⟩ := ih
      obtain ⟨ψ, hψ, hψ', hstep⟩ := bankTransportAt_succ D D' hc w hw hM hN hK p z hz
      refine ⟨ψ ≫ χ, ?_, ?_, fun f ↦ ?_⟩
      · simp only [comp_f, DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hχ,
          hψ]
      · simp only [comp_f, DaggerCategory.dagger_comp, Category.assoc, reassoc_of% hψ',
          hχ']
      · rw [hstep, h, comp_f, Category.assoc]
  · have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w M N K
    refine ⟨𝟙 _, by simp, by simp, fun f ↦ ?_⟩
    rw [bankTransportAt_apply, bankTransportAt_zero]
    simp only [List.length_nil, List.count_nil, List.rotate_nil, id_f, Category.id_comp]
    erw [ringRotation_zpow_zero_apply, ringRotation_zpow_zero_apply]

end Cut

end CategoryTheory.Center
