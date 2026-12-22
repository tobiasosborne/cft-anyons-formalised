/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BankCutIndependence
public import CftAnyons.Results.Fusion.NaturalFamilyRules
public import CftAnyons.Results.Fusion.SphericalTrace
import CftAnyons.Defs.UnitaryFusion.UnitTrace

/-! # Embedding of natural families across a periodic bank -/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing Preadditive MonoidalPreadditive Limits
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem family_ext {Y : C} {n : ℕ} {S T : naturalFamilyAlgebra C Y n}
    (h : ∀ p : Puncture C, block S.val p p = block T.val p p) : S = T := by
  apply Subtype.ext
  apply lp.ext_operatorBlock
  intro p q
  change block S.val p q = block T.val p q
  by_cases hpq : p = q
  · subst q
    exact h p
  · rw [S.property.1.1 p q hpq, T.property.1.1 p q hpq]

private noncomputable def familyOfBlocks {Y : C} {n : ℕ}
    (B : ∀ p : Puncture C, RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ p, ‖B p‖ ≤ c)
    (hn : ∀ (p q : Puncture C) (h : p.obj ⟶ q.obj) (f : RingSpace q.obj.obj q.dual Y n),
      B p (h.hom.f ≫ f) = (h.hom.f ≫ B q f : RingSpace p.obj.obj p.dual Y n)) :
    naturalFamilyAlgebra C Y n := by
  let T : PunctureSum C Y n →L[ℂ] _ := lp.diagonal B hc hb
  refine ⟨T, mem_naturalFamilyAlgebra_iff.mpr ⟨?_, ?_⟩⟩
  · intro p q hpq
    exact lp.operatorBlock_diagonal_ne B hc hb hpq
  · intro p q h f
    change lp.operatorBlock T p p _ = h.hom.f ≫ lp.operatorBlock T q q f
    simpa [T] using hn p q h f

@[simp] private theorem block_familyOfBlocks {Y : C} {n : ℕ}
    (B : ∀ p : Puncture C, RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ p, ‖B p‖ ≤ c) (hn) (p : Puncture C) :
    block (familyOfBlocks B hc hb hn).val p p = B p :=
  lp.operatorBlock_diagonal_same B hc hb p

section Bank

variable (D D' : (isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
  [IsStandard D.obj.1 D'.obj.1]

private theorem isStandard_bankPuncture (k : ℕ) (p : Puncture C) :
    letI := tensorPowPairing D D' k
    letI := daggerSwap (tensorPow D k).obj.1 (dualPow D' k).obj.1
    IsStandard (p.obj.obj.1 ⊗ (dualPow D' k).obj.1) ((tensorPow D k).obj.1 ⊗ p.dual) := by
  let := tensorPowPairing D D' k
  let := daggerSwap (tensorPow D k).obj.1 (dualPow D' k).obj.1
  have := isStandard_tensorPowPairing D D' k
  have := isStandard_daggerSwap (tensorPow D k).obj.1 (dualPow D' k).obj.1
  exact isStandard_tensor

end Bank

/-- The cut-zero transport determines a unique unital star algebra homomorphism.
`module: bank-embedding.exists_unique` -/
theorem existsUnique_bankEmbedding
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) :
  letI := tensorPowPairing D D' K
  letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  ∃! ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
    ∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
      (f : RingSpace p.obj.obj p.dual D.obj.1 M),
      bankTransportAt D D' w hM hN hK 0 p.obj.obj
        (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
        block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (bankTransportAt D D' w hM hN hK 0 p.obj.obj f) := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  let Q := fun p : Puncture C ↦ p.tensor (dualPow D' K) (tensorPow D K).obj.1
    (isStandard_bankPuncture D D' K p)
  let Ψ (p : Puncture C) : RingSpace p.obj.obj p.dual D.obj.1 M ≃ₗᵢ[ℂ]
      RingSpace (Q p).obj.obj (Q p).dual D.obj.1 N :=
    { LinearEquiv.ofBijective (bankTransportAt D D' w hM hN hK 0 p.obj.obj)
        (bankTransportAt_bijective D D' w hM hN hK 0 p.obj.obj) with
      norm_map' := by
        intro f
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
          ringSpace_inner, ringSpace_inner]
        congr 2
        exact traceForm_bankTransportAt D D' hc w hM hN hK 0 p.obj.obj p.obj.property p.dual f f }
  let B (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C) :=
    (Ψ p).symm.conjStarAlgEquiv (block T.val (Q p) (Q p))
  have hB (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C) : ‖B T p‖ ≤ ‖T.val‖ := by
    refine (ContinuousLinearMap.opNorm_le_bound (B T p) (norm_nonneg (block T.val (Q p) (Q p)))
      (fun f ↦ ?_)).trans ?_
    · simpa [B] using (block T.val (Q p) (Q p)).le_opNorm (Ψ p f)
    · exact lp.norm_operatorBlock_le T.val (Q p) (Q p)
  have intertwines (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (f : RingSpace p.obj.obj p.dual D.obj.1 M) :
      Ψ p (B T p f) = block T.val (Q p) (Q p) (Ψ p f) := by simp [B]
  let S (T : naturalFamilyAlgebra C D.obj.1 N) :=
    familyOfBlocks (B T) (norm_nonneg T.val) (hB T) (by
      intro p q h f
      apply (Ψ p).injective
      let g : (Q p).obj ⟶ (Q q).obj := h ▷ dualPow D' K
      erw [intertwines T p (h.hom.f ≫ f)]
      change block T.val (Q p) (Q p) (bankTransportAt D D' w hM hN hK 0 p.obj.obj
        (h.hom.f ≫ f)) = bankTransportAt D D' w hM hN hK 0 p.obj.obj (h.hom.f ≫ B T q f)
      erw [bankTransportAt_comp D D' w hM hN hK 0 _ _ p.obj.property q.obj.property h.hom,
        bankTransportAt_comp D D' w hM hN hK 0 _ _ p.obj.property q.obj.property h.hom]
      exact (T.property.1.2 (Q p) (Q q) g (Ψ q f)).trans
        (congrArg (g.hom.f ≫ ·) (intertwines T q f)).symm)
  have hS (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C) :
      block (S T).val p p = B T p := block_familyOfBlocks ..
  let ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M :=
    { toFun := S
      map_one' := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv (block 1 (Q p) (Q p)) = block 1 p p
        simp
      map_mul' T U := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv (block (T.val * U.val) (Q p) (Q p)) =
          block ((S T).val * (S U).val) p p
        rw [block_mul _ _ _ _ U.property.1.1, block_mul _ _ _ _ (S U).property.1.1, hS, hS]
        exact map_mul (Ψ p).symm.conjStarAlgEquiv _ _
      map_zero' := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv (block 0 (Q p) (Q p)) = block 0 p p
        simp
      map_add' T U := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv (block (T.val + U.val) (Q p) (Q p)) =
          block ((S T).val + (S U).val) p p
        simp only [block_add, map_add, hS, B]
      commutes' c := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv
          (block (algebraMap ℂ (PunctureSum C D.obj.1 N →L[ℂ] _) c) (Q p) (Q p)) =
          block (algebraMap ℂ (PunctureSum C D.obj.1 M →L[ℂ] _) c) p p
        simpa only [Algebra.algebraMap_eq_smul_one, block_smul, block_one] using
          AlgHomClass.commutes (Ψ p).symm.conjStarAlgEquiv c
      map_star' T := by
        apply family_ext
        intro p
        rw [hS]
        change (Ψ p).symm.conjStarAlgEquiv (block (star T.val) (Q p) (Q p)) =
          block (star (S T).val) p p
        rw [block_star, block_star, hS]
        exact map_star (Ψ p).symm.conjStarAlgEquiv _ }
  have hι (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (f : RingSpace p.obj.obj p.dual D.obj.1 M) :
      Ψ p (block (ι T).val p p f) = block T.val (Q p) (Q p) (Ψ p f) := by
    change Ψ p (block (S T).val p p f) = _
    rw [hS, intertwines]
  refine ⟨ι, fun T p _ f ↦ hι T p f, ?_⟩
  intro j hj
  apply StarAlgHom.ext
  intro T
  apply family_ext
  intro p
  apply ContinuousLinearMap.ext
  intro f
  apply (Ψ p).injective
  exact (hj T p (isStandard_bankPuncture D D' K p) f).trans (hι T p f).symm

/-- A bank embedding intertwines transport at every cut.
`module: bank-embedding.cut` -/
theorem bankTransportAt_block_bankEmbedding
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) :
  letI := tensorPowPairing D D' K
  letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  ∀ ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
    (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
      (f : RingSpace p.obj.obj p.dual D.obj.1 M),
      bankTransportAt D D' w hM hN hK 0 p.obj.obj
        (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
        block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
    ∀ (c : ℕ) (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
      (f : RingSpace p.obj.obj p.dual D.obj.1 M),
      bankTransportAt D D' w hM hN hK c p.obj.obj
        (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
        block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (bankTransportAt D D' w hM hN hK c p.obj.obj f) := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  intro ι hι c T p hp f
  obtain ⟨χ, _, _, hχ⟩ :=
    exists_bankTransportAt_eq_comp D D' hc w hM hN hK c p.obj.obj p.obj.property
  let q := p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp
  let χ' : q.obj ⟶ q.obj := ⟨χ⟩
  erw [hχ ((block (ι T).val p p) f), hχ f, hι T p hp f]
  exact (T.property.1.2 q q χ' _).symm


-- Tensoring split maps from the unit gives a split map into the detail powers.
private theorem split_detailPower (D D' : (isUnitary C).FullSubcategory)
    (j : 𝟙_ _ ⟶ D ⊗ D') (r : D ⊗ D' ⟶ 𝟙_ _) (h : j ≫ r = 𝟙 _) (k : ℕ) :
    ∃ (jₖ : 𝟙_ _ ⟶ tensorPow D k ⊗ dualPow D' k)
      (rₖ : tensorPow D k ⊗ dualPow D' k ⟶ 𝟙_ _), jₖ ≫ rₖ = 𝟙 _ := by
  induction k with
  | zero => exact ⟨(ρ_ _).inv, (ρ_ _).hom, Iso.inv_hom_id _⟩
  | succ k ih =>
    obtain ⟨i, s, hs⟩ := ih
    let a : D ⊗ D' ≅ (D ⊗ 𝟙_ _) ⊗ D' := whiskerRightIso (ρ_ D).symm D'
    let b : (D ⊗ (tensorPow D k ⊗ dualPow D' k)) ⊗ D' ≅
        tensorPow D (k + 1) ⊗ dualPow D' (k + 1) :=
      whiskerRightIso (α_ D (tensorPow D k) (dualPow D' k)).symm D' ≪≫
        α_ (D ⊗ tensorPow D k) (dualPow D' k) D'
    refine ⟨j ≫ a.hom ≫ (D ◁ i) ▷ D' ≫ b.hom,
      b.inv ≫ (D ◁ s) ▷ D' ≫ a.inv ≫ r, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      ← whiskerLeft_comp, hs, whiskerLeft_id, id_whiskerRight, Category.id_comp, h]

private theorem split_sitePair (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (hc : IsCentralPairing D D')
    (hD : 𝟙 D.obj.1 ≠ 0) :
    ∃ (j : 𝟙_ _ ⟶ D ⊗ D') (r : D ⊗ D' ⟶ 𝟙_ _), j ≫ r = 𝟙 _ := by
  obtain ⟨cup, hcup⟩ := hc.1
  let j : 𝟙_ _ ⟶ D ⊗ D' := ⟨cup⟩
  have hj : j.hom.f ≠ 0 := by
    intro hz
    have hη : η_ D.obj.1 D'.obj.1 = 0 := hcup.symm.trans hz
    have h := evaluation_coevaluation D.obj.1 D'.obj.1
    rw [hη, zero_whiskerRight, zero_comp] at h
    apply hD
    calc
      𝟙 D.obj.1 = (λ_ D.obj.1).inv ≫ ((λ_ D.obj.1).hom ≫ (ρ_ D.obj.1).inv) ≫
          (ρ_ D.obj.1).hom := by simp
      _ = 0 := by erw [← h]; simp
  let c := unitScalar (j.hom.f ≫ j.hom.f†)
  have hc' : c ≠ 0 := by
    intro hz
    apply hj
    apply DaggerCategory.comp_dagger_eq_zero_iff.mp
    have h0 : c • 𝟙 (𝟙_ C) = 0 := by rw [hz, zero_smul]
    exact (unitScalar_smul_id _).symm.trans h0
  refine ⟨j, c⁻¹ • j†, ?_⟩
  ext
  change j.hom.f ≫ (c⁻¹ • j.hom.f†) = 𝟙 _
  erw [Linear.comp_smul, ← unitScalar_smul_id (j.hom.f ≫ j.hom.f†), smul_smul]
  change ((c⁻¹ * c) • 𝟙 (𝟙_ C)) = _
  rw [inv_mul_cancel₀ hc', one_smul]
  rfl

/-- The embedding is injective when there is at least one retained site.
`module: bank-embedding.injective` -/
theorem bankEmbedding_injective
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) (hNpos : 1 ≤ N) :
  letI := tensorPowPairing D D' K
  letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  ∀ ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
    (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
      (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
      (f : RingSpace p.obj.obj p.dual D.obj.1 M),
      bankTransportAt D D' w hM hN hK 0 p.obj.obj
        (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
        block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
          (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
    Function.Injective ι := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  intro ι hι T U hTU
  by_cases hD : 𝟙 D.obj.1 = 0
  · have hYN : 𝟙 (tensorPow D.obj.1 N) = 0 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hNpos)
      rw [tensorPow_succ, ← id_whiskerRight, hD, zero_whiskerRight]
    apply family_ext
    intro q
    apply ContinuousLinearMap.ext
    intro f
    have hf : (f : q.obj.obj.1 ⟶ tensorPow D.obj.1 N) = 0 := by
      erw [← Category.comp_id (f : q.obj.obj.1 ⟶ tensorPow D.obj.1 N), hYN, comp_zero]
      rfl
    change f = (0 : RingSpace q.obj.obj q.dual D.obj.1 N) at hf
    rw [hf, map_zero, map_zero]
  · obtain ⟨j, r, hr⟩ := split_sitePair D D' hc hD
    obtain ⟨jₖ, rₖ, hrₖ⟩ := split_detailPower D D' j r hr K
    have := isStandard_tensorPowPairing D D' K
    apply family_ext
    intro q
    apply ContinuousLinearMap.ext
    intro f
    let p := q.tensor (tensorPow D K) (dualPow D' K).obj.1 isStandard_tensor
    let hp := isStandard_bankPuncture D D' K p
    let a := p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp
    let i : q.obj ⟶ a.obj := (ρ_ q.obj).inv ≫ q.obj ◁ jₖ ≫ (α_ _ _ _).inv
    let s : a.obj ⟶ q.obj := (α_ _ _ _).hom ≫ q.obj ◁ rₖ ≫ (ρ_ q.obj).hom
    have his : i ≫ s = 𝟙 q.obj := by
      change ((ρ_ q.obj).inv ≫ q.obj ◁ jₖ ≫ (α_ q.obj (tensorPow D K) (dualPow D' K)).inv) ≫
        (α_ q.obj (tensorPow D K) (dualPow D' K)).hom ≫ q.obj ◁ rₖ ≫ (ρ_ q.obj).hom = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, hrₖ,
        whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
    have his' : i.hom.f ≫ s.hom.f = 𝟙 q.obj.obj.1 := congrArg (fun h ↦ h.hom.f) his
    let g : RingSpace a.obj.obj a.dual D.obj.1 N := s.hom.f ≫ f
    have hfg : i.hom.f ≫ g = (f : q.obj.obj.1 ⟶ tensorPow D.obj.1 N) := by
      change i.hom.f ≫ s.hom.f ≫ f = _
      erw [← Category.assoc, his', Category.id_comp]
    obtain ⟨x, hx⟩ := (bankTransportAt_bijective D D' w hM hN hK 0 p.obj.obj).2 g
    have hga : block T.val a a g = block U.val a a g := by
      calc
        _ = bankTransportAt D D' w hM hN hK 0 p.obj.obj (block (ι T).val p p x) := by
          simpa only [hx] using (hι T p hp x).symm
        _ = bankTransportAt D D' w hM hN hK 0 p.obj.obj (block (ι U).val p p x) := by rw [hTU]
        _ = _ := by simpa only [hx] using hι U p hp x
    have eqT := T.property.1.2 q a i g
    have eqU := U.property.1.2 q a i g
    erw [hfg] at eqT eqU
    exact eqT.trans ((congrArg (fun x : RingSpace a.obj.obj a.dual D.obj.1 N ↦
      (i.hom.f ≫ x : RingSpace q.obj.obj q.dual D.obj.1 N)) hga).trans eqU.symm)


section Neutral

local notation "unitP" => (Puncture.unit (C := C))

private theorem exists_neutralBasis (p : Puncture C) :
    ∃ (d : ℕ) (v : Fin d → ((unitP).obj ⟶ p.obj)),
      (∀ i j, (v j).hom.f ≫ ((v i).hom.f)† = if i = j then 𝟙 (𝟙_ C) else 0) ∧
      ∀ a : (unitP).obj ⟶ p.obj, ∑ i, unitScalar (a.hom.f ≫ ((v i).hom.f)†) • v i = a := by
  classical
  let F := (isUnitary C).ι ⋙ forget C
  let L : ((unitP).obj ⟶ p.obj) →ₗ[ℂ] (𝟙_ C ⟶ p.obj.obj.1) := F.mapLinearMap ℂ
  let : NormedAddCommGroup (𝟙_ C ⟶ p.obj.obj.1) :=
    (traceFormCore p.obj.obj.1 (𝟙_ C)).toNormedAddCommGroup
  let : InnerProductSpace ℂ (𝟙_ C ⟶ p.obj.obj.1) :=
    .ofCore (traceFormCore p.obj.obj.1 (𝟙_ C)).toCore
  let e := LinearEquiv.ofInjective L (by
    intro x y h
    ext
    exact h)
  let b := stdOrthonormalBasis ℂ L.range
  let v := fun i ↦ e.symm (b i)
  have he (i) : L (v i) = (b i : 𝟙_ C ⟶ p.obj.obj.1) := congrArg Subtype.val
    (e.apply_symm_apply (b i))
  have hi (i) (a : (unitP).obj ⟶ p.obj) :
      ⟪b i, e a⟫_ℂ = unitScalar (a.hom.f ≫ ((v i).hom.f)†) := by
    change traceForm (𝟙_ C) (b i : 𝟙_ C ⟶ p.obj.obj.1) (L a) = _
    rw [← he]
    change unitScalar (@trace C _ _ _ (𝟙_ C) (𝟙_ C) exactPairingUnit
      (a.hom.f ≫ ((v i).hom.f)†)) = _
    rw [trace_unitPairing]
  refine ⟨_, v, ?_, ?_⟩
  · intro i j
    have hij := hi i (v j)
    change ⟪b i, e (e.symm (b j))⟫_ℂ = _ at hij
    rw [e.apply_symm_apply, b.inner_eq_ite] at hij
    exact unitScalar_injective (hij.symm.trans (by split_ifs <;> simp))
  · intro a
    apply e.injective
    simp only [map_sum, map_smul, v, LinearEquiv.apply_symm_apply, ← hi]
    simpa [v] using b.sum_repr' (e a)

private theorem inner_neutralPrecomp {Y : C} {n : ℕ} (p : Puncture C)
    (v : (unitP).obj ⟶ p.obj) (f : RingSpace p.obj.obj p.dual Y n)
    (g : RingSpace (unitP).obj.obj (unitP).dual Y n) :
    @inner ℂ (RingSpace (unitP).obj.obj (unitP).dual Y n) _ (v.hom.f ≫ f) g =
      @inner ℂ (RingSpace p.obj.obj p.dual Y n) _ f (v.hom.f† ≫ g) := by
  erw [ringSpace_inner, ringSpace_inner]
  apply congrArg unitScalar
  calc
    _ = trace (unitP).obj.obj.1 (unitP).dual ((g ≫ f†) ≫ v.hom.f†) :=
      congrArg (trace (unitP).obj.obj.1 (unitP).dual)
        ((congrArg (g ≫ ·) (DaggerCategory.dagger_comp _ _)).trans (Category.assoc _ _ _).symm)
    _ = trace p.obj.obj.1 p.dual (v.hom.f† ≫ (g ≫ f†)) :=
      trace_comp_comm v.hom.f† (g ≫ f†)
    _ = _ := congrArg (trace p.obj.obj.1 p.dual) (Category.assoc _ _ _).symm

private theorem exists_neutralBlock {Y : C} {n : ℕ} (p : Puncture C)
    (A : RingSpace (unitP).obj.obj (unitP).dual Y n →L[ℂ]
      RingSpace (unitP).obj.obj (unitP).dual Y n)
    {d : ℕ} (v : Fin d → ((unitP).obj ⟶ p.obj))
    (hv : ∀ i j, (v j).hom.f ≫ ((v i).hom.f)† = if i = j then 𝟙 (𝟙_ C) else 0) :
    ∃ B : RingSpace p.obj.obj p.dual Y n →L[ℂ] RingSpace p.obj.obj p.dual Y n,
      ‖B‖ ≤ ‖A‖ ∧ ∀ f, B f = (∑ i, ((v i).hom.f)† ≫ A ((v i).hom.f ≫ f) :
        RingSpace p.obj.obj p.dual Y n) := by
  let H := RingSpace (unitP).obj.obj (unitP).dual Y n
  let J : RingSpace p.obj.obj p.dual Y n →L[ℂ] PiLp 2 (fun _ : Fin d ↦ H) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ (v i).hom.f ≫ f)
        map_add' := by
          intro f g
          apply PiLp.ext
          intro i
          exact comp_add _ _ _ (v i).hom.f f g
        map_smul' := by
          intro c f
          apply PiLp.ext
          intro i
          exact Linear.comp_smul _ _ _ (v i).hom.f c f }
  let L : PiLp 2 (fun _ : Fin d ↦ H) →L[ℂ] RingSpace p.obj.obj p.dual Y n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ∑ i, ((v i).hom.f)† ≫ g i
        map_add' := by
          intro g h
          change (∑ i, ((v i).hom.f)† ≫ (g i + h i)) = (∑ i, ((v i).hom.f)† ≫ g i) +
            (∑ i, ((v i).hom.f)† ≫ h i)
          exact (Finset.sum_congr rfl fun i _ ↦ comp_add _ _ _ ((v i).hom.f)† (g i)
            (h i)).trans Finset.sum_add_distrib
        map_smul' := by
          intro c g
          change (∑ i, ((v i).hom.f)† ≫ (c • g i)) = c • ∑ i, ((v i).hom.f)† ≫ g i
          exact (Finset.sum_congr rfl fun i _ ↦ Linear.comp_smul _ _ _ ((v i).hom.f)† c
            (g i)).trans (Finset.smul_sum ..).symm }
  have hL (g : PiLp 2 (fun _ : Fin d ↦ H)) :
      L g = (∑ i, ((v i).hom.f)† ≫ g i : RingSpace p.obj.obj p.dual Y n) := rfl
  have hJ (f : RingSpace p.obj.obj p.dual Y n) (i : Fin d) :
      J f i = ((v i).hom.f ≫ f : H) := rfl
  have hJL : J ∘L L = 1 := by
    refine ContinuousLinearMap.ext fun g ↦ PiLp.ext fun i ↦ ?_
    change J (L g) i = g i
    rw [hJ, hL]
    change (v i).hom.f ≫ (∑ j, ((v j).hom.f)† ≫ g j) = _
    erw [comp_sum]
    trans ∑ j, ((v i).hom.f ≫ ((v j).hom.f)†) ≫ g j
    · exact Finset.sum_congr rfl fun j _ ↦ (Category.assoc _ _ _).symm
    rw [Finset.sum_eq_single i]
    · erw [hv i i, ite_eq_left rfl, Category.id_comp]
    · intro j _ hj
      erw [hv j i, ite_eq_right hj, zero_comp]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have hadj : L.adjoint = J := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℂ fun g ↦ ?_
    erw [L.adjoint_inner_right, PiLp.inner_apply, hL, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hJ]
      exact (inner_conj_symm _ _).symm.trans
        ((congrArg star (inner_neutralPrecomp p (v i) f (g i))).symm.trans (inner_conj_symm _ _))
  have hLn (g : PiLp 2 (fun _ : Fin d ↦ H)) : ‖L g‖ = ‖g‖ :=
    (L.norm_map_iff_adjoint_comp_self).mpr (by rw [hadj]; exact hJL) g
  have hJb : ‖J‖ ≤ 1 := by
    rw [← hadj, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound L zero_le_one fun g ↦ by rw [hLn, one_mul]
  let A' : PiLp 2 (fun _ : Fin d ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin d ↦ H) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ WithLp.toLp 2 (fun i ↦ A (g i))
        map_add' := by intro g h; ext i; exact A.map_add _ _
        map_smul' := by intro c g; ext i; exact A.map_smul _ _ }
  have hA' (g : PiLp 2 (fun _ : Fin d ↦ H)) (i : Fin d) : A' g i = A (g i) := rfl
  have hAb (g : PiLp 2 (fun _ : Fin d ↦ H)) : ‖A' g‖ ≤ ‖A‖ * ‖g‖ := by
    refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [hA', ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _
  refine ⟨L ∘L A' ∘L J, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun f ↦ ?_, ?_⟩
  · change ‖L (A' (J f))‖ ≤ _
    rw [hLn]
    exact (hAb _).trans (mul_le_mul_of_nonneg_left (by
      simpa using J.le_of_opNorm_le hJb f) (norm_nonneg A))
  · intro f
    change L (A' (J f)) = _
    rw [hL]
    simp only [hA', hJ]

private theorem neutralBasis_expand {p : Puncture C} {d : ℕ}
    (v : Fin d → ((unitP).obj ⟶ p.obj))
    (hv : ∀ a : (unitP).obj ⟶ p.obj, ∑ i, unitScalar (a.hom.f ≫ ((v i).hom.f)†) • v i = a)
    (a : (unitP).obj ⟶ p.obj) :
    ∑ i, unitScalar (a.hom.f ≫ ((v i).hom.f)†) • (v i).hom.f = a.hom.f := by
  let F := (isUnitary C).ι ⋙ forget C
  have h := congrArg (F.mapLinearMap ℂ) (hv a)
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h

/-- Every bounded operator on the neutral puncture extends to a natural family.
`module: bank-embedding.neutral_surjective` -/
theorem neutralProjection_surjective (Y : C) (n : ℕ) :
    Function.Surjective (neutralProjection (C := C) Y n) := by
  classical
  intro A
  choose d v hv hspan using fun p : Puncture C ↦ exists_neutralBasis p
  choose B hB happ using fun p ↦ exists_neutralBlock p A (v p) (hv p)
  have hn (p q : Puncture C) (h : p.obj ⟶ q.obj) (f : RingSpace q.obj.obj q.dual Y n) :
      B p (h.hom.f ≫ f) = (h.hom.f ≫ B q f : RingSpace p.obj.obj p.dual Y n) := by
    let c (i : Fin (d p)) (j : Fin (d q)) :=
      unitScalar ((v p i).hom.f ≫ h.hom.f ≫ ((v q j).hom.f)†)
    have hforward (i) :
        (v p i).hom.f ≫ h.hom.f = ∑ j, c i j • (v q j).hom.f := by
      have he := (neutralBasis_expand (v q) (hspan q) (v p i ≫ h)).symm
      change (v p i).hom.f ≫ h.hom.f = ∑ j, unitScalar
        (((v p i).hom.f ≫ h.hom.f) ≫ ((v q j).hom.f)†) • (v q j).hom.f at he
      exact he.trans (Finset.sum_congr rfl fun j _ ↦
        congrArg (fun x ↦ unitScalar x • (v q j).hom.f) (Category.assoc _ _ _))
    have hback (j) :
        h.hom.f ≫ ((v q j).hom.f)† = ∑ i, c i j • ((v p i).hom.f)† := by
      have hh := congrArg DaggerCategory.dagger
        (neutralBasis_expand (v p) (hspan p) (v q j ≫ h†))
      change (∑ i, unitScalar (((v q j).hom.f ≫ h.hom.f†) ≫ ((v p i).hom.f)†) •
        (v p i).hom.f)† = ((v q j).hom.f ≫ h.hom.f†)† at hh
      simp only [DaggerCategory.dagger_sum, DaggerLinear.dagger_smul, ← unitScalar_dagger] at hh
      have e : ((v q j).hom.f ≫ h.hom.f†)† = h.hom.f ≫ ((v q j).hom.f)† :=
        (DaggerCategory.dagger_comp _ _).trans
          (congrArg (· ≫ ((v q j).hom.f)†) (DaggerCategory.dagger_dagger _))
      exact (e.symm.trans hh.symm).trans (Finset.sum_congr rfl fun i _ ↦
        congrArg (fun x ↦ unitScalar x • ((v p i).hom.f)†)
          ((DaggerCategory.dagger_comp _ _).trans
            (congrArg₂ (· ≫ ·) (DaggerCategory.dagger_dagger _) e)))
    erw [happ p (h.hom.f ≫ f), happ q f]
    change (∑ i, ((v p i).hom.f)† ≫ A ((v p i).hom.f ≫ h.hom.f ≫ f)) =
      h.hom.f ≫ ∑ j, ((v q j).hom.f)† ≫ A ((v q j).hom.f ≫ f)
    let state (j : Fin (d q)) : RingSpace (unitP).obj.obj (unitP).dual Y n :=
      (v q j).hom.f ≫ f
    have hA (i : Fin (d p)) :
        A ((v p i).hom.f ≫ h.hom.f ≫ f) = ∑ j, c i j • A (state j) := by
      have hh : ((v p i).hom.f ≫ h.hom.f ≫ f : RingSpace (unitP).obj.obj (unitP).dual Y n) =
          ∑ j, c i j • state j := by
        erw [← Category.assoc ((v p i).hom.f) h.hom.f f, hforward i, sum_comp]
        exact Finset.sum_congr rfl fun j _ ↦ Linear.smul_comp _ _ _ (c i j) (v q j).hom.f f
      exact (congrArg A hh).trans
        ((map_sum A _ _).trans (Finset.sum_congr rfl fun _ _ ↦ A.map_smul _ _))
    let summand (i : Fin (d p)) (j : Fin (d q)) : p.obj.obj.1 ⟶ tensorPow Y n :=
      c i j • (((v p i).hom.f)† ≫ A (state j))
    calc
      _ = ∑ i, ∑ j, summand i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        erw [hA i, comp_sum]
        exact Finset.sum_congr rfl fun j _ ↦
          Linear.comp_smul _ _ _ ((v p i).hom.f)† (c i j) (A (state j))
      _ = ∑ j, ∑ i, summand i j := Finset.sum_comm
      _ = _ := by
        erw [comp_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        erw [← Category.assoc h.hom.f ((v q j).hom.f)† (A (state j)), hback j, sum_comp]
        exact Finset.sum_congr rfl fun i _ ↦
          (Linear.smul_comp _ _ _ (c i j) ((v p i).hom.f)† (A (state j))).symm
  let T := familyOfBlocks B (norm_nonneg A) hB hn
  refine ⟨T, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change block T.val unitP unitP f = A f
  rw [block_familyOfBlocks, happ]
  have hid := neutralBasis_expand (v unitP) (hspan unitP) (𝟙 (unitP).obj)
  change ∑ i, unitScalar (𝟙 (𝟙_ C) ≫ ((v unitP i).hom.f)†) •
    (v unitP i).hom.f = 𝟙 (𝟙_ C) at hid
  simp only [Category.id_comp] at hid
  calc
    _ = ∑ i, (unitScalar (((v unitP i).hom.f)†) • (v unitP i).hom.f) ≫ A f := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let a := (v unitP i).hom.f
      change a† ≫ A (a ≫ f) = (unitScalar a† • a) ≫ A f
      have haf : (a ≫ f : RingSpace (unitP).obj.obj (unitP).dual Y n) =
          unitScalar a • f := by
        conv_lhs => erw [← unitScalar_smul_id a, Linear.smul_comp, Category.id_comp]
        rfl
      erw [haf, A.map_smul, Linear.comp_smul, ← Linear.smul_comp]
      have hscalar : unitScalar a • a† = unitScalar a† • a := by
        have scalar_mul (x : ℂ) (b : 𝟙_ C ⟶ 𝟙_ C) :
            x • b = (x * unitScalar b) • 𝟙 (𝟙_ C) :=
          (congrArg (fun y : 𝟙_ C ⟶ 𝟙_ C ↦ x • y) (unitScalar_smul_id b).symm).trans
            (smul_smul _ _ _)
        erw [scalar_mul (unitScalar a) a†, scalar_mul (unitScalar a†) a, mul_comm]
      exact congrArg (· ≫ A f) hscalar
    _ = _ := by erw [← sum_comp, hid, Category.id_comp]

end Neutral

end CategoryTheory.Center
