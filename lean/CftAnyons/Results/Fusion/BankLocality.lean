/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BankEmbedding
public import CftAnyons.Results.Fusion.BankGathering
public import CftAnyons.Results.Fusion.BankCutIndependence
public import CftAnyons.Results.Fusion.NaturalFamilyRules
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.SphericalTrace

/-! # The bank embedding on vacancy states and arcs -/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open CftAnyons MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

-- The ring-space type synonym and the underlying morphism space occur in the same equations.
set_option backward.isDefEq.respectTransparency.types false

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

private theorem bankTransportAt_reference
    (D D' : (isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    (w : List Bool) {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N)
    (hK : w.count false = K) (z : Center C) (f : z.1 ⟶ tensorPow D.obj.1 M) :
    bankTransportAt D D' w hM hN hK 0 z f = bankTransport D D' w hM hN hK z f := by
  simp only [bankTransportAt, LinearMap.comp_apply, LinearEquiv.coe_coe, Nat.zero_div,
    Nat.zero_mul, Nat.zero_mod, List.take_zero, List.count_nil, Nat.zero_add, Int.natCast_zero,
    zpow_zero, neg_zero, one_apply_eq_self]
  change bankTransport D D' (w.rotate 0) _ _ _ z f = _
  have ge (v : List Bool) (hv : v = w) (hm : v.length = M) (hn : v.count true = N)
      (hk : v.count false = K) :
      bankTransport D D' v hm hn hk z f = bankTransport D D' w hM hN hK z f := by
    subst v
    rfl
  exact ge _ (List.rotate_zero _) _ _ _

private theorem detailBend_vacancy {a X E Q : C} [ExactPairing E Q]
    (i : 𝟙_ C ⟶ E) (g : a ⟶ X) :
    detailBend a X E Q (g ≫ (ρ_ X).inv ≫ X ◁ i) =
      (a ◁ ((λ_ Q).inv ≫ i ▷ Q ≫ (η_ E Q)†) ≫ (ρ_ a).hom) ≫ g := by
  change (g ≫ (ρ_ X).inv ≫ X ◁ i) ▷ Q ≫ (α_ X E Q).hom ≫ X ◁ (η_ E Q)† ≫
    (ρ_ X).hom = _
  calc
    _ = g ▷ Q ≫ X ◁ ((λ_ Q).inv ≫ i ▷ Q ≫ (η_ E Q)†) ≫ (ρ_ X).hom := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange_assoc, rightUnitor_naturality]
      simp only [Category.assoc]

private theorem bankTransportAt_vacancy (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (hc : IsCentralPairing D D') (w : List Bool)
    {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (i : 𝟙_ (Center C) ⟶ D.obj) (z : Center C) :
    ∃ φ : z ⊗ (dualPow D' K).obj ⟶ z, ∀ g : z.1 ⟶ tensorPow D.obj.1 N,
      bankTransportAt D D' w hM hN hK 0 z (g ≫ detailInsertion D.obj.1 i.f w hM hN) =
        φ.f ≫ g := by
  let := tensorPowPairing D D' K
  obtain ⟨cap, hcap⟩ := cap_pow_central D D' hc K
  let e : (dualPow D' K).obj ⟶ 𝟙_ (Center C) :=
    (λ_ _).inv ≫ (vacancyPow D i K) ▷ (dualPow D' K).obj ≫ cap
  refine ⟨z ◁ e ≫ (ρ_ z).hom, fun g ↦ ?_⟩
  rw [bankTransportAt_reference]
  change detailBend z.1 (tensorPow D.obj.1 N) (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ((g ≫ detailInsertion D.obj.1 i.f w hM hN) ≫ gather D w hM hN hK) = _
  rw [Category.assoc, detailInsertion_gather D i w hM hN hK, detailBend_vacancy]
  simp only [comp_f, whiskerLeft_f, rightUnitor_hom_f, e, leftUnitor_inv_f, whiskerRight_f, hcap,
    Category.assoc]
  rfl

private theorem isStandard_detailTensor (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (K : ℕ) (p : Puncture C) :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual) := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  have := isStandard_tensorPowPairing D D' K
  have := isStandard_daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  exact isStandard_tensor

/-- The embedding intertwines insertion of a central vacancy in every detail slot.
`module: bank-locality.vacancy` -/
theorem block_bankEmbedding_detailInsertion
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ}
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (i : 𝟙_ (Center C) ⟶ D.obj) :
  letI := tensorPowPairing D D' K
  letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  ∀ ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
  (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
    (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
    (f : RingSpace p.obj.obj p.dual D.obj.1 M),
    bankTransportAt D D' w hM hN hK 0 p.obj.obj
      (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
      block (T : PunctureSum C D.obj.1 N →L[ℂ] _) (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
        (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
        (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
  ∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C) (g : p.obj.obj.1 ⟶ tensorPow D.obj.1 N),
    block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p (g ≫ detailInsertion D.obj.1 i.f w hM hN) =
      ((block (T : PunctureSum C D.obj.1 N →L[ℂ] _) p p g : p.obj.obj.1 ⟶ tensorPow D.obj.1 N) ≫
        detailInsertion D.obj.1 i.f w hM hN : RingSpace p.obj.obj p.dual D.obj.1 M) := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  intro ι hι T p g
  let hp := isStandard_detailTensor D D' K p
  let q := p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp
  obtain ⟨φ, hφ⟩ := bankTransportAt_vacancy D D' hc w hM hN hK i p.obj.obj
  let φ' : q.obj ⟶ p.obj := ⟨φ⟩
  apply (bankTransportAt_bijective D D' w hM hN hK 0 p.obj.obj).injective
  erw [hι T p hp (g ≫ detailInsertion D.obj.1 i.f w hM hN), hφ, hφ]
  exact T.property.1.2 q p φ' g


private def padded (Y : C) {l m n M : ℕ} (h : l + (m + n) = M)
    (T : tensorPow Y m ⟶ tensorPow Y m) : tensorPow Y M ⟶ tensorPow Y M :=
  (tensorPowIso Y h).inv ≫ tensorPow Y l ◁
    ((tensorPowIso Y rfl).inv ≫ T ▷ tensorPow Y n ≫ (tensorPowIso Y rfl).hom) ≫
    (tensorPowIso Y h).hom

private theorem gather_eq_of_word_eq (D : (isUnitary C).FullSubcategory) {w v : List Bool}
    (hw : w = v) {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N)
    (hK : w.count false = K) (hvM : v.length = M) (hvN : v.count true = N)
    (hvK : v.count false = K) : gather D w hM hN hK = gather D v hvM hvN hvK := by
  subst v
  rfl

private theorem gather_conj_suffix (D : (isUnitary C).FullSubcategory)
    (w u v : List Bool) (hw : w = u ++ v) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K)
    (hMf : u.length + (v.length + 0) = M)
    (hNf : u.count true + (v.count true + 0) = N)
    (B : tensorPow D.obj.1 (v.count true) ⟶ tensorPow D.obj.1 (v.count true)) :
    let b := gather D v rfl rfl rfl
    let B' := b ≫ B ▷ (tensorPow D (v.count false)).obj.1 ≫ b†
    gather D w hM hN hK ≫ (padded D.obj.1 hNf B) ▷ (tensorPow D K).obj.1 ≫
      (gather D w hM hN hK)† = padded D.obj.1 hMf B' := by
  have hw' : w = u ++ v ++ ([] : List Bool) := hw.trans (List.append_nil _).symm
  have hMu : u.length + v.length + ([] : List Bool).length = M := by
    simpa only [hw', List.length_append] using hM
  have hNu : u.count true + v.count true + ([] : List Bool).count true = N := by
    simpa only [hw', List.count_append] using hN
  have hKu : u.count false + v.count false + ([] : List Bool).count false = K := by
    simpa only [hw', List.count_append] using hK
  rw [gather_eq_of_word_eq D hw' hM hN hK
    (by simpa only [List.length_append] using hMu)
    (by simpa only [List.count_append] using hNu)
    (by simpa only [List.count_append] using hKu)]
  simpa only [padded, List.count_nil, List.length_nil, Iso.trans_inv, Iso.trans_hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc, whiskerLeft_comp] using
    gather_conj_padding D u v [] hMu hNu hKu rfl rfl rfl B

private theorem detailBend_postcomp {a X E Q : C} [ExactPairing E Q]
    (k : a ⟶ X ⊗ E) (B : X ⟶ X) :
    detailBend a X E Q (k ≫ B ▷ E) = detailBend a X E Q k ≫ B := by
  change (k ≫ B ▷ E) ▷ Q ≫ (α_ X E Q).hom ≫ X ◁ (η_ E Q)† ≫ (ρ_ X).hom = _
  change _ = (k ▷ Q ≫ (α_ X E Q).hom ≫ X ◁ (η_ E Q)† ≫ (ρ_ X).hom) ≫ B
  calc
    _ = k ▷ Q ⊗≫ (B ▷ (E ⊗ Q) ≫ X ◁ (η_ E Q)†) ⊗≫ 𝟙 X := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem bankTransport_suffix (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (w u v : List Bool) (hw : w = u ++ v)
    {M N K : ℕ} (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K)
    (hMf : u.length + (v.length + 0) = M) (hNf : u.count true + (v.count true + 0) = N)
    (B : tensorPow D.obj.1 (v.count true) ⟶ tensorPow D.obj.1 (v.count true))
    (z : Center C) (f : z.1 ⟶ tensorPow D.obj.1 M) :
    let b := gather D v rfl rfl rfl
    let B' := b ≫ B ▷ (tensorPow D (v.count false)).obj.1 ≫ b†
    bankTransport D D' w hM hN hK z (f ≫ padded D.obj.1 hMf B') =
      bankTransport D D' w hM hN hK z f ≫ padded D.obj.1 hNf B := by
  let := tensorPowPairing D D' K
  let G := gather D w hM hN hK
  let P := padded D.obj.1 hNf B
  let b := gather D v rfl rfl rfl
  let B' := b ≫ B ▷ (tensorPow D (v.count false)).obj.1 ≫ b†
  let P' := padded D.obj.1 hMf B'
  have hconj : G ≫ P ▷ (tensorPow D K).obj.1 ≫ G† = P' :=
    gather_conj_suffix D w u v hw hM hN hK hMf hNf B
  have hcomm : P' ≫ G = G ≫ P ▷ (tensorPow D K).obj.1 := by
    rw [← hconj, Category.assoc, Category.assoc, (gather_unitary D w hM hN hK).2,
      Category.comp_id]
  change detailBend z.1 _ _ _ ((f ≫ P') ≫ G) = detailBend z.1 _ _ _ (f ≫ G) ≫ P
  rw [Category.assoc, hcomm, ← Category.assoc, detailBend_postcomp]

private theorem arcOp_rotate_apply (z : Center C) (Y Y' : C) [ExactPairing Y Y']
    {m n M : ℕ} (h : m + n = M) (j r : ℤ) (B : tensorPow Y m ⟶ tensorPow Y m)
    (f : z.1 ⟶ tensorPow Y M) :
    arcOp z Y Y' h (j + r) B ((ringRotation z Y Y' M ^ r) f) =
      (ringRotation z Y Y' M ^ r) (arcOp z Y Y' h j B f) := by
  rw [arcOp_add_start]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, zpow_neg]
  rw [show (ringRotation z Y Y' M ^ r)⁻¹ ((ringRotation z Y Y' M ^ r) f) = f
    from (ringRotation z Y Y' M ^ r).symm_apply_apply f]

private theorem arcOp_lifted (p : Puncture C) (Y Y' : C) [ExactPairing Y Y']
    [IsStandard Y Y'] {m n M : ℕ} [NeZero M] (h : m + n = M) (j : ℕ)
    (B : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp p.obj.obj Y Y' h ((j : ZMod M).val : ℤ) B = arcOp p.obj.obj Y Y' h (j : ℤ) B :=
  arcOp_eq_of_intCast_eq p.obj.obj p.obj.property p.dual Y Y' h
    (by simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val (j : ZMod M)) B

/-- The embedding sends a coarse arc into the fine arc with its detail slots included.
`module: bank-locality.locality` -/
theorem bankEmbedding_mem_arcSubalgebra
    (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1]
    (hc : IsCentralPairing D D') (w : List Bool) {M N K : ℕ} [NeZero M] [NeZero N]
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) :
  letI := tensorPowPairing D D' K
  letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  ∀ ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
  (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
    (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
    (f : RingSpace p.obj.obj p.dual D.obj.1 M),
    bankTransportAt D D' w hM hN hK 0 p.obj.obj
      (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
      block (T : PunctureSum C D.obj.1 N →L[ℂ] _) (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
        (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
        (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
  ∀ (c : ℕ) (u v : List Bool), w.rotate c = u ++ v →
    ∀ {m n m' n' : ℕ} (h : m + n = N) (h' : m' + n' = M),
    v.length = m' → v.count true = m → m < N →
    ∀ T ∈ arcSubalgebra D.obj.1 D'.obj.1 h
        (((c / M) * N + (w.take (c % M)).count true + u.count true : ℕ) : ZMod N),
      ι T ∈ arcSubalgebra D.obj.1 D'.obj.1 h' ((c + u.length : ℕ) : ZMod M) := by
  let := tensorPowPairing D D' K
  let := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
  intro ι hι c u v hw m n m' n' h h' hvM hvN _ T hT
  subst m m'
  let k := (c / M) * N + (w.take (c % M)).count true
  let wr := w.rotate c
  have hMr : wr.length = M := (List.length_rotate ..).trans hM
  have hNr : wr.count true = N := ((List.rotate_perm w c).count_eq _).trans hN
  have hKr : wr.count false = K := ((List.rotate_perm w c).count_eq _).trans hK
  have hMf : u.length + (v.length + 0) = M := by
    simpa only [wr, hw, List.length_append, Nat.add_zero] using hMr
  have hNf : u.count true + (v.count true + 0) = N := by
    simpa only [wr, hw, List.count_append, Nat.add_zero] using hNr
  obtain ⟨B, hB⟩ := (mem_arcSubalgebra_iff D.obj.1 D'.obj.1 h
    ((k + u.count true : ℕ) : ZMod N) T).mp hT
  let b := gather D v rfl rfl rfl
  let B' := b ≫ B ▷ (tensorPow D (v.count false)).obj.1 ≫ b†
  apply (mem_arcSubalgebra_iff D.obj.1 D'.obj.1 h' ((c + u.length : ℕ) : ZMod M) (ι T)).mpr
  refine ⟨B', fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  let hp := isStandard_detailTensor D D' K p
  let q := p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp
  let U := ringRotation p.obj.obj D.obj.1 D'.obj.1 M
  let V := ringRotation q.obj.obj D.obj.1 D'.obj.1 N
  let J := bankTransport D D' wr hMr hNr hKr p.obj.obj
  have htransport (f : p.obj.obj.1 ⟶ tensorPow D.obj.1 M) :
      bankTransportAt D D' w hM hN hK c p.obj.obj f =
        (V ^ (k : ℤ)) (J ((U ^ (-(c : ℤ))) f)) := rfl
  have hcoarse := hB q
  rw [arcOp_lifted q _ _ h (k + u.count true) B] at hcoarse
  have hfine := arcOp_lifted p D.obj.1 D'.obj.1 h' (c + u.length) B'
  have hBN (g : q.obj.obj.1 ⟶ tensorPow D.obj.1 N) :
      block T.val q q ((V ^ (k : ℤ)) g) =
        (V ^ (k : ℤ)) (g ≫ padded D.obj.1 hNf B) := by
    rw [hcoarse]
    change arcOp q.obj.obj D.obj.1 D'.obj.1 h ((k + u.count true : ℕ) : ℤ) B
      ((V ^ (k : ℤ)) g) = _
    rw [Nat.cast_add, add_comm (k : ℤ), arcOp_rotate_apply, arcOp_natCast _ _ _ h hNf]
    rfl
  change block (ι T).val p p f =
    (arcOp p.obj.obj D.obj.1 D'.obj.1 h' ((c + u.length : ℕ) : ZMod M).val B' f :
      RingSpace p.obj.obj p.dual D.obj.1 M)
  apply (bankTransportAt_bijective D D' w hM hN hK c p.obj.obj).injective
  erw [bankTransportAt_block_bankEmbedding D D' hc w hM hN hK ι hι c T p hp f, hfine,
    htransport f, hBN, htransport]
  apply congrArg (V ^ (k : ℤ))
  have hs := arcOp_rotate_apply p.obj.obj D.obj.1 D'.obj.1 h'
    ((c + u.length : ℕ) : ℤ) (-(c : ℤ)) B' f
  rw [show ((c + u.length : ℕ) : ℤ) + (-(c : ℤ)) = (u.length : ℤ) by omega,
    arcOp_natCast _ _ _ h' hMf] at hs
  symm at hs
  change (U ^ (-(c : ℤ))) (arcOp p.obj.obj D.obj.1 D'.obj.1 h'
    ((c + u.length : ℕ) : ℤ) B' f) =
      (U ^ (-(c : ℤ))) f ≫ padded D.obj.1 hMf B' at hs
  erw [hs]
  exact (bankTransport_suffix D D' wr u v hw hMr hNr hKr hMf hNf B p.obj.obj
    ((U ^ (-(c : ℤ))) f)).symm

end CategoryTheory.Center
