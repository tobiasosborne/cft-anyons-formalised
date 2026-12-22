/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcUnitaryLayers
public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.MarkWave
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Fusion.AngularCollars
public import CftAnyons.Results.Fusion.BankEmbedding
public import CftAnyons.Results.Fusion.BankLocality
public import CftAnyons.Results.Fusion.GroupGateLift
public import CftAnyons.Results.Fusion.GroupPairStep
public import CftAnyons.Results.Fusion.InsertionIsometry
public import CftAnyons.Results.Fusion.MarkWave
public import CftAnyons.Results.Fusion.StageAlgebra

/-!
# One step of the lattice tower

Module `refinement-step`. The gates of a refinement circuit are lifted to a unitary natural family
`G` on the new ring. The isometry `V` inserts the vacancies and applies `G` at the unit puncture,
and the bank embedding is conjugated by `G`.

## Main results

* `CategoryTheory.Center.refinementStep`: the step on the algebras of natural families.
* `CategoryTheory.Center.stageStep`: the step on the stage algebras, with the collar of an arc.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A unitary family composed with an isometry is an isometry on the neutral ring. -/
private theorem neutral_comp_isometry {Y : C} {M : ℕ} {G : naturalFamilyAlgebra C Y M}
    (hG : G ∈ unitary (naturalFamilyAlgebra C Y M)) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : H →L[ℂ] NeutralRing C Y M)
    (hF : F.adjoint ∘L F = 1) :
    (neutralProjection Y M G ∘L F).adjoint ∘L (neutralProjection Y M G ∘L F) = 1 := by
  have hGG : (neutralProjection Y M G).adjoint ∘L neutralProjection Y M G = 1 := by
    change star (neutralProjection Y M G) * neutralProjection Y M G = 1
    rw [← map_star, ← map_mul, (Unitary.mem_iff.1 hG).1, map_one]
  generalize neutralProjection Y M G = P at hGG ⊢
  rw [ContinuousLinearMap.adjoint_comp]
  calc
    _ = F.adjoint ∘L (P.adjoint ∘L P) ∘L F := rfl
    _ = _ := by rw [hGG]; exact hF

/-- An operator with `V† V = 1` is a linear isometry. -/
private theorem exists_linearIsometry {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : H →L[ℂ] K) (hV : V.adjoint ∘L V = 1) : ∃ W : H →ₗᵢ[ℂ] K, W.toContinuousLinearMap = V :=
  ⟨⟨V.toLinearMap, ((V.norm_map_iff_adjoint_comp_self).2 hV)⟩, rfl⟩

/-- Conjugation by an operator with `P† P = 1` carries an intertwining relation along. -/
private theorem conj_intertwine {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {P A A' : H →L[ℂ] H} {F : K →L[ℂ] H} {T : K →L[ℂ] K} (hA' : A' = P ∘L A ∘L P.adjoint)
    (hP : P.adjoint ∘L P = 1) (hF : A ∘L F = F ∘L T) : A' ∘L (P ∘L F) = (P ∘L F) ∘L T := by
  calc
    _ = P ∘L A ∘L (P.adjoint ∘L P) ∘L F := by rw [hA']; rfl
    _ = P ∘L (A ∘L F) := by rw [hP]; rfl
    _ = _ := by rw [hF]; rfl

/-- Two unitary families `A`, `B` after an isometry `F`: the isometry `(A B)₁ F` and its composite
intertwining relation. -/
private theorem exists_circuitIsometry {Y : C} {M : ℕ} (A B : naturalFamilyAlgebra C Y M)
    (hA : A ∈ unitary (naturalFamilyAlgebra C Y M)) (hB : B ∈ unitary (naturalFamilyAlgebra C Y M))
    {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (F : H →L[ℂ] NeutralRing C Y M) (hF : F.adjoint ∘L F = 1) (c : K →L[ℂ] H)
    (c' : K' →L[ℂ] NeutralRing C Y M) (P : K →L[ℂ] K') (Q : K' →L[ℂ] K') (LL : K →L[ℂ] K')
    (hP : neutralProjection Y M B ∘L F ∘L c = c' ∘L P)
    (hQ : neutralProjection Y M A ∘L c' = c' ∘L Q) (hL : LL = Q ∘L P) :
    ∃ V : H →ₗᵢ[ℂ] NeutralRing C Y M,
      V.toContinuousLinearMap = neutralProjection Y M (A * B) ∘L F ∧
      V.toContinuousLinearMap ∘L c = c' ∘L LL := by
  obtain ⟨V, hV⟩ := exists_linearIsometry _ (neutral_comp_isometry (mul_mem hA hB) F hF)
  refine ⟨V, hV, ?_⟩
  have h : neutralProjection Y M (A * B) = neutralProjection Y M A ∘L neutralProjection Y M B :=
    map_mul _ _ _
  rw [hV, h, hL]
  calc
    _ = neutralProjection Y M A ∘L (neutralProjection Y M B ∘L F ∘L c) := rfl
    _ = (neutralProjection Y M A ∘L c') ∘L P := by rw [hP]; rfl
    _ = _ := by rw [hQ]; rfl

/-- The product of the layers is unitary. -/
private theorem layers_prod_mem_unitary {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m s M : ℕ}
    [NeZero m] [NeZero M] {depth width : ℕ}
    {layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))}
    (h : ArcUnitaryLayers Y Y' m s depth width layers) :
    (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∈
      unitary (naturalFamilyAlgebra C Y M) := by
  refine list_prod_mem fun x hx ↦ ?_
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨E, hE, rfl⟩ := hx
  refine list_prod_mem fun y hy ↦ ?_
  obtain ⟨g, hgE, rfl⟩ := List.mem_map.1 hy
  exact (h.2.2 E hE g hgE).2.1

/-- The product of the pair gates is unitary. -/
private theorem pairs_prod_mem_unitary {Y : C} {M : ℕ}
    (pairs : List (ℕ × naturalFamilyAlgebra C Y M))
    (h : ∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C Y M)) :
    (pairs.map (fun p ↦ p.2)).prod ∈ unitary (naturalFamilyAlgebra C Y M) := by
  refine list_prod_mem fun x hx ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact h q hq

/-- The circuit on the new ring. The bank does not enter. -/
private theorem exists_refinementCircuit (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _) {n m t s R R' d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Option (Fin R') → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) :
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C Y (m * s)))
      (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y (m * s))))
      (G : naturalFamilyAlgebra C Y (m * s))
      (V : NeutralRing C Y (n * t) →ₗᵢ[ℂ] NeutralRing C Y (m * s)),
      (∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
        p.2 ∈ arcSubalgebra Y Y' hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s))) ∧
      ArcUnitaryLayers Y Y' m s depth width layers ∧
      G = (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
        (pairs.map (fun p ↦ p.2)).prod ∧
      G ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
      V.toContinuousLinearMap = neutralProjection Y (m * s) G ∘L
        ringPostcomp _ _ (detailInsertion Y i w hM hN) ∧
      V.toContinuousLinearMap ∘L groupCode g (markWave n R) =
        groupCode g' (markWave m R') ∘L L.op := by
  obtain ⟨μ, hμ, hμw⟩ := exists_markSplit (n := n) hm hR hR' hRR
  -- `Exists.imp` instead of `obtain`: taking these tuples apart by `rcases` is slow
  refine (exists_pairLift Y Y' hi hm hts hg hg' L μ hμ (markWave n R) (markWave m R') hμw w hw
    hM hN).imp fun _ h ↦ h.imp fun pairs hp ↦ ?_
  refine (exists_layerLift Y Y' hg' L.layers L.length_layers_le L.pairwise_disjoint).imp
    fun layers hl ↦ ⟨(layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
      (pairs.map (fun p ↦ p.2)).prod, ?_⟩
  have hA := layers_prod_mem_unitary hl.1
  have hB := pairs_prod_mem_unitary pairs fun p h ↦ (hp.1 p h).1
  exact (exists_circuitIsometry _ _ hA hB _ (ringPostcomp_isometry _ _
    (detailInsertion_comp_dagger Y i hi w hM hN)) _ _ _ _ L.op hp.2 (hl.2 (markWave m R')) rfl).imp
      fun V hV ↦ ⟨hp.1, hl.1, rfl, mul_mem hA hB, hV.1, hV.2⟩

/-- `(ι T)₁ v = v T₁` as an equation of operators (`bank-locality.vacancy` at the unit puncture). -/
private theorem neutral_bank_insertion (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (w : List Bool) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) :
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
      ∀ T, neutralProjection D.obj.1 M (ι T) ∘L ringPostcomp (Puncture.unit (C := C)).obj.obj
          Puncture.unit.dual (detailInsertion D.obj.1 i.f w hM hN) =
        ringPostcomp (Puncture.unit (C := C)).obj.obj Puncture.unit.dual
          (detailInsertion D.obj.1 i.f w hM hN) ∘L neutralProjection D.obj.1 N T := by
  intro ι hι T
  exact ContinuousLinearMap.ext fun x ↦
    block_bankEmbedding_detailInsertion D D' hD w hM hN hK i ι hι T Puncture.unit x

/-- The image of a conjugate under a representation. -/
private theorem map_conj_adjoint {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a b : A) :
    π (a * b * star a) = π a ∘L π b ∘L (π a).adjoint := by
  rw [map_mul, map_mul, map_star]
  rfl

/-- The intertwining relation of `conj_intertwine` for an isometry. -/
private theorem conj_intertwine_isometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {P A A' : H →L[ℂ] H} {F : K →L[ℂ] H} {T : K →L[ℂ] K} (hA' : A' = P ∘L A ∘L P.adjoint)
    (hP : P.adjoint ∘L P = 1) (hF : A ∘L F = F ∘L T) {V : K →ₗᵢ[ℂ] H}
    (hV : V.toContinuousLinearMap = P ∘L F) :
    A' ∘L V.toContinuousLinearMap = V.toContinuousLinearMap ∘L T := by
  rw [hV]
  exact conj_intertwine hA' hP hF

/-- Conjugating a bank embedding by a unitary family intertwines the conjugated vacancy
insertion. -/
private theorem exists_conjBank (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (w : List Bool) {M N K : ℕ} [NeZero N] (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) :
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
      ∀ G ∈ unitary (naturalFamilyAlgebra C D.obj.1 M),
        ∀ V : NeutralRing C D.obj.1 N →ₗᵢ[ℂ] NeutralRing C D.obj.1 M,
          V.toContinuousLinearMap = neutralProjection D.obj.1 M G ∘L
            ringPostcomp _ _ (detailInsertion D.obj.1 i.f w hM hN) →
        ∃ α : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
          (∀ T, α T = G * ι T * star G) ∧ Function.Injective α ∧
          ∀ T, neutralProjection D.obj.1 M (α T) ∘L V.toContinuousLinearMap =
            V.toContinuousLinearMap ∘L neutralProjection D.obj.1 N T := by
  intro ι hι G hGu V hV
  have hGG : (neutralProjection D.obj.1 M G).adjoint ∘L neutralProjection D.obj.1 M G = 1 := by
    change star (neutralProjection D.obj.1 M G) * neutralProjection D.obj.1 M G = 1
    rw [← map_star, ← map_mul, (Unitary.mem_iff.1 hGu).1, map_one]
  let e := Unitary.conjStarAlgAut ℂ (naturalFamilyAlgebra C D.obj.1 M) ⟨G, hGu⟩
  refine ⟨(StarAlgHom.ofClass e).comp ι, fun T ↦ rfl, ?_, ?_⟩
  · exact (EquivLike.injective e).comp
      (bankEmbedding_injective D D' hD w hM hN hK NeZero.one_le ι hι)
  · intro T
    exact conj_intertwine_isometry (map_conj_adjoint _ G (ι T)) hGG
      (neutral_bank_insertion D D' hD i w hM hN hK ι hι T) hV

/-- One refinement step on natural families: the lifted circuit `G`, the isometry `V = G₁ ∘ v` of the
neutral rings, its intertwining with the group codes, and the bank conjugated by `G`.
`module: refinement-step.circuit` -/
theorem refinementStep {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {n m t s R R' d d' depth width K : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow D.obj.1 t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Option (Fin R') → (𝟙_ C ⟶ tensorPow D.obj.1 s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) (hK : w.count false = K) :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ∃ (hpairs : 2 * s + (m * s - 2 * s) = m * s)
      (pairs : List (ℕ × naturalFamilyAlgebra C D.obj.1 (m * s)))
      (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C D.obj.1 (m * s))))
      (G : naturalFamilyAlgebra C D.obj.1 (m * s))
      (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s)),
      (∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
        p.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s))) ∧
      ArcUnitaryLayers D.obj.1 D'.obj.1 m s depth width layers ∧
      G = (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
        (pairs.map (fun p ↦ p.2)).prod ∧
      G ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
      V.toContinuousLinearMap = neutralProjection D.obj.1 (m * s) G ∘L
        ringPostcomp _ _ (detailInsertion D.obj.1 i.f w hM hN) ∧
      V.toContinuousLinearMap ∘L groupCode g (markWave n R) = groupCode g' (markWave m R') ∘L L.op ∧
      ∀ ι : naturalFamilyAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 (m * s),
        (∀ (T : naturalFamilyAlgebra C D.obj.1 (n * t)) (p : Puncture C)
          (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
          (f : RingSpace p.obj.obj p.dual D.obj.1 (m * s)),
          bankTransportAt D D' w hM hN hK 0 p.obj.obj
              (block (ι T : PunctureSum C D.obj.1 (m * s) →L[ℂ] _) p p f) =
            block (T : PunctureSum C D.obj.1 (n * t) →L[ℂ] _)
              (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
              (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
              (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
        ∃ α : naturalFamilyAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 (m * s),
          (∀ T, α T = G * ι T * star G) ∧ Function.Injective α ∧
          ∀ T, neutralProjection D.obj.1 (m * s) (α T) ∘L V.toContinuousLinearMap =
            V.toContinuousLinearMap ∘L neutralProjection D.obj.1 (n * t) T := by
  refine (exists_refinementCircuit D.obj.1 D'.obj.1 (i := i.f) hi hm hts hR hR' hRR hg hg' L w hw
    hM hN).imp fun _ ↦ Exists.imp fun pairs ↦ Exists.imp fun layers ↦ Exists.imp fun G ↦
      Exists.imp fun V h ↦ ?_
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun ι hι ↦
    exists_conjBank D D' hD i w hM hN hK ι hι G h.2.2.2.1 V h.2.2.2.2.1⟩

/-- One step of the lattice tower, in the form used by `StageTower` and `StageTower.Observables`: the
isometry of the neutral rings, the injective map of the stage algebras, the intertwining with the
group codes and the collar of an arc. `module: refinement-step.step` -/
theorem stageStep {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i)
    {n m t s R R' d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : Fin d × Option (Fin R) → (𝟙_ C ⟶ tensorPow D.obj.1 t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Option (Fin R') → (𝟙_ C ⟶ tensorPow D.obj.1 s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width) :
    ∃ (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s))
      (α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s)),
      Function.Injective α ∧
      (∀ a, stageProjection D.obj.1 (m * s) (α a) ∘L V.toContinuousLinearMap =
        V.toContinuousLinearMap ∘L stageProjection D.obj.1 (n * t) a) ∧
      V.toContinuousLinearMap ∘L groupCode g (markWave n R) = groupCode g' (markWave m R') ∘L L.op ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s)) := by
  let w := (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten
  have hM : w.length = m * s := by
    simp only [w, List.length_flatten, List.map_replicate, List.sum_replicate, List.length_append,
      List.length_replicate, smul_eq_mul, Nat.add_sub_cancel' hts, hm]
    ring
  have hN : w.count true = n * t := by
    simp [w, List.count_flatten, List.count_replicate]
  let _ := tensorPowPairing D D' (w.count false)
  let _ := daggerSwap (tensorPow D (w.count false)).obj.1 (dualPow D' (w.count false)).obj.1
  obtain ⟨ι, hι, -⟩ := existsUnique_bankEmbedding D D' hD w hM hN rfl
  obtain ⟨hpairs, pairs, layers, G, V, hP, hLay, rfl, hG, hV, hC, h⟩ :=
    refinementStep D D' hD i hi hm hts hR hR' hRR hg hg' L w rfl hM hN rfl
  obtain ⟨α, hα, hinj, hαV⟩ := h ι hι
  obtain ⟨β, hβ, hβinj⟩ := exists_stageHom α
  have ht : 0 < t := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (n * t) (by simp [h])
  refine ⟨V, β, hβinj hinj, fun a ↦ ?_, ?_, fun k j hk hL hold a ha ↦ ?_⟩
  · rw [stageProjection_apply, stageProjection_apply, hβ]
    exact hαV _
  · exact hC
  · rw [mem_stageArc, hβ, hα]
    exact bankCircuit_angularCollar D D' hD n m t s (n * t) (m * s) _ ht hts hm rfl rfl w rfl
      hM hN rfl ι hι depth width k j hk hL hold hpairs pairs layers hP hLay.1 hLay.2.1 hLay.2.2 _
      (mem_stageArc.1 ha)

end CategoryTheory.Center
