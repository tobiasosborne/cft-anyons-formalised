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
import CftAnyons.Defs.UnitaryFusion.UnitBlock
import CftAnyons.ForMathlib.OperatorIntertwining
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
and the bank embedding is conjugated by `G`. The registers enter only through the matrix that splits
them. So the helpers are stated for any registers, and `static-stage-tower` uses them too.

## Main results

* `CategoryTheory.Center.refinementStep`: the step on the algebras of natural families.
* `CategoryTheory.Center.stageStep`: the step on the stage algebras, with the collar of an arc.

An example in finite-dimensional Hilbert spaces, with a gate across the seam, shows that the
hypotheses hold together and that the collar can be a proper run.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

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
  obtain ⟨V, hV⟩ := ContinuousLinearMap.exists_linearIsometry _
    (ContinuousLinearMap.adjoint_comp_self_comp
      ((neutralProjection Y M).adjoint_comp_self_of_mem_unitary (mul_mem hA hB)) hF)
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

/-- The circuit on the new ring, for any registers that split isometrically. The bank does not
enter. The modules `refinement-step` and `static-stage-tower` use it. -/
theorem exists_refinementCircuit (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {i : 𝟙_ C ⟶ Y} (hi : i ≫ i† = 𝟙 _) {n m t s d d' depth width : ℕ} [NeZero n] [NeZero m]
    [NeZero (m * s)] (hm : m = 2 * n) (hts : t ≤ 2 * s)
    {Λ Λ' : Type*} [Fintype Λ] [Fintype Λ'] [DecidableEq Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y t)} (hg : IsUnitCopies g)
    {g' : Fin d' × Λ' → (𝟙_ C ⟶ tensorPow Y s)} (hg' : IsUnitCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    (μ : Λ → Λ' × Λ' → ℂ)
    (hμ : ∀ r r', ∑ x, starRingEnd ℂ (μ r x) * μ r' x = if r = r' then 1 else 0)
    (χ : (ZMod n → Λ) → ℂ) (χ' : (ZMod m → Λ') → ℂ)
    (hχ : ∀ l', ∑ l, χ l * ∏ p, μ (l p)
      (l' (2 * (p.val : ZMod m)), l' (2 * (p.val : ZMod m) + 1)) = χ' l')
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
      V.toContinuousLinearMap ∘L groupCode g χ = groupCode g' χ' ∘L L.op := by
  -- `Exists.imp` instead of `obtain`: taking these tuples apart by `rcases` is slow
  refine (exists_pairLift Y Y' hi hm hts hg hg' L μ hμ χ χ' hχ w hw hM hN).imp fun _ h ↦
    h.imp fun pairs hp ↦ ?_
  refine (exists_layerLift Y Y' hg' L.layers L.length_layers_le L.pairwise_disjoint).imp
    fun layers hl ↦ ⟨(layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
      (pairs.map (fun p ↦ p.2)).prod, ?_⟩
  have hA := layers_prod_mem_unitary hl.1
  have hB := pairs_prod_mem_unitary pairs fun p h ↦ (hp.1 p h).1
  exact (exists_circuitIsometry _ _ hA hB _ (ringPostcomp_isometry _ _
    (detailInsertion_comp_dagger Y i hi w hM hN)) _ _ _ _ L.op hp.2 (hl.2 χ') rfl).imp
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
  let e := Unitary.conjStarAlgAut ℂ (naturalFamilyAlgebra C D.obj.1 M) ⟨G, hGu⟩
  refine ⟨(StarAlgHom.ofClass e).comp ι, fun T ↦ rfl, ?_, ?_⟩
  · exact (EquivLike.injective e).comp
      (bankEmbedding_injective D D' hD w hM hN hK NeZero.one_le ι hι)
  · intro T
    exact ContinuousLinearMap.conj_intertwine_isometry (StarAlgHom.map_conj_adjoint _ G (ι T))
      ((neutralProjection D.obj.1 M).adjoint_comp_self_of_mem_unitary hGu)
      (neutral_bank_insertion D D' hD i w hM hN hK ι hι T) hV

/-- One refinement step on natural families: the lifted circuit `G`, the isometry `V = G₁ ∘ v` of
the neutral rings, its intertwining with the group codes, and the bank conjugated by `G`.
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
  have h := (exists_markSplit (n := n) hm hR hR' hRR).elim fun μ hμ ↦
    exists_refinementCircuit D.obj.1 D'.obj.1 (i := i.f) hi hm hts hg hg' L μ hμ.1 _ _ hμ.2 w hw
      hM hN
  refine h.imp fun _ ↦ Exists.imp fun pairs ↦ Exists.imp fun layers ↦ Exists.imp fun G ↦
    Exists.imp fun V h ↦ ?_
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, fun ι hι ↦
    exists_conjBank D D' hD i w hM hN hK ι hι G h.2.2.2.1 V h.2.2.2.2.1⟩

/-- The slot word of one step has `m * s` letters, `n * t` of them coarse. -/
theorem slotWord_length_count {n m t s : ℕ} (hm : m = 2 * n) (hts : t ≤ 2 * s) :
    (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten.length =
        m * s ∧
      (List.replicate n (List.replicate t true ++
        List.replicate (2 * s - t) false)).flatten.count true = n * t := by
  refine ⟨?_, by simp [List.count_flatten, List.count_replicate]⟩
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_append,
    List.length_replicate, smul_eq_mul, Nat.add_sub_cancel' hts, hm]
  ring

/-- The step on the stage algebras for a circuit that is already lifted to the new ring: the bank
embedding conjugated by the circuit, its intertwining with the isometry and the collar of an arc.
No code enters. The modules `refinement-step` and `static-stage-tower` use it. -/
theorem exists_stageHom_of_circuit (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) {n m t s depth width : ℕ} [NeZero m] [NeZero (n * t)]
    [NeZero (m * s)] (hm : m = 2 * n) (hts : t ≤ 2 * s) (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t)
    (hpairs : 2 * s + (m * s - 2 * s) = m * s)
    (pairs : List (ℕ × naturalFamilyAlgebra C D.obj.1 (m * s)))
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C D.obj.1 (m * s))))
    (hP : ∀ p ∈ pairs, p.2 ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
      p.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 hpairs ((2 * s * p.1 : ℕ) : ZMod (m * s)))
    (hLay : ArcUnitaryLayers D.obj.1 D'.obj.1 m s depth width layers)
    (V : NeutralRing C D.obj.1 (n * t) →ₗᵢ[ℂ] NeutralRing C D.obj.1 (m * s))
    (hV : V.toContinuousLinearMap = neutralProjection D.obj.1 (m * s)
      ((layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
        (pairs.map (fun p ↦ p.2)).prod) ∘L
        ringPostcomp _ _ (detailInsertion D.obj.1 i.f w hM hN)) :
    ∃ α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s),
      Function.Injective α ∧
      (∀ a, stageProjection D.obj.1 (m * s) (α a) ∘L V.toContinuousLinearMap =
        V.toContinuousLinearMap ∘L stageProjection D.obj.1 (n * t) a) ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s)) := by
  let _ := tensorPowPairing D D' (w.count false)
  let _ := daggerSwap (tensorPow D (w.count false)).obj.1 (dualPow D' (w.count false)).obj.1
  obtain ⟨ι, hι, -⟩ := existsUnique_bankEmbedding D D' hD w hM hN rfl
  obtain ⟨α, hα, hinj, hαV⟩ := exists_conjBank D D' hD i w hM hN rfl ι hι _
    (mul_mem (layers_prod_mem_unitary hLay) (pairs_prod_mem_unitary pairs fun p h ↦ (hP p h).1))
    V hV
  obtain ⟨β, hβ, hβinj⟩ := exists_stageHom α
  have ht : 0 < t := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (n * t) (by simp [h])
  refine ⟨β, hβinj hinj, fun a ↦ ?_, fun k j hk hL hold a ha ↦ ?_⟩
  · rw [stageProjection_apply, stageProjection_apply, hβ]
    exact hαV _
  · rw [mem_stageArc, hβ, hα]
    exact bankCircuit_angularCollar D D' hD n m t s (n * t) (m * s) _ ht hts hm rfl rfl w hw
      hM hN rfl ι hι depth width k j hk hL hold hpairs pairs layers hP hLay.1 hLay.2.1 hLay.2.2 _
      (mem_stageArc.1 ha)

/-- One step of the lattice tower, in the form used by `StageTower` and `StageTower.Observables`:
the isometry of the neutral rings, the injective map of the stage algebras, the intertwining with
the group codes and the collar of an arc. `module: refinement-step.step` -/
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
  obtain ⟨hM, hN⟩ := slotWord_length_count hm hts
  obtain ⟨hpairs, pairs, layers, G, V, hP, hLay, rfl, -, hV, hC, -⟩ :=
    refinementStep D D' hD i hi hm hts hR hR' hRR hg hg' L _ rfl hM hN rfl
  obtain ⟨α, hinj, hαV, hcollar⟩ := exists_stageHom_of_circuit D D' hD i hm hts _ rfl hM hN hpairs
    pairs layers hP hLay V hV
  exact ⟨V, α, hinj, hαV, hC, hcollar⟩

end CategoryTheory.Center

/-! ### An example on three parents

The data of the example: finite-dimensional Hilbert spaces, three parents with one spin state, six
children with two, one site for a parent and two for a child, one mark in each group. The circuit
puts `01` on every pair and then exchanges the spins of the children `5` and `0`, by a gate of width
two across the seam. -/

namespace CategoryTheory.GradedHilb

/-- The exchange of the factors of a tensor product of Hilbert spaces. -/
private def flip (X Y : GradedHilb Unit) : X ⊗ Y ≅ Y ⊗ X :=
  permIso (Equiv.prodComm X.ι Y.ι) fun _ ↦ rfl

private theorem mat_flip (X Y : GradedHilb Unit) (x y) :
    mat (flip X Y).hom x y = if (x.2, x.1) = y then 1 else 0 := rfl

private theorem mat_assoc (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).hom x y = if (x.1.1, x.1.2, x.2) = y then 1 else 0 := rfl

private theorem mat_assoc' (X Y Z : GradedHilb Unit) (x y) :
    mat (α_ X Y Z).inv x y = if ((x.1, x.2.1), x.2.2) = y then 1 else 0 := rfl

/-- Hilbert spaces are braided by the exchange of the factors. -/
@[implicit_reducible]
private def braided : BraidedCategory (GradedHilb Unit) where
  braiding := flip
  braiding_naturality_right X Y Z f := by
    ext ⟨x, y⟩ ⟨z', x'⟩
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_flip, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, Prod.ext_iff]
  braiding_naturality_left f Z := by
    ext ⟨x, z⟩ ⟨z', y'⟩
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_flip, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, Prod.ext_iff]
  hexagon_forward X Y Z := by
    ext ⟨⟨x, y⟩, z⟩ ⟨y', z', x'⟩
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_flip, mat_assoc, Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole]
    split_ifs <;> rfl
  hexagon_reverse X Y Z := by
    ext ⟨x, y, z⟩ ⟨⟨z', x'⟩, y'⟩
    simp only [mat_comp, Matrix.mul_apply, mat_whiskerLeft, mat_whiskerRight,
      Matrix.kroneckerMap_apply, mat_flip, mat_assoc', Matrix.one_apply]
    simp [Fintype.sum_prod_type, ite_and, -Finset.sum_boole]
    split_ifs <;> rfl

end CategoryTheory.GradedHilb

namespace CftAnyons

/-- The spins `01` on every pair of children. -/
private def pairWord : ZMod 6 → Fin 2 := fun j ↦ if j.val % 2 = 0 then 0 else 1

/-- The exchange of the children `5` and `0`. -/
private def seamPerm : ZMod 6 ≃ ZMod 6 := Equiv.swap 5 0

private noncomputable def seamSwap : unitary (SpinWords 6 2 →L[ℂ] SpinWords 6 2) :=
  Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.arrowCongr seamPerm (Equiv.refl (Fin 2))))

private theorem seamSwap_apply (w : ZMod 6 → Fin 2) :
    (seamSwap : SpinWords 6 2 →L[ℂ] SpinWords 6 2) (spinWordBasis 6 2 w) =
      spinWordBasis 6 2 (w ∘ seamPerm) := by
  have h (w : ZMod 6 → Fin 2) : spinWordBasis 6 2 w = EuclideanSpace.single w (1 : ℂ) := by simp
  rw [h, h]
  change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ _ _ = _
  rw [EuclideanSpace.piLpCongrLeft_single]
  congr 1

/-- The gate that exchanges the spins of the children `5` and `0`. -/
private noncomputable def seamGate : BinGate (spinWordBasis 6 2) 2 where
  start := 5
  size := 2
  size_le := le_rfl
  op := seamSwap
  op_mem_unitary := seamSwap.2
  isBinSupportedOn := by
    have h5 : (5 : ZMod 6) ∈ (cyclicArc 6 2 5 : Set (ZMod 6)) := by rw [Finset.mem_coe]; decide
    have h0 : (0 : ZMod 6) ∈ (cyclicArc 6 2 5 : Set (ZMod 6)) := by rw [Finset.mem_coe]; decide
    refine ⟨fun u v ↦ if u ⟨5, h5⟩ = v ⟨0, h0⟩ ∧ u ⟨0, h0⟩ = v ⟨5, h5⟩ then 1 else 0,
      fun w w' ↦ ?_⟩
    rw [seamSwap_apply, orthonormal_iff_ite.mp (spinWordBasis 6 2).orthonormal]
    have key : (w = w' ∘ seamPerm) ↔ (∀ i ∉ (cyclicArc 6 2 5 : Set (ZMod 6)), w i = w' i) ∧
        w 5 = w' 0 ∧ w 0 = w' 5 := by
      constructor
      · rintro rfl
        refine ⟨fun i hi ↦ congrArg w' (Equiv.swap_apply_of_ne_of_ne ?_ ?_), rfl, rfl⟩
        · rintro rfl; exact hi h5
        · rintro rfl; exact hi h0
      · rintro ⟨h, h1, h2⟩
        funext i
        by_cases hi5 : i = 5
        · subst hi5; exact h1
        by_cases hi0 : i = 0
        · subst hi0; exact h2
        rw [Function.comp_apply, seamPerm, Equiv.swap_apply_of_ne_of_ne hi5 hi0]
        refine h i fun hi ↦ ?_
        rw [Finset.mem_coe] at hi
        revert hi hi5 hi0; revert i; decide
    by_cases h : ∀ i ∉ (cyclicArc 6 2 5 : Set (ZMod 6)), w i = w' i
    · rw [ite_eq_left h]; exact if_congr (key.trans ⟨And.right, And.intro h⟩) rfl rfl
    · rw [ite_eq_right h, ite_eq_right (fun e ↦ h (key.1 e).1)]

/-- The circuit that puts `01` on every pair and then applies the gate across the seam. -/
private noncomputable def seamCircuit :
    BinCircuit 3 6 rfl (spinWordBasis 3 1) (spinWordBasis 6 2) 1 2 where
  pair _ _ x := if x = (0, 1) then 1 else 0
  hasSum_pair _ a a' := by
    rw [Subsingleton.elim a a', ite_eq_left rfl]
    convert hasSum_fintype (fun x : Fin 2 × Fin 2 ↦
      starRingEnd ℂ (if x = (0, 1) then (1 : ℂ) else 0) * if x = (0, 1) then 1 else 0)
    simp
  pairOp := ContinuousLinearMap.toSpanSingleton ℂ (spinWordBasis 6 2 pairWord) ∘L
    innerSL ℂ (spinWordBasis 3 1 default)
  inner_pairOp w w' := by
    rw [Subsingleton.elim w default]
    have h1 : ⟪spinWordBasis 3 1 default, spinWordBasis 3 1 default⟫_ℂ = 1 := by
      rw [orthonormal_iff_ite.mp (spinWordBasis 3 1).orthonormal, ite_eq_left rfl]
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, h1,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      orthonormal_iff_ite.mp (spinWordBasis 6 2).orthonormal]
    have h2 : (w' = pairWord) ↔ ∀ p : ZMod 3,
        (w' (2 * (p.val : ZMod 6)), w' (2 * (p.val : ZMod 6) + 1)) =
          ((0 : Fin 2), (1 : Fin 2)) := by
      constructor
      · rintro rfl; decide
      · intro h
        have h0 := h 0; have h1 := h 1; have h2 := h 2
        simp only [Prod.mk.injEq] at h0 h1 h2
        funext j
        fin_cases j
        exacts [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    simp only [h2, Finset.prod_ite_zero, Finset.mem_univ, true_imp_iff, Finset.prod_const_one]
  layers := [[seamGate]]
  length_layers_le := le_rfl
  pairwise_disjoint := by simp

end CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- Two letters from orthonormal copies are orthonormal copies. -/
private theorem isUnitCopies_pair {X : C} {ι : Type*} {b : ι → (𝟙_ C ⟶ X)} (hb : IsUnitCopies b) :
    IsUnitCopies (fun p : ι × ι ↦ unitWord b 2 ![p.1, p.2]) := by
  classical
  have key (x y x' y' : ι) : unitWord b 2 ![x, y] ≫ (unitWord b 2 ![x', y'])† =
      if x = x' ∧ y = y' then 𝟙 _ else 0 := by
    have h1 (w : Fin 1 → ι) : unitWord b 1 w = b (w 0) ≫ (ρ_ X).inv := unitWord_one b w
    rw [unitWord_succ b 1 ![x, y], unitWord_succ b 1 ![x', y'], h1, h1]
    change ((λ_ (𝟙_ C)).inv ≫ (b x ⊗ₘ (b y ≫ (ρ_ X).inv))) ≫
      ((λ_ (𝟙_ C)).inv ≫ (b x' ⊗ₘ (b y' ≫ (ρ_ X).inv)))† = _
    have hy : (b y ≫ (ρ_ X).inv) ≫ (b y' ≫ (ρ_ X).inv)† = b y ≫ (b y')† := by
      simp
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
      DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc] at hy ⊢
    rw [hy]
    by_cases hx : x = x'
    · subst hx
      by_cases h : y = y'
      · subst h; simp [hb.1]
      · simp [h, hb.2 _ _ h]
    · simp [hx, hb.2 _ _ hx]
  constructor
  · intro p; rw [key, ite_eq_left ⟨rfl, rfl⟩]
  · intro p q hpq
    rw [key, ite_eq_right (fun h ↦ hpq (Prod.ext h.1 h.2))]

/-- Orthonormal copies in an object are orthonormal copies in its first tensor power. -/
private theorem isUnitCopies_one {X : C} {ι : Type*} {b : ι → (𝟙_ C ⟶ X)} (hb : IsUnitCopies b) :
    IsUnitCopies (fun k ↦ (b k ≫ (ρ_ X).inv : 𝟙_ C ⟶ tensorPow X 1)) := by
  have h (k l) : (b k ≫ (ρ_ X).inv) ≫ (b l ≫ (ρ_ X).inv)† = b k ≫ (b l)† := by simp
  exact ⟨fun k ↦ (h k k).trans (hb.1 k), fun k l hkl ↦ (h k l).trans (hb.2 k l hkl)⟩

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem isUnitCopies_reindex {X : C} {ι κ : Type*} {b : ι → (𝟙_ C ⟶ X)}
    (hb : IsUnitCopies b) (e : κ → ι) (he : Function.Injective e) :
    IsUnitCopies (fun k ↦ b (e k)) :=
  ⟨fun _ ↦ hb.1 _, fun _ _ h ↦ hb.2 _ _ (fun h' ↦ h (he h'))⟩

-- All hypotheses hold together for the data above, and the collar is a proper run: the arc of one
-- parent goes to the arc of four of the six children, on eight of the twelve sites.
example : ∃ (B B' : GradedHilb Unit) (_ : ExactPairing B B') (_ : IsStandard B B')
    (g : Fin 1 × Option (Fin 1) → (𝟙_ (GradedHilb Unit) ⟶ tensorPow B 1))
    (g' : Fin 2 × Option (Fin 1) → (𝟙_ (GradedHilb Unit) ⟶ tensorPow B 2))
    (V : NeutralRing (GradedHilb Unit) B (3 * 1) →ₗᵢ[ℂ] NeutralRing (GradedHilb Unit) B (6 * 2))
    (α : StageAlgebra (GradedHilb Unit) B (3 * 1) →⋆ₐ[ℂ] StageAlgebra (GradedHilb Unit) B (6 * 2)),
    IsUnitCopies g ∧ IsUnitCopies g' ∧ Function.Injective α ∧
    (∀ a, stageProjection B (6 * 2) (α a) ∘L V.toContinuousLinearMap =
      V.toContinuousLinearMap ∘L stageProjection B (3 * 1) a) ∧
    V.toContinuousLinearMap ∘L groupCode g (markWave 3 1) =
      groupCode g' (markWave 6 1) ∘L seamCircuit.op ∧
    ∀ j : ℤ, ∀ a ∈ stageArc B B' (by decide : 1 + 2 = 3 * 1) (j : ZMod (3 * 1)),
      α a ∈ stageArc B B' (by decide : 8 + 4 = 6 * 2) ((2 * (2 * j - 1) : ℤ) : ZMod (6 * 2)) := by
  obtain ⟨B, B', P, hP, b, hb⟩ := GradedHilb.exists_isUnitCopies (Fin 2)
  let := GradedHilb.braided
  let F := ofBraided (GradedHilb Unit)
  let D : (Center.isUnitary (GradedHilb Unit)).FullSubcategory :=
    ⟨F.obj B, fun _ ↦ GradedHilb.permIso_isUnitary _ _⟩
  let D' : (Center.isUnitary (GradedHilb Unit)).FullSubcategory :=
    ⟨F.obj B', fun _ ↦ GradedHilb.permIso_isUnitary _ _⟩
  let : ExactPairing D.obj.1 D'.obj.1 := P
  let : IsStandard D.obj.1 D'.obj.1 := hP
  have hD : IsCentralPairing D D' :=
    ⟨⟨Functor.LaxMonoidal.ε F ≫ F.map (η_ B B') ≫ Functor.OplaxMonoidal.δ F B B',
        (Category.id_comp _).trans (Category.comp_id _)⟩,
      ⟨Functor.LaxMonoidal.μ F B' B ≫ F.map (ε_ B B') ≫ Functor.OplaxMonoidal.η F,
        (Category.id_comp _).trans (Category.comp_id _)⟩⟩
  let i : 𝟙_ (Center (GradedHilb Unit)) ⟶ D.obj := Functor.LaxMonoidal.ε F ≫ F.map (b 0)
  have hi : IsCentralVacancy i := by
    have h : i.f = b 0 := Category.id_comp _
    rw [IsCentralVacancy, h]
    exact hb.1 0
  let o : Option (Fin 1) → Fin 2 := fun x ↦ if x.isSome then 1 else 0
  have hg := isUnitCopies_reindex (isUnitCopies_one hb)
    (fun x : Fin 1 × Option (Fin 1) ↦ o x.2) (by decide)
  have hg' := isUnitCopies_reindex (isUnitCopies_pair hb)
    (fun x : Fin 2 × Option (Fin 1) ↦ (x.1, o x.2)) (by decide)
  have : NeZero (3 * 1) := ⟨by decide⟩
  have : NeZero (6 * 2) := ⟨by decide⟩
  obtain ⟨V, α, h₁, h₂, h₃, h₄⟩ := stageStep D D' hD i hi (t := 1) (s := 2) (by decide) (by decide)
    one_pos one_pos (by decide) hg hg' seamCircuit
  refine ⟨B, B', P, hP, _, _, V, α, hg, hg', h₁, h₂, h₃, fun j a ha ↦ ?_⟩
  have h (x : ℤ) (hx : x = j) :
      a ∈ stageArc B B' (by decide : 1 + 2 = 3 * 1) (x : ZMod (3 * 1)) := by
    rwa [hx]
  exact h₄ 1 j one_pos (by decide) (by decide) a (h _ (one_mul j))

end CategoryTheory.Center
