/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcUnitaryLayers
public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.StageAlgebra
import CftAnyons.ForMathlib.OperatorIntertwining
public import CftAnyons.Results.Fusion.AngularCollars
public import CftAnyons.Results.Fusion.BankEmbedding
public import CftAnyons.Results.Fusion.BankLocality
import CftAnyons.Results.Fusion.ChargedGateLift
import CftAnyons.Results.Fusion.ChargedPairStep
import CftAnyons.Results.Fusion.InsertionIsometry
import CftAnyons.Results.Fusion.PunctureProjection
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# One step of the lattice tower at every puncture

Module `charged-refinement-step`. The gates of a refinement circuit are lifted to one unitary `G` of
the stage algebra of the new ring, and the bank embedding is conjugated by `G`. Both are chosen
before the puncture. At every puncture `p` the insertion of the vacancies followed by the image of
`G` is an isometry of the ring spaces. It intertwines the two stage algebras, and on the codes with
one charged mark it is the circuit.

## Main results

* `CategoryTheory.Center.exists_chargedStep`: the step on the stage algebras, with the collar of an
  arc.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The product of layers of arc unitaries and of pair unitaries is unitary. -/
private theorem circuit_mem_unitary {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {m s M : ℕ}
    [NeZero m] [NeZero M] {depth width : ℕ}
    {layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))}
    (hLay : ArcUnitaryLayers Y Y' m s depth width layers)
    {pairs : List (ℕ × naturalFamilyAlgebra C Y M)}
    (hP : ∀ x ∈ pairs, x.2 ∈ unitary (naturalFamilyAlgebra C Y M)) :
    (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
      (pairs.map (fun x ↦ x.2)).prod ∈ unitary (naturalFamilyAlgebra C Y M) := by
  refine mul_mem (list_prod_mem fun x hx ↦ ?_) (list_prod_mem fun x hx ↦ ?_)
  · obtain ⟨E, hE, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
    refine list_prod_mem fun y hy ↦ ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    exact (hLay.2.2 E hE g hg).2.1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hP y hy

/-- A bank embedding conjugated by a unitary family `G`. At every puncture the vacancy insertion
followed by `G` is an isometry that intertwines the conjugated embedding. -/
private theorem exists_conjBank (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i) (w : List Bool) {M N K : ℕ} [NeZero N]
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
      ∀ G ∈ unitary (naturalFamilyAlgebra C D.obj.1 M),
        ∃ α : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M,
          (∀ T, α T = G * ι T * star G) ∧ Function.Injective α ∧
          ∀ p : Puncture C, ∃ V : RingSpace p.obj.obj p.dual D.obj.1 N →ₗᵢ[ℂ]
              RingSpace p.obj.obj p.dual D.obj.1 M,
            V.toContinuousLinearMap = punctureProjection p D.obj.1 M G ∘L
              ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∧
            ∀ T, punctureProjection p D.obj.1 M (α T) ∘L V.toContinuousLinearMap =
              V.toContinuousLinearMap ∘L punctureProjection p D.obj.1 N T := by
  intro ι hι G hG
  let e := Unitary.conjStarAlgAut ℂ (naturalFamilyAlgebra C D.obj.1 M) ⟨G, hG⟩
  refine ⟨(StarAlgHom.ofClass e).comp ι, fun T ↦ rfl, (EquivLike.injective e).comp
    (bankEmbedding_injective D D' hD w hM hN hK NeZero.one_le ι hι), fun p ↦ ?_⟩
  have hu := (punctureProjection p D.obj.1 M).adjoint_comp_self_of_mem_unitary hG
  have h (T) : punctureProjection p D.obj.1 M (ι T) ∘L
        ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) =
      ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∘L
        punctureProjection p D.obj.1 N T :=
    ContinuousLinearMap.ext fun x ↦
      block_bankEmbedding_detailInsertion D D' hD w hM hN hK i ι hι T p x
  -- `Exists.imp` instead of `obtain`: taking these tuples apart by `rcases` is slow
  exact (ContinuousLinearMap.exists_linearIsometry _
    (ContinuousLinearMap.adjoint_comp_self_comp hu (ringPostcomp_isometry p.obj.obj p.dual
      (detailInsertion_comp_dagger D.obj.1 i.f hi w hM hN)))).imp fun V hV ↦
    ⟨hV, fun T ↦ ContinuousLinearMap.conj_intertwine_isometry
      (StarAlgHom.map_conj_adjoint _ G (ι T)) hu (h T) hV⟩

/-- The conjugated bank embedding of `exists_conjBank` on the stage algebras. -/
private theorem exists_stageConjBank (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i) (w : List Bool) {M N K : ℕ} [NeZero N]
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
      ∀ G₀ ∈ unitary (naturalFamilyAlgebra C D.obj.1 M),
        ∃ (G : unitary (StageAlgebra C D.obj.1 M))
          (α : StageAlgebra C D.obj.1 N →⋆ₐ[ℂ] StageAlgebra C D.obj.1 M),
          stageEquiv D.obj.1 M (G : StageAlgebra C D.obj.1 M) = G₀ ∧
          (∀ a, stageEquiv D.obj.1 M (α a) = G₀ * ι (stageEquiv D.obj.1 N a) * star G₀) ∧
          Function.Injective α ∧
          ∀ p : Puncture C, ∃ V : RingSpace p.obj.obj p.dual D.obj.1 N →ₗᵢ[ℂ]
              RingSpace p.obj.obj p.dual D.obj.1 M,
            V.toContinuousLinearMap =
              stagePunctureProjection p D.obj.1 _ (G : StageAlgebra C D.obj.1 M) ∘L
                ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∧
            ∀ a, stagePunctureProjection p D.obj.1 _ (α a) ∘L V.toContinuousLinearMap =
              V.toContinuousLinearMap ∘L stagePunctureProjection p D.obj.1 _ a := by
  intro ι hι G₀ hG
  refine (exists_conjBank D D' hD i hi w hM hN hK ι hι G₀ hG).elim fun α hα ↦
    (exists_stageHom α).elim fun β hβ ↦
      ((stageEquiv D.obj.1 M).exists_unitary_apply_eq hG).elim fun G hGe ↦
        ⟨G, β, hGe, fun a ↦ (hβ.1 a).trans (hα.1 _), hβ.2 hα.2.1, fun p ↦
          (hα.2.2 p).imp fun V h ↦ ⟨?_, fun a ↦ ?_⟩⟩
  · rw [stagePunctureProjection_apply, hGe]
    exact h.1
  · rw [stagePunctureProjection_apply, stagePunctureProjection_apply, hβ.1]
    exact h.2 _

/-- The bank part of a step at every puncture. Given pair unitaries and layers of arc unitaries,
their product `G` and the bank embedding conjugated by `G` serve all punctures: `v_p` followed by
`G_p` is an isometry that intertwines the stage algebras, and the arcs keep their collars. No code
enters. -/
private theorem exists_bankStep (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i) {n m t s depth width : ℕ} [NeZero m]
    [NeZero (n * t)] [NeZero (m * s)] (hm : m = 2 * n) (hts : t ≤ 2 * s) (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) (hpairs : 2 * s + (m * s - 2 * s) = m * s)
    (pairs : List (ℕ × naturalFamilyAlgebra C D.obj.1 (m * s)))
    (hP : ∀ x ∈ pairs, x.2 ∈ unitary (naturalFamilyAlgebra C D.obj.1 (m * s)) ∧
      x.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 hpairs ((2 * s * x.1 : ℕ) : ZMod (m * s)))
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C D.obj.1 (m * s))))
    (hLay : ArcUnitaryLayers D.obj.1 D'.obj.1 m s depth width layers) :
    ∃ (G : unitary (StageAlgebra C D.obj.1 (m * s)))
      (α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s)),
      stageEquiv D.obj.1 (m * s) (G : StageAlgebra C D.obj.1 (m * s)) =
        (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
          (pairs.map (fun x ↦ x.2)).prod ∧
      Function.Injective α ∧
      (∀ p : Puncture C, ∃ V : RingSpace p.obj.obj p.dual D.obj.1 (n * t) →ₗᵢ[ℂ]
          RingSpace p.obj.obj p.dual D.obj.1 (m * s),
        V.toContinuousLinearMap =
          stagePunctureProjection p D.obj.1 _ (G : StageAlgebra C D.obj.1 (m * s)) ∘L
            ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∧
        ∀ a, stagePunctureProjection p D.obj.1 _ (α a) ∘L V.toContinuousLinearMap =
          V.toContinuousLinearMap ∘L stagePunctureProjection p D.obj.1 _ a) ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s)) := by
  let _ := tensorPowPairing D D' (w.count false)
  let _ := daggerSwap (tensorPow D (w.count false)).obj.1 (dualPow D' (w.count false)).obj.1
  obtain ⟨ι, hι, -⟩ := existsUnique_bankEmbedding D D' hD w hM hN rfl
  have ht : 0 < t := Nat.pos_of_ne_zero fun h ↦ NeZero.ne (n * t) (by simp [h])
  refine (exists_stageConjBank D D' hD i hi w hM hN rfl ι hι _
    (circuit_mem_unitary hLay fun x hx ↦ (hP x hx).1)).imp fun G ↦ Exists.imp fun α h ↦
      ⟨h.1, h.2.2.1, h.2.2.2, fun k j hk hL hold a ha ↦ ?_⟩
  rw [mem_stageArc, h.2.1]
  exact bankCircuit_angularCollar D D' hD n m t s (n * t) (m * s) _ ht hts hm rfl rfl w hw
    hM hN rfl ι hι depth width k j hk hL hold hpairs pairs layers hP hLay.1 hLay.2.1 hLay.2.2 _
    (mem_stageArc.1 ha)

/-- One step of the lattice tower at every puncture. One unitary `G` and one injective map `α` of
the stage algebras serve all punctures. At each puncture the vacancy insertion followed by `G` is an
isometry that intertwines `α` and carries the codes with one charged mark, for every trial with its
phase, to those of the refined ring after the circuit. `module: charged-refinement-step.step` -/
theorem exists_chargedStep {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    (i : 𝟙_ (Center C) ⟶ D.obj) (hi : IsCentralVacancy i) {ι : Type*} [Finite ι] {b : ι → C}
    {n m t s R R' d d' depth width : ℕ} [NeZero n] [NeZero m] [NeZero (n * t)] [NeZero (m * s)]
    (hm : m = 2 * n) (hts : t ≤ 2 * s) (hR : 0 < R) (hR' : 0 < R') (hRR : R ∣ 2 * R')
    {g : ∀ x : Fin d × Option (ι × Fin R),
      markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow D.obj.1 t}
    (hg : IsObjectCopies g)
    {g' : ∀ x : Fin d' × Option (ι × Fin R'),
      markObj b (x.2.map _root_.Prod.fst) ⟶ tensorPow D.obj.1 s}
    (hg' : IsObjectCopies g')
    (L : BinCircuit n m hm (spinWordBasis n d) (spinWordBasis m d') depth width)
    {q : ι → ℂ} (hq : ∀ c, ‖q c‖ = 1) (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = m * s) (hN : w.count true = n * t) :
    ∃ (G : unitary (StageAlgebra C D.obj.1 (m * s)))
      (α : StageAlgebra C D.obj.1 (n * t) →⋆ₐ[ℂ] StageAlgebra C D.obj.1 (m * s)),
      Function.Injective α ∧
      (∀ p : Puncture C, ∃ V : RingSpace p.obj.obj p.dual D.obj.1 (n * t) →ₗᵢ[ℂ]
          RingSpace p.obj.obj p.dual D.obj.1 (m * s),
        V.toContinuousLinearMap =
          stagePunctureProjection p D.obj.1 _ (G : StageAlgebra C D.obj.1 (m * s)) ∘L
            ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∧
        (∀ a, stagePunctureProjection p D.obj.1 _ (α a) ∘L V.toContinuousLinearMap =
          V.toContinuousLinearMap ∘L stagePunctureProjection p D.obj.1 _ a) ∧
        ∀ (c : ι) (f : p.obj.obj.1 ⟶ b c), V.toContinuousLinearMap ∘L
            chargedCode p.obj.obj p.dual g c f (q c ^ (2 * R' / R)) =
          chargedCode p.obj.obj p.dual g' c f (q c) ∘L L.op) ∧
      ∀ (k : ℕ) (j : ℤ), 0 < k →
        ∀ (hL : s * (2 * k + 2 * (depth * (width - 1))) < m * s)
          (hold : t * k + (n * t - t * k) = n * t),
        ∀ a ∈ stageArc D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod (n * t)),
          α a ∈ stageArc D.obj.1 D'.obj.1 (Nat.add_sub_of_le hL.le)
            (((s : ℤ) * (2 * j - ((depth * (width - 1) : ℕ) : ℤ)) : ℤ) : ZMod (m * s)) := by
  obtain ⟨hpairs, pairs, hP, hPc⟩ :=
    exists_chargedPairLift D.obj.1 D'.obj.1 (i := i.f) hi hm hts hR hR' hRR hg hg' L hq w hw hM hN
  obtain ⟨layers, hLay, hLc⟩ :=
    exists_chargedLayerLift D.obj.1 D'.obj.1 hg' L.layers L.length_layers_le L.pairwise_disjoint
  obtain ⟨G, α, hG, hinj, hV, hcollar⟩ :=
    exists_bankStep D D' hD i hi hm hts w hw hM hN hpairs pairs hP layers hLay
  refine ⟨G, α, hinj, fun p ↦ (hV p).imp fun V h ↦ ⟨h.1, h.2, fun c f ↦ ?_⟩, hcollar⟩
  rw [h.1, stagePunctureProjection_apply, hG, map_mul]
  calc
    _ = punctureProjection p D.obj.1 (m * s)
          (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L
        (punctureProjection p D.obj.1 (m * s) (pairs.map (fun x ↦ x.2)).prod ∘L
          ringPostcomp p.obj.obj p.dual (detailInsertion D.obj.1 i.f w hM hN) ∘L
            chargedCode p.obj.obj p.dual g c f (q c ^ (2 * R' / R))) := rfl
    _ = (punctureProjection p D.obj.1 (m * s)
          (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L
        chargedCode p.obj.obj p.dual g' c f (q c)) ∘L L.pairOp := by rw [hPc]; rfl
    _ = _ := by rw [hLc]; rfl

end CategoryTheory.Center
