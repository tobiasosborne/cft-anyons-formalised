/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.DualPower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.SpinArc
public import CftAnyons.Defs.SpinGate
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.NeutralRingSpinAction
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.NaturalFamilyRules
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.RingLocality
import CftAnyons.Results.Fusion.RingOfBlocks
import CftAnyons.Results.Fusion.StageAlgebra

/-!
# Lifts of spin operators to the ring of sites

A gate on a run of blocks gives an element of the algebra of the corresponding run of sites. With
the spin gates of the clock this lifts a spin operator on a run of bins to the stage algebra. The
lift has at most the norm of the operator at all punctures together, and it acts on the site code as
the operator does.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The adjoint of an arc operator. -/
private theorem adjoint_ringOp_arcOp' (z : Center C) (hz : z.2.IsUnitary) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m n M : ℕ} (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    adjoint (ringOp a' (arcOp z Y Y' h j T)) = ringOp a' (arcOp z Y Y' h j (T†)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [ringSpace_inner, ringSpace_inner]
  have := traceForm_arcOp z hz a' Y Y' h j (T†) f g
  rwa [DaggerCategory.dagger_dagger] at this

/-- A block gate is a natural family on the ring of `M` sites. `module: site-spin-lift.gate` -/
theorem exists_siteGate (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m N M a l a₁ l₁ : ℕ}
    [NeZero M]
    (hM : N * m = M) (h : a + l = N) (ha : a₁ = a * m) (h' : a₁ + l₁ = M) (j : ℤ) (i : ZMod M)
    (hi : i = ((j * m : ℤ) : ZMod M))
    (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a) :
    letI := tensorPowExactPairing Y Y' m
    ∃ x ∈ stageArc Y Y' h' i, ∀ (p : Puncture C),
      block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) : PunctureSum C Y M →L[ℂ] _) p p ∘L
          siteRegroup p.obj.obj p.dual Y m N hM =
        siteRegroup p.obj.obj p.dual Y m N hM ∘L
          ringOp p.dual (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) h j T) := by
  subst hM ha hi
  obtain rfl : l₁ = l * m := by
    have : a * m + l * m = N * m := by rw [← h, Nat.add_mul]
    omega
  obtain ⟨S, hS, h2⟩ := exists_mem_arcSubalgebra_blockArc Y Y' h h' j T
  refine ⟨(stageEquiv Y (N * m)).symm S, ?_, fun p ↦ ?_⟩
  · rw [stageArc, StarSubalgebra.mem_comap]
    simpa using hS
  · ext1 f
    have h3 (g : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) N) :
        siteRegroup p.obj.obj p.dual Y m N rfl g = (g ≫ (blockPowerIso Y m N).hom :
          p.obj.obj.1 ⟶ tensorPow Y (N * m)) :=
      (siteRegroup_apply _ _ Y m N rfl g).trans (by rw [eqToHom_refl, Category.comp_id])
    have h4 := h2 p f
    rw [StarAlgEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    exact (congrArg _ (h3 f)).trans (h4.trans (h3 _).symm)

/-- A bound on the blocks at all punctures bounds an element of the stage algebra. -/
theorem norm_le_of_blocks {Y : C} {M : ℕ} (x : StageAlgebra C Y M) {c : ℝ}
    (h : ∀ p : Puncture C, ‖block ((stageEquiv Y M x : naturalFamilyAlgebra C Y M) :
      PunctureSum C Y M →L[ℂ] _) p p‖ ≤ c) : ‖x‖ ≤ c := by
  have : Nonempty (Puncture C) := ⟨Puncture.unit⟩
  rw [← norm_stageEquiv Y M x]
  exact (norm_eq_iSup_block (stageEquiv Y M x).2).trans_le (ciSup_le h)

/-- An operator that a unitary carries to an operator of norm at most `c` has norm at most `c`. -/
private theorem norm_le_of_comp_unitary {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {W : E →L[ℂ] F} (h1 : adjoint W ∘L W = 1) (h2 : W ∘L adjoint W = 1)
    {S : F →L[ℂ] F} {T : E →L[ℂ] E}
    (h : S ∘L W = W ∘L T) : ‖S‖ ≤ ‖T‖ := by
  have hW (x) : ‖W x‖ = ‖x‖ := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x
  have hW' (x) : ‖adjoint W x‖ = ‖x‖ := by
    rw [← hW]; exact congrArg norm (DFunLike.congr_fun h2 x)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hx : S x = W (T (adjoint W x)) :=
    (congrArg S (DFunLike.congr_fun h2 x).symm).trans (DFunLike.congr_fun h (adjoint W x))
  rw [hx, hW, ← hW' x]
  exact T.le_opNorm _

/-- Compressions of an operator and its adjoint to an invariant isometric copy are adjoint to each
other. -/
private theorem eq_adjoint_of_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {W : E →L[ℂ] F} (hW : adjoint W ∘L W = 1) {S : F →L[ℂ] F} {O B : E →L[ℂ] E}
    (h1 : S ∘L W = W ∘L O) (h2 : adjoint S ∘L W = W ∘L B) :
    B = adjoint O := by
  calc B = (adjoint W ∘L W) ∘L B := by rw [hW]; rfl
    _ = adjoint W ∘L (adjoint S ∘L W) := by rw [h2]; rfl
    _ = adjoint (S ∘L W) ∘L W := by rw [ContinuousLinearMap.adjoint_comp]; rfl
    _ = adjoint O ∘L (adjoint W ∘L W) := by rw [h1, ContinuousLinearMap.adjoint_comp]; rfl
    _ = _ := by rw [hW]; rfl

/-- The lift of a spin operator on `r` bins from the bin `j` to the ring of sites: it lies in the
algebra of the `r` groups, has at most the norm of the operator at all punctures together, and
acts on the code as the operator, as does its adjoint. `module: site-spin-lift.lift` -/
theorem exists_siteLift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {n R m d r l : ℕ}
    [NeZero n] [NeZero (n * (R * m))] (hR : 0 < R) {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) (hr : r < n) (h : R * m * r + l = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ x ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m))), ‖x‖ ≤ ‖O‖ ∧
      stageProjection Y _ x ∘L siteCode b = siteCode b ∘L O ∧
      stageProjection Y _ (star x) ∘L siteCode b = siteCode b ∘L adjoint O := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ := tensorPowExactPairing Y Y' m
  have : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨A, hA, hAO⟩ := exists_eq_spinArc hr j O hO
  have hrR : r * R + (n * R - r * R) = n * R := Nat.add_sub_of_le (Nat.mul_le_mul_right R hr.le)
  obtain ⟨x, hx, hblock⟩ := exists_siteGate Y Y' (m := m) (Nat.mul_assoc n R m) hrR
    (show R * m * r = r * R * m by ring) h (j * R)
    ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m))) (by congr 1; push_cast; ring) (spinGate b A)
  obtain ⟨hdag, hnorm⟩ := spinGate_spec hR hb A
  let W := siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  let G (A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) :=
    ringOp (𝟙_ C) (arcOp (𝟙_ (Center C)) (tensorPow Y m) (dualPow Y' m) hrR (j * R) (spinGate b A))
  let D := idleComparison (tensorPow Y m) hR b
  let S : RingSpace (𝟙_ (Center C)) (𝟙_ C) Y (n * (R * m)) →L[ℂ]
      RingSpace (𝟙_ (Center C)) (𝟙_ C) Y (n * (R * m)) :=
    stageProjection Y (n * (R * m)) x
  have hWD : W ∘L D = siteCode b := siteRegroup_comp_idleComparison Y hR hb
  have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) (Nat.mul_assoc n R m)
  have hz : (𝟙_ (Center C)).2.IsUnitary := (Puncture.unit (C := C)).obj.property
  have hS : S ∘L W = W ∘L G A := by
    have := hblock Puncture.unit
    change stageProjection Y (n * (R * m)) x ∘L _ = _
    rw [stageProjection_apply]
    exact this
  have hG (A) : G A ∘L D = D ∘L spinArc j A :=
    spinGate_comp_idleComparison _ (dualPow Y' m) hR hr hrR hb j A
  have hGs : adjoint (G A) = G (adjoint A) := by
    refine (adjoint_ringOp_arcOp' _ hz (𝟙_ C) (tensorPow Y m) (dualPow Y' m) hrR (j * R)
      (spinGate b A)).trans ?_
    rw [hdag]
  have hSs : adjoint S ∘L W = W ∘L G (adjoint A) := by
    rw [← hGs]
    calc adjoint S ∘L W = (W ∘L adjoint W) ∘L adjoint S ∘L W := by rw [hW.2]; rfl
      _ = W ∘L adjoint (S ∘L W) ∘L W := by rw [ContinuousLinearMap.adjoint_comp]; rfl
      _ = W ∘L adjoint (G A) ∘L (adjoint W ∘L W) := by
          rw [hS, ContinuousLinearMap.adjoint_comp]; rfl
      _ = _ := by rw [hW.1]; rfl
  have h1 : S ∘L (W ∘L D) = (W ∘L D) ∘L O := by
    calc _ = (S ∘L W) ∘L D := rfl
      _ = W ∘L (G A ∘L D) := by rw [hS]; rfl
      _ = _ := by rw [hG, ← hA]; rfl
  have h2 : adjoint S ∘L (W ∘L D) = (W ∘L D) ∘L spinArc j (adjoint A) := by
    calc _ = (adjoint S ∘L W) ∘L D := rfl
      _ = W ∘L (G (adjoint A) ∘L D) := by rw [hSs]; rfl
      _ = _ := by rw [hG]; rfl
  rw [hWD] at h1 h2
  have h3 : spinArc j (adjoint A) = adjoint O := eq_adjoint_of_comp (siteCode_isometry hR hb) h1 h2
  refine ⟨x, hx, ?_, h1, ?_⟩
  · refine (norm_le_of_blocks x fun p ↦ ?_).trans hAO
    have hWp := siteRegroup_unitary p.obj.obj p.dual Y m (n * R) (Nat.mul_assoc n R m)
    exact (norm_le_of_comp_unitary hWp.1 hWp.2 (hblock p)).trans
      (hnorm p.obj.obj p.obj.property p.dual (dualPow Y' m) hrR (j * R))
  · rw [map_star, ← h3]
    exact h2

end CategoryTheory.Center
