/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.ChargedGroupCode
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.PunctureProjection
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Fusion.ChargedGateLift
import CftAnyons.Results.Fusion.ChargedGroupCode
import CftAnyons.Results.Fusion.MarkTransfer.Codes
import CftAnyons.Results.Fusion.PunctureProjection
import CftAnyons.Results.Fusion.RingLocality
import CftAnyons.Results.Fusion.RingRotation
import CftAnyons.Results.Fusion.StageAlgebra
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Moving the waiting mark from the vacuum puncture to another puncture

Module `mark-transfer`. The rings at two punctures `ζ o` and `ζ s` are different Hilbert spaces.
If the object of `ζ o` is the unit up to isomorphism, its mark can be removed from the first `r` of
the `n` groups and the mark of `ζ s` put in its place. This operator has norm at most one and does
not touch the other groups. Between the site codes it is the scalar `r / n`, the weight of the run.
Conjugation with the same power of the rotations of the two rings moves the run to any place, also
across the seam, and changes the scalar by a phase. Composed with the lift of a spin operator `O` on
the run it is the operator between the rings that acts as `O` in the site codes and intertwines the
whole algebra of the complementary run.

## Main results

* `CategoryTheory.Center.exists_markTransfer`: the operator between the rings.

The operator at the cut is constructed in `MarkTransfer.Cut` and compared with the site codes in
`MarkTransfer.Codes`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap
open scoped InnerProductSpace DaggerCategory ComplexOrder

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

section Rotation

private theorem unitary_zpow_comp {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (V : unitary (K →L[ℂ] K)) (S : unitary (H →L[ℂ] H)) {A : H →L[ℂ] K} {ω : ℂ} (hω : ω ≠ 0)
    (h : (V : K →L[ℂ] K) ∘L A = ω • (A ∘L (S : H →L[ℂ] H))) (j : ℤ) :
    ((V ^ j : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L A =
      ω ^ j • (A ∘L ((S ^ j : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by
  have hV : ((V⁻¹ : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L (V : K →L[ℂ] K) = 1 :=
    congrArg Subtype.val (inv_mul_cancel V)
  have hS : (S : H →L[ℂ] H) ∘L ((S⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1 :=
    congrArg Subtype.val (mul_inv_cancel S)
  have h' : ((V⁻¹ : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L A =
      ω⁻¹ • (A ∘L ((S⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by
    have e : A = ω⁻¹ • ((V : K →L[ℂ] K) ∘L A ∘L ((S⁻¹ : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by
      rw [← ContinuousLinearMap.comp_assoc, h, smul_comp, ContinuousLinearMap.comp_assoc, hS,
        smul_smul, inv_mul_cancel₀ hω, one_smul]
      rfl
    conv_lhs => rw [e]
    rw [comp_smul, ← ContinuousLinearMap.comp_assoc, hV]
    rfl
  have step (V' : unitary (K →L[ℂ] K)) (S' : unitary (H →L[ℂ] H)) (η : ℂ)
      (h₁ : (V' : K →L[ℂ] K) ∘L A = η • (A ∘L (S' : H →L[ℂ] H))) (i : ℤ)
      (ih : ((V ^ i : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L A =
        ω ^ i • (A ∘L ((S ^ i : unitary (H →L[ℂ] H)) : H →L[ℂ] H))) :
      ((V ^ i * V' : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L A =
        (ω ^ i * η) • (A ∘L ((S ^ i * S' : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) := by
    change ((V ^ i : unitary (K →L[ℂ] K)) : K →L[ℂ] K) ∘L (V' : K →L[ℂ] K) ∘L A =
      (ω ^ i * η) • ((A ∘L ((S ^ i : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) ∘L (S' : H →L[ℂ] H))
    rw [h₁, comp_smul, ← ContinuousLinearMap.comp_assoc, ih, smul_comp, smul_smul, mul_comm η]
  induction j using Int.induction_on with
  | zero =>
    simp only [zpow_zero, one_smul]
    rfl
  | succ i ih =>
    rw [zpow_add_one, zpow_add_one, zpow_add_one₀ hω]
    exact step V S ω h i ih
  | pred i ih =>
    rw [zpow_sub_one, zpow_sub_one, zpow_sub_one₀ hω]
    exact step V⁻¹ S⁻¹ ω⁻¹ h' (-i) ih

private theorem adjoint_coe_unitary_zpow_neg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (V : unitary (K →L[ℂ] K)) (i : ℤ) :
    adjoint ((V ^ (-i) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) =
      ((V ^ i : unitary (K →L[ℂ] K)) : K →L[ℂ] K) := by
  have h : (V ^ (-i))⁻¹ = V ^ i := by rw [zpow_neg, inv_inv]
  exact congrArg Subtype.val h

/-- The rotation as a unitary of the ring space. -/
private theorem exists_unitary_ringRotation (z : Center C) (hz : z.2.IsUnitary) (a' Y Y' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing Y Y'] [IsStandard Y Y'] (M : ℕ) :
    ∃ u : unitary (RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M),
      (u : RingSpace z a' Y M →L[ℂ] RingSpace z a' Y M) =
        ringOp a' (ringRotation z Y Y' M).toLinearMap := by
  let e : RingSpace z a' Y M ≃ₗ[ℂ] RingSpace z a' Y M := ringRotation z Y Y' M
  let W : RingSpace z a' Y M ≃ₗᵢ[ℂ] RingSpace z a' Y M :=
    e.isometryOfInner (traceForm_ringRotation z hz a' Y Y' M)
  exact ⟨Unitary.linearIsometryEquiv.symm W, ContinuousLinearMap.ext fun f ↦ rfl⟩

private theorem exists_unitary_isBinShift (n d : ℕ) [NeZero n] :
    ∃ S : unitary (SpinWords n d →L[ℂ] SpinWords n d),
      IsBinShift (spinWordBasis n d) (S : SpinWords n d →L[ℂ] SpinWords n d) := by
  classical
  let B := EuclideanSpace.basisFun (ZMod n → Fin d) ℂ
  let L : SpinWords n d →ₗ[ℂ] SpinWords n d :=
    B.toBasis.constr ℂ (fun v : ZMod n → Fin d ↦ B (fun i ↦ v (i - 1)))
  have hL : IsBinShift (spinWordBasis n d) L.toContinuousLinearMap := fun v ↦ by
    simp only [spinWordBasis, OrthonormalBasis.coe_toHilbertBasis]
    exact B.toBasis.constr_basis ℂ _ v
  exact ⟨⟨_, Unitary.mem_iff.2 ⟨hL.adjoint_comp, hL.comp_adjoint⟩⟩, hL⟩

/-- The transfer inside a run that starts at the group `j`: the transfer at the cut, rotated by `j`
groups on both rings. -/
private theorem exists_rotatedTransfer (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*}
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) {n R m d r l : ℕ} [NeZero n]
    [NeZero (n * (R * m))] (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (s : ι)
    (hrn : r < n) (h : l + R * m * r = n * (R * m)) (j : ℤ) :
    ∃ D : RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      ‖D‖ ≤ 1 ∧
      (∀ y ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * (j + r) : ℤ) : ZMod (n * (R * m))),
        stagePunctureProjection (ζ s) Y _ y ∘L D = D ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      ∃ ω : ℂ, ‖ω‖ = 1 ∧
        adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L D ∘L chargedSiteCode ζ spin (R := R) e o =
          (ω * ((r / n : ℝ) : ℂ)) • (1 : SpinWords n d →L[ℂ] SpinWords n d) := by
  obtain ⟨T, hT, hTB, hTC⟩ := exists_codeTransfer Y Y' hζ hR he ho s hrn h
  choose u hu using fun c ↦ exists_unitary_ringRotation (ζ c).obj.obj (ζ c).obj.property (ζ c).dual
    Y Y' (n * (R * m))
  obtain ⟨S, hS⟩ := exists_unitary_isBinShift n d
  let ω (c : ι) : ℂ := Complex.exp (2 * Real.pi * (spin c / n) * Complex.I)
  have hω (c) : ‖ω c‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (spin c / n))
    push_cast at this
    exact this
  have hω₀ (c) : ω c ≠ 0 := Complex.exp_ne_zero _
  let q : ℤ := ((R * m : ℕ) : ℤ) * j
  let U (c) (i : ℤ) : RingSpace (ζ c).obj.obj (ζ c).dual Y (n * (R * m)) →L[ℂ]
      RingSpace (ζ c).obj.obj (ζ c).dual Y (n * (R * m)) :=
    ((u c ^ i : unitary _) : _ →L[ℂ] _)
  let S' (i : ℤ) : SpinWords n d →L[ℂ] SpinWords n d := ((S ^ i : unitary _) : _ →L[ℂ] _)
  have hU (c i x) : U c (-i) (U c i x) = x := by
    have := congrArg Subtype.val (inv_mul_cancel (u c ^ i))
    rw [← zpow_neg] at this
    exact DFunLike.congr_fun this x
  -- the code at `c` under the rotation by `i` groups
  have hC (c) (i : ℤ) : U c (((R * m : ℕ) : ℤ) * i) ∘L chargedSiteCode ζ spin (R := R) e c =
      ω c ^ i • (chargedSiteCode ζ spin (R := R) e c ∘L S' i) := by
    simp only [U, S']
    rw [zpow_mul, zpow_natCast]
    refine unitary_zpow_comp (u c ^ (R * m)) S (hω₀ c) ?_ i
    rw [SubmonoidClass.coe_pow, hu]
    exact chargedSiteCode_rotation hζ Y' e hR c hS
  have hCo : U o (-q) ∘L chargedSiteCode ζ spin (R := R) e o =
      ω o ^ (-j) • (chargedSiteCode ζ spin (R := R) e o ∘L S' (-j)) := by
    rw [← hC, mul_neg]
  have hCs : adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L U s q =
      starRingEnd ℂ (ω s ^ (-j)) • (S' j ∘L adjoint (chargedSiteCode ζ spin (R := R) e s)) := by
    have h := congrArg adjoint (hC s (-j))
    rw [adjoint_comp, map_smulₛₗ, adjoint_comp, mul_neg] at h
    simpa only [U, S', q, adjoint_coe_unitary_zpow_neg] using h
  -- the operators of the complement
  have hA (c) (B : tensorPow Y l ⟶ tensorPow Y l) :
      ringOp (ζ c).dual (arcOp (ζ c).obj.obj Y Y' h (((R * m * r : ℕ) : ℤ) + q) B) = U c q ∘L
        ringOp (ζ c).dual (arcOp (ζ c).obj.obj Y Y' h ((R * m * r : ℕ) : ℤ) B) ∘L U c (-q) := by
    simp only [U]
    rw [coe_zpow_eq_ringOp _ (hu c), coe_zpow_eq_ringOp _ (hu c), arcOp_add_start]
    rfl
  refine ⟨U s q ∘L T ∘L U o (-q), ?_, fun y hy ↦ ?_, starRingEnd ℂ (ω s ^ (-j)) * ω o ^ (-j),
    ?_, ?_⟩
  · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      norm_map_of_mem_unitary (u s ^ q).2, ← norm_map_of_mem_unitary (u o ^ (-q)).2 x]
    exact T.le_of_opNorm_le hT _
  · obtain ⟨B, hB⟩ := (mem_arcSubalgebra_iff Y Y' h _ _).1 (mem_stageArc.1 hy)
    have hy' (c) : stagePunctureProjection (ζ c) Y _ y = ringOp (ζ c).dual
        (arcOp (ζ c).obj.obj Y Y' h (((R * m * r : ℕ) : ℤ) + q) B) := by
      rw [stagePunctureProjection_apply]
      refine (hB (ζ c)).trans (congrArg (ringOp (ζ c).dual) ?_)
      refine arcOp_eq_of_intCast_eq _ (ζ c).obj.property (ζ c).dual Y Y' h ?_ B
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      congr 1
      simp only [q]
      push_cast
      ring
    rw [hy', hy', hA, hA]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, hU]
    exact congrArg (U s q) (DFunLike.congr_fun (hTB B) _)
  · rw [norm_mul, RCLike.norm_conj, norm_zpow, norm_zpow, hω, hω, one_zpow, one_mul]
  · have hS' : S' j ∘L S' (-j) = 1 := by
      have := congrArg Subtype.val (mul_inv_cancel (S ^ j))
      rwa [← zpow_neg] at this
    calc adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L (U s q ∘L T ∘L U o (-q)) ∘L
          chargedSiteCode ζ spin (R := R) e o =
        (adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L U s q) ∘L T ∘L
          (U o (-q) ∘L chargedSiteCode ζ spin (R := R) e o) := rfl
      _ = (starRingEnd ℂ (ω s ^ (-j)) * ω o ^ (-j)) • (S' j ∘L
          (adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L T ∘L
            chargedSiteCode ζ spin (R := R) e o) ∘L S' (-j)) := by
        rw [hCs, hCo, smul_comp, comp_smul, comp_smul, smul_smul]
        rfl
      _ = _ := by
        rw [hTC, smul_comp, comp_smul, smul_smul]
        exact congrArg _ hS'

end Rotation

section Result

/-- On a ring of `l + K` cells the run of `K` cells from `a` and the run of the other `l` cells do
not meet. -/
private theorem disjoint_cyclicArc_compl {M K l : ℕ} [NeZero M] (h : l + K = M) (a : ℤ) :
    Disjoint (cyclicArc M l ((a + K : ℤ) : ZMod M)) (cyclicArc M K (a : ZMod M)) := by
  rw [Finset.disjoint_left]
  rintro i hi hi'
  obtain ⟨x, hx, rfl⟩ := mem_cyclicArc.1 hi
  obtain ⟨y, hy, e⟩ := mem_cyclicArc.1 hi'
  have e' : ((a + y : ℤ) : ZMod M) = ((a + K + x : ℤ) : ZMod M) := by push_cast at e ⊢; exact e
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
  have h₁ : (0 : ℤ) < M * t := by omega
  have h₂ : (M : ℤ) * t < M * 1 := by omega
  have h₃ := lt_of_mul_lt_mul_left h₂ (by positivity)
  have h₄ := pos_of_mul_pos_right h₁ (by positivity)
  omega

/-- The transfer, for an element `x` of the stage algebra that lifts the spin operator `O` at the
puncture of `o`. -/
private theorem exists_markTransfer_of_lift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {ι : Type*} {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin)
    {n R m d r l : ℕ} [NeZero n] [NeZero (n * (R * m))] (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (s : ι)
    (hr : 0 < r) (hrn : r < n) (h : l + R * m * r = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d) (h' : R * m * r + l = n * (R * m))
    {x : StageAlgebra C Y (n * (R * m))}
    (hx : x ∈ stageArc Y Y' h' ((((R * m : ℕ) : ℤ) * j : ℤ) : ZMod (n * (R * m))))
    (hxO : ‖x‖ ≤ ‖O‖)
    (hxC : stagePunctureProjection (ζ o) Y _ x ∘L chargedSiteCode ζ spin (R := R) e o =
      chargedSiteCode ζ spin (R := R) e o ∘L O) :
    ∃ D : RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      ‖D‖ ≤ (n : ℝ) / r * ‖O‖ ∧
      (∀ y ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * (j + r) : ℤ) : ZMod (n * (R * m))),
        stagePunctureProjection (ζ s) Y _ y ∘L D = D ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L D ∘L chargedSiteCode ζ spin (R := R) e o =
        O := by
  obtain ⟨D, hD, hDy, ω, hω, hDC⟩ := exists_rotatedTransfer Y Y' hζ hR he ho s hrn h j
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hω₀ : ω ≠ 0 := fun h₀ ↦ by simp [h₀] at hω
  have hxn : ‖stagePunctureProjection (ζ o) Y _ x‖ ≤ ‖O‖ :=
    (NonUnitalStarAlgHom.norm_apply_le _ x).trans hxO
  refine ⟨((n / r : ℂ) * ω⁻¹) • (D ∘L stagePunctureProjection (ζ o) Y _ x), ?_, fun y hy ↦ ?_, ?_⟩
  · rw [norm_smul, norm_mul, norm_inv, hω, inv_one, mul_one, norm_div, Complex.norm_natCast,
      Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (opNorm_comp_le _ _).trans ((mul_le_mul hD hxn (norm_nonneg _) zero_le_one).trans
      (one_mul _).le)
  · have hxy : stagePunctureProjection (ζ o) Y _ y ∘L stagePunctureProjection (ζ o) Y _ x =
        stagePunctureProjection (ζ o) Y _ x ∘L stagePunctureProjection (ζ o) Y _ y := by
      have hc : Commute y x := by
        refine stageArc_commute Y Y' h h' _ _ ?_ y x hy hx
        have := disjoint_cyclicArc_compl h (((R * m : ℕ) : ℤ) * j)
        rwa [Nat.cast_mul (R * m) r, ← mul_add] at this
      exact (hc.map (stagePunctureProjection (ζ o) Y (n * (R * m)))).eq
    rw [comp_smul, smul_comp, ← ContinuousLinearMap.comp_assoc, hDy y hy,
      ContinuousLinearMap.comp_assoc, hxy, ← ContinuousLinearMap.comp_assoc]
  · rw [smul_comp, comp_smul, ContinuousLinearMap.comp_assoc, hxC,
      ← ContinuousLinearMap.comp_assoc D, ← ContinuousLinearMap.comp_assoc, hDC, smul_comp,
      smul_smul]
    have : (n / r : ℂ) * ω⁻¹ * (ω * ((r / n : ℝ) : ℂ)) = 1 := by
      push_cast
      field_simp
    rw [this, one_smul]
    rfl

/-- A spin operator `O` on a run of `r` groups, as an operator between the rings at two punctures,
if the object of the first is the unit up to isomorphism. It acts as `O` in the site codes and
intertwines the arc algebra of the complementary run, and its norm is at most `n / r` times that of
`O`. `module: mark-transfer.exists` -/
theorem exists_markTransfer {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Finite ι]
    {ζ : ι → Puncture C} {spin : ι → ℝ} (hζ : IsTwistMatching ζ spin) {n R m d r l : ℕ} [NeZero n]
    [NeZero (n * (R * m))] (hR : 0 < R)
    {e : ∀ x : Option (Fin d) × Option ι, markObj (fun c ↦ (ζ c).obj.obj.1) x.2 ⟶ tensorPow Y m}
    (he : IsObjectCopies e) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (s : ι)
    (hr : 0 < r) (hrn : r < n) (h : l + R * m * r = n * (R * m)) (j : ℤ)
    (O : SpinWords n d →L[ℂ] SpinWords n d)
    (hO : IsBinSupportedOn (spinWordBasis n d) (cyclicArc n r (j : ZMod n) : Set (ZMod n)) O) :
    ∃ D : RingSpace (ζ o).obj.obj (ζ o).dual Y (n * (R * m)) →L[ℂ]
        RingSpace (ζ s).obj.obj (ζ s).dual Y (n * (R * m)),
      ‖D‖ ≤ (n : ℝ) / r * ‖O‖ ∧
      (∀ y ∈ stageArc Y Y' h ((((R * m : ℕ) : ℤ) * (j + r) : ℤ) : ZMod (n * (R * m))),
        stagePunctureProjection (ζ s) Y _ y ∘L D = D ∘L stagePunctureProjection (ζ o) Y _ y) ∧
      adjoint (chargedSiteCode ζ spin (R := R) e s) ∘L D ∘L chargedSiteCode ζ spin (R := R) e o =
        O := by
  have h' : R * m * r + l = n * (R * m) := (Nat.add_comm _ _).trans h
  obtain ⟨x, hx, hxO, hxC⟩ := exists_chargedSiteLift Y Y' spin hR he hrn h' j O hO
  exact exists_markTransfer_of_lift Y Y' hζ hR he ho s hr hrn h j O h' hx hxO (hxC o).1

end Result

end CategoryTheory.Center
