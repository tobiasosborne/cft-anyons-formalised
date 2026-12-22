import Clauses
import CftAnyons.Results.Fusion.UniformInverse
import CftAnyons.Results.Nets.ExteriorExample
import CftAnyons.Results.Nets.SectorExamples
import CftAnyons.Results.Nets.SectorTowerExists

/-! Draft of D3 and D13 of `briefs/l68.md`: the main theorem for a finite list of sectors, to which the
vacuum is added. It replaces `MainTheorem` in `MainTheorem.lean`. Statement only, not library code; it
elaborates against `Hamiltonian.lean`, `Model.lean`, `Clauses.lean` in this folder
(`modules/sector-definitions/elaborate.sh Assembly`). -/

open ContinuousLinearMap

noncomputable section

universe w v u

namespace CftAnyons

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- D3. A covariant sector of the net `A` with the rotations `Rot`, together with its Hilbert space.
A finite list of sectors is a family `S : ι → A.Sector Rot`. -/
structure CircleNet.Sector (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) where
  /-- The space of the sector. -/
  K : Type w
  [normedAddCommGroup : NormedAddCommGroup K]
  [innerProductSpace : InnerProductSpace ℂ K]
  [completeSpace : CompleteSpace K]
  /-- The representation, one map for every proper arc. -/
  π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)
  /-- The rotations. -/
  U : ℝ → unitary (K →L[ℂ] K)
  /-- The heat. -/
  X : K →L[ℂ] K
  /-- The full turn is `e^{2πi spin}`. -/
  spin : ℝ
  isCovariantSector : A.IsCovariantSector Rot π U X spin

attribute [instance] CircleNet.Sector.normedAddCommGroup CircleNet.Sector.innerProductSpace
  CircleNet.Sector.completeSpace

/-- The vacuum representation of an irreducible net on its own space, with spin zero. -/
def CircleNet.Sector.vacuum {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (hA : A.IsIrreducible) (hR : A.IsRotationCovariant Rot) (hX : NetDynamics A.vacuum Rot X₀) :
    A.Sector Rot :=
  ⟨H, fun _ a ↦ a, Rot, X₀, 0, isCovariantSector_vacuum hA hR hX⟩

/-- The vacuum sector of a rational vacuum net. -/
def IsRationalVacuumNet.vacuumSector {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X₀) : A.Sector Rot :=
  .vacuum
    (have := hA.dynamics.separableSpace
     (hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag).isIrreducible hA.haag)
    hA.rotation hA.dynamics

end CftAnyons

namespace CategoryTheory.Center

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

/-- D11, copy of `CategoryTheory.IsGeneratingSite`. -/
def IsGeneratingSite' {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] (Y : C) :
    Prop := ∀ Z : C, ∃ (m : ℕ) (v : Z ⟶ tensorPow Y m), v ≫ DaggerCategory.dagger v = 𝟙 Z

/-- D13. The main theorem for a net on the circle, a finite list `S` of covariant sectors and punctures
`ζ`. The clauses are about the list `Option ι`: its entry `none` is the vacuum representation on `H`
itself, at the unit puncture. The list `S` need not be complete and may be empty. The condition on the
punctures is that they, with the unit, are simple and pairwise not isomorphic, and that their twists
are the full turns of the sectors. -/
def SectorTheorem (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] : Prop :=
  ∀ u : UnitSite C, IsGeneratingSite' u.unitaryObj.obj.1 →
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
        (hA : IsRationalVacuumNet A Rot X₀) {ι : Type} [Fintype ι] (S : ι → A.Sector Rot)
        (ζ : ι → Puncture C),
        let S₀ : Option ι → A.Sector Rot := fun o ↦ o.elim hA.vacuumSector S
        let ζ₀ : Option ι → Puncture C := fun o ↦ o.elim Puncture.unit ζ
        IsTwistMatching ζ₀ (fun o ↦ (S₀ o).spin) → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
          HasSectorClauses u.unitaryObj.obj.1 D'.obj.1 ζ₀ A Rot X₀ (fun o ↦ (S₀ o).π)
            (fun o ↦ (S₀ o).U) (fun o ↦ (S₀ o).X) (fun o ↦ (S₀ o).spin) ℓ

/-- The chiral case: the heat of every sector, the vacuum included, is the heat of the generator of its
rotations, `U_s(x) = e^{2πixD_s}` with `X_s = e^{-D_s}`. It is the case of `SectorTheorem` in which the
hypothesis says which dynamics is realised; the proof does not use it. -/
def ChiralSectorTheorem (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] : Prop :=
  ∀ u : UnitSite C, IsGeneratingSite' u.unitaryObj.obj.1 →
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H)
        (hA : IsRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀)
        {ι : Type} [Fintype ι]
        (S : ι → A.toCircleNet.Sector fun x ↦ A.U (mobiusRot (2 * Real.pi * x)))
        (ζ : ι → Puncture C),
        let S₀ : Option ι → A.toCircleNet.Sector fun x ↦ A.U (mobiusRot (2 * Real.pi * x)) :=
          fun o ↦ o.elim hA.vacuumSector S
        let ζ₀ : Option ι → Puncture C := fun o ↦ o.elim Puncture.unit ζ
        (∀ o x, ((S₀ o).U x : (S₀ o).K →L[ℂ] (S₀ o).K) = stripUnitary (S₀ o).X (2 * Real.pi * x)) →
        IsTwistMatching ζ₀ (fun o ↦ (S₀ o).spin) → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
          HasSectorClauses u.unitaryObj.obj.1 D'.obj.1 ζ₀ A.toCircleNet
            (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X₀ (fun o ↦ (S₀ o).π)
            (fun o ↦ (S₀ o).U) (fun o ↦ (S₀ o).X) (fun o ↦ (S₀ o).spin) ℓ

/-- The chiral theorem is a special case. -/
example (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (h : SectorTheorem.{w} C) :
    ChiralSectorTheorem.{w} C := fun u hu ↦ by
  obtain ⟨D', P, hP, hD, h⟩ := h u hu
  exact ⟨D', P, hP, hD, fun A X₀ hA ι _ S ζ _ hm ↦ h hA S ζ hm⟩

end CategoryTheory.Center

namespace CftAnyons

open Filter Topology

/-- The first step of the assembly: one finite spin tower with the spins of the listed sectors and of the
vacuum itself. The spins of the vacuum are the encodings `F.T` of the tower. -/
theorem IsRationalVacuumNet.exists_spinTower_option {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X₀) {ι : Type*} [Finite ι]
    (S : ι → A.Sector Rot) {ℓ : ℝ} (hℓ : ℓ < 1) :
    ∃ (F : FiniteSpinTower A Rot X₀)
      (T : ∀ o : Option ι, SectorSpins F ((o.elim hA.vacuumSector S).π) (o.elim hA.vacuumSector S).U
        (o.elim hA.vacuumSector S).X (o.elim hA.vacuumSector S).spin),
      (T none).T = F.T ∧ (∀ k, F.n k = 8 * 2 ^ k) ∧ (∀ k, (F.n k : ℝ) ^ 2 ≤ F.c k) ∧
      ∀ o, F.HasExteriorComparison (o.elim hA.vacuumSector S).π (T o).T ℓ := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨V, hV, hVc⟩ := hA.implementers
  obtain ⟨C, -, F, T, -, -, -, -, hCn, hn, -, -, hc, -, -, -, -, -, -, -, -, -, hext⟩ :=
    A.exists_sector_tower hA.rotation hA.additive hA.haag
      (hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag) hV hVc
      ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
      hA.dynamics (fun s ↦ (S s).isCovariantSector) hℓ
  obtain ⟨T₀, -, hT₀, -⟩ := F.exists_sectorSpins_vacuum
  have hF (k : ℕ) : F.n k = 8 * 2 ^ k := by rw [hn, hCn]
  refine ⟨F, fun o ↦ match o with | none => T₀ | some s => T s, hT₀, hF, hc, ?_⟩
  rintro (_ | s)
  · have hlim : Tendsto F.n atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hF k).symm ▸ (Nat.lt_two_pow_self (n := k)).le.trans
        (Nat.le_mul_of_pos_left _ (by norm_num))) tendsto_id
    refine hT₀ ▸ A.hasExteriorComparison_vacuum hlim _ F.T (fun ξ η ↦ ?_) ℓ
    have h (k : ℕ) : inner ℂ (F.T k η) (F.T k ξ) = inner ℂ η (F.P k ξ) := by
      rw [← F.adjoint_comp_T k, comp_apply, adjoint_inner_right]
    simpa only [h] using tendsto_const_nhds.inner (F.tendsto_P ξ)
  · exact hext s

end CftAnyons
