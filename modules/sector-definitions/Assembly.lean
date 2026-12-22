import Clauses
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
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

/-- D3. The data of a sector of a net on `H`, with its Hilbert space. A finite list of sectors is a family
`S : ι → SectorData H`; that its members are covariant sectors is a separate hypothesis
(`SectorData.IsSectorOf`). -/
structure SectorData (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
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

attribute [instance] SectorData.normedAddCommGroup SectorData.innerProductSpace
  SectorData.completeSpace

/-- The data are an irreducible covariant sector of the net `A` with the rotations `Rot` (D1). -/
abbrev SectorData.IsSectorOf (S : SectorData H) (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) :
    Prop :=
  A.IsCovariantSector Rot S.π S.U S.X S.spin

/-- The vacuum representation on `H` itself, with the rotations `Rot`, the heat `X₀` and spin zero. -/
abbrev SectorData.vacuum (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H) : SectorData H :=
  ⟨H, fun _ a ↦ a, Rot, X₀, 0⟩

/-- The list `S` with the vacuum added, as the entry `none`. -/
abbrev SectorData.withVacuum {ι : Type*} (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H)
    (S : ι → SectorData H) : Option ι → SectorData H :=
  fun o ↦ o.elim (.vacuum Rot X₀) S

/-- The vacuum entry is a sector: with the vacuum added, all members are. -/
theorem IsRationalVacuumNet.isSectorOf_withVacuum {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X₀) {ι : Type*} {S : ι → SectorData H}
    (hS : ∀ s, (S s).IsSectorOf A Rot) (o : Option ι) :
    (SectorData.withVacuum Rot X₀ S o).IsSectorOf A Rot := by
  obtain _ | s := o
  · have := hA.dynamics.separableSpace
    exact CircleNet.isCovariantSector_vacuum
      ((hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag).isIrreducible hA.haag)
      hA.rotation hA.dynamics
  · exact hS s

end CftAnyons

namespace CategoryTheory.Center

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

/-- D11, copy of the library declaration in Defs/GeneratingSite, which cannot be imported beside the
copies in `Hamiltonian.lean`. -/
def IsGeneratingSite {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] (Y : C) :
    Prop := ∀ Z : C, ∃ (m : ℕ) (v : Z ⟶ tensorPow Y m), v ≫ DaggerCategory.dagger v = 𝟙 Z

/-- D13, the clauses of the main theorem for one net with a finite list `S` of sectors at punctures `ζ`,
on the site `Y` with the dual `Y'`: the vacuum is added to the list at the unit puncture, and if all
punctures are simple and pairwise not isomorphic with the twists prescribed by the spins, then the
lattice clauses hold for the list `Option ι`, for every bound `ℓ < 1` on the length of the arcs. -/
def SectorsRealised {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H) {ι : Type} [Fintype ι] (S : ι → SectorData H)
    (ζ : ι → Puncture C) : Prop :=
  let S₀ : Option ι → SectorData H := .withVacuum Rot X₀ S
  let ζ₀ : Option ι → Puncture C := fun o ↦ o.elim Puncture.unit ζ
  IsTwistMatching ζ₀ (fun o ↦ (S₀ o).spin) → ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
    HasSectorClauses Y Y' ζ₀ A Rot X₀ (fun o ↦ (S₀ o).π) (fun o ↦ (S₀ o).U) (fun o ↦ (S₀ o).X)
      (fun o ↦ (S₀ o).spin) ℓ

/-- D13. The main theorem for a net on the circle, a finite list `S` of covariant sectors and punctures
`ζ`. The clauses are about the list `Option ι`: its entry `none` is the vacuum representation on `H`
itself, at the unit puncture. The list `S` need not be complete and may be empty. The condition on the
punctures is that they, with the unit, are simple and pairwise not isomorphic, and that their twists
are the full turns of the sectors. It covers sectors of the time-zero net of a full theory, but it does
not say that their heats are the time evolution of a representation of the net on the cylinder; there is
no separate clause for full theories, since L68 does not treat them. -/
def SectorTheorem (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] : Prop :=
  ∀ u : UnitSite C, IsGeneratingSite u.unitaryObj.obj.1 →
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H},
        IsRationalVacuumNet A Rot X₀ → ∀ {ι : Type} [Fintype ι] (S : ι → SectorData H)
        (ζ : ι → Puncture C), (∀ s, (S s).IsSectorOf A Rot) →
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X₀ S ζ

/-- **The headline.** Every finite list of sectors of a completely rational chiral net, together with
its vacuum, is a scaling limit of one lattice model on a generating site of `𝒞`, one sector at each
puncture. The heat of every member is `e^{-D}` for the generator `D` of its rotations,
`U(x) = e^{2πixD}`; this hypothesis says which dynamics is realised, and the proof does not use it.

What it does not say. The energies of the sectors are put into the Hamiltonian as programs; they are not
derived from `𝒞`. Nothing in the hypotheses ties a sector to its puncture except the twist: by
`exists_vacuum_matching` every finite family of simple, pairwise different punctures is matched by the
vacuum representation with shifted energies, and two entries of the list may be equivalent sectors at
different punctures. Nothing is claimed on fusion, on braiding or on an identification of `DHR(A)` with
`Z(𝒞)`. The matching of `Option ι` excludes the unit puncture and every repetition from `ζ`. The clause
on interval algebras is about reducing elements, with equality on arcs shorter than `ℓ`, in a model that
may depend on `ℓ`. Of the punctures outside the list only the lower bound of the Hamiltonian is said. -/
def ChiralSectorTheorem (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] : Prop :=
  ∀ u : UnitSite C, IsGeneratingSite u.unitaryObj.obj.1 →
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H),
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        IsCompletelyRationalVacuumNet A.toCircleNet Rot X₀ →
        ∀ {ι : Type} [Fintype ι] (S : ι → SectorData H) (ζ : ι → Puncture C),
        (∀ s, (S s).IsSectorOf A.toCircleNet Rot) →
        (∀ o x, ((SectorData.withVacuum Rot X₀ S o).U x : _ →L[ℂ] _) =
          stripUnitary (SectorData.withVacuum Rot X₀ S o).X (2 * Real.pi * x)) →
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ

/-- The headline is a special case of the general theorem. -/
theorem SectorTheorem.chiral {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (h : SectorTheorem.{w} C) :
    ChiralSectorTheorem.{w} C := fun u hu ↦ by
  obtain ⟨D', P, hP, hD, h⟩ := h u hu
  exact ⟨D', P, hP, hD, fun A X₀ hA ι _ S ζ hS _ ↦ h hA.isRationalVacuumNet S ζ hS⟩

/-- The hypothesis on the site is no restriction on `𝒞`: every unitary fusion category has a unit site,
of power one, whose object is a generating site, and on it all of this holds. The hypothesis `hsite` is
the verified theorem `exists_generating_unitSite` (`charged-letters`). -/
theorem SectorTheorem.exists_site {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (h : SectorTheorem.{w} C)
    (hsite : ∃ s : UnitSite C, s.power = 1 ∧ IsGeneratingSite s.obj.1) :
    ∃ (u : UnitSite C) (D' : (Center.isUnitary C).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H},
        IsRationalVacuumNet A Rot X₀ → ∀ {ι : Type} [Fintype ι] (S : ι → SectorData H)
        (ζ : ι → Puncture C), (∀ s, (S s).IsSectorOf A Rot) →
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X₀ S ζ := by
  obtain ⟨u, h1, hu⟩ := hsite
  obtain ⟨D', P, hP, hD, h⟩ := h u hu
  exact ⟨u, D', P, hP, h1, hu, hD, h⟩

end CategoryTheory.Center

namespace CftAnyons

open Filter Topology

/-- The first step of the assembly: one finite spin tower with the spins of the listed sectors and of the
vacuum itself. The spins of the vacuum are the encodings `F.T` of the tower. -/
theorem IsRationalVacuumNet.exists_spinTower_option {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X₀) {ι : Type*} [Finite ι]
    {S : ι → SectorData H} (hS : ∀ s, (S s).IsSectorOf A Rot) {ℓ : ℝ} (hℓ : ℓ < 1) :
    ∃ (F : FiniteSpinTower A Rot X₀)
      (T : ∀ o : Option ι, SectorSpins F (SectorData.withVacuum Rot X₀ S o).π
        (SectorData.withVacuum Rot X₀ S o).U (SectorData.withVacuum Rot X₀ S o).X
        (SectorData.withVacuum Rot X₀ S o).spin),
      (T none).T = F.T ∧ (∀ k, F.n k = 8 * 2 ^ k) ∧ (∀ k, (F.n k : ℝ) ^ 2 ≤ F.c k) ∧
      ∀ o, F.HasExteriorComparison (SectorData.withVacuum Rot X₀ S o).π (T o).T ℓ := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨V, hV, hVc⟩ := hA.implementers
  obtain ⟨C, -, F, T, -, -, -, -, hCn, hn, -, -, hc, -, -, -, -, -, -, -, -, -, hext⟩ :=
    A.exists_sector_tower hA.rotation hA.additive hA.haag
      (hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag) hV hVc
      ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
      hA.dynamics hS hℓ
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
