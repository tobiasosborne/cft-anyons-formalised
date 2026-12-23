/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite
import CftAnyons.Results.Carrier.CentreAveraging
import CftAnyons.Results.Fusion.ChargedLetters
import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Fusion.SectorIntervalAlgebras
import CftAnyons.Results.Fusion.SectorLatticeLimit
import CftAnyons.Results.Fusion.SectorSchedule
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.SectorTowerVacuum

/-!
# Finite lists of sectors on one lattice

Every finite list of sectors of a completely rational chiral net, together with its vacuum, is a
scaling limit of one lattice model on a generating site of a unitary fusion category, one sector at
each puncture.
-/

public section

universe w v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons ContinuousLinearMap

/-- The main theorem for a net on the circle, a finite list `S` of covariant sectors and punctures
`ζ`. The clauses are about the list on `Option ι`: its entry `none` is the vacuum representation on
`H` itself, at the unit puncture. The list `S` need not be complete and may be empty. The
punctures, with the unit, are simple and pairwise not isomorphic, and their twists are the full
turns of the sectors. A sector is here a representation with its rotations and its heat, not a
class. Only `D'` and the solution are chosen before the net. The theorem covers sectors of the
time-zero net of a full theory, but it does not say that their heats are the time evolution of a
representation of the net on the cylinder; there is no separate clause for full theories, since L68
does not treat them.
`module: uniform-inverse-sectors.main` -/
theorem uniformInverse_sectors {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H},
        IsRationalVacuumNet A Rot X₀ → ∀ {ι : Type*} [Fintype ι] (S : ι → SectorData H)
        (ζ : ι → Puncture C), (∀ s, (S s).IsSectorOf A Rot) →
        IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ)
          (fun o ↦ (SectorData.withVacuum Rot X₀ S o).spin) →
        SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X₀ S ζ := by
  obtain ⟨D', P, hP, hD⟩ := u.exists_standardDual
  refine ⟨D', P, hP, hD, fun {H} _ _ _ {A Rot X₀} hA {ι} _ S ζ hS hζ ℓ _ hℓ ↦ ?_⟩
  have hin := hA.additive.isInnerContinuous hA.rotation
  have hS₀ := hA.isSectorOf_withVacuum hS
  obtain ⟨F, T, hT, hn, hc, hext⟩ := hA.exists_spinTower_option hS hℓ
  have hn2 (k : ℕ) : 2 ≤ F.n k := by
    rw [hn]
    have := Nat.one_le_two_pow (n := k)
    omega
  obtain ⟨c, c', p, hp, κ, hκ⟩ := exists_isDimensionWeightedProbe C
  let Q : SectorProbe (fun o : Option ι ↦ o.elim Puncture.unit ζ) :=
    ⟨c, c', κ, hκ, fun s ↦
      probe_cup_isometry _ (Option.elim s Puncture.unit ζ).obj.property c c' hκ⟩
  obtain ⟨W⟩ := u.nonempty_sectorSchedule hu Q F.n F.d hn2 F.c
  obtain ⟨𝓛, G, i1, i2, i3, j, J, σ, h1, h2, h3, h4⟩ :=
    exists_sectorLatticeLimit u.unitaryObj D' hD u.vacancy u.isCentralVacancy Q F (hn2 0)
      (fun s ↦ (hS₀ s).map_add) (fun s ↦ (hS₀ s).continuous)
      (fun s ↦ (hS₀ s).extendedTraceNorm_rpow_ne_top) T hζ W
  refine ⟨F, T, Q, W, 𝓛, G, i1, i2, i3, j, J, σ, hn2 0, hc, h1, h2, h3, h4, fun s₀ I ↦
    ⟨fun a ha ↦ 𝓛.mem_jointCompression hζ hin (fun s ↦ (hS₀ s).family) (fun s ↦ (h1 s).tendsto_emb)
      (fun s ↦ (h1 s).rep_emb) s₀ I ha, fun hI B hB ↦ ?_⟩⟩
  exact 𝓛.exists_of_mem_jointCompression hζ hin (fun s ↦ (hS₀ s).family)
    (fun s ↦ (h1 s).tendsto_emb) (fun s ↦ (h1 s).rep_emb)
    (fun s ↦ (h1 s).rep_step) s₀ I hA.haag (o := none) ⟨Iso.refl _⟩ (LinearIsometryEquiv.refl ℂ H)
    (fun _ _ _ _ ↦ rfl) (fun k ξ ↦ by rw [hT]; rfl)
    (fun s _ ↦ hext s) hI hB

/-- **The headline.** Take a completely rational chiral net and a finite list `S` of its sectors,
and simple punctures `ζ` of `𝒞`, pairwise not isomorphic and not the unit, whose twists are the
full turns of the sectors. Then for every bound `ℓ < 1` on the length of the arcs there is one
lattice model on a generating site of `𝒞` whose scaling limit is the list with the vacuum of the
net, one sector at each puncture. The heat of every member is `e^{-D}` for the generator `D` of its
rotations, `U(x) = e^{2πixD}`; this hypothesis says which dynamics is realised, and the proof does
not use it. A sector is here an irreducible representation with its rotations and its heat, not a
class, and only covariance under rotations is asked.

What it does not say.

* The energies of the sectors are put into the Hamiltonian as programs; they are not derived from
  `𝒞`. One term contains the whole matrix of the truncated energies of a member, which need not be
  local on the spins.
* The terms act on two neighbouring blocks of `O(log M)` sites of a ring of `M` sites. Their
  couplings grow with the number `N = n_k R_k` of blocks, up to `N ^ 108`. The Hamiltonian has the
  period of one group of `R_k` blocks and not of one site.
* Only the site and its dual are chosen before the net. Everything else depends on the net, the
  list, the punctures and `ℓ`.
* `ζ s` is the incoming puncture, the source in `Hom(ζ s, Y ^ M)`. It is matched to `S s` by the
  twist only. Under an identification of the sectors of the net with `Z(𝒞)` as in L68 it can be the
  dual of the label of `S s`, and nothing here fixes this.
* Nothing in the hypotheses ties a sector to its puncture except the twist: by
  `exists_vacuum_matching` every finite family of simple, pairwise different punctures is matched
  by the vacuum representation with shifted energies, and two entries of the list may be equivalent
  sectors at different punctures. Nothing is claimed on fusion, on braiding or on an identification
  of `DHR(A)` with `Z(𝒞)`. The matching of `Option ι` excludes the unit puncture and every
  repetition from `ζ`.
* The clause on interval algebras is about reducing elements, with equality on arcs shorter than
  `ℓ`, in a model that may depend on `ℓ`; the compression of all elements can be larger.
* Real time is strong convergence, uniform for bounded times; time averages of width `1/n_k` (L68
  §2) are not included. Of the punctures outside the list only the lower bound of the Hamiltonian
  is said.

`module: uniform-inverse-sectors.chiral` -/
theorem uniformInverse_sectors_chiral {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.unitaryObj.obj.1) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H),
        let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
        IsCompletelyRationalVacuumNet A.toCircleNet Rot X₀ →
        ∀ {ι : Type*} [Fintype ι] (S : ι → SectorData H) (ζ : ι → Puncture C),
        (∀ s, (S s).IsSectorOf A.toCircleNet Rot) →
        (∀ o x, ((SectorData.withVacuum Rot X₀ S o).U x : _ →L[ℂ] _) =
          stripUnitary (SectorData.withVacuum Rot X₀ S o).X (2 * Real.pi * x)) →
        IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ)
          (fun o ↦ (SectorData.withVacuum Rot X₀ S o).spin) →
        SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := by
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_sectors u hu
  exact ⟨D', P, hP, hD, fun A X₀ hA ι _ S ζ hS _ hζ ↦ h hA.isRationalVacuumNet S ζ hS hζ⟩

/-- The hypothesis on the site is no restriction on `𝒞`: every unitary fusion category has a unit
site of power one whose object is a generating site, and on it all of this holds.
`module: uniform-inverse-sectors.site` -/
theorem exists_unitSite_sectorsRealised {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ (u : UnitSite C) (D' : (Center.isUnitary C).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H},
        IsRationalVacuumNet A Rot X₀ → ∀ {ι : Type*} [Fintype ι] (S : ι → SectorData H)
        (ζ : ι → Puncture C), (∀ s, (S s).IsSectorOf A Rot) →
        IsTwistMatching (fun o : Option ι ↦ o.elim Puncture.unit ζ)
          (fun o ↦ (SectorData.withVacuum Rot X₀ S o).spin) →
        SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X₀ S ζ := by
  obtain ⟨u, h1, hu⟩ := exists_generating_unitSite (C := C)
  obtain ⟨D', P, hP, hD, h⟩ := uniformInverse_sectors u hu
  exact ⟨u, D', P, hP, h1, hu, hD, h⟩

end CategoryTheory.Center
