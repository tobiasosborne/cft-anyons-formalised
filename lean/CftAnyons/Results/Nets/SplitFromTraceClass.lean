/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Results.Nets.ArcAlgebraFactor
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SplitOfCommutingFactors
import CftAnyons.Results.Nets.VacuumPairing

/-! # The split property from trace-class heat

For a local Möbius covariant net whose vacuum is the only invariant vector up to scalars,
trace-class heat of the rotations gives the split property. The proof uses neither modular theory
nor Haag duality.

For `J` compactly inside `I` the algebra of `J` and the commutant of the algebra of `I` are
commuting factors, and a unitary `W : H ≃ H ⊗̂ H` carries their products `a b` to `a ⊗ b`. The
operators that `W` carries to some `c ⊗ 1` form the type I factor between the two algebras. -/

@[expose] public section

open Set
open scoped Pointwise

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Next to an arc compactly inside `I` there is room for another arc in `I`. -/
private theorem ProperArc.CompactlyInside.exists_le_disjoint {J I : ProperArc}
    (h : J.CompactlyInside I) :
    ∃ L : ProperArc, L ≤ I ∧ Disjoint (L : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) := by
  obtain ⟨a, a', b', b, haa', hab', hbb', hba, hJ, hI⟩ := h.exists_turns
  refine ⟨.ofTurnIoo a a' haa' (by linarith), ?_, ?_⟩
  · change circleTurnPoint '' Ioo a a' ⊆ (I : Set (OnePoint ℝ))
    rw [hI]
    exact image_mono (Ioo_subset_Ioo_right (by linarith))
  · rw [ProperArc.coe_ofTurnIoo, hJ, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := circleTurnPoint_injOn_Ico a ⟨by linarith [hy.1], by linarith [hy.2]⟩
      ⟨hx.1.le, by linarith [hx.2]⟩ hxy
    linarith [hx.2, hy.1]

namespace LocalMobiusNet

variable (A : LocalMobiusNet H)

/-- Operators of disjoint arcs commute, in terms of the commutant. -/
private theorem algebras_le_commutant {I J : ProperArc}
    (h : Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ))) :
    A.algebras I ≤ (A.algebras J).commutant := fun a ha ↦
  VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ (A.locality h a ha b hb).symm.eq

/-- For `J` compactly inside `I` a unitary carries the products of the algebra of `J` with the
commutant of the algebra of `I` to tensor products. -/
private theorem exists_equiv_tensor (hA : A.HasUniqueVacuum) (hh : HasTraceClassRotationHeat A.U)
    {J I : ProperArc} (hJI : J.CompactlyInside I) :
    ∃ W : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ A.algebras J, ∀ b ∈ (A.algebras I).commutant,
      W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b := by
  -- the vacuum is cyclic for every set that contains the algebra of an arc
  have hcyc (K : ProperArc) {S : Set (H →L[ℂ] H)} (hS : (A.algebras K : Set (H →L[ℂ] H)) ⊆ S) :
      Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' S) :=
    (A.hasCyclicSeparatingVacuum K).1.mono (image_mono hS)
  have hle : A.algebras J ≤ A.algebras I := A.algebras.monotone (subset_closure.trans hJI)
  obtain ⟨L, hLI, hLJ⟩ := hJI.exists_le_disjoint
  obtain ⟨μ, χ₁, χ₂, hχ⟩ := A.exists_vacuum_pairing hh hJI
  refine exists_equiv_tensor_of_factors
    (fun a ha b hb ↦ VonNeumannAlgebra.mem_commutant_iff.mp hb a (hle ha))
    (fun z hz hz' ↦ hA.exists_eq_smul_one J hz hz')
    (fun z hz hz' ↦ hA.exists_eq_smul_one I (by rwa [VonNeumannAlgebra.commutant_commutant] at hz')
      hz)
    (hcyc J subset_rfl) (hcyc I.compl (A.algebras_le_commutant I.disjoint_compl.symm))
    (hcyc J.compl (A.algebras_le_commutant J.disjoint_compl.symm)) (hcyc I ?_)
    (hcyc L (subset_inter (A.algebras_le_commutant hLJ) ?_)) χ₁ χ₂ hχ
  · rw [VonNeumannAlgebra.commutant_commutant]
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact A.algebras.monotone hLI

end LocalMobiusNet

/-- An operator that commutes with every `1 ⊗ d` is `c ⊗ 1`. -/
private theorem exists_eq_map_one_right {T : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hT : ∀ d : H →L[ℂ] H, Commute (HilbertTensor.map 1 d) T) :
    ∃ c : H →L[ℂ] H, T = HilbertTensor.map c 1 := by
  let σ := (HilbertTensor.comm (E := H) (F := H)).conjStarAlgEquiv
  have hσ (a b : H →L[ℂ] H) : σ (HilbertTensor.map a b) = HilbertTensor.map b a := by
    ext ζ
    have h := DFunLike.congr_fun (HilbertTensor.comm_natural a b) (HilbertTensor.comm.symm ζ)
    simpa [σ, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using h
  obtain ⟨c, hc⟩ := HilbertTensor.exists_eq_map_one_left (T := σ T) fun d ↦ by
    simpa only [hσ] using (hT d).map σ
  exact ⟨c, EquivLike.injective σ (by rw [hc, hσ])⟩

/-- The operators that a unitary `W : H ≃ H ⊗̂ H` carries to operators `c ⊗ 1` form a type I factor.
It is the commutant of the operators that `W` carries to `1 ⊗ d`. -/
private theorem exists_isTypeIFactor (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    ∃ F : VonNeumannAlgebra H, IsTypeIFactor F ∧
      ∀ T, T ∈ F ↔ ∃ c, W.conjStarAlgEquiv T = HilbertTensor.map c 1 := by
  let φ := W.conjStarAlgEquiv
  let D : Set (H →L[ℂ] H) := {T | ∃ d, φ T = HilbertTensor.map 1 d}
  have hD : star D = D := by
    refine Subset.antisymm ?_ ?_ <;> rintro T ⟨d, hd⟩
    · exact ⟨star d, by rw [← star_star T, map_star, hd, HilbertTensor.star_map, star_one]⟩
    · exact ⟨star d, by rw [map_star, hd, HilbertTensor.star_map, star_one]⟩
  let F : VonNeumannAlgebra H :=
    { StarSubalgebra.centralizer ℂ D with
      centralizer_centralizer' := by
        change centralizer (centralizer (StarSubalgebra.centralizer ℂ D : Set (H →L[ℂ] H))) =
          (StarSubalgebra.centralizer ℂ D : Set (H →L[ℂ] H))
        rw [StarSubalgebra.coe_centralizer, hD, union_self, centralizer_centralizer_centralizer] }
  have hF (T : H →L[ℂ] H) : T ∈ F ↔ ∃ c, φ T = HilbertTensor.map c 1 := by
    have hmem : T ∈ F ↔ T ∈ centralizer D := by
      change T ∈ (StarSubalgebra.centralizer ℂ D : Set (H →L[ℂ] H)) ↔ _
      rw [StarSubalgebra.coe_centralizer, hD, union_self]
    rw [hmem]
    constructor
    · intro hT
      refine exists_eq_map_one_right fun d ↦ ?_
      have h : φ (φ.symm (HilbertTensor.map 1 d)) = HilbertTensor.map 1 d := φ.apply_symm_apply _
      rw [← h]
      exact Commute.map (hT _ ⟨d, h⟩) φ
    · rintro ⟨c, hc⟩ S ⟨d, hd⟩
      refine EquivLike.injective φ ?_
      rw [map_mul, map_mul, hc, hd, HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul,
        mul_one, one_mul, mul_one]
  exact ⟨F, ⟨H, H, _, _, inferInstance, _, _, inferInstance, W, hF⟩, hF⟩

/-- A local Möbius covariant net with a unique vacuum and trace-class rotation heat has the split
property. `module: split-from-trace-class.main` -/
theorem LocalMobiusNet.hasSplitProperty_of_heat (A : LocalMobiusNet H) (hA : A.HasUniqueVacuum)
    (hh : HasTraceClassRotationHeat A.U) : A.toCircleNet.HasSplitProperty := by
  intro J I hJI
  obtain ⟨W, hW⟩ := A.exists_equiv_tensor hA hh hJI
  obtain ⟨F, hF, hFmem⟩ := exists_isTypeIFactor W
  refine ⟨F, hF, fun a ha ↦ (hFmem a).mpr ⟨a, ?_⟩, fun T hT ↦ ?_⟩
  · simpa using hW a ha 1 (one_mem _)
  · -- `T` commutes with the commutant of the algebra of `I`
    obtain ⟨c, hc⟩ := (hFmem T).mp hT
    change T ∈ A.algebras I
    rw [← VonNeumannAlgebra.commutant_commutant (A.algebras I), VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    have hb' : W.conjStarAlgEquiv b = HilbertTensor.map 1 b := by
      simpa using hW 1 (one_mem _) b hb
    refine EquivLike.injective W.conjStarAlgEquiv ?_
    rw [map_mul, map_mul, hc, hb', HilbertTensor.map_mul_map, HilbertTensor.map_mul_map, one_mul,
      mul_one, one_mul, mul_one]

/-- A local Möbius covariant net with a unique vacuum and trace-class rotation heat is spatially
split. Strong additivity and Haag duality are not assumed.
`module: split-from-trace-class.spatial` -/
theorem LocalMobiusNet.hasSpatialSplit_of_heat (A : LocalMobiusNet H) (hA : A.HasUniqueVacuum)
    (hh : HasTraceClassRotationHeat A.U) : A.toCircleNet.HasSpatialSplit := by
  intro I₁ I₂ hI
  have h : I₁.CompactlyInside I₂.compl := by
    rw [ProperArc.CompactlyInside, ProperArc.coe_compl, interior_compl]
    exact hI.subset_compl_right
  obtain ⟨W, hW⟩ := A.exists_equiv_tensor hA hh h
  exact ⟨W, fun a ha b hb ↦ hW a ha b (A.algebras_le_commutant I₂.disjoint_compl hb)⟩

end CftAnyons
