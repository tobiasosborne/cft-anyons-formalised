/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.MobiusSector
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RamondVector
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SectorsRealised
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TwistMatching
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaSplit
import CftAnyons.Results.Fermion.MajoranaTwoInterval
import CftAnyons.Results.Fusion.CyclicPunctures
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ConformalNetSectors
import CftAnyons.Results.Nets.ConformalWeight
import CftAnyons.Results.Nets.HeatWeightSpaces
import CftAnyons.Results.Nets.MajoranaDiffeoCovariance
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaOddWeight
import CftAnyons.Results.Nets.MobiusSectorUnique
import CftAnyons.Results.Nets.MobiusSectorVacuum
import CftAnyons.Results.Nets.RamondSector
import CftAnyons.Results.Nets.SpatialSplit

/-!
# The vacuum and two sectors of the even part of the real free fermion on lattice models

The even part of the real free fermion is a completely rational conformal net. The odd part is a
sector of it with conformal weight `1 / 2`, and the even part of the periodic fermion is a sector of
it with conformal weight `1 / 16`. We apply the theorem on finite lists of sectors to this net and
these two sectors: for every `ℓ < 1` there is one sequence of lattice models, which depends on `ℓ`,
for the vacuum and both sectors together. The category is that of the graded Hilbert spaces of the
cyclic group of order `16`, which only supplies punctures with the right twists. An operator that
intertwines two sectors with different conformal weights is zero, so the vacuum and the two sectors
are pairwise inequivalent.
-/

@[expose] public section

universe w

open ContinuousLinearMap

namespace CftAnyons

open mobiusCover

/-- An operator that intertwines two irreducible sectors with different conformal weights is zero.
Otherwise a multiple of it is a unitary, and the representation of the covering group is determined
by the sector. `module: ramond-sectors-realised.inequivalent` -/
theorem LocalMobiusNet.IsMobiusSector.eq_zero_of_intertwines {H K K' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] {A : LocalMobiusNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {V : mobiusCover →* unitary (K →L[ℂ] K)}
    {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} {V' : mobiusCover →* unitary (K' →L[ℂ] K')}
    (hV : A.IsMobiusSector π V) (hV' : A.IsMobiusSector π' V') {h h' : ℝ}
    (hh : HasConformalWeight V h) (hh' : HasConformalWeight V' h') (hne : h ≠ h') {T : K →L[ℂ] K'}
    (hT : ∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π I a = π' I a ∘L T) : T = 0 := by
  have hs {I : ProperArc} {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) :
      π I a ∘L adjoint T = adjoint T ∘L π' I a := by
    have ha' : star a ∈ A.algebras I := star_mem ha
    have h₁ := congrArg adjoint (hT I _ ha')
    rw [adjoint_comp, adjoint_comp, ← star_eq_adjoint, ← star_eq_adjoint (A := π' I (star a)),
      (hV.family.1 I trivial).map_star I rfl a ha, (hV'.family.1 I trivial).map_star I rfl a ha,
      star_star, star_star] at h₁
    exact h₁
  obtain ⟨z, hz⟩ := hV.irreducible (adjoint T ∘L T) fun I a ha ↦ by
    change (adjoint T ∘L T) ∘L π I a = π I a ∘L (adjoint T ∘L T)
    rw [comp_assoc, hT I a ha, ← comp_assoc, ← hs ha, comp_assoc]
  obtain ⟨z', hz'⟩ := hV'.irreducible (T ∘L adjoint T) fun I a ha ↦ by
    change (T ∘L adjoint T) ∘L π' I a = π' I a ∘L (T ∘L adjoint T)
    rw [comp_assoc, ← hs ha, ← comp_assoc, hT I a ha, comp_assoc]
  have hz (x : K) : adjoint T (T x) = z • x := DFunLike.congr_fun hz x
  have hz' (y : K') : T (adjoint T y) = z' • y := DFunLike.congr_fun hz' y
  by_contra h₀
  obtain ⟨ξ, hξ⟩ : ∃ ξ, T ξ ≠ 0 := by
    by_contra! h
    exact h₀ (ContinuousLinearMap.ext h)
  have hξ₀ : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hn (x : K) : ((‖T x‖ ^ 2 : ℝ) : ℂ) = z * (‖x‖ ^ 2 : ℝ) := by
    have h := adjoint_inner_right T x (T x)
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    simpa using h.symm
  let r : ℝ := ‖T ξ‖ / ‖ξ‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hξ) (norm_pos_iff.mpr hξ₀)
  have hzr : z = (r ^ 2 : ℝ) := by
    have h₁ : ((‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ₀)
    rw [div_pow, Complex.ofReal_div, eq_div_iff h₁, ← hn]
  have hz₀ : z' ≠ 0 := by
    rintro rfl
    have h := hz' (T ξ)
    rw [hz, map_smul, zero_smul, smul_eq_zero, hzr] at h
    exact h.elim (by exact_mod_cast pow_ne_zero 2 hr.ne') hξ
  have hTn (x : K) : ‖T x‖ = r * ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow]
    exact_mod_cast hzr ▸ hn x
  let W : K ≃ₗᵢ[ℂ] K' := LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((r⁻¹ : ℝ) : ℂ) • T.toLinearMap
      norm_map' := fun x ↦ by
        change ‖((r⁻¹ : ℝ) : ℂ) • T x‖ = ‖x‖
        rw [norm_smul, hTn, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel_left₀ hr.ne'] } fun y ↦ by
      refine ⟨((r : ℂ) * z'⁻¹) • adjoint T y, ?_⟩
      change ((r⁻¹ : ℝ) : ℂ) • T (((r : ℂ) * z'⁻¹) • adjoint T y) = y
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [map_smul, hz', smul_smul, smul_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ hr',
        inv_mul_cancel₀ hz₀, one_smul]
  refine hne (((hV.map_apply hV' W fun I a ha ξ ↦ ?_).2 h).mp hh |>.unique hh')
  change ((r⁻¹ : ℝ) : ℂ) • T (π I a ξ) = π' I a (((r⁻¹ : ℝ) : ℂ) • T ξ)
  rw [map_smul]
  exact congrArg _ (DFunLike.congr_fun (hT I a ha) ξ)

/-- The net of the even algebras with all properties that the theorem on lists of sectors asks for.
It is irreducible. The last clause describes its representation of the Möbius group. -/
private theorem exists_conformalNet_majorana {F H : Type w}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ A : LocalMobiusNet H,
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      A.toCircleNet.IsIrreducible ∧
      ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
        (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
        (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
          r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
        W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
          ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x) := by
  obtain ⟨A, b, hA, hΩ, hb, hbU, -, hU⟩ := exists_majoranaEvenNet hc hj
  obtain ⟨Z, -, hZ, hZU⟩ := exists_heat_of_hilbertBasis b ⟨∅, by simp⟩
    (fun S ↦ ∑ n ∈ S.1, ((n : ℝ) + 1 / 2)) (fun S ↦ Finset.sum_nonneg fun n _ ↦ by positivity)
    (fun S ↦ by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ by positivity]
      refine ⟨fun h ↦ Subtype.ext (Finset.eq_empty_of_forall_notMem fun n hn ↦ ?_), fun h ↦ ?_⟩
      · have h₁ := h n hn
        have h₂ : (0 : ℝ) < n + 1 / 2 := by positivity
        linarith
      · simp [h])
    (fun t ht ↦ (summable_exp_neg_sum_half_integer ht).subtype _)
    (fun t ↦ A.U (mobiusRot t)) hbU
  rw [hb] at hZ
  have hadd : A.toCircleNet.IsStronglyAdditive := isStronglyAdditive_of_algebras_eq hc hj hA
  have hhaag : A.toCircleNet.IsHaagDual := isHaagDual_of_algebras_eq hc hj hA
  have hsplit : A.toCircleNet.HasSplitProperty :=
    hasSplitProperty_of_evenAlgebra_majoranaSpace hc hj hA
  have : TopologicalSpace.SeparableSpace H := by
    have h := (Set.countable_range b).isSeparable.span (R := ℂ) |>.closure
    rw [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe] at h
    exact TopologicalSpace.isSeparable_univ_iff.mp h
  exact ⟨A, hA, hΩ, ⟨LocalMobiusNet.hasUniqueVacuum_of_netDynamics hZ hZU,
    isDiffeomorphismCovariant_of_algebras_eq hc hj hA hU,
    ⟨hadd, hsplit,
      (hasFiniteTwoIntervalIndex_of_evenAlgebra_majoranaSpace hc hj hA).hasFiniteIndexPair⟩,
    hZ.hasTraceClassRotationHeat hZU, hhaag⟩,
    (hsplit.hasSpatialSplit _ A.toCircleNet_isRotationCovariant hadd hhaag).isIrreducible hhaag, hU⟩

end CftAnyons

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons mobiusCover

/-- The site, the punctures, the net of the even part with the odd part as a sector, and for every
bound `ℓ < 1` on the arcs the lattice models for the list of the odd part and any given sector of
conformal weight `1 / 16`. The last clause on the net is the one that the construction of this
sector asks for. -/
private theorem exists_sectorsRealised_majorana_pair :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Fin 2 → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      (ζ 0).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 8) ∧
      (ζ 1).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 1) ∧
      IsTwistMatching (fun o : Option (Fin 2) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 ![1 / 2, 1 / 16]) ∧
      ∀ {F H K₁ : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K₁ →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H)
          (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) (V₁ : mobiusCover →* unitary (K₁ →L[ℂ] K₁))
          (X₁ : K₁ →L[ℂ] K₁),
          let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
          j A.vacuum = Ω ∧
          (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
            HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
          (A.IsMobiusSector π₁ V₁ ∧ HasTraceClassHeat V₁ ∧ HasConformalWeight V₁ (1 / 2) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₁ a, X₁ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₁ (rot x) : K₁ →L[ℂ] K₁) = stripUnitary X₁ (2 * Real.pi * x)) ∧
          (∀ I : ProperArc, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
            ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ ξ,
              j₁ (π₁ I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
                j.toContinuousLinearMap) ξ) = c x (c x' (j₁ ξ))) ∧
          (∀ T : K₁ →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₁ I a = a ∘L T) → T = 0) ∧
          (∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
            (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
            (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
              r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
            W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
              ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) ∧
          ∀ {K₂ : Type w} [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
            {π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)}
            {V₂ : mobiusCover →* unitary (K₂ →L[ℂ] K₂)},
            A.IsMobiusSector π₂ V₂ → HasTraceClassHeat V₂ → HasConformalWeight V₂ (1 / 16) →
            ∃ X₂ : K₂ →L[ℂ] K₂,
              (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₂ a, X₂ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
              (∀ x : ℝ, (V₂ (rot x) : K₂ →L[ℂ] K₂) = stripUnitary X₂ (2 * Real.pi * x)) ∧
              (∀ T : K₂ →L[ℂ] H,
                (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ I a = a ∘L T) → T = 0) ∧
              (∀ T : K₂ →L[ℂ] K₁,
                (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ I a = π₁ I a ∘L T) → T = 0) ∧
              SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
                ![⟨K₁, π₁, fun x ↦ V₁ (rot x), X₁, 1 / 2⟩,
                  ⟨K₂, π₂, fun x ↦ V₂ (rot x), X₂, 1 / 16⟩] ζ := by
  obtain ⟨u, ζ, h1, hu, hz₀, hz₁, hζ⟩ := exists_isTwistMatching_half_sixteenth
  obtain ⟨D', P, hP, hD, hmain⟩ := uniformInverse_sectors_conformalNet u hu
  refine ⟨u, D', P, hP, ζ, h1, hu, hD, hz₀, hz₁, hζ, ?_⟩
  intro F H K₁ _ _ _ _ _ _ _ _ _ c Ω hc j hj j₁ hj₁
  obtain ⟨A, hA, hΩ, hnet, hirr, hU⟩ := exists_conformalNet_majorana hc hj
  obtain ⟨X₀, hX₀, hX₀U, hreal⟩ := hmain A hnet.1 hnet.2.1 hnet.2.2.1 hnet.2.2.2.1 hnet.2.2.2.2
  obtain ⟨hV₀, hw₀, -⟩ := LocalMobiusNet.isMobiusSector_vacuum hirr
  obtain ⟨π₁, V₁, hV₁, ht₁, hw₁, hπ₁⟩ := exists_isMobiusSector_majoranaOdd hc hj hj₁ hA hU
  obtain ⟨X₁, ⟨hX₁, hs₁, hU₁⟩, -⟩ := hV₁.exists_heat ht₁ hw₁
  refine ⟨A, X₀, π₁, V₁, X₁, hA, hΩ, hnet, hX₀, fun x ↦ hX₀U _, ⟨hV₁, ht₁, hw₁, hX₁, hU₁⟩, hπ₁,
    fun T hT ↦ hV₁.eq_zero_of_intertwines hV₀ hw₁ hw₀ (by norm_num) hT, hU, ?_⟩
  intro K₂ _ _ _ π₂ V₂ hV₂ ht₂ hw₂
  obtain ⟨X₂, ⟨hX₂, hs₂, hU₂⟩, -⟩ := hV₂.exists_heat ht₂ hw₂
  refine ⟨X₂, hX₂, hU₂, fun T hT ↦ hV₂.eq_zero_of_intertwines hV₀ hw₂ hw₀ (by norm_num) hT,
    fun T hT ↦ hV₂.eq_zero_of_intertwines hV₁ hw₂ hw₁ (by norm_num) hT,
    hreal _ ζ (fun s ↦ ?_) (fun s x ↦ ?_) ?_⟩
  · fin_cases s
    exacts [hs₁, hs₂]
  · fin_cases s
    exacts [hU₁ x, hU₂ x]
  · convert hζ using 1
    funext o
    obtain _ | s := o
    · rfl
    · fin_cases s <;> rfl

/-- **The vacuum and two sectors of the even part of the real free fermion.** On the graded Hilbert
spaces of the cyclic group of order `16` there are a generating unit site of power one and two
punctures `ζ 0` and `ζ 1`, on the lines of degree `8` and `1`, whose twists match the spins `1 / 2`
and `1 / 16`, such that the following holds for every Fock representation with even part `j` and odd
part `j₁` and every second Fock representation with even part `j₂`. The net of the even algebras is
completely rational. The odd part is an irreducible Möbius covariant sector of it with conformal
weight `1 / 2`, given by the action of the even elements. The even part of the second
representation carries such a sector with conformal weight `1 / 16`, which represents the product of
two antiperiodic fields of an arc by the product of the periodic fields that arise by a cut outside
the arc. No operator other than zero intertwines two of the three. For every bound `ℓ < 1` on the
length of the arcs there is one sequence of lattice models, which depends on `ℓ`, whose scaling
limit is the vacuum at the unit puncture together with the two sectors at `ζ 0` and `ζ 1`.

What it does not say.

* These three are not said to be all sectors of the net. Nothing is said on fusion and braiding, and
  no relation between the sectors and the centre of the category. The cyclic group only supplies
  punctures with the right twists.
* The punctures are labels that are matched by the twists alone. The last clause holds at the same
  `ζ` for the vacuum with its energies shifted by `1 / 2` and `1 / 16`; only the other clauses say
  which sectors these are. At all other punctures only the lower bound of the Hamiltonians is said.
* The conformal weights are computed from the free fermion and not derived from the category. The
  energies are put into the Hamiltonians as programs. One term contains the whole matrix of the
  truncated energies, and the couplings grow with the number of blocks.
* Of the symmetry only the rotations are recovered. On arcs shorter than `ℓ` the interval algebras
  are compared only for elements that reduce the image of the net.
* No operator that changes the sector is said to be a limit of lattice operators, and no relation to
  a known spin chain is claimed.
* What `uniformInverse_sectors_chiral` does not say is not said here either.

`module: ramond-sectors-realised.realised` -/
theorem exists_sectorsRealised_ramond :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Fin 2 → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      (ζ 0).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 8) ∧
      (ζ 1).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 1) ∧
      IsTwistMatching (fun o : Option (Fin 2) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 ![1 / 2, 1 / 16]) ∧
      ∀ {F H K₁ F₂ K₂ : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
        [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
        {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K₁ →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∀ {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}, IsFockRep c₂ Ω₂ →
        ∀ {j₂ : K₂ →ₗᵢ[ℂ] F₂}, IsEvenPart c₂ Ω₂ j₂ →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H)
          (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) (V₁ : mobiusCover →* unitary (K₁ →L[ℂ] K₁))
          (X₁ : K₁ →L[ℂ] K₁)
          (π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)) (V₂ : mobiusCover →* unitary (K₂ →L[ℂ] K₂))
          (X₂ : K₂ →L[ℂ] K₂),
          let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
          let q : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 → (H →L[ℂ] H) := fun x x' ↦
            adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
          j A.vacuum = Ω ∧
          (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
            HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
          (A.IsMobiusSector π₁ V₁ ∧ HasTraceClassHeat V₁ ∧ HasConformalWeight V₁ (1 / 2) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₁ a, X₁ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₁ (rot x) : K₁ →L[ℂ] K₁) = stripUnitary X₁ (2 * Real.pi * x)) ∧
          (∀ I : ProperArc, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
            ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ ξ,
              j₁ (π₁ I (q x x') ξ) = c x (c x' (j₁ ξ))) ∧
          (A.IsMobiusSector π₂ V₂ ∧ HasTraceClassHeat V₂ ∧ HasConformalWeight V₂ (1 / 16) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₂ a, X₂ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₂ (rot x) : K₂ →L[ℂ] K₂) = stripUnitary X₂ (2 * Real.pi * x)) ∧
          (∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
            ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
              ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ,
                j₂ (π₂ I (q x x') ξ) = c₂ y (c₂ y' (j₂ ξ))) ∧
          (∀ T : K₁ →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₁ I a = a ∘L T) → T = 0) ∧
          (∀ T : K₂ →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ I a = a ∘L T) → T = 0) ∧
          (∀ T : K₂ →L[ℂ] K₁,
            (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ I a = π₁ I a ∘L T) → T = 0) ∧
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
            ![⟨K₁, π₁, fun x ↦ V₁ (rot x), X₁, 1 / 2⟩,
              ⟨K₂, π₂, fun x ↦ V₂ (rot x), X₂, 1 / 16⟩] ζ := by
  obtain ⟨u, D', P, hP, ζ, h1, hu, hD, hz₀, hz₁, hζ, h⟩ := exists_sectorsRealised_majorana_pair.{w}
  refine ⟨u, D', P, hP, ζ, h1, hu, hD, hz₀, hz₁, hζ, ?_⟩
  intro F H K₁ F₂ K₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c Ω hc j hj j₁ hj₁ c₂ Ω₂ hc₂ j₂ hj₂
  obtain ⟨A, X₀, π₁, V₁, X₁, hA, hΩ, hnet, hX₀, hX₀U, hV₁, hπ₁, h₁, hU, h⟩ := h hc hj hj₁
  obtain ⟨π₂, V₂, -, hV₂, ht₂, hw₂, -, hπ₂⟩ := exists_isMobiusSector_ramond hc hj hc₂ hj₂ hA hU
  obtain ⟨X₂, hX₂, hU₂, h₂, h₂₁, hreal⟩ := h hV₂ ht₂ hw₂
  exact ⟨A, X₀, π₁, V₁, X₁, π₂, V₂, X₂, hA, hΩ, hnet, hX₀, hX₀U, hV₁, hπ₁,
    ⟨hV₂, ht₂, hw₂, hX₂, hU₂⟩, hπ₂, h₁, h₂, h₂₁, hreal⟩

/-- The hypotheses of `exists_sectorsRealised_ramond` can be met. There are a completely rational
conformal net with trace-class rotation heat, two irreducible Möbius covariant sectors of it with
conformal weights `1 / 2` and `1 / 16`, and data on the graded Hilbert spaces of the cyclic group of
order `16`, such that the list of the two sectors together with the vacuum is lattice realised at
two punctures with matching twists. `module: ramond-sectors-realised.example` -/
theorem exists_sectorsRealised_ramond_example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : Fin 2 → SectorData H)
      (V : ∀ i, mobiusCover →* unitary ((S i).K →L[ℂ] (S i).K))
      (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Fin 2 → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ i, A.IsMobiusSector (S i).π (V i) ∧ HasTraceClassHeat (V i) ∧
        HasConformalWeight (V i) (![1 / 2, 1 / 16] i) ∧ (S i).spin = ![1 / 2, 1 / 16] i ∧
        (∀ x, (S i).U x = V i (rot x)) ∧
        ∀ x : ℝ, ((S i).U x : (S i).K →L[ℂ] (S i).K) = stripUnitary (S i).X (2 * Real.pi * x)) ∧
      IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      IsTwistMatching (fun o : Option (Fin 2) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 ![1 / 2, 1 / 16]) ∧
      SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := by
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep (lp (fun _ : ℕ ↦ ℂ) 2)
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  let E : Submodule ℂ F := (LinearMap.range j.toLinearMap)ᗮ
  have hE : LinearMap.range E.subtypeₗᵢ.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ :=
    E.range_subtype
  obtain ⟨u, D', P, hP, ζ, -, hu, hD, -, -, hζ, h⟩ := exists_sectorsRealised_ramond.{0}
  obtain ⟨A, X₀, π₁, V₁, X₁, π₂, V₂, X₂, -, -, hnet, -, hX₀, h₁, -, h₂, -, -, -, -, hreal⟩ :=
    h hc hj hE hc hj
  refine ⟨H, _, _, ‹_›, A, X₀, _, fun i ↦ match i with | 0 => V₁ | 1 => V₂, u, D', P, hP, ζ, hnet,
    hX₀, fun i ↦ ?_, hu, hD, hζ, hreal⟩
  match i with
  | 0 => exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, rfl, fun _ ↦ rfl, h₁.2.2.2.2⟩
  | 1 => exact ⟨h₂.1, h₂.2.1, h₂.2.2.1, rfl, fun _ ↦ rfl, h₂.2.2.2.2⟩

end CategoryTheory.Center
