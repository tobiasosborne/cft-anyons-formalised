/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DisjointRepresentations
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Fermion.EvenIndexFour
import CftAnyons.Results.Fermion.MajoranaSplit
import CftAnyons.Results.Fermion.MajoranaTwoInterval
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.DisjointEndomorphismBound
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.IntertwinerSlices
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.MajoranaDuality
import CftAnyons.Results.Nets.MajoranaEvenNet
import CftAnyons.Results.Nets.MajoranaOddSector
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SectorLocalisation
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.SplitRotation
import CftAnyons.Results.Nets.TwoIntervalGrowth

/-!
# The best constant for two arcs of the even part of the real free fermion

For any two bounded arcs with disjoint closures the dual algebra has exactly one normal conditional
expectation `E` onto the algebra of the two arcs, and `1/4` is the best constant `t` in the bound
`t x ≤ E x`. So the two-interval index is four in the sense of the Pimsner-Popa bound, the sense in
which this library defines finite index. That the inverse of the best constant is the index of
Jones, Kosaki and Longo is a theorem of the literature on infinite factors. It is not claimed.
-/

@[expose] public section

open ClosedSubmodule Set

universe u

namespace CftAnyons

variable {F H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {A : CircleNet H}

/-! ### One-particle vectors of disjoint sets -/

/-- Vectors localised in disjoint sets are orthogonal for the real inner product. -/
private theorem re_inner_eq_zero_of_disjoint {S : ProperArc} {T : Set (OnePoint ℝ)}
    (h : Disjoint (S : Set (OnePoint ℝ)) T) {x y : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace (S : Set (OnePoint ℝ))) (hy : y ∈ majoranaSpace T) :
    (inner ℂ x y).re = 0 := by
  refine mem_orthogonal_iff_re.mp ?_ x hx
  rw [majoranaSpace_orthogonal S.measurableSet_turns]
  refine majoranaSpace_mono ?_ hy
  rw [sdiff_eq_empty.mpr h.subset_compl_left]
  exact finite_empty

/-- Every arc carries a unit vector. -/
private theorem exists_norm_eq_one (I : ProperArc) :
    ∃ f ∈ majoranaSpace (I : Set (OnePoint ℝ)), ‖f‖ = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  obtain ⟨S, hS⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), x ≠ 0 := by
    by_contra! h
    exact S.toClosedSubmodule_ne_bot (hS ▸ le_bot_iff.mp fun x hx ↦ mem_bot.mpr (h x hx))
  refine ⟨‖x‖⁻¹ • x, (majoranaSpace (I : Set (OnePoint ℝ))).smul_mem _ hx, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]

/-- Two arcs with disjoint closures are separated by a real-linear isometry with a Hilbert–Schmidt
antilinear part. -/
private theorem exists_separating_isometry {I₁ I₂ : ProperArc}
    (h : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ R : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℝ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2),
      (Summable fun i ↦
        ‖R (ell2Basis ℕ i) + Complex.I • R (Complex.I • ell2Basis ℕ i)‖ ^ 2) ∧
      (∀ f ∈ majoranaSpace (I₁ : Set (OnePoint ℝ)), (R f).fst = 0) ∧
      ∀ f ∈ majoranaSpace (I₂ : Set (OnePoint ℝ)), (R f).snd = 0 := by
  have hin : I₁.CompactlyInside I₂.compl := by
    change closure (I₁ : Set (OnePoint ℝ)) ⊆ (I₂.compl : Set (OnePoint ℝ))
    rw [ProperArc.coe_compl, interior_compl]
    exact subset_compl_iff_disjoint_right.mpr h
  obtain ⟨R, hR₂, hR₁, hR⟩ := exists_split_rotation hin
  rw [ProperArc.compl_compl] at hR₂
  exact ⟨R, hR ℕ (ell2Basis ℕ), fun f hf ↦ congrArg WithLp.fst (hR₁ f hf),
    fun f hf ↦ congrArg WithLp.snd (hR₂ f hf)⟩

/-! ### The net with its rotations -/

/-- There is a rotation covariant net with the arc algebras of `A` on a separable space. Its vacuum
vector may differ from that of `A`. -/
private theorem exists_covariant_net (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    ∃ (B : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)), B.algebras = A.algebras ∧
      B.IsRotationCovariant R ∧ TopologicalSpace.SeparableSpace H := by
  obtain ⟨B, X, hB, -, -, hX, -⟩ := exists_isCompletelyRationalVacuumNet_majorana hc hj
  exact ⟨B.toCircleNet, _, OrderHom.ext _ _ (funext fun I ↦ (hB I).trans (hA I).symm), hX.rotation,
    hX.dynamics.separableSpace⟩

/-- The spatial split does not depend on the vacuum vector. -/
private theorem hasSpatialSplit_congr {B : CircleNet H} (h : B.algebras = A.algebras)
    (hB : B.HasSpatialSplit) : A.HasSpatialSplit := by
  unfold CircleNet.HasSpatialSplit at *
  rwa [h] at hB

/-- Inner continuity does not depend on the vacuum vector. -/
private theorem isInnerContinuous_congr {B : CircleNet H} (h : B.algebras = A.algebras)
    (hB : B.IsInnerContinuous) : A.IsInnerContinuous := by
  unfold CircleNet.IsInnerContinuous at *
  rwa [h] at hB

/-- A localised endomorphism does not depend on the vacuum vector. -/
private theorem isLocalisedIn_congr {B : CircleNet H} (h : B.algebras = A.algebras)
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I : ProperArc} (hρ : B.IsLocalisedIn ρ I) :
    A.IsLocalisedIn ρ I := by
  obtain ⟨h₁, ⟨h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈, h₉⟩ := hρ
  rw [h] at *
  exact ⟨h₁, ⟨h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈, h₉⟩

/-- Transportability does not depend on the vacuum vector. -/
private theorem isTransportable_congr {B : CircleNet H} (h : B.algebras = A.algebras)
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : B.IsTransportable ρ) : A.IsTransportable ρ :=
  fun L hL ↦ by
    obtain ⟨ρ', u, h₁, hu, hi⟩ := hρ L hL
    exact ⟨ρ', u, isLocalisedIn_congr h h₁, hu, h ▸ hi⟩

/-- No arc algebra is scalar. -/
private theorem exists_ne_smul_one (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (I : ProperArc) : ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1 := by
  obtain ⟨a, ha, b, -, hab⟩ := exists_not_commute_evenAlgebra_majoranaSpace hc hj I
  refine ⟨a, hA I ▸ ha, ?_⟩
  rintro z rfl
  exact hab ((Commute.one_left b).smul_left z)

/-- Only the scalars of the dual algebra commute with the algebra of the two arcs, which contains
countably many isometries with orthogonal ranges. -/
private theorem irreducible_and_exists_isometries (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (I₁ I₂ : ProperArc) :
    TopologicalSpace.SeparableSpace H ∧
      (∀ x ∈ A.twoArcDual I₁ I₂, (∀ b ∈ A.twoArcAlgebra I₁ I₂, Commute x b) →
        ∃ z : ℂ, x = z • 1) ∧
      ∃ s : ℕ → H →L[ℂ] H, (∀ n, s n ∈ A.twoArcAlgebra I₁ I₂) ∧
        ∀ m n, star (s m) * s n = if m = n then 1 else 0 := by
  obtain ⟨B, R, hBA, hR, hsep⟩ := exists_covariant_net hc hj hA
  have hB (I : ProperArc) := (congrArg (· I) hBA).trans (hA I)
  have hadd := isStronglyAdditive_of_algebras_eq hc hj hB
  have hsplit := (hasSplitProperty_of_evenAlgebra_majoranaSpace hc hj hB).hasSpatialSplit B hR hadd
    (isHaagDual_of_algebras_eq hc hj hB)
  have hsA := hasSplitProperty_of_evenAlgebra_majoranaSpace hc hj hA
  obtain ⟨s, hs, hss, -⟩ := hsA.exists_isometries A (exists_ne_smul_one hc hj hA) I₁
  exact ⟨hsep, fun x hx hxb ↦ CircleNet.eq_smul_one_of_mem_twoArcDual
    (isHaagDual_of_algebras_eq hc hj hA) (isStronglyAdditive_of_algebras_eq hc hj hA)
    (isInnerContinuous_congr hBA (hadd.isInnerContinuous hR)) (hasSpatialSplit_congr hBA hsplit)
    hx hxb, s, fun n ↦ A.left_le_twoArcAlgebra I₁ I₂ (hs n), hss⟩

/-- An operator that intertwines a locally normal family with the identity on the bounded arcs
intertwines them on all proper arcs. -/
private theorem intertwines_of_isBounded {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π)
    {S : K →L[ℂ] H} (hS : ∀ J : ProperArc, J.IsBounded →
      ∀ a ∈ A.algebras J, S ∘L π J a = a ∘L S) (J : ProperArc) :
    ∀ a ∈ A.algebras J, S ∘L π J a = a ∘L S := by
  have key (J : ProperArc) (G : Set ProperArc) (hG : ∀ K ∈ G, K ≤ J)
      (hgen : (A.algebras J : Set (H →L[ℂ] H)) =
        centralizer (centralizer (⋃ K ∈ G, (A.algebras K : Set (H →L[ℂ] H)))))
      (h : ∀ K ∈ G, ∀ a ∈ A.algebras K, S ∘L π K a = a ∘L S) :
      ∀ a ∈ A.algebras J, S ∘L π J a = a ∘L S :=
    (hπ.rep J trivial).intertwines_of_generating (CircleNet.isLocallyNormalRep_id A {J}) hG hgen
      fun K hK a ha ↦ by
        rw [← hπ.compatible K trivial J trivial (hG K hK) a ha]
        exact h K hK a ha
  -- first the arcs that miss `∞`, by inner continuity, then all arcs, by strong additivity
  refine key J {K | K ≤ J ∧ Disjoint (K : Set (OnePoint ℝ)) {OnePoint.infty}} (fun K hK ↦ hK.1)
    ?_ fun K hK ↦ key K {L | L.CompactlyInside K} (fun L hL ↦ subset_closure.trans hL) (hin K)
      fun L hL ↦ hS L fun h ↦ disjoint_singleton_right.mp hK.2 (hL h)
  refine (hadd.generated_off_finite J (finite_singleton OnePoint.infty)).trans ?_
  rw [iUnion_subtype]
  rfl

/-! ### The outputs -/

/-- For two bounded arcs with disjoint closures there is only one normal conditional expectation of
the dual algebra onto the algebra of the two arcs. `module: majorana-index-four.unique` -/
theorem eqOn_expectation_twoArcDual_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E)
    (hE' : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E') :
    EqOn E E' (A.twoArcDual I₁ I₂) := by
  obtain ⟨hsep, hirr, s, hs, hss⟩ := irreducible_and_exists_isometries hc hj hA I₁ I₂
  obtain ⟨E₀, hE₀, hb⟩ := exists_isNormalExpectation_twoArcDual hc hj hA h₁ h₂ h₁₂
  obtain ⟨m, hm⟩ := hE₀.exists_basis (by norm_num) hb hs hss
  exact (hE₀.eqOn_of_basis hm hirr hE).trans (hE₀.eqOn_of_basis hm hirr hE').symm

/-- **The best constant is one quarter.** For any two bounded arcs with disjoint closures `1/4` is
the best constant `t` such that a normal conditional expectation `E` of the dual algebra onto the
algebra of the two arcs satisfies `t x ≤ E x` for all `x ≥ 0`. `module: majorana-index-four.best` -/
theorem isGreatest_inv_four_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    IsGreatest {t : ℝ | ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E ∧
        ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → t • x ≤ E x} 4⁻¹ := by
  refine ⟨exists_isNormalExpectation_twoArcDual hc hj hA h₁ h₂ h₁₂, ?_⟩
  rintro t ⟨E, hE, hb⟩
  obtain ⟨hsep, hirr, s, hs, hss⟩ := irreducible_and_exists_isometries hc hj hA I₁ I₂
  obtain ⟨I₃, I₄, -, hG, h₃₄, hdual⟩ := exists_gaps_twoArcDual hc hj hA h₁ h₂ h₁₂
  obtain ⟨R, hR, hR₁, hR₂⟩ := exists_separating_isometry h₁₂
  obtain ⟨R', hR', hR₃, hR₄⟩ := exists_separating_isometry h₃₄
  -- an arc of the pair and a gap are disjoint
  have hd : Disjoint ((I₁ : Set (OnePoint ℝ)) ∪ I₂) ((I₃ : Set (OnePoint ℝ)) ∪ I₄) :=
    hG ▸ disjoint_compl_right.mono_left subset_closure
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right] at hd
  refine hE.le_inv_four_of_evenAlgebra hc hj
    (V₁ := majoranaSpace (I₁ : Set (OnePoint ℝ))) (V₂ := majoranaSpace (I₂ : Set (OnePoint ℝ)))
    (V₃ := majoranaSpace (I₃ : Set (OnePoint ℝ))) (V₄ := majoranaSpace (I₄ : Set (OnePoint ℝ)))
    ?_ (exists_norm_eq_one I₁) (exists_norm_eq_one I₂) (exists_norm_eq_one I₃)
    (exists_norm_eq_one I₄) (ell2Basis ℕ) R hR hR₁ hR₂ R' hR' hR₃ hR₄ ?_ ?_ hirr hs hss hb
  · rintro f (hf | hf) g (hg | hg)
    exacts [re_inner_eq_zero_of_disjoint hd.1.1 hf hg, re_inner_eq_zero_of_disjoint hd.1.2 hf hg,
      re_inner_eq_zero_of_disjoint hd.2.1 hf hg, re_inner_eq_zero_of_disjoint hd.2.2 hf hg]
  · rw [CircleNet.coe_twoArcAlgebra, hA, hA]
  · ext x
    rw [SetLike.mem_coe, hdual, hA, hA, mem_centralizer_iff]
    exact ⟨fun h a ha ↦ ha.elim (fun ha ↦ (h.1 a ha).eq) fun ha ↦ (h.2 a ha).eq,
      fun h ↦ ⟨fun a ha ↦ h a (.inl ha), fun a ha ↦ h a (.inr ha)⟩⟩

/-- At most four transportable endomorphisms of the even part of the real free fermion are pairwise
disjoint. This is a bound, and that there are four is not claimed.
`module: majorana-index-four.card` -/
theorem finite_and_card_le_four_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {ι : Type*} {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) : Finite ι ∧ Nat.card ι ≤ 4 := by
  obtain ⟨B, R, hBA, hR, hsep⟩ := exists_covariant_net hc hj hA
  have hB (I : ProperArc) := (congrArg (· I) hBA).trans (hA I)
  have h₀₁ : (0 : ℝ) < 1 := one_pos
  have h₂₃ : (2 : ℝ) < 3 := by norm_num
  have hcl : Disjoint (closure (ProperArc.ofIoo 0 1 h₀₁ : Set (OnePoint ℝ)))
      (closure (ProperArc.ofIoo 2 3 h₂₃ : Set (OnePoint ℝ))) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo h₀₁,
      ProperArc.closure_image_coe_Ioo h₂₃, disjoint_image_iff OnePoint.coe_injective,
      disjoint_left]
    exact fun x hx hx' ↦ by linarith [hx.2, hx'.1]
  have hb₁ := ProperArc.isBounded_ofIoo _ _ h₀₁
  have hb₂ := ProperArc.isBounded_ofIoo _ _ h₂₃
  obtain ⟨E, hE, hb⟩ := exists_isNormalExpectation_twoArcDual hc hj hB hb₁ hb₂ hcl
  obtain ⟨hfin, h⟩ := CircleNet.finite_and_card_mul_le_one hR (isHaagDual_of_algebras_eq hc hj hB)
    (isStronglyAdditive_of_algebras_eq hc hj hB)
    (hasSplitProperty_of_evenAlgebra_majoranaSpace hc hj hB) hb₁ hb₂ hcl hE (by norm_num) hb
    (fun i ↦ isTransportable_congr hBA.symm (hρ i)) fun i j hij T hT ↦ hd hij T (hBA ▸ hT)
  refine ⟨hfin, ?_⟩
  rw [mul_inv_le_iff₀ (by norm_num), one_mul] at h
  exact_mod_cast h

/-- Every bounded arc carries a transportable endomorphism that is localised in it and disjoint from
the identity. It is a copy of the odd part. `module: majorana-index-four.odd` -/
theorem exists_areDisjoint_id_majorana (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I : ProperArc} (hI : I.IsBounded) :
    ∃ ρ : (H →L[ℂ] H) → (H →L[ℂ] H), A.IsLocalisedIn ρ I ∧ A.IsTransportable ρ ∧
      A.AreDisjoint id ρ := by
  obtain ⟨B, X₀, π, U, X, hB, hB', -, hπ, -, -, hT⟩ := exists_isCovariantSector_vacuum_majoranaOdd
    hc hj (j₁ := (LinearMap.range j.toLinearMap)ᗮ.subtypeₗᵢ) (Submodule.range_subtype _)
  have hBA : B.toCircleNet.algebras = A.algebras :=
    OrderHom.ext _ _ (funext fun I ↦ (hB I).trans (hA I).symm)
  obtain ⟨ρ, V, hρ, hρt, hV⟩ := hπ.family.exists_localised hB'.haag hB'.additive hπ.localisable I hI
  have h : B.toCircleNet.AreDisjoint id ρ := by
    refine CircleNet.AreDisjoint.symm (fun T hTρ ↦ ?_) hρ.rep
      (CircleNet.isLocallyNormalRep_id _ _)
    -- the intertwiner `T V` of the odd part with the identity vanishes
    have hS : T ∘L V.toContinuousLinearEquiv.toContinuousLinearMap = 0 :=
      hT _ (intertwines_of_isBounded hB'.additive (hB'.additive.isInnerContinuous hB'.rotation)
        hπ.family fun J hJ a ha ↦ ContinuousLinearMap.ext fun ξ ↦
          (congrArg T (hV J hJ a ha ξ)).trans congr($(hTρ J hJ a ha) (V ξ)))
    ext ξ
    simpa using congr($hS (V.symm ξ))
  exact ⟨ρ, isLocalisedIn_congr hBA hρ, isTransportable_congr hBA hρt,
    fun T hT ↦ h T (hBA ▸ hT)⟩

end CftAnyons
