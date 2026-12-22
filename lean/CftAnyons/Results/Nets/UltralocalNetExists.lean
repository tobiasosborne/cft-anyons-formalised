/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UltralocalNet
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.ExponentialAlgebraRules
import CftAnyons.Results.Nets.ExponentialVectors

/-!
# The ultralocal net exists

Every exponential map on `L²(ℝ/ℤ)` gives an ultralocal net. It is Haag dual, strongly additive and
irreducible, its arc algebras are not commutative, and the translations of the turn implement its
rotations. It is not a conformal field theory: the arc algebras are of type I, and the generator of
the rotations has both signs.
-/

@[expose] public section

open Set

namespace CftAnyons

/-- If `Q + R - Q * R` is a projection for projections `Q` and `R`, they commute. -/
private theorem commute_of_eq_add_sub_mul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P Q R : K →L[ℂ] K} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hR : IsStarProjection R) (h : P = Q + R - Q * R) :
    Commute Q R := by
  rw [IsSelfAdjoint.commute_iff hQ.isSelfAdjoint hR.isSelfAdjoint,
    show Q * R = Q + R - P by rw [h]; abel]
  exact (hQ.isSelfAdjoint.add hR.isSelfAdjoint).sub hP.isSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : TurnL2 → H}

/-- Every exponential map on the square integrable functions of the turn has an ultralocal net.
`module: ultralocal-net-exists.exists` -/
theorem IsExponential.exists_isUltralocalNet (he : IsExponential e) :
    ∃ A : CircleNet H, IsUltralocalNet e A := by
  have hp := isStarProjection_arcProjection
  refine ⟨{ algebras := ⟨fun I ↦ expAlgebra e (arcProjection I), fun I J h ↦
              he.expAlgebra_mono (hp I) (hp J) (arcProjection_mul_of_le h)⟩
            locality := fun {I J} hIJ a ha b hb ↦ ?_
            vacuum := e 0
            vacuum_norm := he.norm_zero }, he, fun _ ↦ rfl, rfl⟩
  have h₁ : (1 - arcProjection J) * arcProjection I = arcProjection I := by
    rw [sub_mul, one_mul, arcProjection_mul_of_disjoint hIJ.symm, sub_zero]
  have h₂ := he.expAlgebra_mono (hp I) (hp J).one_sub h₁ ha
  rw [← he.commutant_expAlgebra (hp J)] at h₂
  exact (VonNeumannAlgebra.mem_commutant_iff.mp h₂ b hb).symm

namespace IsUltralocalNet

variable {A : CircleNet H}

/-- The ultralocal net is Haag dual. `module: ultralocal-net-exists.haag` -/
theorem isHaagDual (h : IsUltralocalNet e A) : A.IsHaagDual := fun I ↦ by
  rw [h.algebras_eq, h.algebras_eq, arcProjection_compl,
    h.isExponential.commutant_expAlgebra (isStarProjection_arcProjection I)]

/-- The ultralocal net is strongly additive. `module: ultralocal-net-exists.additive` -/
theorem isStronglyAdditive (h : IsUltralocalNet e A) : A.IsStronglyAdditive := by
  intro I I₁ I₂ p _ hI
  have hp := isStarProjection_arcProjection
  have hd := arcProjection_of_diff_singleton hI
  have hc := commute_of_eq_add_sub_mul (hp I) (hp I₁) (hp I₂) hd
  -- The part of the second arc outside the first.
  have hQ : IsStarProjection ((1 - arcProjection I₁) * arcProjection I₂) :=
    (hp I₁).one_sub.mul (hp I₂) ((Commute.one_left _).sub_left hc)
  have h₀ : arcProjection I₁ * ((1 - arcProjection I₁) * arcProjection I₂) = 0 := by
    rw [← mul_assoc, (hp I₁).mul_one_sub_self, zero_mul]
  have h₂ : arcProjection I₂ * ((1 - arcProjection I₁) * arcProjection I₂) =
      (1 - arcProjection I₁) * arcProjection I₂ := by
    rw [← mul_assoc, ← ((Commute.one_left _).sub_left hc).eq, mul_assoc,
      (hp I₂).isIdempotentElem.eq]
  have hs : arcProjection I =
      arcProjection I₁ + (1 - arcProjection I₁) * arcProjection I₂ := by
    rw [hd, sub_mul, one_mul, add_sub_assoc]
  have hU : (I₁ : Set (OnePoint ℝ)) ∪ I₂ ⊆ I := hI ▸ sdiff_subset
  apply subset_antisymm
  · rw [h.algebras_eq I, hs, h.isExponential.expAlgebra_add (hp I₁) hQ h₀, h.algebras_eq I₁,
      h.algebras_eq I₂]
    exact centralizer_subset (centralizer_subset
      (union_subset_union_right _ (h.isExponential.expAlgebra_mono hQ (hp I₂) h₂)))
  · rw [← (A.algebras I).centralizer_centralizer]
    exact centralizer_subset (centralizer_subset
      (union_subset (A.algebras.monotone (subset_union_left.trans hU))
        (A.algebras.monotone (subset_union_right.trans hU))))

/-- The ultralocal net is irreducible. `module: ultralocal-net-exists.irreducible` -/
theorem isIrreducible (h : IsUltralocalNet e A) : A.IsIrreducible := by
  let I := ProperArc.positiveHalfLine
  rw [CircleNet.IsIrreducible,
    ← h.isExponential.centralizer_union (isStarProjection_arcProjection I), ← arcProjection_compl,
    ← h.algebras_eq, ← h.algebras_eq]
  exact centralizer_subset (union_subset
    (subset_iUnion (fun J ↦ (A.algebras J : Set (H →L[ℂ] H))) I)
    (subset_iUnion (fun J ↦ (A.algebras J : Set (H →L[ℂ] H))) I.compl))

/-- No arc algebra of the ultralocal net is commutative.
`module: ultralocal-net-exists.noncommutative` -/
theorem exists_not_commute (h : IsUltralocalNet e A) (I : ProperArc) :
    ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b := by
  rw [h.algebras_eq]
  exact h.isExponential.exists_not_commute (isStarProjection_arcProjection I)
    (arcProjection_ne_zero I)

/-- A unitary of the functions of the turn that moves one arc projection to another one moves the
algebras of the arcs. -/
private theorem image_algebras (h : IsUltralocalNet e A) {I J : ProperArc}
    {v : unitary (TurnL2 →L[ℂ] TurnL2)} {V : unitary (H →L[ℂ] H)}
    (hV : ∀ f, (V : H →L[ℂ] H) (e f) = e ((v : TurnL2 →L[ℂ] TurnL2) f))
    (hv : (v : TurnL2 →L[ℂ] TurnL2) * arcProjection I * star (v : TurnL2 →L[ℂ] TurnL2) =
      arcProjection J) :
    (fun T : H →L[ℂ] H ↦ (V : H →L[ℂ] H) * T * star (V : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) = A.algebras J := by
  rw [h.algebras_eq, h.algebras_eq, image_expAlgebra _ v V hV, hv]

/-- The translations of the turn implement the rotations of the ultralocal net. The generator of
this group has both signs. `module: ultralocal-net-exists.rotations` -/
theorem exists_isRotationCovariant (h : IsUltralocalNet e A)
    {u : ℝ → unitary (TurnL2 →L[ℂ] TurnL2)} (hu : IsTurnTranslation u) :
    ∃ R : ℝ → unitary (H →L[ℂ] H), A.IsRotationCovariant R ∧
      ∀ x f, (R x : H →L[ℂ] H) (e f) = e ((u x : TurnL2 →L[ℂ] TurnL2) f) := by
  obtain ⟨v, hv, h₀, hadd, h₁, hc, hP⟩ := exists_isTurnTranslation
  obtain rfl : u = v := by
    funext x
    apply Subtype.ext
    ext1 f
    exact MeasureTheory.Lp.ext ((hu x f).trans (hv x f).symm)
  obtain ⟨Γ, hΓ, hΓc⟩ := h.isExponential.exists_unitary
  refine ⟨fun x ↦ Γ (u x), ⟨?_, fun x y ↦ ?_, ?_, hΓc u hc, fun x ↦ ?_, fun x I ↦ ?_⟩,
    fun x f ↦ hΓ _ _⟩
  · rw [h₀, map_one]
  · rw [hadd, map_mul]
  · rw [h₁, map_one]
  · rw [h.vacuum_eq, hΓ, map_zero]
  · exact h.image_algebras (hΓ _) (hP x I)

end IsUltralocalNet

end CftAnyons
