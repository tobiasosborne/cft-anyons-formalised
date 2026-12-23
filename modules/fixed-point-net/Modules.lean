module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.RotationWeightSpace
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Results.Nets.TwoArcDualCircle

/-!
# G10: the statements of the modules below `fixed-point-net`. Draft, all proofs open.
-/

@[expose] public section

open Set

namespace CftAnyons

/-! ### General lemmas -/

section general

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

-- fixed-point-commutant.main
theorem commute_fixedPoints_iff {M : VonNeumannAlgebra H} {Ω : H}
    (hΩ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' (M : Set (H →L[ℂ] H))))
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hGΩ : ∀ u ∈ G, (u : H →L[ℂ] H) Ω = Ω)
    (j : K →ₗᵢ[ℂ] H) (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (T : K →L[ℂ] K) :
    (∀ (S : K →L[ℂ] K), ∀ a ∈ M, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) →
      (∀ ξ, j (S ξ) = a (j ξ)) → Commute S T) ↔
    ∃ b ∈ M.commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = b (j ξ) := by
  sorry

-- orthogonal-translates.projection
theorem VonNeumannAlgebra.exists_isStarProjection_norm_mul_conj_lt_one (M : VonNeumannAlgebra H)
    (u : unitary (H →L[ℂ] H))
    (hu : ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    (hne : ∃ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ≠ a) :
    ∃ f ∈ M, IsStarProjection f ∧ f ≠ 0 ∧
      ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1 := by
  sorry

-- orthogonal-translates.correct
theorem VonNeumannAlgebra.exists_orthogonal_translates (M : VonNeumannAlgebra H)
    (G : Subgroup (unitary (H →L[ℂ] H))) [Finite G]
    (hG : ∀ u ∈ G, ∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ M)
    {f : H →L[ℂ] H} (hf : f ∈ M) (hf' : IsStarProjection f)
    (hsmall : ∀ u ∈ G, u ≠ 1 →
      Nat.card G * ‖f * ((u : H →L[ℂ] H) * f * star (u : H →L[ℂ] H))‖ < 1) :
    ∃ ψ ∈ M, star ψ * ψ = f ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  sorry

-- intertwiner-bernstein.main
theorem exists_linearIsometryEquiv_of_isometries (V : H →ₗᵢ[ℂ] K) (W : K →ₗᵢ[ℂ] H) :
    ∃ T : H ≃ₗᵢ[ℂ] K, ∀ (a : H →L[ℂ] H) (b : K →L[ℂ] K),
      (∀ ξ, V (a ξ) = b (V ξ)) → (∀ ξ, V (star a ξ) = star b (V ξ)) →
      (∀ η, W (b η) = a (W η)) → (∀ η, W (star b η) = star a (W η)) →
      ∀ ξ, T (a ξ) = b (T ξ) := by
  sorry

-- dual-expectation.main
theorem hasFiniteIndex_commutant {N M : VonNeumannAlgebra H} (h : N ≤ M) {m : H →L[ℂ] H}
    (hm : m ∈ M) {r : ℝ} (hr : 0 < r) (hmm : m * star m = r • (1 : H →L[ℂ] H))
    (hb : ∀ x ∈ M, ∃ y ∈ N, x * m = m * y ∧ star x * m = m * star y)
    (h1 : ∃ b ∈ N, m * b = 1) :
    HasFiniteIndex M.commutant N.commutant := by
  sorry

-- dual-expectation.trans
theorem HasFiniteIndex.trans {N P M : VonNeumannAlgebra H} (h₁ : HasFiniteIndex N P)
    (h₂ : HasFiniteIndex P M) : HasFiniteIndex N M := by
  sorry

end general

/-! ### Nets -/

section nets

universe w

variable {H K : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
  {B : LocalMobiusNet K}

-- fixed-point-net-exists.exists
theorem LocalMobiusNet.IsSymmetryGroup.exists_isFixedPointNet [Finite G] (hG : A.IsSymmetryGroup G)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) :
    ∃ B : LocalMobiusNet K, IsFixedPointNet A G j B := by
  sorry

-- fixed-point-net-exists.unique
theorem IsFixedPointNet.unique {B' : LocalMobiusNet K} (h : IsFixedPointNet A G j B)
    (h' : IsFixedPointNet A G j B') : B = B' := by
  sorry

-- fixed-point-net-exists.haag
theorem IsFixedPointNet.isHaagDual [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.toCircleNet.IsHaagDual) : B.toCircleNet.IsHaagDual := by
  sorry

-- fixed-point-net-exists.vacuum
theorem IsFixedPointNet.hasUniqueVacuum (h : IsFixedPointNet A G j B) (hA : A.HasUniqueVacuum) :
    B.HasUniqueVacuum := by
  sorry

-- fixed-point-net-exists.heat
theorem IsFixedPointNet.hasTraceClassRotationHeat (h : IsFixedPointNet A G j B)
    (hA : HasTraceClassRotationHeat A.U) : HasTraceClassRotationHeat B.U := by
  sorry

-- fixed-point-diffeos.phase
theorem LocalMobiusNet.IsSymmetryGroup.commute_implementer [Finite G] (hG : A.IsSymmetryGroup G)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A.toCircleNet circleDiffeoGroup U) (hc : IsProjectivelyContinuous U)
    (hz : ∀ u ∈ G, ∀ g, ∃ z : ℂ, ‖z‖ = 1 ∧
      (u : H →L[ℂ] H) * (U g : H →L[ℂ] H) = z • ((U g : H →L[ℂ] H) * (u : H →L[ℂ] H)))
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (g : circleDiffeoGroup) :
    Commute (u : H →L[ℂ] H) (U g : H →L[ℂ] H) := by
  sorry

-- fixed-point-diffeos.covariant
theorem IsFixedPointNet.isDiffeomorphismCovariant [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) (hA : A.IsDiffeomorphismCovariantWith G) :
    B.IsDiffeomorphismCovariant := by
  sorry

-- charged-isometries.exists
theorem LocalMobiusNet.IsSymmetryGroup.exists_charged_isometry [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) (I : ProperArc) :
    ∃ ψ ∈ A.algebras I, star ψ * ψ = 1 ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  sorry

-- charged-isometries.absorb
theorem LocalMobiusNet.IsSymmetryGroup.exists_isometry_to_fixed
    [TopologicalSpace.SeparableSpace H] [Finite G] (hG : A.IsSymmetryGroup G)
    (hs : A.toCircleNet.HasSplitProperty)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (I : ProperArc) :
    ∃ S : H →ₗᵢ[ℂ] K, ∀ b ∈ (A.algebras I).commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ)) := by
  sorry

-- charged-isometries.independent
theorem LocalMobiusNet.IsSymmetryGroup.linearIndependent [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) :
    LinearIndependent ℂ fun u : G ↦ ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  sorry

-- fixed-point-split.main
theorem IsFixedPointNet.hasSplitProperty [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.HasSplitProperty := by
  sorry

-- fixed-point-additive.limit
theorem LocalMobiusNet.exists_mobius_shrink {A : LocalMobiusNet H}
    (hhaag : A.toCircleNet.IsHaagDual) (hadd : A.toCircleNet.IsStronglyAdditive)
    (hs : A.toCircleNet.HasSplitProperty) [TopologicalSpace.SeparableSpace H]
    {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) :
    ∃ m : ℕ → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      (∀ n, m n • I₁ ≤ I₁) ∧ (∀ n, m n • I₂ ≤ I₂) ∧
      ∀ z ∈ A.algebras I, ∀ ξ η : H, Filter.Tendsto
        (fun n ↦ inner ℂ ξ (((A.U (m n) : H →L[ℂ] H) * z * star (A.U (m n) : H →L[ℂ] H)) η))
        Filter.atTop (nhds (inner ℂ A.vacuum (z A.vacuum) * inner ℂ ξ η)) := by
  sorry

-- fixed-point-additive.main
theorem IsFixedPointNet.isStronglyAdditive [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty) :
    B.toCircleNet.IsStronglyAdditive := by
  sorry

-- fixed-point-index.main
theorem IsFixedPointNet.hasFiniteIndex [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    (hB : B.toCircleNet.IsStronglyAdditive) {I₁ I₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hi : HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂) (A.toCircleNet.twoArcDual I₁ I₂)) :
    HasFiniteIndex (B.toCircleNet.twoArcAlgebra I₁ I₂) (B.toCircleNet.twoArcDual I₁ I₂) := by
  sorry

end nets

end CftAnyons
