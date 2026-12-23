module

public import CftAnyons.Results.Fusion.FixedPointNet
public import CftAnyons.Results.Nets.MajoranaCompletelyRational

/-!
# G10: draft of the module `orthogonal-fixed-points`

Not part of the library. The theorem of G10 is in `Results/Fusion/FixedPointNet.lean`. Two declarations stand in for the
branch of *multiplet* and disappear when it is on main: `majoranaMultipletSpace` (here only its defining property) and
`exists_orthogonal_symmetries_multiplet` (`multiplet-symmetries.exists`, accepted on paper, proof open in Lean).
-/

@[expose] public section

universe w

namespace CftAnyons

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Stand-in for `db: majorana-multiplet-space`. -/
theorem exists_majoranaMultipletSpace (ι : Type) [Fintype ι] :
    ∃ V : Set (OnePoint ℝ) → ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ S x, x ∈ V S ↔ ∀ i, x i ∈ majoranaSpace S := by
  sorry

/-- Stand-in for `db: majorana-multiplet-space`. -/
noncomputable def majoranaMultipletSpace (ι : Type) [Fintype ι] :
    Set (OnePoint ℝ) → ClosedSubmodule ℝ (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) :=
  (exists_majoranaMultipletSpace ι).choose

/-- Stand-in for `module: multiplet-symmetries.exists` (*multiplet*). -/
theorem exists_orthogonal_symmetries_multiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H))),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧ j A.vacuum = Ω ∧
      A.HasUniqueVacuum ∧ A.IsCompletelyRational ∧ HasTraceClassRotationHeat A.U ∧
      A.toCircleNet.IsHaagDual ∧ (∀ I, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) ∧
      Finite G ∧ A.IsSymmetryGroup G ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      A.IsDiffeomorphismCovariantWith G := by
  sorry

/-- Derived: for every finite group `O` of orthogonal matrices, the part of the even net of the real
fermions indexed by `ι` that is invariant under `O` is a conformal net with all hypotheses of the
uniform inverse theorem, and its arc algebras are not commutative. -/
theorem exists_orthogonal_fixedPoint_example (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H)))
      (K : Submodule ℂ H) (_ : CompleteSpace K) (B : LocalMobiusNet K),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      IsFixedPointNet A G K.subtypeₗᵢ B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b := by
  obtain ⟨A, G, hA, -, hvac, hrat, htr, hhaag, hns, hfin, hG, hmem, hdiff⟩ :=
    exists_orthogonal_symmetries_multiplet ι hc hj O
  let K : Submodule ℂ H := ⨅ u : G, LinearMap.eqLocus ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H).toLinearMap
    LinearMap.id
  have hK : (K : Set H) = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ} := by
    ext ξ
    simp [K, LinearMap.mem_eqLocus]
  have hcl : IsClosed (K : Set H) := by
    rw [hK, Set.ofPred_forall]
    refine isClosed_iInter fun u ↦ ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ ↦ isClosed_eq (u : H →L[ℂ] H).continuous continuous_id
  have : CompleteSpace K := hcl.completeSpace_coe
  obtain ⟨B, hB, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hG.exists_isFixedPointNet_isCompletelyRational hvac hrat htr hhaag hdiff (j := K.subtypeₗᵢ)
      (by rw [← hK]; simp)
  refine ⟨A, G, K, this, B, hA, hmem, hB, h₁, h₂, h₃, h₄, h₅, h₆ fun h1 ↦ ?_⟩
  -- on a line every operator is a scalar
  obtain ⟨a, -, ha⟩ := hns (Classical.arbitrary ProperArc)
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨z, hz⟩ := hv (a v)
  refine ha z (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨t, rfl⟩ := hv w
  simp [← hz]

end CftAnyons
