/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.RotationWeightSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
import CftAnyons.Results.Fusion.FixedPointNet
import CftAnyons.Results.Nets.MultipletSymmetries

/-!
# Fixed points of a finite group of orthogonal matrices in the even net of n real free fermions

Module `orthogonal-fixed-points`. A finite group of real orthogonal matrices mixes the components of
the real free fermions indexed by a finite set `ι`. It acts on the net of the even part by a finite
group `G` of symmetries, and the diffeomorphisms have implementers that commute with `G` up to
phases (`multiplet-symmetries`). So the theorem on fixed points of a finite group applies: the net
of fixed points is a completely rational local conformal net with trace-class heat, Haag dual on the
circle, and its arc algebras are not commutative.

The matrices `M` and `-M` give the same member of `G`, so `G` can be smaller. Nothing is said on the sectors of the net of
fixed points, on its index or on a known model for it.

## Main result

* `CftAnyons.exists_orthogonal_fixedPointNet`: the net, the group and the net of fixed points.
-/

@[expose] public section

universe w

namespace CftAnyons

/-- **Fixed points of a finite group of orthogonal matrices.** Let `A` be the net of the even part
of the real free fermions indexed by `ι`, and `O` a finite group of real orthogonal matrices. It
acts on `A` by the finite group `G` of the restrictions of the second quantisations. The net of fixed
points of `G` in `A`, on the space `K` of the vectors invariant under `G`, has a unique vacuum, is
diffeomorphism covariant, completely rational and Haag dual on the circle, and its rotations have
trace-class heat. Its arc algebras are not commutative. `module: orthogonal-fixed-points.exists` -/
theorem exists_orthogonal_fixedPointNet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (O : Subgroup (Matrix.orthogonalGroup ι ℝ)) [Finite O] :
    ∃ (A : LocalMobiusNet H) (G : Subgroup (unitary (H →L[ℂ] H)))
      (K : Submodule ℂ H) (_ : CompleteSpace K) (B : LocalMobiusNet K),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      j A.vacuum = Ω ∧ Finite G ∧ A.IsSymmetryGroup G ∧
      (∀ u : unitary (H →L[ℂ] H), u ∈ G ↔ ∃ M ∈ O, ∃ W : F →L[ℂ] F, W Ω = Ω ∧
        (∀ f f' : PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2,
          (∀ i, f' i = ∑ k, (M.val i k : ℂ) • f k) → W * c f = c f' * W) ∧
        ∀ x, j ((u : H →L[ℂ] H) x) = W (j x)) ∧
      IsFixedPointNet A G K.subtypeₗᵢ B ∧
      B.HasUniqueVacuum ∧ B.IsDiffeomorphismCovariant ∧ B.IsCompletelyRational ∧
      HasTraceClassRotationHeat B.U ∧ B.toCircleNet.IsHaagDual ∧
      ∀ I : ProperArc, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b := by
  obtain ⟨A, G, hA, hΩ, hvac, hrat, htr, hhaag, hns, hfin, hG, hmem, hdiff⟩ :=
    exists_orthogonal_symmetries_multiplet ι hc hj O
  -- the space of the invariant vectors is closed
  let K : Submodule ℂ H :=
    ⨅ u : G, LinearMap.eqLocus ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H).toLinearMap LinearMap.id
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
  refine ⟨A, G, K, this, B, hA, hΩ, hfin, hG, hmem, hB, h₁, h₂, h₃, h₄, h₅, h₆ fun h1 ↦ ?_⟩
  -- on a line every operator is a scalar
  obtain ⟨a, -, ha⟩ := hns (Classical.arbitrary ProperArc)
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h1
  obtain ⟨z, hz⟩ := hv (a v)
  refine ha z (ContinuousLinearMap.ext fun w ↦ ?_)
  obtain ⟨t, rfl⟩ := hv w
  simp [← hz]

end CftAnyons
