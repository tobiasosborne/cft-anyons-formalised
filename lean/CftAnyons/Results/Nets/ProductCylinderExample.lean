/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LatticeClauses
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TensorCylinderNet
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.MajoranaCompletelyRational
import CftAnyons.Results.Nets.ProductCylinderNet

/-! # The tensor product of two chiral halves of the real free fermion

The even part of the real free fermion is a local Möbius-covariant net. Two copies of it, one for
each light ray, give a net on the cylinder that satisfies every hypothesis of the full case of the
uniform inverse theorem. So its time-zero net has the lattice clauses.

This is the tensor product of two chiral halves, each the even part of the real free fermion. It is
not the diagonal (modular invariant) theory of the two halves, not the critical Ising model and not
the local fermion theory on the cylinder. Nothing is said on its sectors.

## Main results

* `CftAnyons.exists_full_example`: a net on the cylinder on which both light rays act, with
  non-commutative algebras, that satisfies the hypotheses of the full case.
* `CategoryTheory.Center.exists_hasLatticeClauses_majorana_tensor`: the common vacuum theorem for
  the tensor product of the two chiral halves.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

/-- There is a net on the cylinder that satisfies the hypotheses of the uniform inverse theorem in
the full case, whose algebras are not commutative, and on which both light rays act: the algebra of
one double cone lies in the algebra of another only if both of its arcs lie in those of the other.
The proof takes the tensor product of two chiral halves, each the even part of the real free
fermion. `module: product-cylinder-example.example` -/
theorem exists_full_example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
      IsCompletelyRationalVacuumNet A.timeZeroNet Rot X ∧ A.IsMobiusCovariant ∧
        A.IsTimeCovariant (stripUnitary X) ∧
        (∀ O : DoubleCone, ∃ a ∈ A.algebras O, ∃ b ∈ A.algebras O, ¬ Commute a b) ∧
        ∀ O O' : DoubleCone, A.algebras O ≤ A.algebras O' →
          O.leftArc ≤ O'.leftArc ∧ O.rightArc ≤ O'.rightArc := by
  obtain ⟨H, _, _, _, A, X, hA, hX, -, -, hc⟩ := exists_chiral_example
  have h := LocalMobiusNet.tensorCylinderNet_hypotheses hA hX hA hX
    (Rot := fun x ↦ ⟨_, HilbertTensor.map_mem_unitary (A.U (mobiusRot (2 * Real.pi * x))).2
      (A.U (mobiusRot (2 * Real.pi * -x))).2⟩) fun _ ↦ rfl
  refine ⟨_, _, _, _, A.toCircleNet.tensorCylinderNet A.toCircleNet, _, _, h.1, h.2.1, h.2.2,
    fun O ↦ ?_, fun O O' ↦ LocalMobiusNet.arcs_le_of_tensorCylinderNet_algebras_le hc hc⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hc O.leftArc
  refine ⟨_, map_one_right_mem_vonNeumannTensor _ ha, _, map_one_right_mem_vonNeumannTensor _ hb,
    fun h ↦ hab (sub_eq_zero.mp ?_)⟩
  have h' : HilbertTensor.map (a * b - b * a) (1 : H →L[ℂ] H) = 0 := by
    refine HilbertTensor.ext_tmul fun x y ↦ ?_
    have := DFunLike.congr_fun h.eq (HilbertTensor.tmul x y)
    simpa [sub_eq_zero] using this
  have hne : (1 : H →L[ℂ] H) ≠ 0 := fun h₀ ↦ by
    have := DFunLike.congr_fun h₀ A.vacuum
    simpa [show A.vacuum = 0 by simpa using this] using A.vacuum_norm
  exact (HilbertTensor.map_eq_zero_iff.mp h').resolve_right hne

end CftAnyons

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

universe v u w

namespace CategoryTheory.Center

/-- **The common vacuum theorem for the tensor product of two chiral halves, each the even part of
the real free fermion.** Let `A` be the net of the even part and `X` its heat. The net on the
cylinder with one copy of `A` on each light ray satisfies the hypotheses of the full case of
`uniformInverse_completelyRational` with the heat `X ⊗ X`: the time evolution is `L₀ + L̄₀`, the
rotation of the time-zero circle is `L₀ - L̄₀`. So its time-zero net has the lattice clauses on
every unit site of every unitary fusion category. The full case also says that the time-zero net
and the time evolution generate the algebras of the double cones. That conclusion is not repeated
here.

The category has no relation to the net, as for `exists_hasLatticeClauses_majorana`, and nothing is
said on the sectors of the net. It is the tensor product of the two halves, not the diagonal
(modular invariant) theory, not the critical Ising model and not the local fermion theory on the
cylinder. `module: product-cylinder-example.realised` -/
theorem exists_hasLatticeClauses_majorana_tensor {F H : Type w} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H) (B : CylinderNet (H ⊗̂ H))
      (Rot : ℝ → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H)),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      j A.vacuum = Ω ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      B = A.toCircleNet.tensorCylinderNet A.toCircleNet ∧
      (∀ x : ℝ, (Rot x : H ⊗̂ H →L[ℂ] H ⊗̂ H) = HilbertTensor.map
        (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H)
        (A.U (mobiusRot (2 * Real.pi * -x)) : H →L[ℂ] H)) ∧
      IsCompletelyRationalVacuumNet B.timeZeroNet Rot (HilbertTensor.map X X) ∧
      B.IsMobiusCovariant ∧ B.IsTimeCovariant (stripUnitary (HilbertTensor.map X X)) ∧
      ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C),
        ∃ (D' : (Center.isUnitary C).FullSubcategory)
          (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
          IsCentralPairing u.unitaryObj D' ∧
            HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 B.timeZeroNet Rot
              (HilbertTensor.map X X) := by
  obtain ⟨A, X, hA, hΩ, -, hX, ht, -, -⟩ := exists_isCompletelyRationalVacuumNet_majorana hc hj
  let Rot : ℝ → unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) := fun x ↦ ⟨_, HilbertTensor.map_mem_unitary
    (A.U (mobiusRot (2 * Real.pi * x))).2 (A.U (mobiusRot (2 * Real.pi * -x))).2⟩
  have h := LocalMobiusNet.tensorCylinderNet_hypotheses hX ht hX ht (Rot := Rot) fun _ ↦ rfl
  refine ⟨A, X, _, Rot, hA, hΩ, ht, rfl, fun _ ↦ rfl, h.1, h.2.1, h.2.2, fun u ↦ ?_⟩
  obtain ⟨D', P, hP, hD, -, h'⟩ := uniformInverse_completelyRational u
  exact ⟨D', P, hP, hD, (h' _ Rot _ h.1 h.2.1 h.2.2).1⟩

end CategoryTheory.Center
