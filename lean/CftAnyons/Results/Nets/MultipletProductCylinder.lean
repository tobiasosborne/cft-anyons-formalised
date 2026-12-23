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
public import CftAnyons.Defs.MajoranaMultipletSpace
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TensorCylinderNet
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.LocalisedEvenNet
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MultipletCompletelyRational
import CftAnyons.Results.Nets.ProductCylinderNet

/-! # Different numbers of real free fermions on the two light rays

Let `ι` and `κ` be finite nonempty sets. The even part of `|ι|` real free fermions is a net on the
circle, and so is the even part of `|κ|` real free fermions. Their tensor product, with one of the
nets on each light ray, is a net on the cylinder that satisfies every hypothesis of the full case of
the uniform inverse theorem. So its time-zero net has the lattice clauses. The two numbers are
arbitrary and need not be equal.

It is the tensor product of two chiral halves. The parities of the two halves are separate: both
halves are even. It is not a net of local fermions on the cylinder and not a larger net that
contains the products of an odd field of one half with an odd field of the other. Nothing is said
on its sectors.

## Main results

* `CategoryTheory.Center.exists_hasLatticeClauses_multiplet_tensor`: the common vacuum theorem for
  the tensor product of the even parts of `|ι|` and `|κ|` real free fermions.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped CftAnyons

universe v u w

namespace CategoryTheory.Center

/-- The one-particle space of at least one real fermion is not zero. -/
private theorem nontrivial_multiplet (ι : Type) [Finite ι] [Nonempty ι] :
    Nontrivial (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨e, -⟩ := exists_hilbertBasis_multiplet ι
  exact ⟨_, _, e.orthonormal.ne_zero (0, Classical.arbitrary ι)⟩

/-- **The common vacuum theorem for the tensor product of the even parts of `|ι|` and `|κ|` real
free fermions.** Let `A` be the net of the even part for `ι` with its heat `X`, and `A'` that for
`κ` with its heat `X'`. The net on the cylinder with `A` on the left light ray and `A'` on the right
one satisfies the hypotheses of the full case of `uniformInverse_completelyRational` with the heat
`X ⊗ X'`: the time evolution is `L₀ + L̄₀`, the rotation of the time-zero circle is `L₀ - L̄₀`. Its
algebras are not commutative, and both light rays act: the algebra of one double cone lies in that
of another only if both of its arcs lie in those of the other. So its time-zero net has the lattice
clauses on every unit site of every unitary fusion category.

The category has no relation to the net, as for `exists_hasLatticeClauses_multiplet`, and nothing is
said on the sectors of the net. `module: multiplet-product-cylinder.realised` -/
theorem exists_hasLatticeClauses_multiplet_tensor (ι κ : Type) [Fintype ι]
    [Nonempty ι] [Fintype κ] [Nonempty κ]
    {F F' H K : Type w} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
    {c' : (PiLp 2 fun _ : κ ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'}
    (hc : IsFockRep c Ω) (hc' : IsFockRep c' Ω')
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j' : K →ₗᵢ[ℂ] F'} (hj' : IsEvenPart c' Ω' j') :
    ∃ (A : LocalMobiusNet H) (X : H →L[ℂ] H) (A' : LocalMobiusNet K) (X' : K →L[ℂ] K)
      (B : CylinderNet (H ⊗̂ K)) (Rot : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)),
      (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
      j A.vacuum = Ω ∧
      (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) ∧
      (∀ I : ProperArc, A'.algebras I = evenAlgebra c' j' (majoranaMultipletSpace κ I)) ∧
      j' A'.vacuum = Ω' ∧
      (∀ t : ℝ, (A'.U (mobiusRot t) : K →L[ℂ] K) = stripUnitary X' t) ∧
      B = A.toCircleNet.tensorCylinderNet A'.toCircleNet ∧
      (∀ x : ℝ, (Rot x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map
        (A.U (mobiusRot (2 * Real.pi * x)) : H →L[ℂ] H)
        (A'.U (mobiusRot (2 * Real.pi * -x)) : K →L[ℂ] K)) ∧
      IsCompletelyRationalVacuumNet B.timeZeroNet Rot (HilbertTensor.map X X') ∧
      B.IsMobiusCovariant ∧ B.IsTimeCovariant (stripUnitary (HilbertTensor.map X X')) ∧
      (∀ O : DoubleCone, ∃ a ∈ B.algebras O, ∃ b ∈ B.algebras O, ¬ Commute a b) ∧
      (∀ O O' : DoubleCone, B.algebras O ≤ B.algebras O' →
        O.leftArc ≤ O'.leftArc ∧ O.rightArc ≤ O'.rightArc) ∧
      ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [DaggerCategory C] [IsUnitaryFusionCategory C] (u : UnitSite C),
        ∃ (D' : (Center.isUnitary C).FullSubcategory)
          (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard C _ _ _ _ _ P),
          IsCentralPairing u.unitaryObj D' ∧
            HasLatticeClauses u.unitaryObj.obj.1 D'.obj.1 B.timeZeroNet Rot
              (HilbertTensor.map X X') := by
  classical
  obtain ⟨A, X, -, hA, hΩ, -, -, -, -, hX, ht, -, -⟩ :=
    exists_isCompletelyRationalVacuumNet_multiplet ι hc hj
  obtain ⟨A', X', -, hA', hΩ', -, -, -, -, hX', ht', -, -⟩ :=
    exists_isCompletelyRationalVacuumNet_multiplet κ hc' hj'
  have := nontrivial_multiplet ι
  have := nontrivial_multiplet κ
  have hn (I : ProperArc) : ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b :=
    hA I ▸ (isFermionicLocalisation_majoranaMultipletSpace ι).exists_not_commute hc hj I
  have hn' (I : ProperArc) : ∃ a ∈ A'.algebras I, ∃ b ∈ A'.algebras I, ¬ Commute a b :=
    hA' I ▸ (isFermionicLocalisation_majoranaMultipletSpace κ).exists_not_commute hc' hj' I
  let Rot : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K) := fun x ↦ ⟨_, HilbertTensor.map_mem_unitary
    (A.U (mobiusRot (2 * Real.pi * x))).2 (A'.U (mobiusRot (2 * Real.pi * -x))).2⟩
  have h := LocalMobiusNet.tensorCylinderNet_hypotheses hX ht hX' ht' (Rot := Rot) fun _ ↦ rfl
  refine ⟨A, X, A', X', _, Rot, hA, hΩ, ht, hA', hΩ', ht', rfl, fun _ ↦ rfl, h.1, h.2.1, h.2.2,
    fun O ↦ ?_, fun O O' ↦ LocalMobiusNet.arcs_le_of_tensorCylinderNet_algebras_le hn hn',
    fun u ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hn O.leftArc
    refine ⟨_, map_one_right_mem_vonNeumannTensor _ ha, _, map_one_right_mem_vonNeumannTensor _ hb,
      fun h ↦ hab (sub_eq_zero.mp ?_)⟩
    have h' : HilbertTensor.map (a * b - b * a) (1 : K →L[ℂ] K) = 0 := by
      refine HilbertTensor.ext_tmul fun x y ↦ ?_
      have := DFunLike.congr_fun h.eq (HilbertTensor.tmul x y)
      simpa [sub_eq_zero] using this
    have hne : (1 : K →L[ℂ] K) ≠ 0 := fun h₀ ↦ by
      have := DFunLike.congr_fun h₀ A'.vacuum
      simpa [show A'.vacuum = 0 by simpa using this] using A'.vacuum_norm
    exact (HilbertTensor.map_eq_zero_iff.mp h').resolve_right hne
  · obtain ⟨D', P, hP, hD, -, h'⟩ := uniformInverse_completelyRational u
    exact ⟨D', P, hP, hD, (h' _ Rot _ h.1 h.2.1 h.2.2).1⟩

end CategoryTheory.Center
