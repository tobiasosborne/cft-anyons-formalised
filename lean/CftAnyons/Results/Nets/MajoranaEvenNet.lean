/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalMobiusNet
public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.RealOrthonormalDenseSpan
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SpinorMobius

/-!
# The even part of the real free fermion is a local Möbius-covariant net
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

section general

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- For vectors `v 0, v 1, v 2` that are orthonormal for the real part of the inner product the
commutator of the restrictions of `c (v 0) * c (v 1)` and `c (v 1) * c (v 2)` to the even part is
the restriction of `2 * c (v 0) * c (v 2)`, which is not zero. -/
private theorem exists_not_commute_evenAlgebra (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {V : Set h} {v : Fin 3 → h} (hv : ∀ i, v i ∈ V)
    (hvv : ∀ i k, (inner ℂ (v i) (v k)).re = if i = k then 1 else 0) :
    ∃ a ∈ evenAlgebra c j V, ∃ b ∈ evenAlgebra c j V, ¬ Commute a b := by
  have hsq (i : Fin 3) (x : F) : c (v i) (c (v i) x) = x := by
    have hi : ‖v i‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact (hvv i i).trans (ite_eq_left rfl)
    have h := hc.mul_self (v i)
    rw [hi, Complex.ofReal_one, one_smul] at h
    exact DFunLike.congr_fun h x
  have hanti {i k : Fin 3} (hik : i ≠ k) (x : F) : c (v i) (c (v k) x) = -c (v k) (c (v i) x) := by
    have h := hc.anticomm (v i) (v k)
    rw [hvv, ite_eq_right hik, mul_zero, Complex.ofReal_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h x)
  have hgen (i k : Fin 3) (x : H) := apply_adjoint_generator (hj.apply_mem_range hc) (v i) (v k) x
  refine ⟨_, generator_mem_evenAlgebra c j (hv 0) (hv 1),
    _, generator_mem_evenAlgebra c j (hv 1) (hv 2), fun h ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hj.vacuum_mem_range
  -- Both products on the vacuum, as vectors of `F`.
  have h₁ := congrArg j (DFunLike.congr_fun h.eq ω)
  change j (adjoint j.toContinuousLinearMap (c (v 0) (c (v 1) (j (adjoint j.toContinuousLinearMap
    (c (v 1) (c (v 2) (j ω)))))))) = j (adjoint j.toContinuousLinearMap (c (v 1) (c (v 2) (j
      (adjoint j.toContinuousLinearMap (c (v 0) (c (v 1) (j ω)))))))) at h₁
  rw [hgen, hgen, hgen, hgen, hsq, hanti (i := 2) (k := 0) (by decide),
    hanti (i := 2) (k := 1) (by decide), map_neg, map_neg, map_neg, neg_neg,
    hanti (i := 1) (k := 0) (by decide), hsq, eq_neg_iff_add_eq_zero, ← two_smul ℂ,
    smul_eq_zero_iff_right two_ne_zero] at h₁
  have h₂ : Ω = 0 := by rw [← hω, ← hsq 2 (j ω), ← hsq 0 (c (v 2) (j ω)), h₁, map_zero, map_zero]
  exact one_ne_zero (hc.norm_vacuum.symm.trans (by rw [h₂, norm_zero]))

end general

variable {F H : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- The complex span of the one-particle vectors localised in an arc is dense. -/
private theorem dense_span_majoranaSpace (I : ProperArc) :
    Dense (span ℂ (majoranaSpace (I : Set (OnePoint ℝ)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :
      Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  obtain ⟨K, hK⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  exact hK ▸ K.dense_span

/-- The even algebra of the real free fermion on a proper arc is not commutative.
`module: majorana-even-net.noncommutative` -/
theorem exists_not_commute_evenAlgebra_majoranaSpace (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (I : ProperArc) :
    ∃ a ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))),
      ∃ b ∈ evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))), ¬ Commute a b := by
  have hE : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun h ↦
    not_finite_iff_infinite.mpr (inferInstanceAs (Infinite ℕ))
      (ell2Basis ℕ).orthonormal.linearIndependent.finite
  obtain ⟨v, hv, hvv⟩ := exists_re_inner_eq_ite hE
    (V := (majoranaSpace (I : Set (OnePoint ℝ))).toSubmodule) (dense_span_majoranaSpace I) 3
  exact exists_not_commute_evenAlgebra hc hj hv hvv

end CftAnyons
