/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.SplitProperty
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Fermion.EvenDuality
import CftAnyons.Results.Fermion.EvenSplit
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SplitRotation

/-!
# The even part of the real free fermion has the split property

Let `J` be an arc compactly inside the arc `I`. The real rotation that separates the one-particle
vectors of `J` from those of the complement of `I` gives a type I factor between the even algebra
of `J` and the commutant of the even algebra of the complement of `I`. By duality this commutant is
the even algebra of `I`.

## Main results

- `CftAnyons.hasSplitProperty_of_evenAlgebra_majoranaSpace`: the split property.
-/

@[expose] public section

open ClosedSubmodule

namespace CftAnyons

universe u

/-- **The split property of the even part of the real free fermion**: a circle net whose arc
algebras are the even algebras of the localised one-particle vectors has the split property.
`module: majorana-split.split` -/
theorem hasSplitProperty_of_evenAlgebra_majoranaSpace
    {F H : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.HasSplitProperty := by
  intro J I hJI
  have hst (K : ProperArc) : ∃ S : StandardSubspace (lp (fun _ : ℕ ↦ ℂ) 2),
      S.toClosedSubmodule = majoranaSpace (K : Set (OnePoint ℝ)) :=
    exists_standardSubspace_majoranaSpace
      (K.isOpen.interior_eq.symm ▸ K.isConnected.nonempty) K.property.2.2
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  -- A unit vector localised in the complement of `J`.
  obtain ⟨g₀, hg₀, hg₀J⟩ : ∃ g₀ : lp (fun _ : ℕ ↦ ℂ) 2, ‖g₀‖ = 1 ∧
      g₀ ∈ majoranaSpace (J.compl : Set (OnePoint ℝ)) := by
    obtain ⟨S, hS⟩ := hst J.compl
    obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ S.toClosedSubmodule, x ≠ 0 := by
      by_contra! h
      exact S.toClosedSubmodule_ne_bot (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (h x hx))
    refine ⟨‖x‖⁻¹ • x, ?_, hS ▸ S.toClosedSubmodule.smul_mem _ hx⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
  rw [← majoranaSpace_arc_orthogonal] at hg₀J
  obtain ⟨R, hRI, hRJ, hR⟩ := exists_split_rotation hJI
  obtain ⟨N, hN, hJN, hNI⟩ := exists_isTypeIFactor_evenAlgebra hc hj R (ell2Basis ℕ)
    (hR ℕ (ell2Basis ℕ)) hRJ hRI hg₀ (mem_orthogonal_iff_re.mp hg₀J)
  -- The commutant of the even algebra of the complement of `I` is the even algebra of `I`.
  obtain ⟨S, hS⟩ := hst I.compl
  have h := evenAlgebra_commutant hc hj S
  rw [hS, majoranaSpace_arc_orthogonal, ProperArc.compl_compl] at h
  exact ⟨N, hN, (hA J).trans_le hJN, hNI.trans_eq (h.trans (hA I).symm)⟩

end CftAnyons
