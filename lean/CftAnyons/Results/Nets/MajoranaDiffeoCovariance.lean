/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
import CftAnyons.Results.Nets.FixedArcImplementers
import CftAnyons.Results.Nets.MajoranaImplementers
import CftAnyons.Results.Nets.MobiusDiffeo

/-!
# The even part of the real free fermion is diffeomorphism covariant

Let `A` be a local Möbius-covariant net whose algebra of an arc is the even algebra of the
one-particle vectors that are localised in the arc. The diffeomorphisms of the circle have
projective local implementers `U g` for `A` (`CftAnyons.exists_implementers_of_algebras_eq`). Such
an implementer commutes with the algebra of every arc whose points `g` fixes
(`CftAnyons.LocalImplementers.mem_commutant`).

For a Möbius map `m`, the implementer is a phase times the restriction of the second quantisation of
a complex-linear map that moves the localisation as `m` does. If the Möbius representation of `A` is
the restriction of every such second quantisation, the two agree up to a phase. So `A` is
diffeomorphism covariant.

`module: majorana-diffeo-covariance`
-/

@[expose] public section

namespace CftAnyons

/-- **The even part of the real free fermion is diffeomorphism covariant.** The hypothesis `hU` says
that the Möbius representation of the net comes from the second quantisations of the complex-linear
maps that move the localisation as the Möbius maps do. The net of `module: majorana-even-net.net`
satisfies it. `module: majorana-diffeo-covariance.covariant` -/
theorem isDiffeomorphismCovariant_of_algebras_eq {F H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ)
      (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) →
        ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) : A.IsDiffeomorphismCovariant := by
  obtain ⟨U, hloc, hcont, hmob⟩ := exists_implementers_of_algebras_eq hc hj (A := A.toCircleNet) hA
  refine ⟨U, hloc, hcont, fun g I ↦ hloc.mem_commutant A g I, fun m ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_circleDiffeo_eq_mobius m
  obtain ⟨r, W, z, hr, hW, hWc, hz, hzW⟩ := hmob g m hg
  refine ⟨g, hg, z, hz, ContinuousLinearMap.ext fun x ↦ j.injective ?_⟩
  rw [hzW, ← hU m r W hr hW hWc]
  exact (map_smul j z _).symm

end CftAnyons
