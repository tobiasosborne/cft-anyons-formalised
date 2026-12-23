/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.StripUnitary
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Nets.MajoranaHeat

/-! # The heat of a tensor product

A heat has a Hilbert basis of eigenvectors with energies `E i ≥ 0`, of which only the vacuum has
energy zero. So the tensor product of two heats is a heat, with energies `E i + E' j`, and its
unitary evolution is the tensor product of the two evolutions.
-/

@[expose] public section

universe u

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


/-- A heat has a Hilbert basis of eigenvectors with eigenvalues `exp (-E i)`. The vacuum is a member
of the basis and the only one of energy zero. `module: tensor-heat.eigenbasis` -/
theorem NetDynamics.exists_hilbertBasis {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (h : NetDynamics Ω R X) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (o : ι) (E : ι → ℝ), b o = Ω ∧ (∀ i, 0 ≤ E i) ∧
      (∀ i, E i = 0 ↔ i = o) ∧
      (∀ t : ℝ, 0 < t → Summable fun i ↦ Real.exp (-(t * E i))) ∧
      ∀ i, X (b i) = (Real.exp (-E i) : ℂ) • b i := by
  sorry

/-- The tensor product of two heats is a heat for the tensor product of the vacua and of the
rotations. `module: tensor-heat.main` -/
theorem NetDynamics.tensor {Ω : H} {Ω' : K} {R : ℝ → unitary (H →L[ℂ] H)}
    {S : ℝ → unitary (K →L[ℂ] K)} {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} {X : H →L[ℂ] H}
    {Y : K →L[ℂ] K} (hX : NetDynamics Ω R X) (hY : NetDynamics Ω' S Y)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    NetDynamics (HilbertTensor.tmul Ω Ω') T (HilbertTensor.map X Y) := by
  sorry

/-- The evolution of a tensor product of two heats is the tensor product of the evolutions.
`module: tensor-heat.evolution` -/
theorem NetDynamics.stripUnitary_map {Ω : H} {Ω' : K} {R : ℝ → unitary (H →L[ℂ] H)}
    {S : ℝ → unitary (K →L[ℂ] K)} {X : H →L[ℂ] H} {Y : K →L[ℂ] K} (hX : NetDynamics Ω R X)
    (hY : NetDynamics Ω' S Y) (t : ℝ) :
    stripUnitary (HilbertTensor.map X Y) t =
      HilbertTensor.map (stripUnitary X t) (stripUnitary Y t) := by
  sorry

end CftAnyons
