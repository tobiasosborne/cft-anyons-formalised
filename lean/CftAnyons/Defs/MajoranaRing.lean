/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.TwoBranchSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The critical Ising ring as a ring of Majorana operators

The ring has `n = 4 r` sites. A site `x` carries a self-adjoint operator `γ x` with `γ x ^ 2 = 1`,
different sites anticommute, and `γ (x + n) = -γ x`. The Hamiltonian is
`-1/2 * ∑ x < n, (1 + i γ x γ (x + 1))`. In a Fock representation of the one-particle space of the
`2 r` modes of positive energy the operator of a site is the field of an explicit vector. The modes
have two branches, one near the momentum `0` and one near the momentum `π`.
-/

@[expose] public section

open ContinuousLinearMap Finset

namespace CftAnyons

/-- The one-particle space of the ring with `4 r` sites: the mode `(0, m)` has the momentum
`2 π (m + 1/2) / (4 r)` and the mode `(1, m)` the momentum `π - 2 π (m + 1/2) / (4 r)`.
`db: majorana-ring-modes` -/
abbrev MajoranaRingModes (r : ℕ) := EuclideanSpace ℂ (Fin 2 × Fin r)

/-- The one-particle vector of the site `x` of the ring with `4 r` sites. At a mode of momentum `k`
its value is `√(2 / (4 r)) * exp (-i k x)`. `db: majorana-ring-site` -/
noncomputable def majoranaSite (r x : ℕ) : MajoranaRingModes r :=
  WithLp.toLp 2 fun p ↦ (√(2 / (4 * r)) : ℂ) *
    if p.1 = 0 then Complex.exp (-(2 * Real.pi * (p.2 + 1 / 2) * x / (4 * r)) * Complex.I)
    else (-1) ^ x * Complex.exp (2 * Real.pi * (p.2 + 1 / 2) * x / (4 * r) * Complex.I)

/-- The one-particle vectors of the sites whose point `x / (4 r)` of the circle, in turns, lies in
`S`. `db: majorana-ring-sites-in` -/
def majoranaSitesIn (r : ℕ) (S : Set (OnePoint ℝ)) : Set (MajoranaRingModes r) :=
  {f | ∃ x < 4 * r, circleTurnPoint (x / (4 * r)) ∈ S ∧ f = majoranaSite r x}

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The Hamiltonian `-1/2 * ∑ x < n, (1 + i γ x γ (x + 1))` of a ring of `n` operators `γ`.
`db: majorana-ring-hamiltonian` -/
noncomputable def majoranaRingHamiltonian (n : ℕ) (γ : ℕ → F →L[ℂ] F) : F →L[ℂ] F :=
  -(2⁻¹ : ℂ) • ∑ x ∈ range n, (1 + Complex.I • (γ x * γ (x + 1)))

/-- The lowest energy `-n / 2 - 1 / sin (π / n)` of the ring with `n` sites.
`db: majorana-ring-ground-energy` -/
noncomputable def majoranaRingGroundEnergy (n : ℕ) : ℝ := -(n / 2) - 1 / Real.sin (Real.pi / n)

end

/-- The basis vector `m` of the branch `β` of the one-particle space of two branches.
`db: majorana-ring-embedding` -/
noncomputable def twoBranchBasisVector (p : Fin 2 × ℕ) : TwoBranchL2 :=
  if p.1 = 0 then WithLp.toLp 2 (lp.single 2 p.2 1, 0) else WithLp.toLp 2 (0, lp.single 2 p.2 1)

/-- The basis vectors of the two branches are orthonormal. `db: majorana-ring-embedding` -/
theorem orthonormal_twoBranchBasisVector : Orthonormal ℂ twoBranchBasisVector := by
  classical
  refine orthonormal_iff_ite.2 fun p q ↦ ?_
  obtain ⟨a, m⟩ := p
  obtain ⟨b, n⟩ := q
  fin_cases a <;> fin_cases b <;>
    simp [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_left, lp.single_apply,
      Pi.single_apply, eq_comm]

/-- The isometry that maps the mode `(β, m)` of the ring to the basis vector `m` of the branch `β`.
`db: majorana-ring-embedding` -/
noncomputable def majoranaRingEmbedding (r : ℕ) : MajoranaRingModes r →ₗᵢ[ℂ] TwoBranchL2 :=
  ((EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).toBasis.constr ℂ
    fun p ↦ twoBranchBasisVector (p.1, p.2)).isometryOfOrthonormal
      (v := (EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).toBasis)
      (by simp [(EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).orthonormal])
      (by
        have h : Function.Injective fun p : Fin 2 × Fin r ↦ (p.1, (p.2 : ℕ)) :=
          Function.injective_id.prodMap Fin.val_injective
        convert orthonormal_twoBranchBasisVector.comp _ h using 1
        ext1 p
        exact Module.Basis.constr_basis _ _ _ _)

section

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The rescaled Hamiltonian `n / (4 π) * (H - E)` of the ring with `n = 4 r` sites on the even
part `j` of a representation `c` of its modes. Here `H` is the Hamiltonian of the operators
`c (majoranaSite r x)` and `E` its lowest energy. `db: majorana-ring-generator` -/
noncomputable def majoranaRingGenerator (r : ℕ) (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F))
    (j : H →ₗᵢ[ℂ] F) : H →L[ℂ] H :=
  adjoint j.toContinuousLinearMap ∘L ((r / Real.pi : ℂ) •
    (majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaSite r x)) -
      (majoranaRingGroundEnergy (4 * r) : ℂ) • 1)) ∘L j.toContinuousLinearMap

end

end CftAnyons
