/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower

/-! # Vector codes of a representation on the circuits of a net -/

@[expose] public section

open scoped InnerProduct Topology
open ContinuousLinearMap Filter

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A second representation `π` with rotations `U` of spin `spin` on the bins, the circuits and the
lifts of the cyclic vector code `C` of the net: isometric encodings that are covariant up to the
phase which makes `U` periodic, have summable refinement errors for the **same** circuits, and on
which the **same** lifts act as `π`. The code `C` has to be chosen after the list of the
representations. The structure compares every representation with the vacuum from below only:
nothing in it stops a local operator from telling two representations apart. The common interval
algebra needs the exterior comparison of the particular codes in addition. D4 of `briefs/l68.md`.
`db: sector-vector-code` -/
structure SectorVectorCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (C : CyclicVectorCode A R) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (spin : ℝ) where
  /-- The encoding of the representation space into the stage word space. -/
  code : ∀ k, K →L[ℂ] C.𝒟 k
  adjoint_comp_code : ∀ k, (code k)† ∘L code k = 1
  shift_comp_code : ∀ k, C.shift k ∘L code k =
    Complex.exp (-(2 * Real.pi * (spin / C.n k)) * Complex.I) •
      (code k ∘L (U (1 / C.n k) : K →L[ℂ] K))
  summable : Summable fun k ↦ ‖(C.circuit k).op ∘L code k - code (k + 1)‖
  tendsto_lift : ∀ I J h (a : A.algebras I),
    Tendsto (fun k ↦ ‖C.lift I J h a k ∘L code k - code k ∘L π I (a : H →L[ℂ] H)‖) atTop (𝓝 0)

end CftAnyons
