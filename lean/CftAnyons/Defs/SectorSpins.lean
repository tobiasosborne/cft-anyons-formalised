/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteSpinTower

/-! # Finite spins of a representation on the circuits of a net -/

@[expose] public section

open scoped InnerProduct Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The finite spins of a second representation `π` with rotations `U` and heat `X` on the spins,
the circuits and the lifts of the finite spin tower `F` of the net, with energies `E` of its own and
the complementary energy `F.c` of the tower. Only `F.n`, `F.d`, `F.shift`, `F.c`, the circuits and
the lifts of `F` occur. As for `SectorVectorCode`, the exterior comparison of the representations is
not part of the structure. D5 of `briefs/l68.md`. `db: sector-spins` -/
structure SectorSpins {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A R X₀) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K) (spin : ℝ) where
  /-- The energy bands of the representation. -/
  P : ℕ → K →L[ℂ] K
  isStarProjection : ∀ k, IsStarProjection (P k)
  P_succ_comp : ∀ k, P (k + 1) ∘L P k = P k
  tendsto_P : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ)
  /-- The encodings, with initial projection `P`. -/
  T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)
  adjoint_comp_T : ∀ k, (T k)† ∘L T k = P k
  shift_comp_T : ∀ k, F.shift k ∘L T k =
    Complex.exp (-(2 * Real.pi * (spin / F.n k)) * Complex.I) •
      (T k ∘L (U (1 / F.n k) : K →L[ℂ] K))
  /-- The energy on the spins. -/
  E : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k)
  E_nonneg : ∀ k, 0 ≤ E k
  E_le : ∀ k, E k ≤ (F.c k : ℂ) • 1
  shift_comp_E : ∀ k, F.shift k ∘L E k = E k ∘L F.shift k
  exp_neg_E : ∀ k (t : ℝ), 0 ≤ t → exp (-(t : ℂ) • E k) =
    T k ∘L (X ^ t) ∘L (T k)† + (Real.exp (-(t * F.c k)) : ℂ) • (1 - T k ∘L (T k)†)
  exp_E_comp_T : ∀ k (t : ℝ), exp (((t : ℂ) * Complex.I) • E k) ∘L T k = T k ∘L stripUnitary X t
  summable : Summable fun k ↦ ‖(F.circuit k).op ∘L T k - T (k + 1) ∘L P k‖
  tendsto_lift : ∀ I J h (a : A.algebras I) ξ,
    Tendsto (fun k ↦ ‖F.lift I J h a k (T k ξ) - T k (π I (a : H →L[ℂ] H) ξ)‖) atTop (𝓝 0)

end CftAnyons
