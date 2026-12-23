/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing

/-! # The algebras of an arc as limits of the ring algebras

Placeholder with the two statements only. The proofs are on the branch `t3/majorana-ring-net`. -/

public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
  {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
  [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
  [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
  {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
  {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}

/-- `module: majorana-ring-net.limits` -/
theorem mem_twoBranch_iff_majoranaRingLimit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (I : ProperArc) (T : H →L[ℂ] H) :
    T ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))) ↔
      ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) ∧
        (∀ r, ‖A r‖ ≤ 2 * ‖T‖) ∧
        (∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop
          (𝓝 (T ξ))) ∧
        ∀ ξ, Tendsto (fun r ↦ V r (adjoint (A r) (adjoint (V r).toContinuousLinearMap ξ))) atTop
          (𝓝 (adjoint T ξ)) := sorry

/-- `module: majorana-ring-net.weak` -/
theorem mem_twoBranch_of_weakLimit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (I : ProperArc) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {M : ℝ} {A : ∀ r, K r →L[ℂ] K r}
    (hA : ∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) (hM : ∀ r, ‖A r‖ ≤ M)
    {T : H →L[ℂ] H} (hT : ∀ ξ η, Tendsto (fun r ↦
      ⟪adjoint (V r).toContinuousLinearMap ξ, A r (adjoint (V r).toContinuousLinearMap η)⟫_ℂ) l
        (𝓝 ⟪ξ, T η⟫_ℂ)) :
    T ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))) := sorry

end CftAnyons
