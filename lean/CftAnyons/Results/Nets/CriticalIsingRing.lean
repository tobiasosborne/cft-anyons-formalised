/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Nets.MajoranaRingHeat
import CftAnyons.Results.Nets.MajoranaRingNet
import CftAnyons.Results.Nets.TwoBranchNet

/-!
# The critical Majorana ring and its limit

The rings with `4 r` Majorana operators and the seam `γ (x + 4 r) = -γ x` converge, along the whole
sequence, to the even part of the vacuum sector of two Majorana branches, one moving to the right
and one to the left. The heats converge in trace norm, and the algebra of an arc consists of the
limits of bounded families from the lattice algebras of the same arc.

This is not the Ising conformal field theory: there is no spin field and no Ramond sector, and no
covariance of the limit is stated. The odd sector of the Ising chain has the other seam and is not
treated. There is no map between rings of different size.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open scoped ENNReal InnerProductSpace

universe u

namespace CftAnyons

/-- With the seam the Hamiltonian of the site vectors is that of the given operators. -/
private theorem sum_seam {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {r : ℕ} {γ : ℕ → F →L[ℂ] F} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)}
    (h : ∀ x < 4 * r, c (majoranaSite r x) = γ x) (hs : γ (4 * r) = -γ 0) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaSite r x)) =
      majoranaRingHamiltonian (4 * r) γ := by
  unfold majoranaRingHamiltonian
  refine congrArg _ (Finset.sum_congr rfl fun x hx ↦ ?_)
  rw [Finset.mem_range] at hx
  have h1 : c (majoranaSite r (x + 1)) = γ (x + 1) := by
    obtain h' | h' := Nat.lt_or_ge (x + 1) (4 * r)
    · exact h _ h'
    · have e : x + 1 = 0 + 4 * r := by omega
      rw [e, majoranaSite_add (by omega), map_neg, h 0 (by omega), zero_add, hs]
  simp only [h x hx, h1]

/-- **The critical Majorana ring and its limit.** For every `r` let `γ r` be an irreducible family
of `4 r` self-adjoint anticommuting unitaries with the seam `γ r (4 r) = -γ r 0`, and let `H_r` be the
ring Hamiltonian. The rings are Fock representations of the modes, the ground state is the vacuum,
and the even parts `K r` embed by the second quantisation `V r` of the inclusion of the modes into
the even part `H` of the vacuum sector of two Majorana branches, one moving to the right and one to
the left. Along the whole sequence the heats of `4 r / (4 π) * (H_r - E_r)` converge in trace norm
to `X ^ t`, where the unitaries `X ^ (-i s)` rotate the two branches with the positive energies
`m + 1/2`. The algebra of a proper arc is the algebra of all limits of bounded families from the
lattice algebras of the arc, and the net of these algebras is Haag dual and not commutative.

On the even part the ring is the periodic critical Ising chain with `2 r` spins on the sector where
the product of the spin flips is one. What is not said: the odd sector has the other seam and is not
treated, there is no spin field, no Ramond sector, no covariance of the limit and no map between
rings of different size. The limit is not the Ising conformal field theory.
`module: critical-ising-ring.main` -/
theorem exists_criticalIsingRing_limit
    {F' : ℕ → Type u} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
    [∀ r, CompleteSpace (F' r)] [∀ r, Nontrivial (F' r)]
    (γ : ∀ r, ℕ → F' r →L[ℂ] F' r) (hsa : ∀ r, ∀ x < 4 * r, IsSelfAdjoint (γ r x))
    (hγ : ∀ r, ∀ x < 4 * r, ∀ y < 4 * r,
      γ r x * γ r y + γ r y * γ r x = if x = y then 2 else 0)
    (hseam : ∀ r, 0 < r → γ r (4 * r) = -γ r 0)
    (hirr : ∀ r, ∀ T : F' r →L[ℂ] F' r, (∀ x < 4 * r, Commute T (γ r x)) →
      ∃ z : ℂ, T = z • 1) :
    ∃ (c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)) (Ω' : ∀ r, F' r)
      (K : ℕ → Type u) (_ : ∀ r, NormedAddCommGroup (K r)) (_ : ∀ r, InnerProductSpace ℂ (K r))
      (_ : ∀ r, FiniteDimensional ℂ (K r)) (_ : ∀ r, CompleteSpace (K r))
      (j' : ∀ r, K r →ₗᵢ[ℂ] F' r)
      (F H : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F)
      (B : CircleNet H) (X : H →L[ℂ] H) (U : ∀ r, F' r →ₗᵢ[ℂ] F) (V : ∀ r, K r →ₗᵢ[ℂ] H),
      -- the rings
      (∀ r, IsFockRep (c' r) (Ω' r)) ∧ (∀ r, IsEvenPart (c' r) (Ω' r) (j' r)) ∧
      (∀ r, ∀ x < 4 * r, c' r (majoranaSite r x) = γ r x) ∧
      (∀ r, majoranaRingHamiltonian (4 * r) (fun x ↦ c' r (majoranaSite r x)) =
        majoranaRingHamiltonian (4 * r) (γ r)) ∧
      (∀ r, 0 < r → majoranaRingHamiltonian (4 * r) (γ r) =
        (majoranaRingGroundEnergy (4 * r) : ℂ) • 1 +
          ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
            (fieldCreation (c' r) (EuclideanSpace.single p 1) *
              fieldAnnihilation (c' r) (EuclideanSpace.single p 1))) ∧
      -- the limit space and the comparison
      IsFockRep c Ω ∧ IsEvenPart c Ω j ∧ (∀ r, U r (Ω' r) = Ω) ∧
      (∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x)) ∧
      (∀ r x, j (V r x) = U r (j' r x)) ∧
      -- the net
      (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) ∧ j B.vacuum = Ω ∧ B.IsHaagDual ∧
      B.HasCyclicSeparatingVacuum ∧ B.IsInnerContinuous ∧
      (∀ I, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b) ∧
      -- the heat of the limit
      0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
      (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      (∀ ξ, X ξ = ξ ↔ ∃ z : ℂ, j ξ = z • Ω) ∧
      (∀ s : ℝ, ∃ (u : unitary (TwoBranchL2 →L[ℂ] TwoBranchL2)) (W : unitary (F →L[ℂ] F)),
        (∀ p, (u : TwoBranchL2 →L[ℂ] TwoBranchL2) (twoBranchBasisVector p) =
          Complex.exp (s * (p.2 + 1 / 2) * Complex.I) • twoBranchBasisVector p) ∧
        (W : F →L[ℂ] F) Ω = Ω ∧ (∀ f, (W : F →L[ℂ] F) * c f = c ((u : _ →L[ℂ] _) f) * W) ∧
        ∀ ξ, j (stripUnitary X s ξ) = (W : F →L[ℂ] F) (j ξ)) ∧
      -- the convergence of the heats
      (∀ t : ℝ, 0 < t →
        (∃ C : NNReal, ∀ r, extendedTraceNorm
          (NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ≤ C) ∧
        ∃ P : HeatLimit atTop K H H,
          (∀ r, P.heat r = NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ∧
          P.limitHeat = X ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id) ∧
      -- the convergence of the algebras of an arc
      (∀ (I : ProperArc) (T : H →L[ℂ] H), T ∈ B.algebras I ↔
        ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) ∧
          (∀ r, ‖A r‖ ≤ 2 * ‖T‖) ∧
          (∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop
            (𝓝 (T ξ))) ∧
          ∀ ξ, Tendsto (fun r ↦ V r (adjoint (A r) (adjoint (V r).toContinuousLinearMap ξ))) atTop
            (𝓝 (adjoint T ξ))) ∧
      ∀ (I : ProperArc) (l : Filter ℕ) [l.NeBot] (M : ℝ) (A : ∀ r, K r →L[ℂ] K r) (T : H →L[ℂ] H),
        l ≤ atTop → (∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) →
        (∀ r, ‖A r‖ ≤ M) → (∀ ξ η, Tendsto (fun r ↦
          ⟪adjoint (V r).toContinuousLinearMap ξ,
            A r (adjoint (V r).toContinuousLinearMap η)⟫_ℂ) l (𝓝 ⟪ξ, T η⟫_ℂ)) →
        T ∈ B.algebras I := by
  choose c' Ω' hc' hsite using fun r ↦ exists_isFockRep_majoranaSite (hsa r) (hγ r) (hirr r)
  choose K i₁ i₂ i₃ j' hj' using fun r ↦ (hc' r).exists_isEvenPart
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep TwoBranchL2
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  have hfin r : FiniteDimensional ℂ (K r) := (hc' r).finiteDimensional_evenPart (j' r)
  choose U hU _ using fun r ↦ (hc' r).existsUnique_linearIsometry hc (majoranaRingEmbedding r)
  choose V hV _ using fun r ↦
    (hj' r).existsUnique_linearIsometry hj (majoranaRingEmbedding r) (hU r).1 (hU r).2
  have hU₁ r := (hU r).1
  have hU₂ r := (hU r).2
  have hsum r : majoranaRingHamiltonian (4 * r) (fun x ↦ c' r (majoranaSite r x)) =
      majoranaRingHamiltonian (4 * r) (γ r) := by
    obtain rfl | hr := r.eq_zero_or_pos
    · simp [majoranaRingHamiltonian]
    · exact sum_seam (hsite r) (hseam r hr)
  obtain ⟨B, hB, hΩ, hD, hcs, hin, hN⟩ := exists_twoBranchNet hc hj
  obtain ⟨X, hX₀, hX₁, hXi, hXt, hXf, hXs, hX⟩ := exists_majoranaRingHeat hc hj
  refine ⟨c', Ω', K, i₁, i₂, hfin, i₃, j', F, H, _, _, _, _, _, _, c, Ω, j, B, X, U, V, hc', hj',
    hsite, hsum, fun r hr ↦ (hsum r).symm.trans (majoranaRingHamiltonian_eq hr (hc' r)), hc, hj,
    hU₁, hU₂, hV, hB, hΩ, hD, hcs, hin, hN, hX₀, hX₁, hXi, hXt, hXf, hXs,
    fun t ht ↦ hX hc' hj' U hU₁ hU₂ V hV t ht, fun I T ↦ ?_, fun I l _ M A T hl hA hM hT ↦ ?_⟩
  · rw [hB]
    exact mem_twoBranch_iff_majoranaRingLimit hc hj hc' hj' U hU₁ hU₂ V hV I T
  · rw [hB]
    exact mem_twoBranch_of_weakLimit hc hj hc' hj' U hU₁ hU₂ V hV I hl hA hM hT

end CftAnyons
