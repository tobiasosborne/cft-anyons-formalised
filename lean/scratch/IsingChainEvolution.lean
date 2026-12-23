import CftAnyons.Defs.EvenAlgebra
import CftAnyons.Defs.CircleNet
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.PeriodicMajoranaRing
import CftAnyons.Defs.TimeTranslate
import CftAnyons.Results.Nets.TwoBranchNet

/-! G16, module 12 `ising-chain-evolution`, statements with `sorry`. -/

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- **The two heats move the local operators in the same way.** If the arc `J` contains all points at
a distance of at most `|s| / 2π` turns from the arc `I`, then the time evolution of the first summand
maps the operators of `I` to operators of `J`, and the representation on the second summand carries it
to the time evolution there. -/
theorem timeTranslate_isingRepresentation (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {B : CircleNet H} (hB : ∀ I : ProperArc, B.algebras I = evenAlgebra c j (twoBranchSpace I))
    {b : HilbertBasis {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ℂ H} {X X' : H →L[ℂ] H}
    (hb : ∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
      fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω)
    (hX : ∀ S, X (b S) = (Real.exp (-∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)) : ℂ) • b S)
    (hX' : ∀ S, X' (b S) =
      (Real.exp (-(1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))) : ℂ) • b S)
    {π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H)} (hπ : B.IsLocallyNormalFamily Set.univ π)
    (hpair : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ p' ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
        ∀ q q', IsTwoBranchPeriodicCut a p q → IsTwoBranchPeriodicCut a p' q' → ∀ ξ,
          j (π I (adjoint j.toContinuousLinearMap ∘L (c p * c p') ∘L j.toContinuousLinearMap) ξ) =
            c q (c q' (j ξ)))
    (I J : ProperArc) (s : ℝ)
    (hIJ : ∀ t u : ℝ, circleTurnPoint t ∈ (I : Set (OnePoint ℝ)) → |u| ≤ |s| / (2 * Real.pi) →
      circleTurnPoint (t + u) ∈ (J : Set (OnePoint ℝ)))
    {T : H →L[ℂ] H} (hT : T ∈ B.algebras I) :
    timeTranslate X s T ∈ B.algebras J ∧
      π J (timeTranslate X s T) = timeTranslate X' s (π I T) := by sorry

/-- **The representation on the second summand is not equivalent to the net itself.** -/
theorem isingRepresentation_not_equivalent (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {B : CircleNet H} (hB : ∀ I : ProperArc, B.algebras I = evenAlgebra c j (twoBranchSpace I))
    {π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H)} (hπ : B.IsLocallyNormalFamily Set.univ π)
    (hpair : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ p' ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
        ∀ q q', IsTwoBranchPeriodicCut a p q → IsTwoBranchPeriodicCut a p' q' → ∀ ξ,
          j (π I (adjoint j.toContinuousLinearMap ∘L (c p * c p') ∘L j.toContinuousLinearMap) ξ) =
            c q (c q' (j ξ))) :
    ¬ ∃ W : H ≃ₗᵢ[ℂ] H, ∀ I : ProperArc, ∀ T ∈ B.algebras I, ∀ ξ, W (π I T ξ) = T (W ξ) := by sorry

end CftAnyons
