import CftAnyons.Defs.CircleNet
import CftAnyons.Defs.EvenAlgebra
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.Defs.HeatLimit
import CftAnyons.Defs.IsingChain
import CftAnyons.Defs.IsingChainEmbedding
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.PeriodicMajoranaRing
import CftAnyons.Defs.TimeTranslate
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Nets.TwoBranchNet
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! G16, statements with `sorry`. Stage 1: modules 1 to 6. Stage 2: modules 7 to 10. -/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

/-! ## 1. periodic-majorana-ring -/

theorem majoranaPeriodicSite_add (r x : ℕ) :
    majoranaPeriodicSite r (x + 4 * r) = majoranaPeriodicSite r x := by sorry

theorem re_inner_majoranaPeriodicSite {r x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (⟪majoranaPeriodicSite r x, majoranaPeriodicSite r y⟫_ℂ).re = if x = y then 1 else 0 := by sorry

theorem span_majoranaPeriodicSite (r : ℕ) :
    Submodule.span ℝ (majoranaPeriodicSite r '' Set.Iio (4 * r)) = ⊤ := by sorry

theorem exists_isFockRep_majoranaPeriodicSite {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F] {r : ℕ} {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < 4 * r, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧
      ∀ x < 4 * r, c (majoranaPeriodicSite r x) = γ x := by sorry

/-! ## 2. periodic-ring-energy -/

theorem majoranaRingHamiltonian_periodic_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {r : ℕ}
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaPeriodicSite r x)) =
      ((majoranaRingGroundEnergy (4 * r) + Real.tan (Real.pi / (8 * r)) : ℝ) : ℂ) • 1 +
        ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + p.1) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by sorry

theorem periodicGroundEnergy_bounds :
    (∀ r : ℕ, 0 < r → 1 / 8 ≤ r / Real.pi * Real.tan (Real.pi / (8 * r))) ∧
      Tendsto (fun r : ℕ ↦ r / Real.pi * Real.tan (Real.pi / (8 * r))) atTop (𝓝 (1 / 8)) := by sorry

theorem periodicRingEnergy_bounds :
    (∀ r m : ℕ, m ≤ r → 2 / Real.pi * m ≤
        r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r))) ∧
      r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r))) ≤ m) ∧
    ∀ m : ℕ, Tendsto (fun r : ℕ ↦ r / Real.pi * (2 * Real.sin (2 * Real.pi * m / (4 * r)))) atTop
      (𝓝 (m : ℝ)) := by sorry

/-! ## 3. ising-chain-majoranas -/

theorem chainMajorana_relations (n : ℕ) [NeZero n] :
    (∀ x < 2 * n, IsSelfAdjoint (chainMajorana n x)) ∧
    (∀ x < 2 * n, ∀ y < 2 * n, chainMajorana n x * chainMajorana n y +
      chainMajorana n y * chainMajorana n x = if x = y then 2 else 0) ∧
    (∀ T : SpinWords n 2 →L[ℂ] SpinWords n 2, (∀ x < 2 * n, Commute T (chainMajorana n x)) →
      ∃ z : ℂ, T = z • 1) ∧
    IsSelfAdjoint (spinString n n) ∧ spinString n n * spinString n n = 1 ∧
    ∀ x < 2 * n, spinString n n * chainMajorana n x = -(chainMajorana n x * spinString n n) := by
  sorry

/-- The terms of the chain are products of two neighbouring Jordan–Wigner operators. -/
theorem chainMajorana_pairs (n : ℕ) [NeZero n] :
    (∀ i < n, Complex.I • (chainMajorana n (2 * i) * chainMajorana n (2 * i + 1)) =
      pauliZ n (i : ℕ)) ∧
    (∀ i, i + 1 < n → Complex.I • (chainMajorana n (2 * i + 1) * chainMajorana n (2 * i + 2)) =
      pauliX n (i : ℕ) * pauliX n (i + 1 : ℕ)) ∧
    Complex.I • (chainMajorana n (2 * n - 1) * chainMajorana n 0) =
      -(spinString n n * (pauliX n (n - 1 : ℕ) * pauliX n 0)) := by sorry

/-- The chain is the ring with the seam where the spin flip is `1` and the ring without a seam where
it is `-1`. The scalar `n` is the difference of the two conventions for the energy. -/
theorem isingChainHamiltonian_apply_eq (n : ℕ) [NeZero n]
    {γ : ℕ → SpinWords n 2 →L[ℂ] SpinWords n 2} (hγ : ∀ x < 2 * n, γ x = chainMajorana n x)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : γ (2 * n) = -σ • γ 0) {ξ : SpinWords n 2}
    (hξ : spinString n n ξ = σ • ξ) :
    isingChainHamiltonian n ξ = majoranaRingHamiltonian (2 * n) γ ξ + (n : ℂ) • ξ := by sorry

/-! ## 4. ising-chain-vacua -/

theorem spinString_vacuum {r : ℕ} [NeZero (2 * r)]
    {c : MajoranaRingModes r →ₗ[ℝ] (SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2)}
    {Ω : SpinWords (2 * r) 2} (hc : IsFockRep c Ω)
    (h : ∀ x < 4 * r, c (majoranaSite r x) = chainMajorana (2 * r) x) :
    spinString (2 * r) (2 * r) Ω = Ω := by sorry

theorem spinString_periodicVacuum {r : ℕ} [NeZero (2 * r)]
    {c : MajoranaRingModes r →ₗ[ℝ] (SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2)}
    {Ω : SpinWords (2 * r) 2} (hc : IsFockRep c Ω)
    (h : ∀ x < 4 * r, c (majoranaPeriodicSite r x) = chainMajorana (2 * r) x) :
    spinString (2 * r) (2 * r) Ω = -Ω := by sorry

/-! ## 5. ising-chain-sectors -/

section limit
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- The comparison isometry of one chain. -/
theorem exists_isingChainEmbedding (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (r : ℕ) [NeZero (2 * r)] :
    ∃ V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H), IsIsingChainEmbedding c Ω j r V := by sorry

/-! ## 6. critical-ising-chain -/

/-- **The heat of the critical Ising spin chain converges.** The number of spins is even,
`2 (k + 1)`. Both values of the spin flip symmetry are treated together, with one scalar subtracted
from the Hamiltonian. -/
theorem exists_criticalIsingChain_limit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ (b : HilbertBasis {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ℂ H) (X X' : H →L[ℂ] H)
      (Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
      (V : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)),
      -- the energies of the two summands
      (∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
        fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω) ∧
      (∀ S, X (b S) = (Real.exp (-∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      (∀ S, X' (b S) =
        (Real.exp (-(1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))) : ℂ) • b S) ∧
      (∀ ξ, Y ξ = WithLp.toLp 2 (X ξ.fst, X' ξ.snd)) ∧
      0 ≤ Y ∧ Y ≤ 1 ∧ Function.Injective Y ∧
      -- the comparison isometries
      (∀ k, IsIsingChainEmbedding c Ω j (k + 1) (V k)) ∧
      -- the heats and the partition functions
      ∀ t : ℝ, 0 < t →
        (∃ P : HeatLimit atTop (fun k : ℕ ↦ SpinWords (2 * (k + 1)) 2)
            (WithLp 2 (H × H)) (WithLp 2 (H × H)),
          (∀ k, P.heat k = NormedSpace.exp ((-t : ℂ) • isingChainGenerator (2 * (k + 1)))) ∧
          P.limitHeat = Y ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id) ∧
        (Summable fun S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ↦
          Real.exp (-(t * ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)))) ∧
        (Summable fun S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ↦
          Real.exp (-(t * (1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))))) ∧
        Tendsto (fun k : ℕ ↦ LinearMap.trace ℂ _
            (NormedSpace.exp ((-t : ℂ) • isingChainGenerator (2 * (k + 1)))).toLinearMap) atTop
          (𝓝 ((∑' S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}, Real.exp (-(t * ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2))) +
            ∑' S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}, Real.exp
              (-(t * (1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1)))) : ℝ) : ℂ)) := by
  sorry

/-! ## 7. two-branch-periodic-cut -/

theorem exists_isTwoBranchPeriodicCut_iff (a : ℝ) :
    ∃ R : TwoBranchL2 ≃ₗᵢ[ℝ] TwoBranchL2, ∀ p q, IsTwoBranchPeriodicCut a p q ↔ R p = q := by sorry

theorem IsTwoBranchPeriodicCut.exists_eq_smul (I : ProperArc) {a a' : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ)))
    (ha' : circleTurnPoint a' ∉ (I : Set (OnePoint ℝ))) :
    ∃ σ : ℤˣ, ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ q q' : TwoBranchL2,
      IsTwoBranchPeriodicCut a p q → IsTwoBranchPeriodicCut a' p q' → q' = σ • q := by sorry

/-! ## 8. two-branch-local-equivalence -/

theorem IsFockRep.exists_twoBranch_periodic_localisation (hc : IsFockRep c Ω)
    (hj : IsEvenPart c Ω j) (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ W : H ≃ₗᵢ[ℂ] H, ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
      ∀ p' ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ q q', IsTwoBranchPeriodicCut a p q →
        IsTwoBranchPeriodicCut a p' q' → ∀ ξ η, j η = c q (c q' (j ξ)) →
          j (W η) = c p (c p' (j (W ξ))) := by sorry

/-! ## 9. periodic-sampled-fields -/

/-- One family of real coefficients on the sites in the arc approximates a vector with the seam and
its cut without the seam. The sites are counted in the turn that begins at `a`. The points of the
sites and of their spins lie in the arc. -/
theorem exists_tendsto_periodic_sample (I : ProperArc) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) {p q : TwoBranchL2}
    (hp : p ∈ twoBranchSpace (I : Set (OnePoint ℝ))) (hpq : IsTwoBranchPeriodicCut a p q) :
    ∃ s : ∀ _ : ℕ, ℕ →₀ ℝ,
      (∀ r, ∀ x ∈ (s r).support, 4 * r * a < x ∧ (x : ℝ) < 4 * r * (a + 1) ∧
        circleTurnPoint (x / (4 * r)) ∈ (I : Set (OnePoint ℝ)) ∧
        circleTurnPoint (((x / 2 : ℕ) : ℝ) / (2 * r)) ∈ (I : Set (OnePoint ℝ))) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r ((s r).sum fun x t ↦ t • majoranaSite r x))
        atTop (𝓝 p) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r ((s r).sum fun x t ↦ t • majoranaPeriodicSite r x))
        atTop (𝓝 q) := by sorry

/-! ## 10. ising-chain-local-limit -/

/-- **Every local operator of the net is a limit from the chain, in both summands.** The second
summand carries an irreducible representation `π` of the net. One direction only: nothing is said
on the limits of arbitrary bounded families of local operators of the chain. -/
theorem exists_isingChain_localLimit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {B : CircleNet H} (hB : ∀ I : ProperArc, B.algebras I = evenAlgebra c j (twoBranchSpace I))
    {V : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)}
    (hV : ∀ k, IsIsingChainEmbedding c Ω j (k + 1) (V k)) :
    ∃ π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H),
      B.IsLocallyNormalFamily Set.univ π ∧
      -- the representation on the products of two fields of an arc
      (∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ p ∈ twoBranchSpace (I : Set (OnePoint ℝ)), ∀ p' ∈ twoBranchSpace (I : Set (OnePoint ℝ)),
          ∀ q q', IsTwoBranchPeriodicCut a p q → IsTwoBranchPeriodicCut a p' q' → ∀ ξ,
            j (π I (adjoint j.toContinuousLinearMap ∘L (c p * c p') ∘L j.toContinuousLinearMap) ξ) =
              c q (c q' (j ξ))) ∧
      -- it is irreducible
      (∀ T : H →L[ℂ] H, (∀ I, ∀ A ∈ B.algebras I, Commute T (π I A)) → ∃ z : ℂ, T = z • 1) ∧
      -- every operator of the net, in both summands, is a limit from the same arc of the chain
      ∀ I, ∀ T ∈ B.algebras I, ∃ A : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →L[ℂ] SpinWords (2 * (k + 1)) 2,
        (∀ k, A k ∈ isingEvenAlgebra (2 * (k + 1)) (I : Set (OnePoint ℝ))) ∧
        (∀ k, ‖A k‖ ≤ 2 * ‖T‖) ∧
        (∀ ξ, Tendsto (fun k ↦ V k (A k (adjoint (V k).toContinuousLinearMap ξ))) atTop
          (𝓝 (WithLp.toLp 2 (T ξ.fst, π I T ξ.snd)))) ∧
        ∀ ξ, Tendsto (fun k ↦ V k (adjoint (A k) (adjoint (V k).toContinuousLinearMap ξ))) atTop
          (𝓝 (WithLp.toLp 2 (adjoint T ξ.fst, adjoint (π I T) ξ.snd))) := by sorry

/-! ## 12. ising-chain-evolution -/

/-- **The two heats move the local operators in the same way.** If the arc `J` contains all points at
a distance of at most `|s| / 2π` turns from the arc `I`, then the time evolution of the first summand
maps the operators of `I` to operators of `J`, and the representation on the second summand carries it
to the time evolution there. One branch moves by `s / 2π` turns and the other by `-s / 2π`, and `J`
contains the whole way of both. This is needed: for `s = π` both branches end on the same arc, but with
opposite signs, so the product of one field of each branch gets the sign `-1`. -/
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

end limit

/-! ## 11. ising-chain-and-net: 6, 10 and 12 together, no hypotheses. Proved from them. -/

/-- **The critical Ising spin chain and its limit.** The chains with `2 (k + 1)` spins and periodic
boundary condition, with one scalar subtracted from the Hamiltonian, converge along the whole
sequence to `H ⊕ H`, where `H` is the even part of the Fock space of two Majorana branches. The
first summand is the value `1` of the spin flip symmetry, the second the value `-1`.
The heats converge in trace norm. The energies of the limit are sums of `m + 1/2` in the first
summand, and `1/8` plus sums of `m` and `m + 1` in the second. The net `B` of the first summand has an
irreducible representation `π` on the second one, and every operator of `B` of an arc is in both
summands the limit of local operators of the chain in the same arc. The second heat moves the
represented operators as the first moves the operators themselves, in arcs that contain the whole way,
and the two representations are not equivalent.
Not said: anything on the operators of a single `X j`, which exchange the summands, on the limits of
arbitrary bounded families of local operators, and on covariance beyond the time evolution. -/
theorem exists_criticalIsingChain_net :
    ∃ (F H : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F) (B : CircleNet H)
      (b : HilbertBasis {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ℂ H) (X X' : H →L[ℂ] H)
      (Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
      (V : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →ₗᵢ[ℂ] WithLp 2 (H × H))
      (π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H)),
      IsFockRep c Ω ∧ IsEvenPart c Ω j ∧ (∀ k, IsIsingChainEmbedding c Ω j (k + 1) (V k)) ∧
      -- the heats
      (∀ S, X (b S) = (Real.exp (-∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      (∀ S, X' (b S) =
        (Real.exp (-(1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))) : ℂ) • b S) ∧
      (∀ ξ, Y ξ = WithLp.toLp 2 (X ξ.fst, X' ξ.snd)) ∧
      (∀ t : ℝ, 0 < t → ∃ P : HeatLimit atTop (fun k : ℕ ↦ SpinWords (2 * (k + 1)) 2)
            (WithLp 2 (H × H)) (WithLp 2 (H × H)),
          (∀ k, P.heat k = NormedSpace.exp ((-t : ℂ) • isingChainGenerator (2 * (k + 1)))) ∧
          P.limitHeat = Y ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id) ∧
      -- the net and its representation
      (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) ∧ j B.vacuum = Ω ∧ B.IsHaagDual ∧
      B.IsLocallyNormalFamily Set.univ π ∧
      (∀ T : H →L[ℂ] H, (∀ I, ∀ A ∈ B.algebras I, Commute T (π I A)) → ∃ z : ℂ, T = z • 1) ∧
      (∀ I, ∀ T ∈ B.algebras I, ∃ A : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →L[ℂ] SpinWords (2 * (k + 1)) 2,
        (∀ k, A k ∈ isingEvenAlgebra (2 * (k + 1)) (I : Set (OnePoint ℝ))) ∧
        (∀ k, ‖A k‖ ≤ 2 * ‖T‖) ∧
        (∀ ξ, Tendsto (fun k ↦ V k (A k (adjoint (V k).toContinuousLinearMap ξ))) atTop
          (𝓝 (WithLp.toLp 2 (T ξ.fst, π I T ξ.snd)))) ∧
        ∀ ξ, Tendsto (fun k ↦ V k (adjoint (A k) (adjoint (V k).toContinuousLinearMap ξ))) atTop
          (𝓝 (WithLp.toLp 2 (adjoint T ξ.fst, adjoint (π I T) ξ.snd)))) ∧
      -- the time evolution, and the inequivalence of the two representations
      (∀ (I J : ProperArc) (s : ℝ), (∀ t u : ℝ, circleTurnPoint t ∈ (I : Set (OnePoint ℝ)) →
          |u| ≤ |s| / (2 * Real.pi) → circleTurnPoint (t + u) ∈ (J : Set (OnePoint ℝ))) →
        ∀ T ∈ B.algebras I, timeTranslate X s T ∈ B.algebras J ∧
          π J (timeTranslate X s T) = timeTranslate X' s (π I T)) ∧
      ¬ ∃ W : H ≃ₗᵢ[ℂ] H, ∀ I : ProperArc, ∀ T ∈ B.algebras I, ∀ ξ, W (π I T ξ) = T (W ξ) := by
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep TwoBranchL2
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  obtain ⟨B, hB, hΩ, hD, -⟩ := exists_twoBranchNet hc hj
  obtain ⟨b, X, X', Y, V, hb, hX, hX', hY, -, -, -, hV, hheat⟩ :=
    exists_criticalIsingChain_limit hc hj
  obtain ⟨π, hπ, hpair, hirr, hlim⟩ := exists_isingChain_localLimit hc hj hB hV
  exact ⟨F, H, _, _, _, _, _, _, c, Ω, j, B, b, X, X', Y, V, π, hc, hj, hV, hX, hX', hY,
    fun t ht ↦ (hheat t ht).1, hB, hΩ, hD, hπ, hirr, hlim,
    fun I J s hIJ T hT ↦ timeTranslate_isingRepresentation hc hj hB hb hX hX' hπ hpair I J s hIJ hT,
    isingRepresentation_not_equivalent hc hj hB hπ hpair⟩

end CftAnyons
