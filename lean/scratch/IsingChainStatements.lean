import CftAnyons.Defs.CircleNet
import CftAnyons.Defs.EvenAlgebra
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.Defs.HeatLimit
import CftAnyons.Defs.IsingChain
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.PeriodicMajoranaRing
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! G16, statements with `sorry`. Stage 1: modules 1 to 6. Stage 2: modules 7 to 10. -/

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

/-! ## 1. periodic-majorana-ring -/

theorem majoranaPeriodicSite_add {r : ℕ} (hr : 0 < r) (x : ℕ) :
    majoranaPeriodicSite r (x + 4 * r) = majoranaPeriodicSite r x := by sorry

theorem re_inner_majoranaPeriodicSite {r x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (⟪majoranaPeriodicSite r x, majoranaPeriodicSite r y⟫_ℂ).re = if x = y then 1 else 0 := by sorry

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
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hr : 0 < r) (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaPeriodicSite r x)) =
      ((majoranaRingGroundEnergy (4 * r) + Real.tan (Real.pi / (8 * r)) : ℝ) : ℂ) • 1 +
        ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + p.1) / (4 * r)) : ℂ) •
          (fieldCreation c (EuclideanSpace.single p 1) *
            fieldAnnihilation c (EuclideanSpace.single p 1)) := by sorry

theorem periodicGroundEnergy_bounds :
    (∀ r : ℕ, 0 < r → 1 / 8 ≤ r / Real.pi * Real.tan (Real.pi / (8 * r))) ∧
      Tendsto (fun r : ℕ ↦ r / Real.pi * Real.tan (Real.pi / (8 * r))) atTop (𝓝 (1 / 8)) := by sorry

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

/-- The comparison isometry of one chain: the spin flip becomes the sign of the summand, and the
products of two Jordan–Wigner operators become products of two fields. -/
theorem exists_isingChainEmbedding (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (r : ℕ) [NeZero (2 * r)] :
    ∃ V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H),
      (∀ ξ, V (spinString (2 * r) (2 * r) ξ) = WithLp.toLp 2 ((V ξ).fst, -(V ξ).snd)) ∧
      ∀ x < 4 * r, ∀ y < 4 * r, ∀ ξ,
        j (V (chainMajorana (2 * r) x (chainMajorana (2 * r) y ξ))).fst =
          c (majoranaRingEmbedding r (majoranaSite r x))
            (c (majoranaRingEmbedding r (majoranaSite r y)) (j (V ξ).fst)) ∧
        j (V (chainMajorana (2 * r) x (chainMajorana (2 * r) y ξ))).snd =
          c (majoranaRingEmbedding r (majoranaPeriodicSite r x))
            (c (majoranaRingEmbedding r (majoranaPeriodicSite r y)) (j (V ξ).snd)) := by sorry

/-! ## 6. critical-ising-chain -/

/-- **The heat of the critical Ising spin chain converges**, both spin-flip sectors together. -/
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
      (∀ k ξ, V k (spinString _ (2 * (k + 1)) ξ) = WithLp.toLp 2 ((V k ξ).fst, -(V k ξ).snd)) ∧
      (∀ k, ∀ x < 4 * (k + 1), ∀ y < 4 * (k + 1), ∀ ξ,
        j (V k (chainMajorana _ x (chainMajorana _ y ξ))).fst =
          c (majoranaRingEmbedding _ (majoranaSite (k + 1) x))
            (c (majoranaRingEmbedding _ (majoranaSite (k + 1) y)) (j (V k ξ).fst)) ∧
        j (V k (chainMajorana _ x (chainMajorana _ y ξ))).snd =
          c (majoranaRingEmbedding _ (majoranaPeriodicSite (k + 1) x))
            (c (majoranaRingEmbedding _ (majoranaPeriodicSite (k + 1) y)) (j (V k ξ).snd))) ∧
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
its cut without the seam. The sites are counted in the turn that begins at `a`. -/
theorem exists_tendsto_periodic_sample (I : ProperArc) {a : ℝ} (ha₀ : 0 ≤ a)
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) {p q : TwoBranchL2}
    (hp : p ∈ twoBranchSpace (I : Set (OnePoint ℝ))) (hpq : IsTwoBranchPeriodicCut a p q) :
    ∃ s : ∀ _ : ℕ, ℕ →₀ ℝ,
      (∀ r, ∀ x ∈ (s r).support, 4 * r * a < x ∧ (x : ℝ) < 4 * r * (a + 1) ∧
        circleTurnPoint (x / (4 * r)) ∈ (I : Set (OnePoint ℝ))) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r ((s r).sum fun x t ↦ t • majoranaSite r x))
        atTop (𝓝 p) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r ((s r).sum fun x t ↦ t • majoranaPeriodicSite r x))
        atTop (𝓝 q) := by sorry

/-! ## 10. ising-chain-local-limit -/

/-- **The local algebras of the chain in both sectors.** `V` is the family of comparison isometries
of module 6. -/
theorem exists_isingChain_localLimit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    {B : CircleNet H} (hB : ∀ I : ProperArc, B.algebras I = evenAlgebra c j (twoBranchSpace I))
    {V : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)}
    (hV : ∀ k ξ, V k (spinString _ (2 * (k + 1)) ξ) = WithLp.toLp 2 ((V k ξ).fst, -(V k ξ).snd))
    (hVγ : ∀ k, ∀ x < 4 * (k + 1), ∀ y < 4 * (k + 1), ∀ ξ,
      j (V k (chainMajorana _ x (chainMajorana _ y ξ))).fst =
        c (majoranaRingEmbedding _ (majoranaSite (k + 1) x))
          (c (majoranaRingEmbedding _ (majoranaSite (k + 1) y)) (j (V k ξ).fst)) ∧
      j (V k (chainMajorana _ x (chainMajorana _ y ξ))).snd =
        c (majoranaRingEmbedding _ (majoranaPeriodicSite (k + 1) x))
          (c (majoranaRingEmbedding _ (majoranaPeriodicSite (k + 1) y)) (j (V k ξ).snd))) :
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

end limit

end CftAnyons
