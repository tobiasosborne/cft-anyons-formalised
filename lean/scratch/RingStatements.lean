module
public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finset.Sort
import CftAnyons.Results.Fermion.FockRepresentationExists
import CftAnyons.Results.Fermion.FockRepresentationRules

public section
universe u v
open ContinuousLinearMap Filter Topology
open scoped ENNReal InnerProductSpace
namespace CftAnyons

/-! ### two-branch-space -/

theorem twoBranchSpace_mono {S T : Set (OnePoint ℝ)} (h : S ⊆ T) :
    twoBranchSpace S ≤ twoBranchSpace T := sorry

theorem twoBranchSpace_arc_orthogonal (I : ProperArc) :
    (twoBranchSpace (I : Set (OnePoint ℝ)))ᗮ = twoBranchSpace (I.compl : Set (OnePoint ℝ)) := sorry

theorem exists_standardSubspace_twoBranchSpace (I : ProperArc) :
    ∃ K : StandardSubspace TwoBranchL2,
      K.toClosedSubmodule = twoBranchSpace (I : Set (OnePoint ℝ)) := sorry

section net
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- two-branch-net -/
theorem exists_twoBranchNet (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ B : CircleNet H, (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) ∧ j B.vacuum = Ω ∧
      B.IsHaagDual ∧ B.HasCyclicSeparatingVacuum ∧ B.IsInnerContinuous ∧
      ∀ I, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b := sorry
end net

/-! ### majorana-ring -/

theorem majoranaSite_add {r : ℕ} (hr : 0 < r) (x : ℕ) : majoranaSite r (x + 4 * r) = -majoranaSite r x := sorry

theorem re_inner_majoranaSite {r x y : ℕ} (hx : x < 4 * r) (hy : y < 4 * r) :
    (⟪majoranaSite r x, majoranaSite r y⟫_ℂ).re = if x = y then 1 else 0 := sorry

theorem span_majoranaSite (r : ℕ) :
    Submodule.span ℝ (majoranaSite r '' Set.Iio (4 * r)) = ⊤ := sorry

theorem exists_majoranaRingRotation (r : ℕ) :
    ∃ ρ : unitary (MajoranaRingModes r →L[ℂ] MajoranaRingModes r),
      (∀ x, (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (majoranaSite r x) = majoranaSite r (x + 1)) ∧
      ∀ m : Fin r,
        (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (EuclideanSpace.single (0, m) 1) =
          Complex.exp (-(2 * Real.pi * (m + 1 / 2) / (4 * r)) * Complex.I) •
            EuclideanSpace.single (0, m) 1 ∧
        (ρ : MajoranaRingModes r →L[ℂ] MajoranaRingModes r) (EuclideanSpace.single (1, m) 1) =
          -Complex.exp (2 * Real.pi * (m + 1 / 2) / (4 * r) * Complex.I) •
            EuclideanSpace.single (1, m) 1 := sorry

theorem exists_isFockRep_majoranaSite {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [Nontrivial F] {r : ℕ} {γ : ℕ → F →L[ℂ] F}
    (hsa : ∀ x < 4 * r, IsSelfAdjoint (γ x))
    (hγ : ∀ x < 4 * r, ∀ y < 4 * r, γ x * γ y + γ y * γ x = if x = y then 2 else 0)
    (hirr : ∀ T : F →L[ℂ] F, (∀ x < 4 * r, Commute T (γ x)) → ∃ z : ℂ, T = z • 1) :
    ∃ (c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F), IsFockRep c Ω ∧
      ∀ x < 4 * r, c (majoranaSite r x) = γ x := sorry

/-! ### fock-isometry -/
section isometry
variable {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}

theorem IsFockRep.existsUnique_linearIsometry (hc : IsFockRep c Ω) (hc₂ : IsFockRep c₂ Ω₂)
    (u : h →ₗᵢ[ℂ] h₂) :
    ∃! U : F →ₗᵢ[ℂ] F₂, U Ω = Ω₂ ∧ ∀ f x, U (c f x) = c₂ (u f) (U x) := sorry

theorem IsEvenPart.existsUnique_linearIsometry
    {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {j : H →ₗᵢ[ℂ] F} {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj : IsEvenPart c Ω j) (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (u : h →ₗᵢ[ℂ] h₂) {U : F →ₗᵢ[ℂ] F₂} (hU : U Ω = Ω₂) (hUc : ∀ f x, U (c f x) = c₂ (u f) (U x)) :
    ∃! V : H →ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x) := sorry

theorem IsFockRep.finiteDimensional_evenPart [FiniteDimensional ℂ h] (hc : IsFockRep c Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : H →ₗᵢ[ℂ] F) :
    FiniteDimensional ℂ H := sorry

theorem IsFockRep.exists_occupationBasis (hc : IsFockRep c Ω) {ι : Type*} [LinearOrder ι]
    (e : HilbertBasis ι ℂ h) :
    ∃ b : HilbertBasis (Finset ι) ℂ F,
      (∀ S, b S = ((S.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω) ∧
      (∀ S i, fieldCreation c (e i) (fieldAnnihilation c (e i) (b S)) = if i ∈ S then b S else 0) ∧
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j → ∀ S : Finset ι,
          (Even S.card → b S ∈ Set.range j) ∧
          (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ) := sorry
end isometry

/-! ### majorana-ring-energy -/
section energy
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

theorem majoranaRingHamiltonian_eq (hr : 0 < r) (hc : IsFockRep c Ω) :
    majoranaRingHamiltonian (4 * r) (fun x ↦ c (majoranaSite r x)) = (majoranaRingGroundEnergy (4 * r) : ℂ) • 1 +
      ∑ p : Fin 2 × Fin r, (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ) •
        (fieldCreation c (EuclideanSpace.single p 1) *
          fieldAnnihilation c (EuclideanSpace.single p 1)) := sorry

theorem majoranaRingEnergy_bounds {r m : ℕ} (hm : m < r) :
    2 / Real.pi * (m + 1 / 2) ≤
        r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ∧
      r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤ m + 1 / 2 ∧
      (m + 1 / 2 : ℝ) - r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r))) ≤
        Real.pi ^ 2 * (m + 1 / 2) ^ 3 / (24 * r ^ 2) := sorry
end energy

/-! ### majorana-ring-heat -/
section family
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
  {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
  [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
  [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
  {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r} {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}

theorem exists_majoranaRingHeat (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ X : H →L[ℂ] H, 0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
      (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      (∀ ξ, X ξ = ξ ↔ ∃ z : ℂ, j ξ = z • Ω) ∧
      (∀ s : ℝ, ∃ (u : unitary (TwoBranchL2 →L[ℂ] TwoBranchL2)) (V : unitary (F →L[ℂ] F)),
        (∀ p, (u : TwoBranchL2 →L[ℂ] TwoBranchL2) (twoBranchBasisVector p) =
          Complex.exp (s * (p.2 + 1 / 2) * Complex.I) • twoBranchBasisVector p) ∧
        (V : F →L[ℂ] F) Ω = Ω ∧ (∀ f, (V : F →L[ℂ] F) * c f = c ((u : _ →L[ℂ] _) f) * V) ∧
        ∀ ξ, j (stripUnitary X s ξ) = (V : F →L[ℂ] F) (j ξ)) ∧
      ∀ {F' : ℕ → Type u} {K : ℕ → Type v} [∀ r, NormedAddCommGroup (F' r)]
        [∀ r, InnerProductSpace ℂ (F' r)] [∀ r, CompleteSpace (F' r)]
        [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
        [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
        {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
        {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}
        (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
        (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
        (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
        (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x)) (t : ℝ), 0 < t →
        (∃ C : NNReal, ∀ r, extendedTraceNorm
          (NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ≤ C) ∧
        ∃ P : HeatLimit atTop K H H,
          (∀ r, P.heat r = NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ∧
          P.limitHeat = X ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id := sorry

/-! ### sampled-fields -/
theorem exists_tendsto_majoranaSite_span (I : ProperArc) {f : TwoBranchL2}
    (hf : f ∈ twoBranchSpace (I : Set (OnePoint ℝ))) :
    ∃ g : ∀ r, MajoranaRingModes r, (∀ r, g r ∈ Submodule.span ℝ (majoranaSitesIn r I)) ∧
      Tendsto (fun r ↦ majoranaRingEmbedding r (g r)) atTop (𝓝 f) := sorry

/-! ### majorana-ring-net -/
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
end family

/-! ### critical-ising-ring -/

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

/-- **The critical Ising ring and its limit.** For every `r` let `γ r` be an irreducible family of
`4 r` self-adjoint anticommuting unitaries with the seam `γ r (4 r) = -γ r 0`, and let `H_r` be the
ring Hamiltonian. The rings are Fock representations of the modes, the ground state is the vacuum,
and the even parts `K r` embed by the second quantisation `V r` of the inclusion of the modes into
the even part `H` of the vacuum sector of two Majorana branches, one moving to the right and one to
the left. Along the whole sequence the heats of `4 r / (4 π) * (H_r - E_r)` converge in trace norm to
`X ^ t`, where the unitaries `X ^ (-i s)` rotate the two branches with the positive energies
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
