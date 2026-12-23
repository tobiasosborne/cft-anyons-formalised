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
      ∀ (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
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

/-- headline -/
theorem exists_criticalIsingRing_limit
    {F' : ℕ → Type u} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
    [∀ r, CompleteSpace (F' r)] [∀ r, Nontrivial (F' r)]
    (γ : ∀ r, ℕ → F' r →L[ℂ] F' r) (hsa : ∀ r, ∀ x < 4 * r, IsSelfAdjoint (γ r x))
    (hγ : ∀ r, ∀ x < 4 * r, ∀ y < 4 * r,
      γ r x * γ r y + γ r y * γ r x = if x = y then 2 else 0)
    (hseam : ∀ r, γ r (4 * r) = -γ r 0)
    (hirr : ∀ r, ∀ T : F' r →L[ℂ] F' r, (∀ x < 4 * r, Commute T (γ r x)) →
      ∃ z : ℂ, T = z • 1) :
    ∃ (c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)) (Ω' : ∀ r, F' r)
      (K : ℕ → Type u) (_ : ∀ r, NormedAddCommGroup (K r)) (_ : ∀ r, InnerProductSpace ℂ (K r))
      (_ : ∀ r, FiniteDimensional ℂ (K r)) (_ : ∀ r, CompleteSpace (K r))
      (j' : ∀ r, K r →ₗᵢ[ℂ] F' r)
      (F H : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
      (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F)
      (B : CircleNet H) (X : H →L[ℂ] H) (V : ∀ r, K r →ₗᵢ[ℂ] H),
      (∀ r, IsFockRep (c' r) (Ω' r)) ∧ (∀ r, IsEvenPart (c' r) (Ω' r) (j' r)) ∧
      (∀ r, ∀ x < 4 * r, c' r (majoranaSite r x) = γ r x) ∧
      (∀ r, majoranaRingHamiltonian (4 * r) (fun x ↦ c' r (majoranaSite r x)) =
        majoranaRingHamiltonian (4 * r) (γ r)) ∧
      IsFockRep c Ω ∧ IsEvenPart c Ω j ∧
      (∀ I, B.algebras I = evenAlgebra c j (twoBranchSpace I)) ∧ B.IsHaagDual ∧
      (∀ I, ∃ a ∈ B.algebras I, ∃ b ∈ B.algebras I, ¬ Commute a b) ∧
      (∀ t : ℝ, 0 < t → ∃ P : HeatLimit atTop K H H,
          (∀ r, P.heat r = NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ∧
          P.limitHeat = X ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id) ∧
      ∀ (I : ProperArc) (T : H →L[ℂ] H), T ∈ B.algebras I ↔
        ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ evenAlgebra (c' r) (j' r) (majoranaSitesIn r I)) ∧
          (∀ r, ‖A r‖ ≤ 2 * ‖T‖) ∧
          (∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop
            (𝓝 (T ξ))) ∧
          ∀ ξ, Tendsto (fun r ↦ V r (adjoint (A r) (adjoint (V r).toContinuousLinearMap ξ))) atTop
            (𝓝 (adjoint T ξ)) := by
  choose c' Ω' hc' hsite using fun r ↦ exists_isFockRep_majoranaSite (hsa r) (hγ r) (hirr r)
  choose K i₁ i₂ i₃ j' hj' using fun r ↦ (hc' r).exists_isEvenPart
  obtain ⟨F, _, _, _, c, Ω, hc⟩ := exists_isFockRep TwoBranchL2
  obtain ⟨H, _, _, _, j, hj⟩ := hc.exists_isEvenPart
  have hfin r : FiniteDimensional ℂ (K r) := (hc' r).finiteDimensional_evenPart (j' r)
  choose U hU _ using fun r ↦ (hc' r).existsUnique_linearIsometry hc (majoranaRingEmbedding r)
  choose V hV _ using fun r ↦
    (hj' r).existsUnique_linearIsometry hj (majoranaRingEmbedding r) (hU r).1 (hU r).2
  obtain ⟨B, hB, -, hD, -, -, hN⟩ := exists_twoBranchNet hc hj
  obtain ⟨X, -, -, -, -, -, -, hX⟩ := exists_majoranaRingHeat (F' := F') (K := K) (c' := c') (Ω' := Ω') (j' := j') hc hj
  refine ⟨c', Ω', K, i₁, i₂, hfin, i₃, j', F, H, _, _, _, _, _, _, c, Ω, j, B, X, V, hc', hj', hsite,
    fun r ↦ sum_seam (hsite r) (hseam r), hc, hj, hB, hD, hN, fun t ht ↦ (hX hc' hj' U (fun r ↦ (hU r).1) (fun r ↦ (hU r).2) V hV t ht).2,
    fun I T ↦ ?_⟩
  rw [hB]
  exact mem_twoBranch_iff_majoranaRingLimit hc hj hc' hj' U (fun r ↦ (hU r).1) (fun r ↦ (hU r).2) V hV I T

end CftAnyons
