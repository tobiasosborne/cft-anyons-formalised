/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ChiralCylinderNet
public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.CylinderNet
public import CftAnyons.Defs.PeriodicBank
public import CftAnyons.Defs.RingTowerClauses
import CftAnyons.Results.Fusion.LatticeVacuumLimit
import CftAnyons.Results.Fusion.UniformInverseCompletelyRational
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.CyclicVectorCodeExists
import CftAnyons.Results.Nets.CylinderGeneration
import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.RigidityFromChargeCancellation
import CftAnyons.Results.Nets.SpatialSplit

/-! # DRAFT: module statements of goal G8 and the clock-free headline theorem -/

@[expose] public section

noncomputable section

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Topology
open NormedSpace (exp)
open scoped DaggerCategory InnerProductSpace

namespace CftAnyons

section Band

variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [CompleteSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- A19.1. `module: bottom-band.main` -/
theorem exists_band_expansion (D V W : E →L[ℂ] E) (hD : IsSelfAdjoint D) (hV : IsSelfAdjoint V)
    (hW : IsSelfAdjoint W) (J : X →ₗᵢ[ℂ] E) (hJ : D ∘L J.toContinuousLinearMap = 0) {g r : ℝ}
    (hg : 0 < g) (hr : 0 < r)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ, g * ‖y‖ ^ 2 ≤ (⟪y, D y⟫_ℂ).re)
    (hrV : r * ‖V‖ + r ^ 2 * ‖W‖ ≤ g / 8) :
    let J' := J.toContinuousLinearMap
    let res : ℂ → E →L[ℂ] E := fun w ↦ Ring.inverse (w • 1 - D)
    let a : ℕ → X →L[ℂ] X := fun i ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, g / 2), w • (adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J')
    let m : ℕ → X →L[ℂ] X := fun i ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      ∮ w in C(0, g / 2), adjoint J' ∘L (res w * (V * res w) ^ i) ∘L J'
    ∃ F : ℕ → X →L[ℂ] X, (∀ i, IsSelfAdjoint (F i)) ∧ F 0 = 0 ∧
      F 1 = adjoint J' ∘L V ∘L J' ∧ (∀ i, ‖F i‖ ≤ g / r ^ i) ∧
      (F 1 = 0 → ∀ G : X →L[ℂ] E, D ∘L G = V ∘L J' → adjoint J' ∘L G = 0 →
        F 2 = adjoint J' ∘L (W ∘L J' - V ∘L G)) ∧
      (W = 0 → ∀ n, 0 < n → (∀ i < n, (∃ z : ℂ, a i = z • 1) ∧ ∃ z : ℂ, m i = z • 1) →
        (∀ i < n, ∃ z : ℂ, F i = z • 1) ∧ ∃ z : ℂ, F n = a n + z • 1) ∧
      ∀ t : ℝ, 0 < t → t ≤ r / 2 → ∀ k : ℕ,
        IsBandApproximation (D + (t : ℂ) • V + ((t : ℂ) ^ 2) • W)
          (∑ i ∈ Finset.range (k + 1), ((t : ℂ) ^ i) • F i) J' (2 * t / r)
          (2 * g * (t / r) ^ (k + 1)) (7 * g / 8) := by
  sorry

/-- A21.1, step 1: the heat and the real-time evolution of a band approximation.
`module: band-heat.main` -/
theorem IsBandApproximation.heat {h : E →L[ℂ] E} {K : X →L[ℂ] X} {J : X →ₗᵢ[ℂ] E} {p q g : ℝ}
    (hB : IsBandApproximation h K J.toContinuousLinearMap p q g) (hh : 0 ≤ h) (hK : 0 ≤ K) :
    (∀ t : ℝ, 0 ≤ t → extendedTraceNorm (exp ((-t : ℂ) • h) -
        J.toContinuousLinearMap ∘L exp ((-t : ℂ) • K) ∘L adjoint J.toContinuousLinearMap) ≤
      ENNReal.ofReal (Module.finrank ℂ X * (t * q + 2 * p) +
        Module.finrank ℂ E * Real.exp (-(t * g)))) ∧
    ∀ t : ℝ, ‖exp (((t : ℂ) * Complex.I) • h) ∘L J.toContinuousLinearMap -
      J.toContinuousLinearMap ∘L exp (((t : ℂ) * Complex.I) • K)‖ ≤ |t| * q + 2 * p := by
  sorry

/-- A low band of a low band is a low band of the large Hamiltonian. The isometries need not
compose, since the low band of the compressed Hamiltonian is only close to the given one.
`module: band-composition.main` -/
theorem IsBandApproximation.trans {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [FiniteDimensional ℂ Y] [CompleteSpace Y] {h : E →L[ℂ] E} {Λ : Y →L[ℂ] Y} {K : X →L[ℂ] X}
    {J₁ : Y →L[ℂ] E} {J₂ : X →L[ℂ] Y} {p₁ q₁ g₁ p₂ q₂ g₂ v : ℝ} (hh : IsSelfAdjoint h)
    (hΛ : IsSelfAdjoint Λ) (h₁ : IsBandApproximation h Λ J₁ p₁ q₁ g₁)
    (h₂ : IsBandApproximation Λ K J₂ p₂ q₂ g₂) (hJ₂ : ‖J₂‖ ≤ 1) (hv : 0 < v)
    (hv' : ‖K‖ + q₁ + q₂ ≤ v) (hg₂ : 16 * v ≤ g₂) :
    IsBandApproximation h K (J₁ ∘L J₂) (p₁ + p₂ + 16 * v / g₂) (q₁ + q₂ + 128 * v ^ 2 / g₂)
      (min g₁ (7 * g₂ / 8)) := by
  sorry

end Band

/-- A19.2 on any graph in which every proper nonempty set of vertices has an edge to its complement.
`module: link-interaction.main` -/
theorem isBandApproximation_link {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {d : ℕ} [NeZero d] (s t : E → V) (hV : 2 ≤ Fintype.card V)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cutSize s t S)
    (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) (hK : 0 ≤ K)
    (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0) :
    let r : ℝ := (8 * max 1 ‖linkInteraction s t K‖)⁻¹
    let N := Fintype.card V
    ∀ τ : ℝ, 0 < τ → τ ≤ r / 2 → ∃ e : ℝ,
      let L := ((τ⁻¹ ^ N : ℝ) : ℂ) •
        (linkCost V E d + (τ : ℂ) • linkInteraction s t K - (e : ℂ) • 1)
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L K (linkInsert V E d) (2 * τ / r) (4 * τ / r ^ (N + 1))
          (3 / 4 * τ⁻¹ ^ N) := by
  sorry

/-- A19.2 on the ring, with the same term at every site. `module: link-interaction.ring` -/
theorem isBandApproximation_linkRing {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (hK : 0 ≤ K) (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0)
    {sh : SpinWords n d →L[ℂ] SpinWords n d} (hsh : IsBinShift (spinWordBasis n d) sh)
    (hKsh : sh ∘L K = K ∘L sh) :
    ∃ τ₀ c : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ e : ℝ,
      0 ≤ linkRing K τ - (e : ℂ) • 1 ∧ (∃ ψ, ψ ≠ 0 ∧ (linkRing K τ - (e : ℂ) • 1) ψ = 0) ∧
        IsBandApproximation (linkRing K τ - (e : ℂ) • 1) K (linkRingInsert n d) (c * τ) (c * τ)
          (3 / 4 * τ⁻¹ ^ n) := by
  sorry

/-- The Hamiltonian of links is one cyclic nearest-neighbour energy with Hermitian factors.
`module: link-interaction.pair` -/
theorem exists_pairEnergy_eq_linkRing {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (τ : ℝ) :
    ∃ P Q : LinkLetter n d × LinkLetter n d → Matrix (LinkLetter n d) (LinkLetter n d) ℂ,
      (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ pairEnergy n P Q = linkRing K τ := by
  sorry

/-- A20.1, with the cost of the letters that are not allowed. `module: static-chain.main` -/
theorem isBandApproximation_chain {n : ℕ} [NeZero n] {X S : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype S] [DecidableEq S] (hn : 2 ≤ n) (P Q : S → Matrix X X ℂ)
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {e₀ : ℝ}
    (hL : 0 ≤ pairEnergy n P Q - (e₀ : ℂ) • 1)
    (hL0 : ∃ ψ, ψ ≠ 0 ∧ (pairEnergy n P Q - (e₀ : ℂ) • 1) ψ = 0) :
    ∃ R₀ : ℕ, ∀ R, R₀ ≤ R → ∀ _ : NeZero (n * R), ∃ e : ℝ,
      let L := chainHamiltonian n R P Q - (e : ℂ) • 1
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L (pairEnergy n P Q - (e₀ : ℂ) • 1) (chainInsert n R X S)
          (32 / (R : ℝ) ^ 12) (16384 / (R : ℝ) ^ 6) (3 / 4 * (R : ℝ) ^ 30) := by
  sorry

end CftAnyons

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A19 and A20 on the rings of a site: every nonnegative cyclic spin energy with minimum zero is
the low band of a static Hamiltonian, nonnegative at all punctures. The parameter `τ` is chosen
first, then the number `R` of blocks. The energies off the band are only bounded below by the
prescribed `G`: the discarded states of the links cost about `τ⁻¹ ^ n`, which does not grow with
`R`. So the heat is not a consequence of the band estimate, because the dimension of the ring grows
with `R`. It is a separate output, for blocks of logarithmic size.
`module: static-site-hamiltonian.main` -/
theorem exists_staticSiteHamiltonian (D D' : (Center.isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] [IsStandard D.obj.1 D'.obj.1] (hD : IsCentralPairing D D')
    {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n) (K : SpinWords n d →L[ℂ] SpinWords n d)
    (hK : 0 ≤ K) (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0) {sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hsh : IsBinShift (spinWordBasis n d) sh) (hKsh : sh ∘L K = K ∘L sh) {ε : ℝ} (hε : 0 < ε)
    (G T a : ℝ) (hT : 1 ≤ T) :
    ∃ (τ : ℝ) (R₀ : ℕ), 0 < τ ∧ ∀ (R m : ℕ) (_ : 0 < m) (_ : R₀ ≤ R)
      (_ : (m : ℝ) ≤ a * (1 + Real.log (n * R : ℕ))) (h : 2 ≤ n * R)
      (_ : NeZero (n * (R * m)))
      (b : ChainLetter (LinkLetter n d) (LinkLetter n d × LinkLetter n d) →
        (𝟙_ C ⟶ tensorPow D.obj.1 m)), IsUnitCopies b →
      ∃ S : StageAlgebra C D.obj.1 (n * (R * m)),
        IsStaticHamiltonian D.obj.1 D'.obj.1 h (Nat.mul_assoc _ _ _) b K τ S ∧
        0 ≤ ((stageEquiv D.obj.1 _ S : naturalFamilyAlgebra C D.obj.1 (n * (R * m))) :
          PunctureSum C D.obj.1 (n * (R * m)) →L[ℂ] PunctureSum C D.obj.1 (n * (R * m))) ∧
        (∃ ω : NeutralRing C D.obj.1 (n * (R * m)), ‖ω‖ = 1 ∧ stageProjection D.obj.1 _ S ω = 0) ∧
        (∃ (h2 : 2 * m + (n * (R * m) - 2 * m) = n * (R * m))
          (x : Fin (n * R) → StageAlgebra C D.obj.1 (n * (R * m))), S = ∑ i, x i ∧
          ∀ i, IsSelfAdjoint (x i) ∧ ‖x i‖ ≤ 2 * (R : ℝ) ^ 36 ∧
            x i ∈ stageArc D.obj.1 D'.obj.1 h2 ((i.val * m : ℕ) : ZMod (n * (R * m)))) ∧
        (∀ p : Puncture C, Commute
          (ringOp p.dual (ringRotation p.obj.obj D.obj.1 D'.obj.1 (n * (R * m))).toLinearMap ^
            (R * m))
          (block ((stageEquiv D.obj.1 _ S : naturalFamilyAlgebra C D.obj.1 (n * (R * m))) :
            PunctureSum C D.obj.1 _ →L[ℂ] _) p p)) ∧
        IsBandApproximation (stageProjection D.obj.1 _ S) K (staticCode b) ε ε G ∧
        ∀ t : ℝ, T⁻¹ ≤ t → t ≤ T → extendedTraceNorm
          (exp ((-t : ℂ) • stageProjection D.obj.1 _ S) -
            staticCode b ∘L exp ((-t : ℂ) • K) ∘L adjoint (staticCode b)) ≤
              ENNReal.ofReal ε := by
  sorry

/-- A21.2 and A22.1: every net with a finite spin tower is statically realised on every unit site.
The dual is any dual in the centre with a standard pairing.
`module: static-vacuum-limit.main` -/
theorem UnitSite.isStaticallyRealised (u : UnitSite C)
    {D' : (Center.isUnitary C).FullSubcategory} [ExactPairing u.unitaryObj.obj.1 D'.obj.1]
    [IsStandard u.unitaryObj.obj.1 D'.obj.1] (hD : IsCentralPairing u.unitaryObj D')
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hRot : A.IsRotationCovariant Rot) (hHaag : A.IsHaagDual)
    (hinner : A.IsInnerContinuous) (hT : Nonempty (FiniteSpinTower A Rot X)) :
    IsStaticallyRealised u.unitaryObj.obj.1 D'.obj.1 A Rot X := by
  sorry

/-- The clauses for a statically realised net. `module: static-clauses.main` -/
theorem IsStaticallyRealised.clauses {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (hdyn : NetDynamics A.vacuum Rot X) (hA : IsStaticallyRealised Y Y' A Rot X) :
    HasStaticClauses Y Y' A Rot X := by
  sorry

private theorem nonempty_spinTower {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : IsRationalVacuumNet A Rot X) : Nonempty (FiniteSpinTower A Rot X) := by
  have := hA.dynamics.separableSpace
  have hin := hA.additive.isInnerContinuous hA.rotation
  obtain ⟨U, hU, hUc⟩ := hA.implementers
  have hsplit := hA.split.hasSpatialSplit A hA.rotation hA.additive hA.haag
  obtain ⟨c, -⟩ := A.exists_cyclicVectorCode hA.rotation hA.additive hA.haag hsplit hU hUc
    ((CircleNet.hasLocalRigidity_iff_hasChargeCancellation hA.haag hA.additive hin).2 hA.rigid)
  exact nonempty_finiteSpinTower _ _ _ hA.dynamics c

/-- **The common vacuum theorem without a clock**, for completely rational nets, chiral and full,
with trace-class heat. The hypotheses are those of `uniformInverse_completelyRational`. The lattice
Hamiltonians have no clock: they are static, nonnegative at every puncture, and the comparison maps
are the spin encodings of the tower followed by product codes. The energies come from the supplied net, the couplings grow, and nothing selects
an interaction from `𝒞`. `module: static-uniform-inverse.main` -/
theorem staticUniformInverse (u : UnitSite C) :
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      (∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : LocalMobiusNet H) (X : H →L[ℂ] H),
        IsCompletelyRationalVacuumNet A.toCircleNet (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X →
        (∀ t : ℝ, (A.U (mobiusRot t) : H →L[ℂ] H) = stripUnitary X t) →
        HasStaticClauses u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet
          (fun x ↦ A.U (mobiusRot (2 * Real.pi * x))) X) ∧
      ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CylinderNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsCompletelyRationalVacuumNet A.timeZeroNet Rot X → A.IsMobiusCovariant →
        A.IsTimeCovariant (stripUnitary X) →
        HasStaticClauses u.unitaryObj.obj.1 D'.obj.1 A.timeZeroNet Rot X ∧
        ∀ O : DoubleCone, (A.algebras O : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer
          (⋃ (s : ℝ) (I : ProperArc)
            (_ : closure ((· + (s, s)) '' (I.timeZeroCone : Set (ℝ × ℝ))) ⊆ O),
            (fun Z : H →L[ℂ] H ↦ stripUnitary X s * Z * star (stripUnitary X s)) ''
              (A.timeZeroNet.algebras I : Set (H →L[ℂ] H)))) := by
  obtain ⟨D', P, hP, hD⟩ := u.exists_standardDual
  have key {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
      (hA : IsRationalVacuumNet A Rot X) :
      HasStaticClauses u.unitaryObj.obj.1 D'.obj.1 A Rot X :=
    (u.isStaticallyRealised hD hA.dynamics hA.rotation hA.haag
      (hA.additive.isInnerContinuous hA.rotation) (nonempty_spinTower hA)).clauses hA.dynamics
  refine ⟨D', P, hP, hD, fun A X hA _ ↦ key hA.isRationalVacuumNet, fun A Rot X hA hcov hV ↦ ?_⟩
  have h := hA.isRationalVacuumNet
  exact ⟨key h, fun O ↦ A.generated_by_time_translates hcov
    (h.additive.isInnerContinuous h.rotation) h.additive hV O⟩

end CategoryTheory.Center
