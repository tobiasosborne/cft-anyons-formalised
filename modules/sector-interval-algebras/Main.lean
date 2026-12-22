import CftAnyons.Defs.SectorClauses
import CftAnyons.Defs.ExteriorComparison
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.TwistMatching
open CategoryTheory MonoidalCategory ExactPairing CftAnyons Filter Topology ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace
universe w v u
namespace CategoryTheory.Center
theorem SectorModel.mem_jointCompression {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] {K : ι → Type w}
    [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {ζ : ι → Puncture C} {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀} {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}
    (𝓛 : SectorModel Y Y' P F T W) (hζ : IsTwistMatching ζ spin) (hA : A.IsInnerContinuous)
    (hπ : ∀ s, A.IsLocallyNormalFamily Set.univ (π s)) {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)]
    [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
    {j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G s} {J : ∀ s, K s →ₗᵢ[ℂ] G s}
    {σ : ∀ s k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)}
    (hJ : ∀ s ξ, Tendsto (fun k ↦ j s k ((𝓛.tower s).Λ k ξ)) atTop (𝓝 (J s ξ)))
    (hσ : ∀ s k x ψ, σ s k x (j s k ψ) = j s k (stagePunctureProjection (ζ s) Y _ x ψ))
    (hα : ∀ s k x, σ s (k + 1) (𝓛.α k x) = σ s k x) (s₀ : ι) (I : ProperArc)
    {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : (fun s ↦ π s I a) ∈ 𝓛.jointCompression s₀ J σ I := by
  sorry

theorem SectorModel.exists_of_mem_jointCompression {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C]
    {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ι : Type*} [Fintype ι] {K : ι → Type w}
    [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {ζ : ι → Puncture C} {P : SectorProbe ζ} {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X₀ : H →L[ℂ] H} {F : FiniteSpinTower A Rot X₀} {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)}
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    {T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s)} {W : SectorSchedule Y P F.n F.d F.c}
    (𝓛 : SectorModel Y Y' P F T W) (hζ : IsTwistMatching ζ spin) (hA : A.IsInnerContinuous)
    (hπ : ∀ s, A.IsLocallyNormalFamily Set.univ (π s)) {G : ι → Type*} [∀ s, NormedAddCommGroup (G s)]
    [∀ s, InnerProductSpace ℂ (G s)] [∀ s, CompleteSpace (G s)]
    {j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (W.size k) →ₗᵢ[ℂ] G s} {J : ∀ s, K s →ₗᵢ[ℂ] G s}
    {σ : ∀ s k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G s →L[ℂ] G s)}
    (hJ : ∀ s ξ, Tendsto (fun k ↦ j s k ((𝓛.tower s).Λ k ξ)) atTop (𝓝 (J s ξ)))
    (hσ : ∀ s k x ψ, σ s k x (j s k ψ) = j s k (stagePunctureProjection (ζ s) Y _ x ψ))
    (hα : ∀ s k x, σ s (k + 1) (𝓛.α k x) = σ s k x) (s₀ : ι) (I : ProperArc)
    (hHD : A.IsHaagDual) {o : ι} (ho : Nonempty ((ζ o).obj.obj.1 ≅ 𝟙_ C)) (V : K o ≃ₗᵢ[ℂ] H)
    (hV : ∀ I, ∀ a ∈ A.algebras I, ∀ ξ, V (π o I a ξ) = a (V ξ)) (hT : ∀ k ξ, (T o).T k ξ = F.T k (V ξ))
    {ℓ : ℝ} (hℓ : ∀ s, s ≠ o → F.HasExteriorComparison (π s) (T s).T ℓ) (hI : I.IsShorterThan ℓ)
    {B : ∀ s, K s →L[ℂ] K s} (hB : B ∈ 𝓛.jointCompression s₀ J σ I) :
    ∃ a ∈ A.algebras I, B = fun s ↦ π s I a := by
  sorry

end CategoryTheory.Center
