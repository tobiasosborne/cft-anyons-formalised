import VTF
import LimA
import LV

/-! Draft of `lattice-time-width` (L57 §4). -/

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology MeasureTheory
open scoped BigOperators DaggerCategory InnerProductSpace

noncomputable section
universe v u

namespace CftAnyons

/-- `band`. One stage. A Hamiltonian `B` with an invariant band `W` on which it is close to `Q`, where `Q` acts on
the code `E` as the generator of the heat `X` and is large on its complement, has short averages close to those of
the net, in operator norm. The polar step of L57 §4 is not needed: only the unitary Duhamel estimate on the band. -/
theorem exists_norm_average_sub_le {f : ℝ → ℂ} (hf : Integrable f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε S : ℝ, 0 < ε ∧ 0 < S ∧ ∀ {E' 𝒳 H : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
      [FiniteDimensional ℂ E'] [CompleteSpace E'] [NormedAddCommGroup 𝒳] [InnerProductSpace ℂ 𝒳]
      [FiniteDimensional ℂ 𝒳] [CompleteSpace 𝒳] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (B : E' →L[ℂ] E') (_ : IsSelfAdjoint B) (Q : 𝒳 →L[ℂ] 𝒳) (_ : IsSelfAdjoint Q)
      (W : 𝒳 →ₗᵢ[ℂ] E') (_ : ∀ x, B (W x) ∈ LinearMap.range W.toLinearMap)
      (_ : ∀ x y, ‖⟪W x, B (W y)⟫_ℂ - ⟪x, Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
      (X : H →L[ℂ] H) (_ : 0 ≤ X) (_ : X ≤ 1) (_ : Function.Injective X)
      (E : H →L[ℂ] 𝒳) (_ : IsStarProjection (adjoint E ∘L E))
      (_ : ∀ t : ℝ, NormedSpace.exp (((t : ℂ) * Complex.I) • Q) ∘L E = E ∘L stripUnitary X t)
      (Λ : H →L[ℂ] E') (_ : ‖Λ‖ ≤ 1) (_ : ‖W.toContinuousLinearMap ∘L E - Λ‖ ≤ ε)
      (g : ℝ) (_ : ∀ x, adjoint E x = 0 → g * ‖x‖ ^ 2 ≤ (⟪x, Q x⟫_ℂ).re)
      (_ : ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, g * ‖x‖ ^ 2 ≤ (⟪x, B x⟫_ℂ).re)
      (η : ℝ) (_ : 0 < η) (_ : η ≤ 1) (_ : S ≤ η * g) (φ : E'),
      ‖(∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • NormedSpace.exp (((t : ℂ) * Complex.I) • B) φ) -
        Λ (∫ t : ℝ, ((η : ℂ)⁻¹ * f (t / η)) • stripUnitary X t (adjoint Λ φ))‖ ≤ ρ * ‖φ‖ := by
  sorry

end CftAnyons

namespace CategoryTheory.Center
open CftAnyons.UnitChart
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
  {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
  {W : LatticeSchedule Y T.n T.d T.c}

/-- `width`. Every sequence of widths that tends to zero more slowly than the inverse padding `1 / c k` of the spin
tower resolves the physical space. -/
theorem LatticeVacuumModel.isTimeResolution (𝓛 : LatticeVacuumModel Y Y' T W) (hn : 2 ≤ T.n 0)
    (hdyn : NetDynamics A.vacuum Rot X) {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f) (hf1 : ∫ u, f u = 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (hη0 : Tendsto η atTop (𝓝 0))
    (hηc : Tendsto (fun k ↦ η k * T.c k) atTop atTop) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f η := by
  sorry

/-- `inverse_cells`. With `n² ≤ c`, as `spin-tower-repad.ready` gives, the inverse number of coarse cells is such a
width: L57 §4. -/
theorem LatticeVacuumModel.isTimeResolution_inv (𝓛 : LatticeVacuumModel Y Y' T W) (hn : 2 ≤ T.n 0)
    (hc : ∀ k, (T.n k : ℝ) ^ 2 ≤ T.c k)
    (hdyn : NetDynamics A.vacuum Rot X) {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) {f : ℝ → ℂ} (hf : Integrable f) (hf1 : ∫ u, f u = 1) :
    IsTimeResolution (fun k ↦ stageProjection Y _ (𝓛.h k)) j J f fun k ↦ (T.n k : ℝ)⁻¹ := by
  have hn0 (k) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  have h0 (k) : (0 : ℝ) < T.n k := by exact_mod_cast (show 0 < T.n k by linarith [hn0 k])
  have h1 : Tendsto (fun k ↦ (T.n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 2).trans (hn0 k)) tendsto_id)
  refine 𝓛.isTimeResolution hn hdyn Q hf hf1 (fun k ↦ inv_pos.2 (h0 k)) (tendsto_inv_atTop_zero.comp h1)
    (tendsto_atTop_mono (fun k ↦ ?_) h1)
  calc (T.n k : ℝ) = (T.n k : ℝ)⁻¹ * (T.n k : ℝ) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc k) (inv_pos.2 (h0 k)).le

end CategoryTheory.Center
