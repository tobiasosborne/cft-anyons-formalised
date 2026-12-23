/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LatticeCorrelation
public import CftAnyons.Defs.LatticeVacuumModel
public import CftAnyons.Defs.VacuumScalingLimit
import CftAnyons.Results.Limits.ScalingLimitProducts
import CftAnyons.Results.Limits.ScalingLimitVacuum
import CftAnyons.Results.Nets.ProductCorrelations

/-!
# The correlation length of lattice states that converge to a vacuum

Let states of rings of sites converge to the vacuum of a net along bounded local representatives. If
the vacuum is cyclic for the algebra of one arc and the algebra of a second arc at a positive
distance is not scalar, then the correlation length of the states is, up to a logarithm, at least of
the order of the size of the ring. The ground states of every vacuum scaling limit converge in this
way, in particular those of the lattice models of L94.
-/

@[expose] public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- States that converge to the vacuum of a net with bounded local representatives have no
correlation length much shorter than the ring: at most by the logarithm of its size.
`module: correlation-length-bound.length` -/
theorem HasVacuumRepresentatives.exists_forall_correlationLength_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] {loc : ∀ k, ProperArc → Set (𝔄 k)}
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H} (hω : HasVacuumRepresentatives l loc ω A)
    {I J : ProperArc} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') (hIJ : I.IsSeparatedBy J δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) (M : κ → ℕ) (C p : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in l, ∀ ξ : ℝ, 0 < ξ → HasCorrelationDecay (loc k) (ω k) (M k) C p ξ →
      δ * M k ≤ ξ * (c₀ + p * Real.log (1 + M k)) := by
  obtain ⟨I', J', hI, hJ', hs⟩ := hIJ.exists_superarcs hδ.le hδ'
  obtain ⟨a, ha, b, hb, hab⟩ :=
    A.exists_covariance_ne_zero (hIJ.disjoint (hδ.trans hδ').le) hcyc hJ
  obtain ⟨x, y, B, hB, hx, hy, hxy⟩ := hω hI hJ' a ha b hb
  have hγ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have hlim := (hxy.sub (hx.mul hy)).norm
  set γ := ‖⟪A.vacuum, a (b A.vacuum)⟫_ℂ - ⟪A.vacuum, a A.vacuum⟫_ℂ * ⟪A.vacuum, b A.vacuum⟫_ℂ‖
  refine ⟨max 1 (Real.log (2 * C * max B 1 ^ 2 / γ)), by positivity, ?_⟩
  filter_upwards [hB, hlim.eventually_const_lt (half_lt_self hγ)] with k ⟨hxI, hyJ, hxB, hyB⟩ hk ξ
    hξ hdec
  have h1 := hk.trans_le (hdec hδ.le hs _ hxI _ hyJ)
  have hM : (0 : ℝ) < 1 + M k := by positivity
  have hE := Real.exp_pos (-(M k * δ / ξ))
  have hP := Real.rpow_pos_of_pos hM p
  have hC : 0 < C := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h hP.le) hE.le) (by positivity : 0 ≤ ‖x k‖ * ‖y k‖)
    linarith
  have h2 : γ / 2 < C * (1 + (M k : ℝ)) ^ p * Real.exp (-(M k * δ / ξ)) * max B 1 ^ 2 := by
    refine h1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [sq]
    exact mul_le_mul (hxB.trans (le_max_left _ _)) (hyB.trans (le_max_left _ _)) (norm_nonneg _)
      (by positivity)
  have h3 : Real.exp (M k * δ / ξ) < 2 * C * max B 1 ^ 2 / γ * (1 + (M k : ℝ)) ^ p := by
    have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (M k * δ / ξ))
    have he : Real.exp (-(M k * δ / ξ)) * Real.exp (M k * δ / ξ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hγ]
    calc _ = 2 * (γ / 2 * Real.exp (M k * δ / ξ)) := by ring
      _ < 2 * (C * (1 + (M k : ℝ)) ^ p * Real.exp (-(M k * δ / ξ)) * max B 1 ^ 2 *
          Real.exp (M k * δ / ξ)) := by linarith
      _ = 2 * C * max B 1 ^ 2 * (1 + (M k : ℝ)) ^ p *
          (Real.exp (-(M k * δ / ξ)) * Real.exp (M k * δ / ξ)) := by ring
      _ = _ := by rw [he, mul_one]
  have h4 := (Real.lt_log_iff_exp_lt (by positivity)).2 h3
  rw [Real.log_mul (by positivity) hP.ne', Real.log_rpow hM] at h4
  have h5 := h4.le.trans (add_le_add_left (le_max_right 1 _) _)
  rw [div_le_iff₀ hξ] at h5
  linarith

/-- On rings of growing size a fixed length is a correlation length of no state far enough along the
filter.
`module: correlation-length-bound.unbounded` -/
theorem HasVacuumRepresentatives.not_hasCorrelationDecay
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] {loc : ∀ k, ProperArc → Set (𝔄 k)}
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H} (hω : HasVacuumRepresentatives l loc ω A)
    {I J : ProperArc} {δ : ℝ} (hδ : 0 < δ) (hIJ : I.IsSeparatedBy J δ)
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) {M : κ → ℕ} (hM : Tendsto M l atTop) (C p ξ : ℝ)
    (hξ : 0 < ξ) :
    ∀ᶠ k in l, ¬HasCorrelationDecay (loc k) (ω k) (M k) C p ξ := by
  obtain ⟨c₀, -, h⟩ :=
    hω.exists_forall_correlationLength_ge (half_pos hδ) (half_lt_self hδ) hIJ hcyc hJ M C p
  have ho : (fun s : ℝ ↦ (ξ * c₀ + δ / 2) + ξ * p * Real.log s) =o[atTop] (id : ℝ → ℝ) :=
    (Asymptotics.isLittleO_const_id_atTop _).add (Real.isLittleO_log_id_atTop.const_mul_left _)
  have hM' : Tendsto (fun k ↦ 1 + (M k : ℝ)) l atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hM)
  filter_upwards [h, hM'.eventually (ho.def (show 0 < δ / 4 by positivity))] with k hk hs hdec
  have h1 := hk ξ hξ hdec
  have h2 := (le_abs_self _).trans hs
  have h3 : (0 : ℝ) < 1 + M k := by positivity
  rw [id, Real.norm_eq_abs, abs_of_pos h3] at h2
  nlinarith

/-- In a vacuum scaling limit, vectors of the rings that converge to the vacuum, up to phases, have
bounded local representatives. `module: correlation-length-bound.vectors` -/
theorem IsVacuumScalingLimit.hasVacuumRepresentatives
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A) (ψ : ∀ k, K k)
    (θ : ℕ → ℂ) (hθ : ∀ k, ‖θ k‖ = 1)
    (hψ : Tendsto (fun k ↦ θ k • j k (ψ k)) atTop (𝓝 (J A.vacuum))) :
    HasVacuumRepresentatives atTop (fun k I ↦ (L.arc k I : Set (O.𝔄 k)))
      (fun k x ↦ ⟪ψ k, O.π k x (ψ k)⟫_ℂ) A := by
  intro I I' J₁ J₁' hI hJ a ha b hb
  obtain ⟨x, M, hx, hxM, hxa, hxa'⟩ := Q.representatives hrep hI a ha
  obtain ⟨y, N, hy, hyN, hyb, -⟩ := Q.representatives hrep hJ b hb
  set u : ℕ → G := fun k ↦ θ k • j k (ψ k)
  -- expectations are taken in the vectors `u k`, which converge to the vacuum
  have hu (k : ℕ) (z : O.𝔄 k) : ⟪ψ k, O.π k z (ψ k)⟫_ℂ = ⟪u k, σ k z (u k)⟫_ℂ := by
    simp only [u, map_smul, Q.rep_emb, inner_smul_left, inner_smul_right, (j k).inner_map_map]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]
    simp
  have key (z : ∀ k, O.𝔄 k) (R : ℝ) (hz : ∀ k, ‖z k‖ ≤ R) (ζ : G)
      (hζ : Tendsto (fun k ↦ σ k (z k) (J A.vacuum)) atTop (𝓝 ζ)) :
      Tendsto (fun k ↦ σ k (z k) (u k)) atTop (𝓝 ζ) := by
    have h0 : Tendsto (fun k ↦ R * ‖u k - J A.vacuum‖) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hψ).const_mul R
    have h1 : Tendsto (fun k ↦ σ k (z k) (u k - J A.vacuum)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((NonUnitalStarAlgHom.norm_apply_le (σ k) (z k)).trans (hz k)) (norm_nonneg _))) h0
    simpa using h1.add hζ
  have hxs : ∀ k, ‖star (x k)‖ ≤ M := fun k ↦ (norm_star (x k)).trans_le (hxM k)
  have h1 := key x M hxM _ (hxa A.vacuum)
  have h2 := key y N hyN _ (hyb A.vacuum)
  have h3 := key _ M hxs _ (hxa' A.vacuum)
  refine ⟨x, y, max M N, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hx, hy] with k h h'
    exact ⟨h, h', (hxM k).trans (le_max_left _ _), (hyN k).trans (le_max_right _ _)⟩
  · simpa only [hu, J.inner_map_map] using hψ.inner (𝕜 := ℂ) h1
  · simpa only [hu, J.inner_map_map] using hψ.inner (𝕜 := ℂ) h2
  · have h4 := h3.inner (𝕜 := ℂ) h2
    rw [J.inner_map_map, adjoint_inner_left] at h4
    refine h4.congr fun k ↦ ?_
    change _ = ⟪ψ k, O.π k (x k * y k) (ψ k)⟫_ℂ
    rw [hu, map_mul, map_star, star_eq_adjoint, adjoint_inner_left]
    rfl

/-- In particular the ground states of the Hamiltonians.
`module: correlation-length-bound.ground_states` -/
theorem IsVacuumScalingLimit.hasVacuumRepresentatives_ground
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : ℕ → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    {S : StageTower K H} {O : S.Observables} {L : O.Local} {h : ∀ k, O.𝔄 k} {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    {j : ∀ k, K k →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G} {σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit L h A X j J σ) (hrep : L.Represents A)
    (hh : ∀ k, IsSelfAdjoint (h k)) (hdyn : NetDynamics A.vacuum Rot X)
    (hsurj : ∀ k, Function.Surjective (O.π k)) (ψ : ∀ k, K k) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, O.π k (h k) (ψ k) = (E k : ℂ) • ψ k) (hE' : ∀ k, (E k : ℂ) • 1 ≤ O.π k (h k)) :
    HasVacuumRepresentatives atTop (fun k I ↦ (L.arc k I : Set (O.𝔄 k)))
      (fun k x ↦ ⟪ψ k, O.π k x (ψ k)⟫_ℂ) A := by
  obtain ⟨-, -, h⟩ := Q.vacuum hh hdyn hsurj
  obtain ⟨-, ⟨θ, hθ, hlim⟩, -⟩ := h ψ E hψ hE hE'
  exact Q.hasVacuumRepresentatives hrep ψ θ hθ hlim

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing in
/-- The rings of L94: the ground states of the lattice model of a net have no correlation length
much shorter than the ring. `module: correlation-length-bound.rings` -/
theorem _root_.CategoryTheory.Center.LatticeVacuumModel.correlationLength_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c} (𝓛 : LatticeVacuumModel Y Y' T W)
    (hrep : 𝓛.loc.Represents A) (hsurj : ∀ k, Function.Surjective (𝓛.obs.π k)) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) (hdyn : NetDynamics A.vacuum Rot X)
    {I I' : ProperArc} {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ') (hI : I.IsSeparatedBy I' δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hI' : ∃ b ∈ A.algebras I', ∀ z : ℂ, b ≠ z • 1)
    (ψ : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, stageProjection Y _ (𝓛.h k) (ψ k) = (E k : ℂ) • ψ k)
    (hE' : ∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) (c p : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop, ∀ ξ : ℝ, 0 < ξ →
      HasCorrelationDecay (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k))))
        (fun x ↦ ⟪ψ k, stageProjection Y _ x (ψ k)⟫_ℂ) (W.size k) c p ξ →
      δ * W.size k ≤ ξ * (c₀ + p * Real.log (1 + W.size k)) := by
  obtain ⟨c₀, h0, h⟩ := (Q.hasVacuumRepresentatives_ground hrep 𝓛.isSelfAdjoint hdyn hsurj ψ E hψ
    hE hE').exists_forall_correlationLength_ge hδ hδ' hI hcyc hI' W.size c p
  exact ⟨c₀, h0, h⟩

end CftAnyons
