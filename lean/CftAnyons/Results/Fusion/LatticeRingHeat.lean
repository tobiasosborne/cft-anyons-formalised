/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.ClockGate
public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.Defs.NeutralRing
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.RingRotation
public import CftAnyons.Defs.RingSpace
public import CftAnyons.Defs.SiteCode
public import CftAnyons.Defs.SiteHamiltonian
public import CftAnyons.Defs.StageAlgebra
public import CftAnyons.Defs.StripUnitary
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.Defs.UnitSite
import CftAnyons.ForMathlib.ExponentialShift
import CftAnyons.Results.Carrier.NeutralRingHeat
import CftAnyons.Results.Carrier.NeutralRingIdle
import CftAnyons.Results.Carrier.NeutralSpinHeatBound
import CftAnyons.Results.Carrier.TraceNorm
import CftAnyons.Results.Fusion.ClockGroupCode
import CftAnyons.Results.Fusion.LatticeAnnulus
import CftAnyons.Results.Fusion.NestedBlockBend
import CftAnyons.Results.Fusion.SiteClockHamiltonian
import CftAnyons.Results.Fusion.SpinTowerRepad
import CftAnyons.Results.Fusion.StageAlgebra
import CftAnyons.Results.Limits.ExtendedTraceNorm

/-!
# Heat, real times and rotation on the comparison maps

On the comparison maps the clock Hamiltonian of the ring of sites approximates the dynamics of the
net: the heat converges in trace norm, the real time evolution in norm uniformly on bounded times,
and the rotation by one group is the rotation of the net through `1 / n`. A shift that tends to zero
makes the heats of the ring contractions at all punctures together. The estimates are those of the
clock on the ring of blocks, carried over by the unitary regrouping.
-/

@[expose] public section

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing CftAnyons
open ContinuousLinearMap Filter Set Topology
open scoped BigOperators DaggerCategory InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The trace norm of a nonnegative operator is its trace. -/
private theorem traceNorm_eq_re_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {S : E →L[ℂ] E} (hS : 0 ≤ S) :
    traceNorm S = (LinearMap.trace ℂ E (S : E →ₗ[ℂ] E)).re := by
  have h := congrArg Complex.re (traceNorm_of_nonneg S hS)
  rwa [Complex.ofReal_re] at h

/-- The trace norm of the heat of a nonnegative operator is its trace. -/
private theorem traceNorm_exp_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {K : E →L[ℂ] E} (hK : 0 ≤ K) (t : ℝ) :
    traceNorm (NormedSpace.exp (-t • K)) =
      (LinearMap.trace ℂ E (NormedSpace.exp (-t • K) : E →L[ℂ] E)).re := by
  have h1 : IsSelfAdjoint K := .of_nonneg hK
  have hs : IsSelfAdjoint (-t • K) := IsSelfAdjoint.smul (.all _) h1
  exact traceNorm_eq_re_trace hs.exp_nonneg

/-- The estimate of `tendsto_heat` at one stage. -/
private theorem traceNorm_smul_sub_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] {C : F →L[ℂ] E} (hC : adjoint C ∘L C = 1)
    (G : E →L[ℂ] E) {S Z Q : F →L[ℂ] F} (hQ : IsStarProjection Q) {r c M : ℝ} (hr : 0 ≤ r)
    (hS : S = Z + (r : ℂ) • (1 - Q)) (hM : traceNorm S ≤ M) :
    traceNorm ((c : ℂ) • G - C ∘L Z ∘L adjoint C) ≤
      |c - 1| * (traceNorm (G - C ∘L S ∘L adjoint C) + M) + traceNorm (G - C ∘L S ∘L adjoint C) +
        Module.finrank ℂ F * r := by
  have hCn : ‖C‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self C).2 hC x, one_mul]
  have hconj (O : F →L[ℂ] F) : traceNorm (C ∘L O ∘L adjoint C) ≤ traceNorm O := by
    refine (traceNorm_comp_comp_le _ _ _).trans ?_
    have h1 : ‖adjoint C‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map C).trans_le hCn
    have h0 := traceNorm_nonneg O
    calc ‖C‖ * traceNorm O * ‖adjoint C‖ ≤ 1 * traceNorm O * 1 := by gcongr
      _ = _ := by ring
  have hQt : traceNorm (1 - Q) ≤ Module.finrank ℂ F := by
    have h2 := traceNorm_eq_re_trace hQ.nonneg
    rw [traceNorm_eq_re_trace hQ.one_sub.nonneg, toLinearMap_sub, map_sub, toLinearMap_one,
      LinearMap.trace_one, Complex.sub_re, ← h2, Complex.natCast_re]
    linarith [traceNorm_nonneg Q]
  have hGt : traceNorm G ≤ traceNorm (G - C ∘L S ∘L adjoint C) + M := by
    have : G = (G - C ∘L S ∘L adjoint C) + C ∘L S ∘L adjoint C := by abel
    calc traceNorm G = traceNorm ((G - C ∘L S ∘L adjoint C) + C ∘L S ∘L adjoint C) := by rw [← this]
      _ ≤ _ := (traceNorm_add_le _ _).trans (add_le_add le_rfl ((hconj S).trans hM))
  have hdec : (c : ℂ) • G - C ∘L Z ∘L adjoint C =
      (((c - 1 : ℝ) : ℂ) • G + (G - C ∘L S ∘L adjoint C)) +
        (r : ℂ) • (C ∘L (1 - Q) ∘L adjoint C) := by
    have h1 : C ∘L S ∘L adjoint C =
        C ∘L Z ∘L adjoint C + (r : ℂ) • (C ∘L (1 - Q) ∘L adjoint C) := by
      rw [hS, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    rw [h1]
    push_cast
    rw [sub_smul, one_smul]
    abel
  rw [hdec]
  refine (traceNorm_add_le _ _).trans
    (add_le_add ((traceNorm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_)
  · rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hGt (abs_nonneg _)
  · rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hconj _).trans hQt) hr

/-- Heats that approximate the spin heats on isometric copies of the spin spaces approximate the
net heat through the encodings, also after factors that tend to one. -/
private theorem FiniteSpinTower.tendsto_heat {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℂ (E k)] [∀ k, FiniteDimensional ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (C : ∀ k, SpinWords (T.n k) (T.d k) →L[ℂ] E k) (hC : ∀ k, adjoint (C k) ∘L C k = 1)
    (G : ∀ k, E k →L[ℂ] E k) {t : ℝ} (ht : 0 < t) (hX : extendedTraceNorm (X ^ t) ≠ ⊤)
    (hG : Tendsto (fun k ↦ traceNorm (G k - C k ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (C k)))
      atTop (𝓝 0)) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 1)) :
    Tendsto (fun k ↦ extendedTraceNorm ((c k : ℂ) • G k -
      (C k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (C k ∘L T.T k))) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := T.exists_trace_exp_le ht hX
  let g (k) := traceNorm (G k - C k ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (C k))
  let F (k) := |c k - 1| * (g k + M) + g k + (T.d k : ℝ) ^ T.n k * Real.exp (-(t * T.c k))
  have hF : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |c k - 1|) atTop (𝓝 0) := by
      simpa using (hc.sub_const 1).abs
    have h2 := ((h1.mul (hG.add_const M)).add hG).add (T.tendsto_complement t ht)
    simpa [F, g] using h2
  have hle (k) : traceNorm ((c k : ℂ) • G k -
      (C k ∘L T.T k) ∘L (X ^ t) ∘L adjoint (C k ∘L T.T k)) ≤ F k := by
    have hS : NormedSpace.exp (-t • T.K k) = T.T k ∘L (X ^ t) ∘L adjoint (T.T k) +
        ((Real.exp (-(t * T.c k)) : ℝ) : ℂ) • (1 - T.T k ∘L adjoint (T.T k)) :=
      (exp_real_smul (T.K k) t).trans (T.exp_neg_K k t ht.le)
    have h := traceNorm_smul_sub_le (hC k) (G k) (c := c k) (T.energy_facts k).1
      (Real.exp_pos _).le hS ((traceNorm_exp_eq (T.K_nonneg k) t).trans_le (hM k))
    have h4 : (Module.finrank ℂ (SpinWords (T.n k) (T.d k)) : ℝ) = (T.d k : ℝ) ^ T.n k := by
      simp [SpinWords, ZMod.card]
    rw [h4] at h
    rw [ContinuousLinearMap.adjoint_comp]
    exact h
  have h0 : Tendsto (fun k ↦ ENNReal.ofReal (F k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k ↦ zero_le)
    fun k ↦ ?_
  change extendedTraceNorm _ ≤ _
  rw [extendedTraceNorm_eq_traceNorm]
  exact ENNReal.ofReal_le_ofReal (hle k)

/-- Transport of the heat estimate along a unitary. -/
private theorem traceNorm_transport {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {W : E →L[ℂ] F}
    (h1 : adjoint W ∘L W = 1) (h2 : W ∘L adjoint W = 1) {A : E →L[ℂ] E} {B : F →L[ℂ] F}
    (h : B ∘L W = W ∘L A) (D : K →L[ℂ] E) (Z : K →L[ℂ] K) (t : ℝ) :
    traceNorm (NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L adjoint (W ∘L D)) ≤
      traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) := by
  have hWn : ‖W‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [(ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 h1 x, one_mul]
  have he : NormedSpace.exp (-t • B) ∘L W = W ∘L NormedSpace.exp (-t • A) := by
    apply exp_comp_eq_comp_exp
    ext1 x
    have := DFunLike.congr_fun h x
    change -t • B (W x) = W (-t • A x)
    rw [map_smul_of_tower]
    exact congrArg (-t • ·) this
  have hkey : NormedSpace.exp (-t • B) - (W ∘L D) ∘L Z ∘L adjoint (W ∘L D) =
      W ∘L (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) ∘L adjoint W := by
    have h3 : NormedSpace.exp (-t • B) = W ∘L NormedSpace.exp (-t • A) ∘L adjoint W := by
      calc _ = NormedSpace.exp (-t • B) ∘L (W ∘L adjoint W) := by rw [h2]; rfl
        _ = (NormedSpace.exp (-t • B) ∘L W) ∘L adjoint W := rfl
        _ = _ := by rw [he]; rfl
    rw [h3, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.adjoint_comp]
    rfl
  rw [hkey]
  refine (traceNorm_comp_comp_le _ _ _).trans ?_
  have h3 : ‖adjoint W‖ ≤ 1 := (ContinuousLinearMap.adjoint.norm_map W).trans_le hWn
  have h0 := traceNorm_nonneg (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D)
  calc ‖W‖ * traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) * ‖adjoint W‖ ≤
        1 * traceNorm (NormedSpace.exp (-t • A) - D ∘L Z ∘L adjoint D) * 1 := by gcongr
    _ = _ := by ring

/-- The encodings of a finite spin tower are contractions. -/
private theorem FiniteSpinTower.norm_T_le {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : ‖T.T k‖ ≤ 1 := by
  have h := ContinuousLinearMap.norm_adjoint_comp_self (T.T k)
  rw [T.adjoint_comp_T] at h
  nlinarith [norm_nonneg (T.T k), (T.isStarProjection k).norm_le]

end CftAnyons

namespace CategoryTheory.Center

open CftAnyons.UnitChart

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The neutral component of the Hamiltonian is the clock Hamiltonian of the neutral ring of
blocks. -/
private theorem IsSiteHamiltonian.neutral {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y']
    {n R m d M : ℕ} [NeZero n] {hR : 0 < R} {h : 2 ≤ n * R} {e : n * R * m = M}
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ tensorPow Y m)} {K : SpinWords n d →L[ℂ] SpinWords n d}
    {S : StageAlgebra C Y M} (hS : IsSiteHamiltonian Y Y' hR h e b K S) :
    letI : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
    letI := tensorPowExactPairing Y Y' m
    (stageProjection Y M S :
        RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M →L[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) Y M) ∘L
        siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e =
      siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (n * R) e ∘L
        clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y m) (dualPow Y' m) b h
          (programOnData hR K) := by
  rw [stageProjection_apply]
  exact hS Puncture.unit

/-- One shift per stage, tending to zero, makes the heats of the Hamiltonians of a tower
contractions at all punctures together. `module: lattice-ring-heat.shift` -/
theorem exists_siteShift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k)
    (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))}
    (hb : ∀ k, IsUnitCopies (b k))
    (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k))) (hSs : ∀ k, IsSelfAdjoint (S k))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k)) :
    ∃ δ : ℕ → ℝ, (∀ k, 0 ≤ δ k) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ k (t : ℝ), 0 ≤ t →
        ‖NormedSpace.exp ((-t : ℂ) • (S k + (δ k : ℂ) • (1 : StageAlgebra C Y _)))‖ ≤ 1 := by
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  refine exists_shift S fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_siteHamiltonian_le (C := C) hε
  filter_upwards [eventually_ge_atTop N₀] with k hk t ht
  have : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have h1 : T.n k ≤ T.n k * R k := Nat.le_mul_of_pos_right _ (hR0 k)
  exact hN₀ Y Y' (by have := hn' k; omega) (hR0 k) (hR k) (hN k) (Nat.mul_assoc _ _ _)
    (by have := hn' k; omega) (hsize k) (b k) (hb k) (T.K k) (T.K_nonneg k)
    ((T.norm_K_le k).trans_lt (henergy k)) (S k) (hSs k) (hS k) t ht

/-- The heat of the shifted Hamiltonian on the neutral rings converges in trace norm to the heat
of the net, carried by the comparison maps `siteCode (b k) ∘L T.T k`.
`module: lattice-ring-heat.heat` -/
theorem tendsto_siteHeat (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hX : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k)
    (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    (L : ℝ) (hlog : ∀ k, (m k : ℝ) ≤ L * (1 + Real.log (T.n k * R k : ℕ)))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))}
    (hb : ∀ k, IsUnitCopies (b k)) (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k ↦ extendedTraceNorm
      (NormedSpace.exp ((-t : ℂ) • (stageProjection Y _ (S k) + (δ k : ℂ) • 1)) -
        (siteCode (b k) ∘L T.T k) ∘L (X ^ t) ∘L adjoint (siteCode (b k) ∘L T.T k)))
      atTop (𝓝 0) := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ (k) := tensorPowExactPairing Y Y' (m k)
  have _ (k) : IsStandard (tensorPow Y (m k)) (dualPow Y' (m k)) :=
    isStandard_tensorPowExactPairing Y Y' (m k)
  have hG := tendsto_traceNorm_exp_clockHamiltonian T hn hR hN hsize
    (fun k ↦ (T.norm_K_le k).trans_lt (henergy k)) Y L hlog (fun k ↦ dualPow Y' (m k)) b hb ht
    (hX _ (half_pos ht))
  have hG' : Tendsto (fun k ↦ traceNorm (NormedSpace.exp (-t • stageProjection Y _ (S k)) -
      siteCode (b k) ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (siteCode (b k)))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ traceNorm_nonneg _) (fun k ↦ ?_) hG
    have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y (m k) (T.n k * R k)
      (Nat.mul_assoc _ _ _)
    have := traceNorm_transport hW.1 hW.2 (hS k).neutral
      (idleComparison (tensorPow Y (m k)) (hR0 k) (b k)) (NormedSpace.exp (-t • T.K k)) t
    rw [siteRegroup_comp_idleComparison Y (hR0 k) (hb k)] at this
    exact this
  have hc : Tendsto (fun k ↦ Real.exp (-t * δ k)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto _).comp (hδ.const_mul (-t))
    simpa [Function.comp_def] using this
  have := T.tendsto_heat (fun k ↦ siteCode (b k)) (fun k ↦ siteCode_isometry (hR0 k) (hb k)) _ ht
    (hX t ht) hG' _ hc
  refine this.congr fun k ↦ ?_
  rw [exp_shift]

/-- Real times: on the comparison maps the ring evolves as the net, uniformly on bounded times.
`module: lattice-ring-heat.evolution` -/
theorem tendsto_siteEvolution (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) {R m : ℕ → ℕ} (hR0 : ∀ k, 0 < R k) (hR : ∀ k, 2 ≤ R k)
    (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, T.c k < (T.n k * R k : ℕ))
    {b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k))}
    (hb : ∀ k, IsUnitCopies (b k)) (S : ∀ k, StageAlgebra C Y (T.n k * (R k * m k)))
    (hS : ∀ k, IsSiteHamiltonian Y Y' (hR0 k) (hN k) (Nat.mul_assoc _ _ _) (b k) (T.K k) (S k))
    (T₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T₀ →
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • stageProjection Y _ (S k)) ∘L
          (siteCode (b k) ∘L T.T k) -
        (siteCode (b k) ∘L T.T k) ∘L stripUnitary X t‖ ≤ ε := by
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ (k) := tensorPowExactPairing Y Y' (m k)
  have _ (k) : IsStandard (tensorPow Y (m k)) (dualPow Y' (m k)) :=
    isStandard_tensorPowExactPairing Y Y' (m k)
  have hn' (k : ℕ) : k + 2 ≤ T.n k := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [T.n_succ]; omega
  obtain ⟨N₀, hN₀⟩ := exists_norm_exp_clockHamiltonian_comp_sub_le (C := C) (T₀ := T₀) hε
  filter_upwards [eventually_ge_atTop N₀] with k hk t ht
  have : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have h1 : T.n k ≤ T.n k * R k := Nat.le_mul_of_pos_right _ (hR0 k)
  have h := hN₀ (tensorPow Y (m k)) (dualPow Y' (m k)) (by have := hn' k; omega) (hR k) (hN k)
    (by have := hn' k; omega) (hsize k) (b k) (hb k) (T.K k) (.of_nonneg (T.K_nonneg k))
    ((T.norm_K_le k).trans_lt (henergy k)) t ht
  have hW := siteRegroup_unitary (𝟙_ (Center C)) (𝟙_ C) Y (m k) (T.n k * R k) (Nat.mul_assoc _ _ _)
  have h2 := norm_evolution_transport hW.1 (hS k).neutral
    (idleComparison (tensorPow Y (m k)) (hR0 k) (b k)) (T.norm_T_le k) (T.exp_K_comp_T k t)
  rw [siteRegroup_comp_idleComparison Y (hR0 k) (hb k)] at h2
  exact h2.trans h

/-- The rotation of the ring of sites by one group is unitary and acts on the comparison maps as
the rotation of the net through `1 / n`. `module: lattice-ring-heat.rotation` -/
theorem siteRotation_comp_siteCode (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    {k R m : ℕ} (hR : 0 < R) {b : Letter (T.n k) R (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y m)}
    (hb : IsUnitCopies b) :
    let U : NeutralRing C Y (T.n k * (R * m)) →L[ℂ] NeutralRing C Y (T.n k * (R * m)) :=
      ringOp Puncture.unit.dual (ringRotation Puncture.unit.obj.obj Y Y'
        (T.n k * (R * m))).toLinearMap ^ (R * m)
    U ∈ unitary (NeutralRing C Y (T.n k * (R * m)) →L[ℂ] NeutralRing C Y (T.n k * (R * m))) ∧
      U ∘L (siteCode b ∘L T.T k) = (siteCode b ∘L T.T k) ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := by
  intro U
  let _ : ExactPairing (𝟙_ (Center C)).1 (𝟙_ C) := exactPairingUnit
  have _ : IsStandard (𝟙_ (Center C)).1 (𝟙_ C) := isStandard_tensorUnit
  let _ := tensorPowExactPairing Y Y' m
  have _ : IsStandard (tensorPow Y m) (dualPow Y' m) := isStandard_tensorPowExactPairing Y Y' m
  have hz : (𝟙_ (Center C)).2.IsUnitary := (Puncture.unit (C := C)).obj.property
  refine ⟨pow_mem (ringOp_ringRotation_mem_unitary (Puncture.unit (C := C)).obj.obj
    (Puncture.unit (C := C)).obj.property Puncture.unit.dual Y Y' _) _, ?_⟩
  let W := siteRegroup (𝟙_ (Center C)) (𝟙_ C) Y m (T.n k * R) (Nat.mul_assoc _ _ _)
  let D := idleComparison (tensorPow Y m) hR b
  let Us := ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) Y Y' (T.n k * (R * m))).toLinearMap
  let Ub := ringOp (𝟙_ C) (ringRotation (𝟙_ (Center C)) (tensorPow Y m) (dualPow Y' m)
    (T.n k * R)).toLinearMap
  have h1 : (Us ^ m) ∘L W = W ∘L Ub :=
    siteRotation_comp_siteRegroup _ hz (𝟙_ C) Y Y' m (T.n k * R) _
  have h2 : (Us ^ (R * m)) ∘L W = W ∘L (Ub ^ R) := by
    refine (congrArg (fun j ↦ (Us ^ j) ∘L W) (Nat.mul_comm R m)).trans ?_
    rw [pow_mul]
    exact pow_comp_of_comp_eq h1 R
  have h3 : (Ub ^ R) ∘L D = D ∘L T.shift k :=
    (idleComparison_rotation (tensorPow Y m) (dualPow Y' m) hR hb (T.isBinShift k)).2
  have hWD : W ∘L D = siteCode b := siteRegroup_comp_idleComparison Y hR hb
  have h4 : (Us ^ (R * m)) ∘L ((W ∘L D) ∘L T.T k) = ((W ∘L D) ∘L T.T k) ∘L
      (Rot (1 / T.n k) : H →L[ℂ] H) := by
    calc _ = ((Us ^ (R * m)) ∘L W) ∘L D ∘L T.T k := rfl
      _ = W ∘L ((Ub ^ R) ∘L D) ∘L T.T k := by rw [h2]; rfl
      _ = (W ∘L D) ∘L (T.shift k ∘L T.T k) := by rw [h3]; rfl
      _ = _ := by rw [T.shift_comp_T]; rfl
  rw [hWD] at h4
  exact h4

end CategoryTheory.Center
