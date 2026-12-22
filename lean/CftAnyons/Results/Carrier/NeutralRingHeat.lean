/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExtendedTraceNorm
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.RingClock
public import CftAnyons.Defs.TraceNorm
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Defs.UnitaryFusion.GradedHilb
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.OperatorExponential
import CftAnyons.Results.Carrier.NeutralRingIdle
import CftAnyons.Results.Carrier.NeutralRingUnused
import CftAnyons.Results.Carrier.NeutralSpinHeatBound
import CftAnyons.Results.Carrier.RingClockForm
import CftAnyons.Results.Carrier.RingClockLocal
import CftAnyons.Results.Carrier.RingClockTransport
import CftAnyons.Results.Carrier.SparseProgram
import CftAnyons.Results.Carrier.SparseWordLimit

/-!
# The clock Hamiltonian of the neutral ring converges to the spin Hamiltonian

The words of decorated letters embed isometrically in the neutral ring and carry the clock
Hamiltonian on words to that of the ring. So the limits on words carry over to the ring. States
with unused blocks have energy at least `N ^ 108 / 2`, which removes them from the heat and from the
low band.

## Main results

* `CategoryTheory.Center.tendsto_traceNorm_exp_clockHamiltonian`: the heat along a spin tower.
* `CategoryTheory.Center.exists_norm_exp_clockHamiltonian_comp_sub_le`: the evolution, uniformly.
* `CategoryTheory.Center.exists_clockHamiltonian_band`: the low band and the gap above it.
-/

@[expose] public section

universe v u

open CftAnyons CftAnyons.UnitChart Filter
open scoped CategoryTheory.DaggerCategory InnerProductSpace Topology

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing ContinuousLinearMap

/-! ### The ring and the words -/

/-- A lower bound for a self-adjoint operator off the image of `S` under an isometry `J` that
intertwines it with `T`: it suffices to bound `T` off `S` and the operator off the range of `J`. -/
private theorem form_ge_of_isometry {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →L[ℂ] F} (hJ : adjoint J ∘L J = 1) {A : F →L[ℂ] F} (hA : IsSelfAdjoint A)
    {T : E →L[ℂ] E} (hT : A ∘L J = J ∘L T) {a : ℝ} {S : Submodule ℂ E}
    (h₁ : ∀ v ∈ Sᗮ, a * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re)
    (h₂ : ∀ x ∈ (LinearMap.range (J : E →ₗ[ℂ] F))ᗮ, a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re) {x : F}
    (hx : ∀ y ∈ S, ⟪J y, x⟫_ℂ = 0) : a * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re := by
  have hJl (v : E) : adjoint J (J v) = v := DFunLike.congr_fun hJ v
  have hAJ (v : E) : A (J v) = J (T v) := DFunLike.congr_fun hT v
  obtain ⟨v, hv⟩ : ∃ v, v = adjoint J x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x - J v := ⟨_, rfl⟩
  have hxy : x = J v + y := by rw [hy, add_sub_cancel]
  have hJy (w : E) : ⟪J w, y⟫_ℂ = 0 := by
    rw [← adjoint_inner_right, hy, map_sub, hJl, hv, sub_self, inner_zero_right]
  have hyJ (w : E) : ⟪y, J w⟫_ℂ = 0 := inner_eq_zero_symm.1 (hJy w)
  have hJJ (w w' : E) : ⟪J w, J w'⟫_ℂ = ⟪w, w'⟫_ℂ := by rw [← adjoint_inner_right, hJl]
  have hvS : v ∈ Sᗮ := (Submodule.mem_orthogonal S v).2 fun w hw ↦ by
    rw [hv, adjoint_inner_right, hx w hw]
  have hyJ' : y ∈ (LinearMap.range (J : E →ₗ[ℂ] F))ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    exact hJy w
  have hcross : ⟪J v, A y⟫_ℂ = 0 := by
    rw [← adjoint_inner_left, hA.adjoint_eq, hAJ, hJy]
  have hform : ⟪x, A x⟫_ℂ = ⟪v, T v⟫_ℂ + ⟪y, A y⟫_ℂ := by
    rw [hxy, map_add, hAJ, inner_add_left, inner_add_right, inner_add_right, hJJ, hcross, hyJ]
    simp
  have hnorm : ‖x‖ ^ 2 = ‖v‖ ^ 2 + ‖y‖ ^ 2 := by
    have hJv : ‖J v‖ = ‖v‖ := J.norm_map_iff_adjoint_comp_self.2 hJ v
    rw [hxy, norm_add_sq (𝕜 := ℂ), hJy, hJv]
    simp
  rw [hform, Complex.add_re, hnorm, mul_add]
  exact add_le_add (h₁ v hvS) (h₂ y hyJ')

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The clock Hamiltonian of the neutral ring for the program operator of `K`: it restricts to the
words, it is self-adjoint and it is at least `N ^ 108 / 2` off the words. -/
private theorem ring_facts (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
    {n R d : ℕ} [NeZero n] (hR : 0 < R) (hN : 2 ≤ n * R)
    {b : Letter n R (Fin d) → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) (hKN : ‖K‖ < (n * R : ℕ)) :
    let Q := programOnData hR K
    let A := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b hN Q
    let J := wordToRing B b
    (IsSelfAdjoint Q ∧ ‖Q‖ ≤ (n * R : ℕ)) ∧ adjoint J ∘L J = 1 ∧ A ∘L J = J ∘L wordHamiltonian Q ∧
      IsSelfAdjoint A ∧ ∀ x ∈ (LinearMap.range (J : Words n R (Fin d) →ₗ[ℂ]
        RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)))ᗮ,
          (((n * R : ℕ) : ℝ) ^ 2) ^ 54 / 2 * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re := by
  intro Q A J
  have hz : (𝟙_ (Center C)).2.IsUnitary := (isUnitary C).prop_unit
  obtain ⟨hQ, -, -, -, hQN, -⟩ := programOnData_energy hR hK
  obtain ⟨hJ, hr, hH⟩ := clockHamiltonian_comp_wordToRing B B' hb hN Q
  refine ⟨⟨hQ, hQN hKN.le⟩, hJ, hH, ?_, fun x hx ↦ ?_⟩
  · have hS := (ringClockSelector_spec _ hz (𝟙_ C) B B' hb hN).1
    have hX := (ringClockRemainder_spec _ hz (𝟙_ C) B B' hb hN hQ).1
    simp only [A, clockHamiltonian_eq]
    exact .add (.smul (.all _) hS) hX
  · rw [hr] at hx
    exact clockHamiltonian_ge_of_unused _ hz (𝟙_ C) B B' hb hN hQ (hQN hKN.le) x hx

/-! ### The outputs -/

/-- The evolution of the ring on the code follows the evolution of the spins, uniformly for bounded
times and in all data. `module: neutral-ring-heat.evolution` -/
theorem exists_norm_exp_clockHamiltonian_comp_sub_le {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {T₀ ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (B B' : C) [ExactPairing B B'] [IsStandard B B']
      [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
      {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (hN : 2 ≤ n * R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) (_ : IsUnitCopies b)
      (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K)
      (_ : ‖K‖ < (n * R : ℕ)) (t : ℝ) (_ : |t| ≤ T₀),
      let H := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b hN (programOnData (by omega) K)
      let D := idleComparison B (show 0 < R by omega) b
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K)‖ ≤ ε := by
  obtain ⟨N₀, h⟩ := exists_norm_exp_wordHamiltonian_comp_sub_le (T₀ := T₀) hε
  refine ⟨N₀, fun B B' _ _ _ _ {n R d} _ _ hn hR hN hN₀ hd b hb K hK hKN t ht ↦ ?_⟩
  intro A D
  obtain ⟨-, hJ, hH, -⟩ := ring_facts B B' (by omega) hN hb hK hKN
  have he := exp_comp_eq_comp_exp (A := ((t : ℂ) * Complex.I) • A)
    (B := ((t : ℂ) * Complex.I) • wordHamiltonian (programOnData (by omega) K))
    (W := wordToRing B b) (by rw [smul_comp, comp_smul, hH])
  have hD : D = wordToRing B b ∘L wordComparison (by omega) := idleComparison_eq B _ b
  rw [hD, ← comp_assoc, he, comp_assoc, comp_assoc, ← comp_sub]
  refine (opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_adjoint_comp_self hJ)).trans
    (h hn hR hN₀ hd K hK hKN t ht)

/-- The ring has an invariant low band that carries the program operator up to `ε`, and the energy
is at least `N ^ 36 / 4` off the band. `module: neutral-ring-heat.band` -/
theorem exists_clockHamiltonian_band {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (B B' : C) [ExactPairing B B'] [IsStandard B B']
      [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)]
      {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (hN : 2 ≤ n * R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (b : Letter n R (Fin d) → (𝟙_ C ⟶ B)) (_ : IsUnitCopies b)
      (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K) (_ : ‖K‖ < (n * R : ℕ)),
      let Q := programOnData (show 0 < R by omega) K
      let H := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' b hN Q
      let X := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
      ∃ W : X →ₗᵢ[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          idleComparison B (by omega) b‖ ≤ ε ∧
        (∀ x y : X, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  obtain ⟨N₀, h⟩ := exists_wordHamiltonian_band hε
  refine ⟨N₀, fun B B' _ _ _ _ {n R d} _ _ hn hR hN hN₀ hd b hb K hK hKN ↦ ?_⟩
  intro Q A X
  obtain ⟨-, hJ, hH, hA, hgap⟩ := ring_facts B B' (by omega) hN hb hK hKN
  obtain ⟨W, hinv, hclose, hform, hW⟩ := h hn hR hN₀ hd K hK hKN
  set J := wordToRing B b
  have hJl (v) : adjoint J (J v) = v := DFunLike.congr_fun hJ v
  have hHJ (v) : A (J v) = J (wordHamiltonian Q v) := DFunLike.congr_fun hH v
  let J' : Words n R (Fin d) →ₗᵢ[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
    ⟨J, J.norm_map_iff_adjoint_comp_self.2 hJ⟩
  refine ⟨J'.comp W, fun x ↦ ?_, ?_, fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hinv x
    exact ⟨y, (congrArg J hy).trans (hHJ (W x)).symm⟩
  · have hD : idleComparison B (by omega) b = J ∘L wordComparison (by omega) :=
      idleComparison_eq B _ b
    have hJW : (J'.comp W).toContinuousLinearMap = J ∘L W.toContinuousLinearMap := rfl
    rw [hD, hJW, comp_assoc, ← comp_sub]
    exact (opNorm_comp_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_adjoint_comp_self hJ)).trans hclose
  · have hxy : ⟪(J'.comp W) x, A ((J'.comp W) y)⟫_ℂ = ⟪W x, wordHamiltonian Q (W y)⟫_ℂ := by
      change ⟪J (W x), A (J (W y))⟫_ℂ = _
      rw [hHJ, ← adjoint_inner_right, hJl]
    rw [hxy]
    exact hform x y
  · refine form_ge_of_isometry hJ hA hH hW (fun y hy ↦ le_trans ?_ (hgap y hy)) ?_
    · have h1 : (1 : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast (by omega : 1 ≤ n * R)
      have h2 : ((n * R : ℕ) : ℝ) ^ 36 ≤ (((n * R : ℕ) : ℝ) ^ 2) ^ 54 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ h1 (by norm_num)
      have h3 : (0 : ℝ) ≤ ((n * R : ℕ) : ℝ) ^ 36 := by positivity
      gcongr ?_ * _
      linarith
    · rintro _ ⟨y, rfl⟩
      exact (Submodule.mem_orthogonal _ x).1 hx _ ⟨y, rfl⟩

private theorem zero_le_traceNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : E →L[ℂ] E) : 0 ≤ traceNorm S :=
  (Complex.nonneg_iff.1 (LinearMap.IsPositive.trace_nonneg
    (nonneg_iff_isPositive.1 (CFC.abs_nonneg S)).toLinearMap)).1

private theorem add_two_le_n {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (T : FiniteSpinTower A Rot X) (hn : 2 ≤ T.n 0) (k : ℕ) : k + 2 ≤ T.n k := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [T.n_succ]; omega

/-- Along a finite spin tower the heat of the ring converges in trace norm to the heat of the spins
on the code. `module: neutral-ring-heat.heat` -/
theorem tendsto_traceNorm_exp_clockHamiltonian {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X)
    (hn : 2 ≤ T.n 0) {R : ℕ → ℕ} (hR : ∀ k, 2 ≤ R k) (hN : ∀ k, 2 ≤ T.n k * R k)
    (hsize : ∀ k, T.d k ^ T.n k ≤ T.n k * R k) (henergy : ∀ k, ‖T.K k‖ < (T.n k * R k : ℕ))
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)] (Y : C)
    {m : ℕ → ℕ} (L : ℝ) (hlog : ∀ k, (m k : ℝ) ≤ L * (1 + Real.log (T.n k * R k : ℕ)))
    (B' : ℕ → C) [∀ k, ExactPairing (tensorPow Y (m k)) (B' k)]
    [∀ k, IsStandard (tensorPow Y (m k)) (B' k)]
    (b : ∀ k, Letter (T.n k) (R k) (Fin (T.d k)) → (𝟙_ C ⟶ tensorPow Y (m k)))
    (hb : ∀ k, IsUnitCopies (b k)) {t : ℝ} (ht : 0 < t) (hX : extendedTraceNorm (X ^ (t / 2)) ≠ ⊤) :
    let D k := idleComparison (tensorPow Y (m k)) (show 0 < R k by have := hR k; omega) (b k)
    let Hk k := clockHamiltonian (𝟙_ (Center C)) (𝟙_ C) (tensorPow Y (m k)) (B' k) (b k) (hN k)
      (programOnData (show 0 < R k by have := hR k; omega) (T.K k))
    Tendsto (fun k ↦ traceNorm (NormedSpace.exp (-t • Hk k) -
      D k ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (D k))) atTop (𝓝 0) := by
  intro D Hk
  have hd (k : ℕ) : NeZero (T.d k) := ⟨(T.d_pos k).ne'⟩
  have hR' (k : ℕ) : 0 < R k := by have := hR k; omega
  have hn' := add_two_le_n T hn
  have hNk : Tendsto (fun k ↦ T.n k * R k) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_id
    exact (by have := hn' k; omega : k ≤ T.n k).trans (Nat.le_mul_of_pos_right _ (hR' k))
  have hsa (k : ℕ) : IsSelfAdjoint (T.K k) := .of_nonneg (T.K_nonneg k)
  let w (k : ℕ) := traceNorm (
    NormedSpace.exp (-t • wordHamiltonian (programOnData (hR' k) (T.K k))) -
      wordComparison (hR' k) ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (wordComparison (hR' k)))
  have hw : Tendsto w atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := T.exists_trace_exp_le (half_pos ht) hX
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun k ↦ ha.trans_le (zero_le_traceNorm _),
      fun ε hε ↦ ?_⟩
    obtain ⟨N₀, h⟩ := exists_traceNorm_exp_wordHamiltonian_sub_le (c₀ := 0) (Mtr := M) ht
      (half_pos hε)
    filter_upwards [hNk.eventually_ge_atTop N₀] with k hk
    refine (h (by have := hn' k; omega) (hR k) hk (hsize k) (T.K k) (hsa k) (henergy k) ?_
      (hM k)).trans_lt (half_lt_self hε)
    have h0 : (-0 : ℝ) • (1 : SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k)) = 0 := by
      ext; simp
    exact h0.trans_le (T.K_nonneg k)
  have hwu := hw.add (tendsto_finrank_mul_exp_unused Y hNk L hlog ht)
  rw [add_zero] at hwu
  refine squeeze_zero (fun k ↦ zero_le_traceNorm _) (fun k ↦ ?_) hwu
  obtain ⟨⟨hQ, hQN⟩, -⟩ := ring_facts (tensorPow Y (m k)) (B' k) (hR' k) (hN k) (hb k) (hsa k)
    (henergy k)
  have h := traceNorm_exp_clockHamiltonian_sub_le (tensorPow Y (m k)) (B' k) (hb k) (hN k) _ hQ hQN
    (wordComparison (hR' k) ∘L NormedSpace.exp (-t • T.K k) ∘L adjoint (wordComparison (hR' k)))
    ht.le
  have hD : D k = wordToRing (tensorPow Y (m k)) (b k) ∘L wordComparison (hR' k) :=
    idleComparison_eq _ _ _
  rw [hD, adjoint_comp]
  exact h

/-! ### An example on two-valued spins -/

private theorem exists_swap :
    ∃ S : SpinWords 2 2 →L[ℂ] SpinWords 2 2, IsBinShift (spinWordBasis 2 2) S := by
  let e : (ZMod 2 → Fin 2) ≃ (ZMod 2 → Fin 2) := (Equiv.addRight 1).arrowCongr (Equiv.refl _)
  refine ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toContinuousLinearEquiv, fun w ↦ ?_⟩
  have h : (fun i ↦ w (i - 1)) = e w := funext fun i ↦ by
    simp [e, Equiv.arrowCongr, sub_eq_add_neg]
  simp [OrthonormalBasis.coe_toHilbertBasis, h]

-- In finite-dimensional Hilbert spaces, with two bins of two-valued spins: let `K` be the
-- projection on a spin word `e`. On a fine enough ring the evolution multiplies the idle state of
-- `e` by `exp (i t)` up to `ε`, for all times up to `T₀`.
example {T₀ ε : ℝ} (hε : 0 < ε) (w : ZMod 2 → Fin 2) :
    ∃ (R : ℕ) (hR : 0 < R) (hN : 2 ≤ 2 * R) (B B' : GradedHilb Unit) (_ : ExactPairing B B')
      (_ : IsStandard B B')
      (_ : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)))
      (b : Letter 2 R (Fin 2) → (𝟙_ (GradedHilb Unit) ⟶ B)),
      let e : SpinWords 2 2 := EuclideanSpace.single w 1
      let A := clockHamiltonian (𝟙_ (Center _)) (𝟙_ _) B B' b hN
        (programOnData hR (ℂ ∙ e).starProjection)
      let x := idleComparison B hR b e
      ‖x‖ = 1 ∧ ∀ t : ℝ, |t| ≤ T₀ →
        ‖NormedSpace.exp (((t : ℂ) * Complex.I) • A) x - Complex.exp (t * Complex.I) • x‖ ≤ ε := by
  obtain ⟨N₀, h⟩ :=
    exists_norm_exp_clockHamiltonian_comp_sub_le (C := GradedHilb Unit) (T₀ := T₀) hε
  obtain ⟨B, B', hB, hB', b, hb⟩ :=
    GradedHilb.exists_isUnitCopies (Letter 2 (N₀ + 2) (Fin 2))
  let hu : ExactPairing (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) := exactPairingUnit
  have : IsStandard (𝟙_ (Center (GradedHilb Unit))).1 (𝟙_ (GradedHilb Unit)) :=
    isStandard_tensorUnit
  refine ⟨N₀ + 2, by omega, by omega, B, B', hB, hB', hu, b, ?_⟩
  intro e A x
  have he : ‖e‖ = 1 := by simp [e]
  have hKe : (ℂ ∙ e).starProjection e = (1 : ℂ) • e := by
    rw [one_smul]
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self e)
  have hK1 : ‖(ℂ ∙ e).starProjection‖ < (2 * (N₀ + 2) : ℕ) :=
    (Submodule.starProjection_norm_le _).trans_lt (by exact_mod_cast (by omega))
  refine ⟨?_, fun t ht ↦ ?_⟩
  · obtain ⟨S, hS⟩ := exists_swap
    have hD := (idleComparison_rotation B B' (by omega) hb hS).1
    exact ((idleComparison B _ b).norm_map_iff_adjoint_comp_self.2 hD e).trans he
  · have h' := h B B' le_rfl (by omega) (by omega) (by omega) (by omega) b hb _
      (isSelfAdjoint_starProjection _) hK1 t ht
    have hexp : NormedSpace.exp (((t : ℂ) * Complex.I) • (ℂ ∙ e).starProjection) e =
        Complex.exp (t * Complex.I) • e := by
      rw [exp_apply_of_apply_eq_smul _ e (t * Complex.I) (by rw [smul_apply, hKe, one_smul]),
        Complex.exp_eq_exp_ℂ]
    refine Eq.trans_le ?_ ((unit_le_opNorm _ e he.le).trans h')
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hexp, map_smul]

end CategoryTheory.Center
