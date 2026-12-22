/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.ForMathlib.CfcIntertwining
import CftAnyons.ForMathlib.OperatorExponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# A finite spin tower with prescribed padding and first stage

The energy operators of a finite spin tower act on the code space through the Hamiltonian and are a
number on its complement. That number can be raised at will, and the first stage can be dropped, so
every net with a finite spin tower has one with at least two bins and a quadratic energy off the
code.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Topology
open scoped ComplexOrder InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The projections of a finite spin tower increase. -/
private theorem FiniteSpinTower.P_comp_P_of_le {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) {k l : ℕ} (h : k ≤ l) :
    T.P l ∘L T.P k = T.P k := by
  induction l, h using Nat.le_induction with
  | base => exact (T.isStarProjection k).isIdempotentElem
  | succ l h ih =>
    calc T.P (l + 1) ∘L T.P k = T.P (l + 1) ∘L (T.P l ∘L T.P k) := by rw [ih]
      _ = (T.P (l + 1) ∘L T.P l) ∘L T.P k := rfl
      _ = T.P k := by rw [T.P_succ_comp, ih]

/-- The encodings of a finite spin tower are partial isometries.
`module: spin-tower-repad.partial` -/
theorem FiniteSpinTower.T_comp_P {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : T.T k ∘L T.P k = T.T k := by
  have hP : T.P k ∘L T.P k = T.P k := (T.isStarProjection k).isIdempotentElem
  have hs : adjoint (T.P k) = T.P k := (T.isStarProjection k).isSelfAdjoint
  have h (ξ : H) : T.T k ξ - T.T k (T.P k ξ) = 0 := by
    rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right]
    have h1 : adjoint (T.T k) (T.T k (ξ - T.P k ξ)) = T.P k (ξ - T.P k ξ) :=
      DFunLike.congr_fun (T.adjoint_comp_T k) _
    have h2 : T.P k (T.P k ξ) = T.P k ξ := DFunLike.congr_fun hP ξ
    rw [h1, map_sub, h2, sub_self, inner_zero_right]
  ext1 ξ
  exact (sub_eq_zero.1 (h ξ)).symm

/-- The complementary energies are nonnegative. -/
private theorem FiniteSpinTower.c_nonneg {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : 0 ≤ T.c k := by
  have h := (T.K_nonneg k).trans (T.K_le k)
  obtain ⟨w⟩ : Nonempty (ZMod (T.n k) → Fin (T.d k)) := ⟨fun _ ↦ ⟨0, T.d_pos k⟩⟩
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.1 h).re_inner_nonneg_right
    (EuclideanSpace.single w (1 : ℂ))
  rw [smul_apply, one_apply_eq_self, inner_smul_right, EuclideanSpace.inner_single_left] at h1
  simpa using h1

private theorem norm_le_of_le_smul_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} {c : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ K) (h : K ≤ (c : ℂ) • 1) :
    ‖K‖ ≤ c := by
  refine (CStarAlgebra.norm_le_iff_le_algebraMap K hc h0).2 (h.trans_eq ?_)
  ext1 x
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) c x).symm

/-- The energy operators are bounded by the complementary energies.
`module: spin-tower-repad.norm` -/
theorem FiniteSpinTower.norm_K_le {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) : ‖T.K k‖ ≤ T.c k :=
  norm_le_of_le_smul_one (T.c_nonneg k) (T.K_nonneg k) (T.K_le k)

/-- The range projection `Q` of the encoding commutes with the energy operator and the bin shift,
and the energy is the complementary energy off the code. `module: spin-tower-repad.energy` -/
theorem FiniteSpinTower.energy_facts {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (k : ℕ) :
    let Q := T.T k ∘L adjoint (T.T k)
    IsStarProjection Q ∧ Q ∘L T.T k = T.T k ∧ T.K k ∘L Q = Q ∘L T.K k ∧
      T.K k ∘L (1 - Q) = (T.c k : ℂ) • (1 - Q) ∧ T.shift k ∘L Q = Q ∘L T.shift k := by
  intro Q
  have hQT : Q ∘L T.T k = T.T k := by
    rw [ContinuousLinearMap.comp_assoc, T.adjoint_comp_T, T.T_comp_P]
  have hQs : adjoint Q = Q := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hQQ : Q ∘L Q = Q := by
    change Q ∘L (T.T k ∘L adjoint (T.T k)) = _
    rw [← ContinuousLinearMap.comp_assoc, hQT]
  have hTQ : adjoint (T.T k) ∘L Q = adjoint (T.T k) := by
    have := congrArg adjoint hQT
    rwa [ContinuousLinearMap.adjoint_comp, hQs] at this
  have hK : IsSelfAdjoint (T.K k) := .of_nonneg (T.K_nonneg k)
  let E := NormedSpace.exp (-T.K k)
  let B := T.T k ∘L (X ^ (1 : ℝ)) ∘L adjoint (T.T k)
  have hE : E = B + (Real.exp (-T.c k) : ℂ) • (1 - Q) := by
    have h := T.exp_neg_K k 1 zero_le_one
    have e : (-((1 : ℝ) : ℂ)) • T.K k = -T.K k := by
      rw [Complex.ofReal_one]; exact neg_one_smul ℂ (T.K k)
    rwa [e, one_mul] at h
  have hQB : Q ∘L B = B := by
    change Q ∘L (T.T k ∘L _) = _
    rw [← ContinuousLinearMap.comp_assoc, hQT]
  have hBQ : B ∘L Q = B := by
    change (T.T k ∘L (X ^ (1 : ℝ)) ∘L adjoint (T.T k)) ∘L Q = _
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hTQ]
  have hEs : IsSelfAdjoint E := IsSelfAdjoint.exp hK.neg
  have hlog : cfc Real.log E = -T.K k := CFC.log_exp (-T.K k) hK.neg
  have hQQ' : Q * Q = Q := hQQ
  have hQB' : Q * B = B := hQB
  have hBQ' : B * Q = B := hBQ
  have hEQ : E * Q = Q * E := by
    rw [hE, add_mul, mul_add, hQB', hBQ', smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hQQ']
    simp
  have hEQ' : E * (1 - Q) = (1 - Q) * algebraMap ℝ _ (Real.exp (-T.c k)) := by
    rw [hE, add_mul, mul_sub, hBQ', smul_mul_assoc, (IsIdempotentElem.one_sub hQQ').eq,
      ← Algebra.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
    rw [mul_one, sub_self, zero_add, one_mul]
    ext1 x
    simp only [smul_apply]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
  have hlog2 : cfc Real.log (algebraMap ℝ
      (SpinWords (T.n k) (T.d k) →L[ℂ] SpinWords (T.n k) (T.d k)) (Real.exp (-T.c k))) =
      algebraMap ℝ _ (-T.c k) := by
    rw [cfc_algebraMap, Real.log_exp]
  refine ⟨⟨hQQ, hQs⟩, hQT, ?_, ?_, ?_⟩
  · have := cfc_real_comp_of_comp_eq hEs hEs hEQ Real.log
    rw [hlog] at this
    simpa using this
  · have := cfc_real_comp_of_comp_eq hEs (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all _)) hEQ'
      Real.log
    rw [hlog, hlog2] at this
    ext1 x
    have h := DFunLike.congr_fun this x
    simp only [ContinuousLinearMap.comp_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
      one_apply_eq_self, neg_apply, map_neg, neg_inj] at h ⊢
    rw [h, map_smul_of_tower]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  · have h1 : T.shift k ∘L T.T k = T.T k ∘L (Rot (1 / T.n k) : H →L[ℂ] H) := T.shift_comp_T k
    have hs := (T.isBinShift k).adjoint_comp
    have hu : (Rot (1 / T.n k) : H →L[ℂ] H) ∘L adjoint (Rot (1 / T.n k) : H →L[ℂ] H) = 1 :=
      Unitary.coe_mul_star_self _
    have h2 : adjoint (T.shift k) ∘L T.T k = T.T k ∘L adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
      calc _ = adjoint (T.shift k) ∘L (T.T k ∘L (Rot (1 / T.n k) : H →L[ℂ] H)) ∘L
            adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
            rw [ContinuousLinearMap.comp_assoc, hu]; rfl
        _ = (adjoint (T.shift k) ∘L T.shift k) ∘L T.T k ∘L
            adjoint (Rot (1 / T.n k) : H →L[ℂ] H) := by
            rw [← h1]; rfl
        _ = _ := by rw [hs]; rfl
    have h3 : adjoint (T.T k) ∘L T.shift k =
        (Rot (1 / T.n k) : H →L[ℂ] H) ∘L adjoint (T.T k) := by
      have := congrArg adjoint h2
      simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] using this
    change T.shift k ∘L (T.T k ∘L adjoint (T.T k)) = (T.T k ∘L adjoint (T.T k)) ∘L T.shift k
    rw [ContinuousLinearMap.comp_assoc, h3, ← ContinuousLinearMap.comp_assoc, h1]
    rfl

/-- The complementary energies of a finite spin tower can be raised at will.
`module: spin-tower-repad.repad` -/
theorem FiniteSpinTower.exists_repad {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) (c' : ℕ → ℝ) (hc : ∀ k, T.c k ≤ c' k) :
    ∃ T' : FiniteSpinTower A Rot X, T'.n = T.n ∧ T'.d = T.d ∧ T'.P = T.P ∧ T'.c = c' := by
  let Q (k : ℕ) := T.T k ∘L adjoint (T.T k)
  let K' (k : ℕ) := T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)
  have hf (k : ℕ) := T.energy_facts k
  have h1Q (k : ℕ) : IsStarProjection (1 - Q k) := (hf k).1.one_sub
  have hdc (k : ℕ) : (0 : ℂ) ≤ ((c' k - T.c k : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.2 (hc k)
  have hexpQ (k : ℕ) (z : ℂ) :
      NormedSpace.exp (z • K' k) ∘L Q k = Q k ∘L NormedSpace.exp (z • T.K k) := by
    apply exp_comp_eq_comp_exp
    have h : K' k ∘L Q k = Q k ∘L T.K k := by
      have h0 : (1 - Q k) ∘L Q k = 0 := by
        change (1 - Q k) * Q k = 0
        rw [sub_mul, one_mul, (hf k).1.isIdempotentElem.eq, sub_self]
      change (T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)) ∘L Q k = _
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp, h0, smul_zero, add_zero]
      exact (hf k).2.2.1
    rw [ContinuousLinearMap.smul_comp, h, ContinuousLinearMap.comp_smul]
  have hexpQ' (k : ℕ) (z : ℂ) : NormedSpace.exp (z • K' k) ∘L (1 - Q k) =
      NormedSpace.exp (z * c' k) • (1 - Q k) := by
    ext1 x
    refine exp_apply_of_apply_eq_smul _ _ _ ?_
    have h : K' k ∘L (1 - Q k) = (c' k : ℂ) • (1 - Q k) := by
      change (T.K k + ((c' k - T.c k : ℝ) : ℂ) • (1 - Q k)) * (1 - Q k) = _
      rw [add_mul, smul_mul_assoc, (h1Q k).isIdempotentElem.eq]
      refine (congrArg (· + _) (hf k).2.2.2.1).trans ?_
      rw [← add_smul]
      congr 1
      push_cast
      ring
    have := DFunLike.congr_fun h x
    change z • (K' k) ((1 - Q k) x) = (z * c' k) • (1 - Q k) x
    refine (congrArg (z • ·) this).trans ?_
    exact smul_smul _ _ _
  refine ⟨{ T with
    K := K'
    c := c'
    K_nonneg := fun k ↦ add_nonneg (T.K_nonneg k) (smul_nonneg (hdc k) (h1Q k).nonneg)
    K_le := fun k ↦ ?_
    shift_comp_K := fun k ↦ ?_
    exp_neg_K := fun k t ht ↦ ?_
    exp_K_comp_T := fun k t ↦ ?_
    tendsto_complement := fun t ht ↦ ?_ }, rfl, rfl, rfl, rfl⟩
  · have h := add_le_add (T.K_le k) (smul_le_smul_of_nonneg_left (h1Q k).le_one (hdc k))
    refine h.trans_eq ?_
    refine (add_smul _ _ _).symm.trans ?_
    congr 1
    push_cast
    ring
  · change T.shift k ∘L (T.K k + _ • (1 - Q k)) = (T.K k + _ • (1 - Q k)) ∘L T.shift k
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, T.shift_comp_K,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, (hf k).2.2.2.2]
    rfl
  · have h : NormedSpace.exp (-(t : ℂ) • K' k) = NormedSpace.exp (-(t : ℂ) • K' k) ∘L Q k +
        NormedSpace.exp (-(t : ℂ) • K' k) ∘L (1 - Q k) := by
      rw [← ContinuousLinearMap.comp_add, add_sub_cancel]; rfl
    have hT := T.exp_neg_K k t ht
    have hq := (hf k).2.1
    have h0 : Q k ∘L (1 - Q k) = 0 := by
      change Q k * (1 - Q k) = 0
      rw [mul_sub, mul_one, (hf k).1.isIdempotentElem.eq, sub_self]
    change NormedSpace.exp (-(t : ℂ) • K' k) = _
    rw [h, hexpQ, hexpQ', hT, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (congrArg₂ (· + ·) rfl ((congrArg _ h0).trans (smul_zero _))).trans ?_
      rw [add_zero, ← ContinuousLinearMap.comp_assoc, hq]
    · refine congrArg (· • (1 - Q k)) ?_
      rw [← Complex.exp_eq_exp_ℂ]
      push_cast
      ring_nf
  · have hq := (hf k).2.1
    calc _ = NormedSpace.exp (((t : ℂ) * Complex.I) • K' k) ∘L (Q k ∘L T.T k) := by rw [hq]
      _ = (NormedSpace.exp (((t : ℂ) * Complex.I) • K' k) ∘L Q k) ∘L T.T k := rfl
      _ = Q k ∘L (NormedSpace.exp (((t : ℂ) * Complex.I) • T.K k) ∘L T.T k) := by rw [hexpQ]; rfl
      _ = (Q k ∘L T.T k) ∘L stripUnitary X t := by rw [T.exp_K_comp_T]; rfl
      _ = _ := by rw [hq]
  · refine squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_) (T.tendsto_complement t ht)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (hc k) ht.le))) (by positivity)

/-- A finite spin tower without its first stage. `module: spin-tower-repad.tail` -/
theorem FiniteSpinTower.exists_tail {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) :
    ∃ T' : FiniteSpinTower A Rot X, ∀ k, T'.n k = T.n (k + 1) ∧ T'.d k = T.d (k + 1) ∧
      T'.P k = T.P (k + 1) ∧ T'.c k = T.c (k + 1) := by
  refine ⟨{
    n := fun k ↦ T.n (k + 1)
    n_succ := fun k ↦ T.n_succ (k + 1)
    d := fun k ↦ T.d (k + 1)
    d_pos := fun k ↦ T.d_pos (k + 1)
    P := fun k ↦ T.P (k + 1)
    isStarProjection := fun k ↦ T.isStarProjection (k + 1)
    P_succ_comp := fun k ↦ T.P_succ_comp (k + 1)
    tendsto_P := fun ξ ↦ (T.tendsto_P ξ).comp (tendsto_add_atTop_nat 1)
    P_vacuum := fun k ↦ T.P_vacuum (k + 1)
    T := fun k ↦ T.T (k + 1)
    adjoint_comp_T := fun k ↦ T.adjoint_comp_T (k + 1)
    shift := fun k ↦ T.shift (k + 1)
    isBinShift := fun k ↦ T.isBinShift (k + 1)
    shift_comp_T := fun k ↦ T.shift_comp_T (k + 1)
    K := fun k ↦ T.K (k + 1)
    c := fun k ↦ T.c (k + 1)
    K_nonneg := fun k ↦ T.K_nonneg (k + 1)
    K_le := fun k ↦ T.K_le (k + 1)
    shift_comp_K := fun k ↦ T.shift_comp_K (k + 1)
    exp_neg_K := fun k ↦ T.exp_neg_K (k + 1)
    exp_K_comp_T := fun k ↦ T.exp_K_comp_T (k + 1)
    tendsto_complement := fun t ht ↦ (T.tendsto_complement t ht).comp (tendsto_add_atTop_nat 1)
    depth := T.depth
    width := T.width
    circuit := fun k ↦ T.circuit (k + 1)
    summable := (summable_nat_add_iff 1).2 T.summable
    lift := fun I J h a k ↦ T.lift I J h a (k + 1)
    eventually_isBinSupportedOn := fun I J h a ↦
      (tendsto_add_atTop_nat 1).eventually (T.eventually_isBinSupportedOn I J h a)
    norm_lift_le := fun I J h a k ↦ T.norm_lift_le I J h a (k + 1)
    adjoint_lift := fun I J h a k ↦ T.adjoint_lift I J h a (k + 1)
    tendsto_lift := fun I J h a ξ ↦ (T.tendsto_lift I J h a ξ).comp (tendsto_add_atTop_nat 1) },
    fun k ↦ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Every net with a finite spin tower has one with at least two bins and with a quadratic energy
off the code, as `neutral-ring-heat` and L57 (6) need. `module: spin-tower-repad.ready` -/
theorem FiniteSpinTower.exists_ready {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (T : FiniteSpinTower A Rot X) :
    ∃ T' : FiniteSpinTower A Rot X, 2 ≤ T'.n 0 ∧ ∀ k, (T'.n k : ℝ) ^ 2 ≤ T'.c k := by
  obtain ⟨T₁, h₁⟩ := T.exists_tail
  obtain ⟨T₂, hn, -, -, hc⟩ := T₁.exists_repad (fun k ↦ max (T₁.c k) ((T₁.n k : ℝ) ^ 2))
    fun k ↦ le_max_left _ _
  refine ⟨T₂, ?_, fun k ↦ ?_⟩
  · rw [hn, (h₁ 0).1, T.n_succ]
    have := NeZero.pos (T.n 0)
    omega
  · rw [hn, hc]
    exact le_max_right _ _

end CftAnyons
