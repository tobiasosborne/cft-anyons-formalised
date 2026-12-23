/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.CommutantApproximation
import CftAnyons.ForMathlib.CompactErrorSelection
import CftAnyons.ForMathlib.DensePointwiseLimit
import CftAnyons.ForMathlib.DoubleAngleCfc
import CftAnyons.ForMathlib.WeakCoefficientLimit

/-!
# Recovering an operator from the weak limits of the commutants

The part of `module: recoverable-commutant.main` that does not mention the heat. The stages are
finite-dimensional spaces `K i` with star subalgebras `M i`, compared with one Hilbert space by
contractions `V i`. An operator that commutes with every weak limit point of contractions from the
commutants of the `M i` is a strong limit of bounded operators from the `M i`.
-/

@[expose] public section

open Filter
open scoped ComplexStarModule InnerProductSpace Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

variable {ι : Type*} {l : Filter ι} {K : ι → Type*}
  [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, FiniteDimensional ℂ (K i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {V : ∀ i, H →L[ℂ] K i} {M : ∀ i, StarSubalgebra ℂ (K i →L[ℂ] K i)} {b : H →L[ℂ] H}

/-- `b` commutes with every weak limit, along a proper filter finer than `l`, of contractions from
the commutants of the stage algebras. -/
private def CommutesWithWeakLimits (l : Filter ι) (V : ∀ i, H →L[ℂ] K i)
    (M : ∀ i, StarSubalgebra ℂ (K i →L[ℂ] K i)) (b : H →L[ℂ] H) : Prop :=
  ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ (C : ∀ i, K i →L[ℂ] K i) (c : H →L[ℂ] H),
    (∀ i, C i ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧ ‖C i‖ ≤ 1) →
    (∀ ξ η : H, Tendsto (fun i ↦ ⟪V i η, C i (V i ξ)⟫_ℂ) l' (𝓝 ⟪η, c ξ⟫_ℂ)) → Commute c b

/-- Contractions of the commutants have matrix elements that are asymptotically symmetric in `b`. -/
private def AsymptoticallySymmetric (l : Filter ι) (V : ∀ i, H →L[ℂ] K i)
    (M : ∀ i, StarSubalgebra ℂ (K i →L[ℂ] K i)) (b : H →L[ℂ] H) : Prop :=
  ∀ (η η' : H) (ε : ℝ), 0 < ε → ∀ᶠ i in l,
    ∀ C ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)), ‖C‖ ≤ 1 →
      ‖⟪V i (b η), C (V i η')⟫_ℂ - ⟪V i η, C (V i (b η'))⟫_ℂ‖ ≤ ε

/-- Step ⟨1⟩4: the asymptotic symmetry is uniform over the contractions of the commutants, by
compactness of the unit ball in the weak operator topology. -/
private theorem CommutesWithWeakLimits.asymptoticallySymmetric
    (h : CommutesWithWeakLimits l V M b) (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖) (hb : IsSelfAdjoint b) :
    AsymptoticallySymmetric l V M b := by
  intro η η' ε hε
  by_contra hbad
  let Bad (i : ι) (C : K i →L[ℂ] K i) : Prop :=
    ε < ‖⟪V i (b η), C (V i η')⟫_ℂ - ⟪V i η, C (V i (b η'))⟫_ℂ‖
  let E : Set ι :=
    {i | ∃ C ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)), ‖C‖ ≤ 1 ∧ Bad i C}
  have hE : (l ⊓ 𝓟 E).NeBot := frequently_mem_iff_neBot.mp fun hE ↦ hbad <| hE.mono
    fun i hi C hC hC1 ↦ not_lt.mp fun hlt ↦ hi ⟨C, hC, hC1, hlt⟩
  have hex (i : ι) : ∃ C : K i →L[ℂ] K i, (C ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧
      ‖C‖ ≤ 1) ∧ (i ∈ E → Bad i C) := by
    by_cases hi : i ∈ E
    · obtain ⟨C, hC, hC1, hlt⟩ := hi
      exact ⟨C, ⟨hC, hC1⟩, fun _ ↦ hlt⟩
    · exact ⟨0, ⟨fun a _ ↦ by simp, by simp⟩, fun h ↦ (hi h).elim⟩
  choose C hC hCE using hex
  have hle : (Ultrafilter.of (l ⊓ 𝓟 E) : Filter ι) ≤ l ⊓ 𝓟 E := Ultrafilter.of_le _
  obtain ⟨c, -, hc⟩ := ContinuousLinearMap.exists_tendsto_inner_of_norm_le
    (Ultrafilter.of (l ⊓ 𝓟 E)) (C := 1)
    (X := fun i ↦ ContinuousLinearMap.adjoint (V i) ∘L C i ∘L V i) fun i ↦ by
      have hV1 : ‖V i‖ ≤ 1 := (V i).opNorm_le_bound zero_le_one fun ξ ↦ by simpa using hV i ξ
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
      exact (ContinuousLinearMap.adjoint (V i)).le_of_opNorm_le_of_le
        ((LinearIsometryEquiv.norm_map _ _).trans_le hV1)
        (((C i).le_of_opNorm_le_of_le (hC i).2 (hV i ξ)).trans_eq (one_mul _))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at hc
  have hcb := h _ (hle.trans inf_le_left) C c hC hc
  have hlim := ((hc η' (b η)).sub (hc (b η') η)).norm
  have h0 : ⟪b η, c η'⟫_ℂ - ⟪η, c (b η')⟫_ℂ = 0 := by
    have h1 : c (b η') = b (c η') := congr($(hcb.eq) η')
    rw [h1, sub_eq_zero]
    exact hb.isSymmetric η (c η')
  rw [h0, norm_zero] at hlim
  obtain ⟨i, hi, hi'⟩ := ((hlim.eventually_lt_const hε).and
    (hle (mem_inf_of_right (mem_principal_self E)))).exists
  exact lt_asymm hi (hCE i hi')

omit [CompleteSpace H] in
/-- Step ⟨1⟩6: finitely many outputs of a self-adjoint operator are approximated by self-adjoint
elements of the stage algebras. No bound on these is claimed. -/
private theorem AsymptoticallySymmetric.exists_approx (h : AsymptoticallySymmetric l V M b)
    (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖) {κ : Type*} [Finite κ] (ξ : κ → H) :
    ∃ x : ∀ i, K i →L[ℂ] K i, (∀ i, x i ∈ M i ∧ IsSelfAdjoint (x i)) ∧
      ∀ m, Tendsto (fun i ↦ ‖x i (V i (ξ m)) - V i (b (ξ m))‖) l (𝓝 0) := by
  have := Fintype.ofFinite κ
  choose x hxM hxs hx using fun i ↦ (M i).exists_isSelfAdjoint_sum_norm_sub_sq_le
    (fun m ↦ V i (ξ m)) fun m ↦ V i (b (ξ m))
  refine ⟨x, fun i ↦ ⟨hxM i, hxs i⟩, ?_⟩
  let N : ℝ := (Fintype.card κ : ℝ) ^ 2
  let ρ : ℝ := √(∑ m, ‖b (ξ m)‖ ^ 2)
  let ρ' : ℝ := √(∑ m, ‖b (b (ξ m))‖ ^ 2)
  let f (δ : ℝ) : ℝ := ρ * (√(N * δ) + √(√(N * δ) * ρ' + N * δ))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous f := by fun_prop
    have h0 : f 0 = 0 := by simp [f]
    have := hc.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsum (i : ι) (z : κ → H) : √(∑ m, ‖V i (z m)‖ ^ 2) ≤ √(∑ m, ‖z m‖ ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hV i _) 2)
  have hS : Tendsto (fun i ↦ ∑ m, ‖V i (b (ξ m)) - x i (V i (ξ m))‖ ^ 2) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hfδ, hδ⟩ := ((hf.eventually_lt_const hε).and self_mem_nhdsWithin).exists
    have hev : ∀ᶠ i in l, ∀ m n, ∀ C ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)), ‖C‖ ≤ 1 →
        ‖⟪V i (b (ξ m)), C (V i (ξ n))⟫_ℂ - ⟪V i (ξ m), C (V i (b (ξ n)))⟫_ℂ‖ ≤ δ ∧
        ‖⟪V i (b (ξ m)), C (V i (b (ξ n)))⟫_ℂ - ⟪V i (ξ m), C (V i (b (b (ξ n))))⟫_ℂ‖ ≤ δ := by
      refine eventually_all.mpr fun m ↦ eventually_all.mpr fun n ↦ ?_
      filter_upwards [h (ξ m) (ξ n) δ hδ, h (ξ m) (b (ξ n)) δ hδ] with i h1 h2 C hC hC1
      exact ⟨h1 C hC hC1, h2 C hC hC1⟩
    filter_upwards [hev] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    refine (hx i (fun m ↦ V i (b (b (ξ m)))) δ fun T hT hT1 m n ↦ hi m n T hT hT1).trans_lt
      (lt_of_le_of_lt ?_ hfδ)
    have h1 := hsum i fun m ↦ b (ξ m)
    have h2 := hsum i fun m ↦ b (b (ξ m))
    dsimp only [f, N, ρ, ρ']
    gcongr
  intro m
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using hS.sqrt)
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun m ↦ ‖V i (b (ξ m)) - x i (V i (ξ m))‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
    (Finset.mem_univ m))

/-- Step ⟨1⟩9: the approximating elements can be taken to be contractions. -/
private theorem CommutesWithWeakLimits.exists_contraction_approx
    (h : CommutesWithWeakLimits l V M b) (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖) (hb : IsSelfAdjoint b)
    (hb1 : ‖b‖ ≤ 1) {κ : Type*} [Finite κ] (ξ : κ → H) :
    ∃ T : ∀ i, K i →L[ℂ] K i, (∀ i, T i ∈ M i ∧ IsSelfAdjoint (T i) ∧ ‖T i‖ ≤ 1) ∧
      ∀ m, Tendsto (fun i ↦ ‖T i (V i (ξ m)) - V i (b (ξ m))‖) l (𝓝 0) := by
  obtain ⟨c, hcs, hcomm, hc⟩ := ContinuousLinearMap.exists_two_smul_eq_mul_one_add_sq hb hb1
  have hc' : CommutesWithWeakLimits l V M c := fun l' _ hl' C a hC ha ↦ hcomm a (h l' hl' C a hC ha)
  have hbc : b * c = c * b := (hcomm b (.refl b)).eq
  -- the inverse of `1 + c²` is `1 - bc / 2`
  let η (m : κ) : H := ξ m - (2⁻¹ : ℂ) • b (c (ξ m))
  have hη1 (m : κ) : η m + c (c (η m)) = ξ m := by
    have h1 : (1 + c * c) * (1 - (2⁻¹ : ℂ) • (b * c)) = 1 := by
      have h2 : (1 + c * c) * (b * c) = (2 : ℂ) • (c * c) := by
        rw [← smul_mul_assoc, hc, ← mul_assoc]
        congr 1
        rw [add_mul, mul_add, one_mul, mul_one, mul_assoc c c b, ← hbc, ← mul_assoc c b c, ← hbc,
          mul_assoc]
      rw [mul_sub, mul_one, mul_smul_comm, h2, smul_smul]
      norm_num
    exact congr($h1 (ξ m))
  have hη2 (m : κ) : (2 : ℂ) • c (η m) = b (ξ m) := by
    have h1 : (2 : ℂ) • c (η m) = b (η m + c (c (η m))) := congr($hc (η m))
    rw [h1, hη1]
  obtain ⟨x, hxM, hx⟩ := (hc'.asymptoticallySymmetric hV hcs).exists_approx hV
    (Sum.elim η fun m ↦ c (η m))
  choose r T hTM hTs hT1 hr1 hr hT using fun i ↦
    (M i).exists_inverse_one_add_sq (hxM i).1 (hxM i).2
  refine ⟨T, fun i ↦ ⟨hTM i, hTs i, hT1 i⟩, fun m ↦ ?_⟩
  have key (i : ι) : T i (V i (ξ m)) - V i (b (ξ m)) =
      (2 : ℂ) • r i (x i (V i (η m)) - V i (c (η m))) -
        T i (x i (V i (c (η m))) - V i (c (c (η m)))) := by
    have h1 : r i (V i (c (η m)) + x i (x i (V i (c (η m))))) = V i (c (η m)) :=
      congr($(hr i) (V i (c (η m))))
    have h2 (v : K i) : T i v = (2 : ℂ) • r i (x i v) := congr($(hT i) v)
    have h3 : V i (b (ξ m)) = (2 : ℂ) • r i (V i (c (η m)) + x i (x i (V i (c (η m))))) := by
      rw [h1, ← hη2, map_smul]
    rw [h3, ← hη1 m]
    simp only [h2, map_add, map_sub, smul_add, smul_sub]
    abel
  refine squeeze_zero (g := fun i ↦ 2 * ‖x i (V i (η m)) - V i (c (η m))‖ +
    ‖x i (V i (c (η m))) - V i (c (c (η m)))‖) (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · rw [key]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Complex.norm_ofNat]
      gcongr
      exact ((r i).le_of_opNorm_le (hr1 i) _).trans_eq (one_mul _)
    · exact ((T i).le_of_opNorm_le (hT1 i) _).trans_eq (one_mul _)
  · simpa using ((hx (.inl m)).const_mul 2).add (hx (.inr m))

/-- Step ⟨1⟩11: one choice of contractions works for all vectors. -/
private theorem CommutesWithWeakLimits.exists_contraction [TopologicalSpace.SeparableSpace H]
    (h : CommutesWithWeakLimits l V M b) (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖) (hb : IsSelfAdjoint b)
    (hb1 : ‖b‖ ≤ 1) :
    ∃ T : ∀ i, K i →L[ℂ] K i, (∀ i, T i ∈ M i ∧ IsSelfAdjoint (T i) ∧ ‖T i‖ ≤ 1) ∧
      ∀ ξ, Tendsto (fun i ↦ ‖T i (V i ξ) - V i (b ξ)‖) l (𝓝 0) := by
  let u := TopologicalSpace.denseSeq H
  let Q (i : ι) : Set (K i →L[ℂ] K i) := {T | T ∈ M i ∧ IsSelfAdjoint T ∧ ‖T‖ ≤ 1}
  have hQ (i : ι) : IsCompact (Q i) := by
    have : ProperSpace (K i →L[ℂ] K i) := FiniteDimensional.proper ℂ _
    have h1 : IsClosed (M i : Set (K i →L[ℂ] K i)) :=
      (M i).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
    have h2 : IsClosed {T : K i →L[ℂ] K i | IsSelfAdjoint T} :=
      isClosed_eq continuous_star continuous_id
    convert (isCompact_closedBall (0 : K i →L[ℂ] K i) 1).inter_left (h1.inter h2) using 1
    ext T
    simp [Q, and_assoc]
  obtain ⟨T, hT, hTu⟩ := exists_forall_tendsto_zero_of_finset_approx (l := l) hQ
    (fun i ↦ ⟨0, zero_mem _, .zero _, by simp⟩)
    (e := fun i (p : ℕ) T ↦ ‖T (V i (u p)) - V i (b (u p))‖)
    (fun i p ↦ by fun_prop) (fun _ _ _ _ ↦ norm_nonneg _) fun s ε hε ↦ by
      obtain ⟨T, hT, hTs⟩ := h.exists_contraction_approx hV hb hb1 fun p : s ↦ u p
      refine ⟨T, hT, (eventually_all_finset s).mpr fun p hp ↦ ?_⟩
      exact (hTs ⟨p, hp⟩).eventually_lt_const hε
  refine ⟨T, hT, (TopologicalSpace.denseRange_denseSeq H).tendsto_nhds_const_of_eventually_dist_le
    (K := 1 + ‖b‖) (by positivity) (.of_forall fun i ξ ξ' ↦ ?_) ?_⟩
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [dist_eq_norm, sub_sub_sub_comm, ← map_sub, ← map_sub, ← map_sub, ← map_sub, add_mul]
    refine (norm_sub_le _ _).trans ?_
    exact add_le_add ((T i).le_of_opNorm_le_of_le (hT i).2.2 (hV i _))
      ((hV i _).trans (b.le_opNorm _))
  · rintro _ ⟨p, rfl⟩
    exact hTu p

/-- Real multiples of self-adjoint operators are self-adjoint. -/
private theorem isSelfAdjoint_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (r : ℝ) {a : E →L[ℂ] E} (ha : IsSelfAdjoint a) :
    IsSelfAdjoint ((r : ℂ) • a) := by
  rw [isSelfAdjoint_iff, star_smul, ha.star_eq, RCLike.star_def, Complex.conj_ofReal]

/-- The first case of step ⟨1⟩12: self-adjoint operators of any norm. -/
private theorem CommutesWithWeakLimits.exists_bounded [TopologicalSpace.SeparableSpace H]
    (h : CommutesWithWeakLimits l V M b) (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖) (hb : IsSelfAdjoint b) :
    ∃ T : ∀ i, K i →L[ℂ] K i, (∀ i, T i ∈ M i ∧ IsSelfAdjoint (T i) ∧ ‖T i‖ ≤ ‖b‖ + 1) ∧
      ∀ ξ, Tendsto (fun i ↦ ‖T i (V i ξ) - V i (b ξ)‖) l (𝓝 0) := by
  let s : ℝ := ‖b‖ + 1
  have hs : 0 < s := by positivity
  have hsb : (s : ℂ) • ((s⁻¹ : ℝ) : ℂ) • b = b := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul]
  have h' : CommutesWithWeakLimits l V M (((s⁻¹ : ℝ) : ℂ) • b) := fun l' _ hl' C c hC hc ↦
    (h l' hl' C c hC hc).smul_right _
  obtain ⟨T, hT, hTb⟩ := h'.exists_contraction hV (isSelfAdjoint_ofReal_smul _ hb) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ hs]
    exact (lt_add_one _).le)
  refine ⟨fun i ↦ (s : ℂ) • T i, fun i ↦ ⟨(M i).smul_mem (hT i).1 _,
    isSelfAdjoint_ofReal_smul _ (hT i).2.1, ?_⟩, fun ξ ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le (hT i).2.2
  · have := (hTb ξ).const_mul s
    rw [mul_zero] at this
    refine this.congr fun i ↦ ?_
    conv_rhs => rw [← hsb]
    simp only [smul_apply, map_smul, ← smul_sub]
    rw [norm_smul (s : ℂ), Complex.norm_real, Real.norm_of_nonneg hs.le]

/-- The operators that commute with the weak limits are closed under adjoints (step ⟨1⟩3). -/
private theorem CommutesWithWeakLimits.adjoint (h : CommutesWithWeakLimits l V M b) :
    CommutesWithWeakLimits l V M (star b) := by
  intro l' _ hl' C c hC hc
  have hC' (i : ι) : star (C i) ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧
      ‖star (C i)‖ ≤ 1 := by
    refine ⟨fun a ha ↦ ?_, (norm_star _).trans_le (hC i).2⟩
    simpa using (congrArg star ((hC i).1 _ (star_mem ha))).symm
  have hc' (ξ η : H) :
      Tendsto (fun i ↦ ⟪V i η, star (C i) (V i ξ)⟫_ℂ) l' (𝓝 ⟪η, star c ξ⟫_ℂ) := by
    simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      RCLike.star_def, inner_conj_symm] using (hc η ξ).star
  simpa only [star_star] using (h l' hl' (fun i ↦ star (C i)) (star c) hC' hc').star_star

/-- Let the stages `K i` be compared with `H` by contractions `V i`, and let `b` commute with every
weak limit, along a proper filter finer than `l`, of contractions from the commutants of the stage
algebras `M i`. Then there are uniformly bounded `B i ∈ M i` that converge to `b` on every vector,
together with their adjoints. Auxiliary to `module: recoverable-commutant.main`. -/
theorem exists_mem_tendsto_of_commute_weakLimits [TopologicalSpace.SeparableSpace H]
    (hV : ∀ i ξ, ‖V i ξ‖ ≤ ‖ξ‖)
    (h : ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ (C : ∀ i, K i →L[ℂ] K i) (c : H →L[ℂ] H),
      (∀ i, C i ∈ Set.centralizer (M i : Set (K i →L[ℂ] K i)) ∧ ‖C i‖ ≤ 1) →
      (∀ ξ η : H, Tendsto (fun i ↦ ⟪V i η, C i (V i ξ)⟫_ℂ) l' (𝓝 ⟪η, c ξ⟫_ℂ)) → Commute c b) :
    ∃ B : ∀ i, K i →L[ℂ] K i, (∀ i, B i ∈ M i) ∧ (∃ R, ∀ i, ‖B i‖ ≤ R) ∧
      ∀ ξ, Tendsto (fun i ↦ ‖B i (V i ξ) - V i (b ξ)‖) l (𝓝 0) ∧
        Tendsto (fun i ↦ ‖star (B i) (V i ξ) - V i (star b ξ)‖) l (𝓝 0) := by
  have hb : CommutesWithWeakLimits l V M b := h
  obtain ⟨b₁, hs1, hb₁⟩ : ∃ a : H →L[ℂ] H, IsSelfAdjoint a ∧ a = (ℜ b : H →L[ℂ] H) :=
    ⟨_, (ℜ b).2, rfl⟩
  obtain ⟨b₂, hs2, hb₂⟩ : ∃ a : H →L[ℂ] H, IsSelfAdjoint a ∧ a = (ℑ b : H →L[ℂ] H) :=
    ⟨_, (ℑ b).2, rfl⟩
  have e1 : b₁ + Complex.I • b₂ = b := by rw [hb₁, hb₂, realPart_add_I_smul_imaginaryPart]
  have e2 : b₁ - Complex.I • b₂ = star b := by
    rw [← e1, star_add, star_smul, hs1.star_eq, hs2.star_eq, RCLike.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have h1 : CommutesWithWeakLimits l V M b₁ := fun l' _ hl' C c hC hc ↦ by
    rw [hb₁, realPart_apply_coe]
    exact ((hb l' hl' C c hC hc).add_right (hb.adjoint l' hl' C c hC hc)).smul_right _
  have h2 : CommutesWithWeakLimits l V M b₂ := fun l' _ hl' C c hC hc ↦ by
    rw [hb₂, imaginaryPart_apply_coe]
    exact (((hb l' hl' C c hC hc).sub_right
      (hb.adjoint l' hl' C c hC hc)).smul_right _).smul_right _
  obtain ⟨S, hS, hSb⟩ := h1.exists_bounded hV hs1
  obtain ⟨T, hT, hTb⟩ := h2.exists_bounded hV hs2
  refine ⟨fun i ↦ S i + Complex.I • T i, fun i ↦ add_mem (hS i).1 ((M i).smul_mem (hT i).1 _),
    ⟨(‖b₁‖ + 1) + (‖b₂‖ + 1), fun i ↦ (norm_add_le _ _).trans (add_le_add (hS i).2.2 ?_)⟩,
    fun ξ ↦ ⟨?_, ?_⟩⟩
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact (hT i).2.2
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using (hSb ξ).add (hTb ξ))
    have he : (S i + Complex.I • T i) (V i ξ) - V i (b ξ) = (S i (V i ξ) - V i (b₁ ξ)) +
        Complex.I • (T i (V i ξ) - V i (b₂ ξ)) := by
      conv_lhs => rw [← e1]
      simp only [add_apply, smul_apply, map_add, map_smul, smul_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (by simpa using (hSb ξ).add (hTb ξ))
    have he : star (S i + Complex.I • T i) (V i ξ) - V i (star b ξ) =
        (S i (V i ξ) - V i (b₁ ξ)) - Complex.I • (T i (V i ξ) - V i (b₂ ξ)) := by
      rw [star_add, star_smul, (hS i).2.1.star_eq, (hT i).2.1.star_eq, ← e2]
      simp only [RCLike.star_def, Complex.conj_I, add_apply, sub_apply, smul_apply, map_sub,
        map_smul, smul_sub, neg_smul, neg_apply]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Complex.norm_I, one_mul])

end CftAnyons
