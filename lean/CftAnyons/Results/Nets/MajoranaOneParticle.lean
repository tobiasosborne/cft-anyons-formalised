/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.MajoranaSpace
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.FourierRealForm
import CftAnyons.ForMathlib.LpIndicatorLimit
import CftAnyons.ForMathlib.LpIndicatorRules
import CftAnyons.Results.Nets.ArcProjectionRules
import CftAnyons.Results.Nets.ArcUniqueness

/-!
# The localised one-particle vectors of the real fermion

The one-particle vectors of the real fermion that are localised in a set `S` of points of the circle
form a closed real subspace of `ℓ²(ℕ)`. Its real orthogonal complement is the space of the
complement of `S`. If `S` and its complement have interior points, the space is a standard subspace.

Under the real-linear isometry `ι` of `ℓ²(ℕ)` into the functions of the turn, the space of `S`
consists of the vectors `x` for which `ι x` vanishes off `S`. The indicator of a measurable set is
real, so multiplication by it preserves the range of `ι`. This gives duality and additivity. For
`x = i y` the coefficients of `ι x + i ι y` at the natural numbers vanish, and a function with this
property that vanishes on an arc is zero. This gives the standard property.

The real inner product on `ℓ²(ℕ)` is the real part of the complex one, the scoped instance of
`ClosedSubmodule`.
-/

@[expose] public section

open ClosedSubmodule Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace CftAnyons

/-- There is a real-linear isometry `ι` of `ℓ²(ℕ)` into the functions of the turn such that `x` is
the one-particle vector of `f` if and only if `ι x = f`. Its range consists of all `f` for which
`exp (π i t) * f t` is real. `module: majorana-one-particle.function` -/
theorem exists_isMajoranaVector_iff :
    ∃ ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2, (∀ f x, IsMajoranaVector f x ↔ ι x = f) ∧
      ∀ f : TurnL2, (∀ᵐ t, starRingEnd ℂ (f t) = fourier (1 : ℤ) t * f t) → ∃ x, ι x = f := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
  refine ⟨ι, hι, fun f hf ↦ ?_⟩
  simpa only [hι] using exists_isMajoranaVector hf

/-- The space of a set of points of the circle grows with the set, and finite sets do not matter.
`module: majorana-one-particle.mono` -/
theorem majoranaSpace_mono {S T : Set (OnePoint ℝ)} (h : (S \ T).Finite) :
    majoranaSpace S ≤ majoranaSpace T := by
  rintro x ⟨f, hf, hx⟩
  refine ⟨f, ?_, hx⟩
  filter_upwards [hf, ae_circleTurnPoint_lift_notMem h] with t h₁ h₂ ht
  exact h₁ fun hS ↦ h₂ ⟨hS, ht⟩

section cut

variable {ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℝ] TurnL2} (hι : ∀ f x, IsMajoranaVector f x ↔ ι x = f)
include hι

/-- The function of a one-particle vector may be cut off to a measurable set. -/
private theorem exists_cut {S : Set (OnePoint ℝ)}
    (hS : MeasurableSet {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S})
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∃ y ∈ majoranaSpace S, ι y = Lp.indicatorCLM ℂ hS (ι x) := by
  have hcut := Lp.coeFn_indicatorCLM ℂ hS (ι x)
  obtain ⟨y, hy⟩ := exists_isMajoranaVector (f := Lp.indicatorCLM ℂ hS (ι x)) <| by
    filter_upwards [hcut, ((hι _ x).mpr rfl).1] with t h₁ h₂
    rw [h₁]
    by_cases ht : t ∈ {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S}
    · rwa [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, map_zero, mul_zero]
  refine ⟨y, ⟨_, ?_, hy⟩, (hι _ _).mp hy⟩
  filter_upwards [hcut] with t h ht
  change t ∉ {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S} at ht
  rw [h, indicator_of_notMem ht]

/-- A vector lies in the space of the complement of `S` if and only if the cut-off of its function
to `S` vanishes. -/
private theorem mem_majoranaSpace_compl_iff {S : Set (OnePoint ℝ)}
    (hS : MeasurableSet {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S})
    {x : lp (fun _ : ℕ ↦ ℂ) 2} :
    x ∈ majoranaSpace Sᶜ ↔ Lp.indicatorCLM ℂ hS (ι x) = 0 := by
  simp only [mem_majoranaSpace_iff_ae hι, Lp.indicatorCLM_apply_eq_zero_iff, mem_compl_iff, not_not,
    mem_ofPred_eq]

/-- For `x` and `i x` in the space of a set whose complement has interior points, `x = 0`. -/
private theorem eq_zero_of_I_smul_mem {S : Set (OnePoint ℝ)} {J : ProperArc}
    (hJ : (J : Set (OnePoint ℝ)) ⊆ Sᶜ) {y : lp (fun _ : ℕ ↦ ℂ) 2} (hy : y ∈ majoranaSpace S)
    (hx : Complex.I • y ∈ majoranaSpace S) : y = 0 := by
  obtain ⟨b, hb⟩ := AddCircle.exists_hilbertBasis_repr_eq_fourierCoeff
  have hcoeff (k : ℤ) : fourierCoeff (ι (Complex.I • y) + Complex.I • ι y : TurnL2) k =
      fourierCoeff (ι (Complex.I • y)) k + Complex.I * fourierCoeff (ι y) k := by
    simp only [← hb, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  have hx' := (hι _ (Complex.I • y)).mpr rfl
  have hy' := (hι _ y).mpr rfl
  -- The function `ι (i y) + i ι y` vanishes on `J`, and so do its coefficients at `n ≥ 0`.
  have h₀ : (ι (Complex.I • y) + Complex.I • ι y : TurnL2) = 0 := by
    refine eq_zero_of_arcProjection_eq_zero_of_fourierCoeff J _ ?_ (-1) (.inr fun n hn ↦ ?_)
    · rw [arcProjection, Lp.indicatorCLM_apply_eq_zero_iff]
      filter_upwards [(mem_majoranaSpace_iff_ae hι).mp hx, (mem_majoranaSpace_iff_ae hι).mp hy,
        Lp.coeFn_add (ι (Complex.I • y)) (Complex.I • ι y), Lp.coeFn_smul Complex.I (ι y)]
        with t h₁ h₂ h₃ h₄ ht
      rw [h₃, Pi.add_apply, h₄, Pi.smul_apply, h₁ (hJ ht), h₂ (hJ ht), smul_zero, add_zero]
    · lift n to ℕ using by omega
      rw [hcoeff, hx'.fourierCoeff_natCast, hy'.fourierCoeff_natCast]
      simp
      ring
  -- The other coefficients are `2 i` times those of `ι y`.
  ext n
  have h := hcoeff (-n - 1)
  rw [h₀, hx'.fourierCoeff_neg_sub_one, hy'.fourierCoeff_neg_sub_one, ← hb, map_zero] at h
  simpa [mul_div_assoc, ← two_mul] using h.symm

end cut

/-- The real orthogonal complement of the space of `S` is the space of the complement of `S`.
`module: majorana-one-particle.compl` -/
theorem majoranaSpace_orthogonal {S : Set (OnePoint ℝ)}
    (hS : MeasurableSet {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S}) :
    (majoranaSpace S)ᗮ = majoranaSpace Sᶜ := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
  have hinner (x y : lp (fun _ : ℕ ↦ ℂ) 2) : inner ℝ y x = (inner ℂ (ι y) (ι x)).re :=
    (ι.inner_map_map y x).symm
  ext x
  change x ∈ (majoranaSpace S)ᗮ ↔ x ∈ majoranaSpace Sᶜ
  constructor
  · intro h
    obtain ⟨y, hyS, hy⟩ := exists_cut hι hS x
    have hP := Lp.isStarProjection_indicatorCLM (E := ℂ) (μ := volume) ℂ hS
    rw [mem_majoranaSpace_compl_iff hι hS]
    have h₁ := (mem_orthogonal _ _).mp h y hyS
    have h₂ : inner ℂ (Lp.indicatorCLM ℂ hS (ι x)) (ι x) =
        inner ℂ (Lp.indicatorCLM ℂ hS (ι x)) (Lp.indicatorCLM ℂ hS (ι x)) := by
      conv_lhs => rw [← hP.isIdempotentElem.eq]
      exact hP.isSelfAdjoint.isSymmetric _ _
    rw [hinner, hy, h₂, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h₁
    simpa using h₁
  · refine fun hx ↦ (mem_orthogonal _ _).mpr fun y hy ↦ ?_
    rw [hinner, L2.inner_def, integral_eq_zero_of_ae, Complex.zero_re]
    filter_upwards [(mem_majoranaSpace_iff_ae hι).mp hx, (mem_majoranaSpace_iff_ae hι).mp hy]
      with t h₁ h₂
    by_cases ht : circleTurnPoint_periodic.lift t ∈ S
    · rw [h₁ (not_not.mpr ht), inner_zero_right, Pi.zero_apply]
    · rw [h₂ ht, inner_zero_left, Pi.zero_apply]

/-- **Duality for an arc**: the real orthogonal complement of the space of a proper arc is the space
of the complementary arc. `module: majorana-one-particle.arc_compl` -/
theorem majoranaSpace_arc_orthogonal (I : ProperArc) :
    (majoranaSpace (I : Set (OnePoint ℝ)))ᗮ = majoranaSpace (I.compl : Set (OnePoint ℝ)) := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
  rw [majoranaSpace_orthogonal I.measurableSet_turns]
  ext x
  change x ∈ majoranaSpace (I : Set (OnePoint ℝ))ᶜ ↔
    x ∈ majoranaSpace (I.compl : Set (OnePoint ℝ))
  have h : 1 - arcProjection I.compl = arcProjection I := by
    rw [arcProjection_compl, sub_sub_cancel]
  rw [mem_majoranaSpace_compl_iff hι I.measurableSet_turns, ← arcProjection, ← h, arcProjection,
    ← Lp.indicatorCLM_compl, Lp.indicatorCLM_apply_eq_zero_iff, mem_majoranaSpace_iff_ae hι]
  rfl

/-- The space of the union of two sets is generated by their spaces.
`module: majorana-one-particle.union` -/
theorem majoranaSpace_union {S T : Set (OnePoint ℝ)}
    (hS : MeasurableSet {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S}) :
    majoranaSpace (S ∪ T) = majoranaSpace S ⊔ majoranaSpace T := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (majoranaSpace_mono ?_) (majoranaSpace_mono ?_))
  · obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
    obtain ⟨y, hyS, hy⟩ := exists_cut hι hS x
    have hT : x - y ∈ majoranaSpace T := by
      rw [mem_majoranaSpace_iff_ae hι, map_sub, hy]
      filter_upwards [(mem_majoranaSpace_iff_ae hι).mp hx, Lp.coeFn_indicatorCLM ℂ hS (ι x),
        Lp.coeFn_sub (ι x) (Lp.indicatorCLM ℂ hS (ι x))] with t h₁ h₂ h₃ ht
      rw [h₃, Pi.sub_apply, h₂]
      by_cases hts : t ∈ {t : AddCircle (1 : ℝ) | circleTurnPoint_periodic.lift t ∈ S}
      · rw [indicator_of_mem hts, sub_self]
      · rw [indicator_of_notMem hts, sub_zero, h₁ fun h ↦ h.elim hts ht]
    rw [← add_sub_cancel y x]
    exact add_mem (le_sup_left (a := majoranaSpace S) hyS) (le_sup_right (b := majoranaSpace T) hT)
  · rw [sdiff_eq_empty.mpr subset_union_left]
    exact finite_empty
  · rw [sdiff_eq_empty.mpr subset_union_right]
    exact finite_empty

/-- Every nonempty open set of points of the circle contains a proper arc. -/
private theorem exists_properArc_subset {U : Set (OnePoint ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ J : ProperArc, (J : Set (OnePoint ℝ)) ⊆ U := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.preimage continuous_circleTurnPoint) c hq
  have hδ : 0 < min ε (1 / 4) := by positivity
  have hδ' := min_le_right ε (1 / 4)
  refine ⟨.ofTurnIoo (c - min ε (1 / 4)) (c + min ε (1 / 4)) (by linarith) (by linarith), ?_⟩
  rw [ProperArc.coe_ofTurnIoo, image_subset_iff, ← Real.ball_eq_Ioo]
  exact (Metric.ball_subset_ball (min_le_left _ _)).trans hεU

section complexSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K L : ClosedSubmodule ℝ H}

private theorem mem_mulI_iff {x : H} : x ∈ K.mulI ↔ Complex.UnitI⁻¹ • x ∈ K := by
  rw [mem_mapEquiv_iff, scalarSMulCLE_symm_apply]

/-- A closed real subspace is cyclic if its real orthogonal complement lies in a separating one. -/
private theorem sup_mulI_eq_top [CompleteSpace H] (hKL : Kᗮ ≤ L) (hL : L ⊓ L.mulI = ⊥) :
    K ⊔ K.mulI = ⊤ := by
  have h : (K ⊔ K.mulI)ᗮ = ⊥ := by
    rw [← inf_orthogonal, ← mulI_orthogonal, eq_bot_iff, ← hL]
    exact inf_le_inf hKL fun x hx ↦ mem_mulI_iff.mpr (hKL (mem_mulI_iff.mp hx))
  rw [← orthogonal_orthogonal_eq (K ⊔ K.mulI), h, bot_orthogonal_eq_top]

end complexSpace

/-- A space of localised one-particle vectors contains no complex line if the complement of the set
has interior points. -/
private theorem majoranaSpace_inf_mulI {S : Set (OnePoint ℝ)} (hS : (interior Sᶜ).Nonempty) :
    majoranaSpace S ⊓ (majoranaSpace S).mulI = ⊥ := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
  obtain ⟨J, hJ⟩ := exists_properArc_subset isOpen_interior hS
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  obtain ⟨hx, hxI⟩ := mem_inf.mp hx
  replace hxI := mem_mulI_iff.mp hxI
  have h : Complex.I • Complex.UnitI⁻¹ • x = x := smul_inv_smul Complex.UnitI x
  have h₀ := eq_zero_of_I_smul_mem hι (hJ.trans interior_subset) hxI (h.symm ▸ hx)
  rw [ClosedSubmodule.mem_bot, ← h, h₀, smul_zero]

/-- **The one-particle Reeh–Schlieder property**: if `S` and its complement have interior points,
the space of `S` is a standard subspace. `module: majorana-one-particle.standard` -/
theorem exists_standardSubspace_majoranaSpace {S : Set (OnePoint ℝ)} (hS : (interior S).Nonempty)
    (hS' : (interior Sᶜ).Nonempty) :
    ∃ K : StandardSubspace (lp (fun _ : ℕ ↦ ℂ) 2), K.toClosedSubmodule = majoranaSpace S := by
  refine ⟨⟨majoranaSpace S, majoranaSpace_inf_mulI hS', ?_⟩, rfl⟩
  obtain ⟨J, hJ⟩ := exists_properArc_subset isOpen_interior hS
  -- The orthogonal complement lies in the space of the complementary arc of an arc inside `S`.
  have hle : (majoranaSpace S)ᗮ ≤ majoranaSpace (J.compl : Set (OnePoint ℝ)) := by
    rw [← majoranaSpace_arc_orthogonal]
    refine orthogonal_le (majoranaSpace_mono ?_)
    rw [sdiff_eq_empty.mpr (hJ.trans interior_subset)]
    exact finite_empty
  have hJ' : (interior (J.compl : Set (OnePoint ℝ))ᶜ).Nonempty := by
    refine J.isConnected.nonempty.mono (interior_maximal ?_ J.isOpen)
    rw [ProperArc.coe_compl]
    exact subset_compl_comm.mp interior_subset
  exact sup_mulI_eq_top hle (majoranaSpace_inf_mulI hJ')

/-- **Inner continuity**: a one-particle vector localised in a proper arc is a limit of vectors
localised in arcs compactly inside it. `module: majorana-one-particle.exhaust` -/
theorem exists_mem_majoranaSpace_compactlyInside (I : ProperArc) {x : lp (fun _ : ℕ ↦ ℂ) 2}
    (hx : x ∈ majoranaSpace (I : Set (OnePoint ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ProperArc, J.CompactlyInside I ∧
      ∃ y ∈ majoranaSpace (J : Set (OnePoint ℝ)), ‖x - y‖ < ε := by
  obtain ⟨ι, hι⟩ := exists_linearIsometry_isMajoranaVector_iff
  obtain ⟨q, hq⟩ := I.property.2.2
  obtain ⟨c, rfl⟩ := circleTurnPoint_surjective q
  rw [interior_compl] at hq
  obtain ⟨a, b, hca, hab, hbc, hI⟩ := I.turnArc_of_cut hq
  -- The arcs `J k` have the ends `a + δ k` and `b - δ k`.
  let δ (k : ℕ) : ℝ := (b - a) / 3 * (1 / (k + 1))
  have hδ₀ (k : ℕ) : 0 < δ k := by have := sub_pos.mpr hab; positivity
  have hδ₁ (k : ℕ) : δ k ≤ (b - a) / 3 := by
    refine mul_le_of_le_one_right (by linarith) ?_
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((b - a) / 3)
  let J (k : ℕ) : ProperArc := .ofTurnIoo (a + δ k) (b - δ k) (by linarith [hδ₁ k])
    (by linarith [hδ₀ k])
  have hlim : Tendsto (fun k ↦ arcProjection (J k) (ι x)) atTop (𝓝 (ι x)) := by
    refine Lp.tendsto_indicatorCLM ℂ (by simp) (fun k ↦ (J k).measurableSet_turns) _ ?_
    filter_upwards [(mem_majoranaSpace_iff_ae hι).mp hx] with t ht ht₀
    have htI := not_imp_comm.mp ht ht₀
    rw [hI] at htI
    obtain ⟨s, hs, hst⟩ := htI
    filter_upwards [hδ.eventually_lt_const (sub_pos.mpr hs.1),
      hδ.eventually_lt_const (sub_pos.mpr hs.2)] with k h₁ h₂
    exact ⟨s, ⟨by linarith, by linarith⟩, hst⟩
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  obtain ⟨y, hyJ, hy⟩ := exists_cut hι (J k).measurableSet_turns x
  refine ⟨J k, ?_, y, hyJ, ?_⟩
  · rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo, hI]
    exact image_mono (Icc_subset_Ioo (by linarith [hδ₀ k]) (by linarith [hδ₀ k]))
  · rwa [← ι.norm_map, map_sub, hy, ← dist_eq_norm, dist_comm]

end CftAnyons
