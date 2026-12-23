/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import CftAnyons.Defs.CircleDiffeoLift
import CftAnyons.ForMathlib.ContDiffAtPartialDeriv
import CftAnyons.ForMathlib.SmoothJoining
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Projective continuity along smooth families is continuity in the smooth topology

A map `U` from the circle diffeomorphisms to the unitaries is projectively continuous along smooth
families of lifts if and only if `‖⟪η, U g ξ⟫‖` is sequentially continuous in `g` for the uniform
convergence of lifts with all derivatives (`isProjectivelyContinuous_iff_tendsto`).

From families to sequences: every sequence has a fast converging subsequence, which lies on a smooth
curve by `exists_contDiff_joining`. From sequences to families: the derivatives of the lifts are
jointly continuous, and the difference of two lifts has period one, so compactness of `[0, 1]` gives
uniform convergence.

`module: smooth-projective-continuity`
-/

@[expose] public section

open Filter Set Topology UnitAddCircle
open scoped ContDiff

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}

/-- A diffeomorphism is determined by a function that describes it in turns. -/
private theorem circleDiffeo_ext {g g' : circleDiffeoGroup} {f : ℝ → ℝ}
    (h : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (f t))
    (h' : ∀ t, g'.val (circleTurnPoint t) = circleTurnPoint (f t)) : g = g' := by
  refine Subtype.ext (Homeomorph.ext fun p ↦ ?_)
  obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
  rw [h, h']

/-- A continuous function that describes a diffeomorphism in turns commutes with the shift by
one. -/
private theorem lift_add_one {g : circleDiffeoGroup} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (f t)) (t : ℝ) :
    f (t + 1) = f t + 1 := by
  obtain ⟨φ, -, hs, -, hp, hφ⟩ := g.2
  obtain ⟨k, hk⟩ := exists_int_of_circleTurnPoint_comp_eq hf hs.continuous
    fun t ↦ (h t).symm.trans (hφ t)
  rw [hk, hk, hp]
  ring

/-- Projective continuity along smooth families gives convergence along a fast converging sequence
of lifts. -/
private theorem IsProjectivelyContinuous.tendsto_of_fast (hU : IsProjectivelyContinuous U)
    {g : ℕ → circleDiffeoGroup} {g₀ : circleDiffeoGroup} {f : ℕ → ℝ → ℝ} {f₀ : ℝ → ℝ}
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hf₀ : ContDiff ℝ ∞ f₀)
    (hg : ∀ k t, (g k).val (circleTurnPoint t) = circleTurnPoint (f k t))
    (hg₀ : ∀ t, g₀.val (circleTurnPoint t) = circleTurnPoint (f₀ t))
    (hb : ∀ k, ∀ i ≤ k, ∀ t, ‖iteratedDeriv i (f k) t - iteratedDeriv i f₀ t‖ ≤ (1 / 2) ^ k ^ 2)
    (ξ η : H) : Tendsto (fun k ↦ ‖inner ℂ η ((U (g k) : H →L[ℂ] H) ξ)‖) atTop
      (𝓝 ‖inner ℂ η ((U g₀ : H →L[ℂ] H) ξ)‖) := by
  obtain ⟨F, hF, hF₀, hFk⟩ := exists_contDiff_joining hf hf₀ hb
  let S : Set (Fin 1 → ℝ) := insert 0 (range fun (k : ℕ) _ ↦ (1 / 2) ^ k)
  have hS (s : S) : ∃ h : circleDiffeoGroup,
      ∀ t, h.val (circleTurnPoint t) = circleTurnPoint (F (s.val 0) t) := by
    obtain ⟨s, rfl | ⟨k, rfl⟩⟩ := s
    · exact ⟨g₀, fun t ↦ (hg₀ t).trans (by rw [← hF₀]; rfl)⟩
    · exact ⟨g k, fun t ↦ by rw [hg, hFk]⟩
  choose h hh using hS
  have hc := hU 1 S (fun s ↦ F (s 0)) h (fun s _ t ↦ (hF.comp
    (f := fun p : (Fin 1 → ℝ) × ℝ ↦ (p.1 0, p.2)) (by fun_prop)).contDiffAt) hh ξ η
  let a : S := ⟨0, mem_insert _ _⟩
  let b (k : ℕ) : S := ⟨fun _ ↦ (1 / 2) ^ k, mem_insert_of_mem _ ⟨k, rfl⟩⟩
  have hab : Tendsto b atTop (𝓝 a) := tendsto_subtype_rng.mpr <| tendsto_pi_nhds.mpr fun _ ↦
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ha : h a = g₀ := circleDiffeo_ext (hh a) fun t ↦ by rw [hg₀, ← hF₀]; rfl
  have hb (k : ℕ) : h (b k) = g k := circleDiffeo_ext (hh (b k)) fun t ↦ by rw [hg, ← hFk]
  simpa only [Function.comp_def, ha, hb] using (hc.tendsto a).comp hab

/-- The lifts of a smooth family converge uniformly with all derivatives. -/
private theorem tendstoUniformly_iteratedDeriv_lift {n : ℕ} {S : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ → ℝ} {h : S → circleDiffeoGroup}
    (hF : ∀ s ∈ S, ∀ t : ℝ, ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ ↦ F p.1 p.2) (s, t))
    (hh : ∀ (s : S) (t : ℝ), (h s).val (circleTurnPoint t) = circleTurnPoint (F s t))
    (hs : ∀ s : S, ContDiff ℝ ∞ (F s)) (s : S) (i : ℕ) :
    TendstoUniformly (fun x : S ↦ iteratedDeriv i (F x)) (iteratedDeriv i (F s)) (𝓝 s) := by
  have hc := continuous_iteratedDeriv_of_contDiffAt hF i
  have hper (x : S) :
      Function.Periodic (fun t ↦ iteratedDeriv i (F s) t - iteratedDeriv i (F x) t) 1 := by
    have he : (fun t ↦ iteratedDeriv i (F s) t - iteratedDeriv i (F x) t) =
        iteratedDeriv i (F s - F x) := funext fun t ↦
      (iteratedDeriv_sub ((hs s).contDiffAt.of_le (mod_cast le_top))
        ((hs x).contDiffAt.of_le (mod_cast le_top))).symm
    intro t
    rw [he, ← congrFun (iteratedDeriv_comp_add_const i (F s - F x) 1) t]
    congr 1
    ext u
    simp only [Pi.sub_apply, lift_add_one (hs s).continuous (hh s),
      lift_add_one (hs x).continuous (hh x)]
    ring
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hK : ∀ᶠ x : S in 𝓝 s, ∀ u ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv i (F s) u - iteratedDeriv i (F x) u| < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    have hd : Continuous fun p : S × ℝ ↦
        |iteratedDeriv i (F s) p.2 - iteratedDeriv i (F p.1) p.2| :=
      ((hc.comp (continuous_const.prodMk continuous_snd)).sub hc).abs
    exact (hd.tendsto (s, u)).eventually_lt_const (by simpa using hε)
  filter_upwards [hK] with x hx t
  obtain ⟨u, hu, he⟩ := (hper x).exists_mem_Ico₀ one_pos t
  rw [Real.dist_eq, show iteratedDeriv i (F s) t - iteratedDeriv i (F x) t = _ from he]
  exact hx u (Ico_subset_Icc_self hu)

/-- Projective continuity along smooth families of lifts is sequential continuity for the uniform
convergence of lifts with all derivatives. `U` is any map to the unitaries. -/
theorem isProjectivelyContinuous_iff_tendsto :
    IsProjectivelyContinuous U ↔
      ∀ (g : ℕ → circleDiffeoGroup) (g₀ : circleDiffeoGroup) (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ),
        (∀ k, ContDiff ℝ ∞ (f k)) → ContDiff ℝ ∞ f₀ →
        (∀ k t, (g k).val (circleTurnPoint t) = circleTurnPoint (f k t)) →
        (∀ t, g₀.val (circleTurnPoint t) = circleTurnPoint (f₀ t)) →
        (∀ i, TendstoUniformly (fun k ↦ iteratedDeriv i (f k)) (iteratedDeriv i f₀) atTop) →
        ∀ ξ η : H, Tendsto (fun k ↦ ‖inner ℂ η ((U (g k) : H →L[ℂ] H) ξ)‖) atTop
          (𝓝 ‖inner ℂ η ((U g₀ : H →L[ℂ] H) ξ)‖) := by
  constructor
  · intro hU g g₀ f f₀ hf hf₀ hg hg₀ hlim ξ η
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hfast (j : ℕ) : ∃ m, ∀ i ≤ j, ∀ t,
        ‖iteratedDeriv i (f (ns m)) t - iteratedDeriv i f₀ t‖ ≤ (1 / 2) ^ j ^ 2 := by
      suffices h : ∀ᶠ k in atTop, ∀ i ∈ Iic j, ∀ t,
          ‖iteratedDeriv i (f k) t - iteratedDeriv i f₀ t‖ ≤ (1 / 2) ^ j ^ 2 from
        (hns.eventually h).exists
      refine (finite_Iic j).eventually_all.mpr fun i _ ↦ ?_
      filter_upwards [Metric.tendstoUniformly_iff.mp (hlim i) ((1 / 2) ^ j ^ 2) (by positivity)]
        with k hk t
      rw [← dist_eq_norm, dist_comm]
      exact (hk t).le
    choose ms hms using hfast
    exact ⟨ms, hU.tendsto_of_fast (fun _ ↦ hf _) hf₀ (fun _ ↦ hg _) hg₀ hms ξ η⟩
  · intro hU n S F h hF hh ξ η
    have hs (s : S) : ContDiff ℝ ∞ (F s) := contDiff_iff_contDiffAt.mpr fun t ↦
      (hF s s.2 t).comp t (f := fun t ↦ (s.val, t)) (by fun_prop)
    refine continuous_iff_seqContinuous.mpr fun x s hx ↦ ?_
    exact hU (fun k ↦ h (x k)) (h s) (fun k ↦ F (x k)) (F s) (fun k ↦ hs _) (hs s)
      (fun k ↦ hh _) (hh s)
      (fun i u hu ↦ hx.eventually (tendstoUniformly_iteratedDeriv_lift hF hh hs s i u hu)) ξ η

end CftAnyons
