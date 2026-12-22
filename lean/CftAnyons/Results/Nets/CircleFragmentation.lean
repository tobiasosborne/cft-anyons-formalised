/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CircleDiffeo
import CftAnyons.ForMathlib.PeriodicSteps
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.CircleDilations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Fragmentation of circle diffeomorphisms

A lift `f` is joined to the identity by the maps `t + θ k t * (f t - t)`, where the periodic
functions `θ k` lead from `0` to `1` in small local steps. The slopes of these lifts are bounded
independently of the number of steps, so the moves and the images of short arcs stay short. -/

@[expose] public section

open Set
open scoped ContDiff

namespace CftAnyons

/-- Bounds of a smooth lift with smooth inverse: its slope lies between two positive constants, and
its displacement is bounded. -/
private theorem exists_lift_bounds (f : ℝ ≃ₜ ℝ) (hm : StrictMono f) (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f.symm) (hadd : ∀ t, f (t + 1) = f t + 1) :
    ∃ c C L : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ C ∧ 0 ≤ L ∧ (∀ t, c ≤ deriv f t) ∧ (∀ t, deriv f t ≤ L) ∧
      ∀ t, |f t - t| ≤ C := by
  have hper : Function.Periodic (fun t ↦ f t - t) 1 := fun t ↦ by simp only [hadd]; ring
  have hdper : Function.Periodic (deriv f) 1 := fun t ↦ by
    rw [← deriv_comp_add_const, funext hadd, deriv_add_const]
  have hdc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hpos (t : ℝ) : 0 < deriv f t := by
    refine lt_of_le_of_ne hm.monotone.deriv_nonneg fun h ↦ ?_
    have h₁ := ((hf'.differentiable (by simp) (f t)).hasDerivAt).comp t
      (hf.differentiable (by simp) t).hasDerivAt
    have h₂ : HasDerivAt (f.symm ∘ f) 1 t := by
      rw [f.symm_comp_self]
      exact hasDerivAt_id t
    simpa [← h] using h₁.unique h₂
  obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous one_ne_zero
    (hf.continuous.sub continuous_id)).exists_norm_le
  obtain ⟨L, hL⟩ := (hdper.isBounded_of_continuous one_ne_zero hdc).exists_norm_le
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hdc.continuousOn
  have hmin (t : ℝ) : deriv f t₀ ≤ deriv f t := by
    obtain ⟨t', ht', h⟩ := hdper.exists_mem_Ico₀ one_pos t
    rw [h]
    exact ht₀ (Ico_subset_Icc_self ht')
  refine ⟨min (deriv f t₀) 1, C, L, lt_min (hpos _) one_pos, min_le_right _ _,
    (norm_nonneg _).trans (hC _ (mem_range_self 0)), (norm_nonneg _).trans
      (hL _ (mem_range_self 0)), fun t ↦ (min_le_left _ _).trans (hmin t), fun t ↦
    (le_abs_self _).trans (hL _ (mem_range_self t)), fun t ↦ hC _ (mem_range_self t)⟩

/-- Interpolation between the identity and a lift with a slowly varying periodic parameter: the
slope stays positive and bounded. -/
private theorem deriv_interpolation {f θ : ℝ → ℝ} {c C L : ℝ} (hf : ContDiff ℝ ∞ f)
    (hθ : ContDiff ℝ ∞ θ) (hc : 0 < c) (hc1 : c ≤ 1) (hL : 0 ≤ L) (hl : ∀ t, c ≤ deriv f t)
    (hu : ∀ t, deriv f t ≤ L) (hC : ∀ t, |f t - t| ≤ C) (h01 : ∀ t, θ t ∈ Icc 0 1)
    (hη : ∀ t, |deriv θ t| ≤ c / (2 * (C + 1))) (t : ℝ) :
    0 < deriv (fun t ↦ t + θ t * (f t - t)) t ∧
      deriv (fun t ↦ t + θ t * (f t - t)) t ≤ L + 2 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hd : HasDerivAt (fun t ↦ t + θ t * (f t - t))
      (1 + (deriv θ t * (f t - t) + θ t * (deriv f t - 1))) t :=
    (hasDerivAt_id' t).add ((hθ.differentiable (by simp) t).hasDerivAt.mul
      ((hf.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id' t)))
  have hsmall : |deriv θ t * (f t - t)| ≤ c / 2 := by
    rw [abs_mul]
    calc |deriv θ t| * |f t - t| ≤ c / (2 * (C + 1)) * (C + 1) :=
          mul_le_mul (hη t) ((hC t).trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = c / 2 := by field_simp
  obtain ⟨h₁, h₂⟩ := abs_le.1 hsmall
  obtain ⟨h0, h1⟩ := h01 t
  rw [hd.deriv]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hl t) h0, mul_le_mul_of_nonneg_left hc1 (sub_nonneg.2 h1)]
  · nlinarith [mul_le_mul_of_nonneg_left (hu t) h0, mul_le_mul_of_nonneg_right h1 hL]

/-- If two lifts agree on `[z, y + 1]`, the quotient of the diffeomorphisms moves only points over
the image of `[y, z]`. -/
private theorem closure_moved_subset {g h : circleDiffeoGroup} {p p' : ℝ → ℝ} (hp : StrictMono p)
    (hg : ∀ t, g.val (circleTurnPoint t) = circleTurnPoint (p t))
    (hh : ∀ t, h.val (circleTurnPoint t) = circleTurnPoint (p' t)) {y z : ℝ}
    (heq : ∀ t ∈ Icc z (y + 1), p' t = p t) :
    closure {q | (h * g⁻¹).val q ≠ q} ⊆ circleTurnPoint '' Icc (p y) (p z) := by
  refine closure_minimal (fun q hq ↦ ?_) (isCompact_Icc.image continuous_circleTurnPoint).isClosed
  obtain ⟨q, rfl⟩ := g.val.surjective q
  obtain ⟨s, rfl⟩ := circleTurnPoint_surjective q
  obtain ⟨t, ht, hst⟩ := circleTurnPoint_periodic.exists_mem_Ico one_pos s y
  rw [hst] at hq ⊢
  have hmove : (h * g⁻¹).val (g.val (circleTurnPoint t)) = h.val (circleTurnPoint t) :=
    congrArg h.val (g.val.symm_apply_apply _)
  rw [mem_ofPred_eq, hmove, hg, hh] at hq
  have htz : t ≤ z := by
    by_contra! hlt
    exact hq (by rw [heq t ⟨hlt.le, ht.2.le⟩])
  exact ⟨p t, ⟨hp.monotone ht.1, hp.monotone htz⟩, (hg t).symm⟩

/-- **Fragmentation.** Every circle diffeomorphism is reached from the identity by finitely many
moves supported in arcs shorter than `ε`, and all partial products keep sufficiently short arcs
shorter than `ε`. `module: circle-fragmentation.fragmentation` -/
theorem exists_circleDiffeo_fragmentation (g : circleDiffeoGroup) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (s : ℕ → circleDiffeoGroup) (δ : ℝ), 0 < δ ∧ s 0 = 1 ∧ s m = g ∧
      (∀ k < m, ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a < ε ∧
        closure {p | (s (k + 1) * (s k)⁻¹).val p ≠ p} ⊆
          (ProperArc.ofTurnIoo a b hab hb : Set (OnePoint ℝ))) ∧
      ∀ k ≤ m, ∀ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a < δ →
        ∃ (a' b' : ℝ) (hab' : a' < b') (hb' : b' < a' + 1), b' - a' < ε ∧
          (ProperArc.ofTurnIoo a b hab hb).map (s k).val = ProperArc.ofTurnIoo a' b' hab' hb' := by
  obtain ⟨f, hm, hf, hf', hadd, hg⟩ := g.2
  obtain ⟨c, C, L, hc, hc1, hC0, hL, hl, hu, hC⟩ := exists_lift_bounds f hm hf hf' hadd
  obtain ⟨e, he, heε, he1⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e ≤ 1 :=
    ⟨min ε 1, lt_min hε one_pos, min_le_left _ _, min_le_right _ _⟩
  have hL2 : 0 < L + 2 := by linarith
  let w := e / (8 * (L + 2))
  have hw : 0 < w := by positivity
  have hwL : (L + 2) * w = e / 8 := by simp only [w]; field_simp
  obtain ⟨m, x, θ, hθ, hθp, hθ0, hθ1, h01, hη, hstep⟩ := exists_periodic_smooth_steps hw
    (by nlinarith : w ≤ 1 / 2) (by positivity : 0 < c / (2 * (C + 1)))
  let p (k : ℕ) (t : ℝ) : ℝ := t + θ k t * (f t - t)
  have hp (k : ℕ) : ContDiff ℝ ∞ (p k) := by
    have := hθ k
    fun_prop
  have hpd (k : ℕ) (hk : k ≤ m) :=
    deriv_interpolation hf (hθ k) hc hc1 hL hl hu hC (h01 k hk) (hη k)
  have hpm (k : ℕ) (hk : k ≤ m) : StrictMono (p k) := strictMono_of_deriv_pos fun t ↦ (hpd k hk t).1
  have hlip (k : ℕ) (hk : k ≤ m) {a b : ℝ} (hab : a ≤ b) : p k b - p k a ≤ (L + 2) * (b - a) :=
    image_sub_le_mul_sub_of_deriv_le ((hp k).differentiable (by simp)) (fun t ↦ (hpd k hk t).2) hab
  have hex (k : ℕ) := exists_circleDiffeo_of_deriv_pos (hp (min k m))
    (fun t ↦ by simp only [p, hθp _ t, hadd]; ring) fun t ↦ (hpd _ (min_le_right k m) t).1
  choose s hs' using hex
  have hs (k : ℕ) (hk : k ≤ m) (t : ℝ) :
      (s k).val (circleTurnPoint t) = circleTurnPoint (p k t) := by
    rw [hs', min_eq_left hk]
  have hext {g h : circleDiffeoGroup}
      (H : ∀ t, g.val (circleTurnPoint t) = h.val (circleTurnPoint t)) : g = h := by
    apply Subtype.ext
    ext1 q
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective q
    exact H t
  refine ⟨m, s, e / (L + 2), by positivity, hext fun t ↦ ?_, hext fun t ↦ ?_, fun k hk ↦ ?_,
    fun k hk a b hab hb hδ ↦ ?_⟩
  · rw [hs 0 (Nat.zero_le m)]
    simp [p, hθ0]
  · rw [hs m le_rfl, hg]
    simp [p, hθ1]
  · have hlen := hlip k hk.le (by linarith : x k - 2 * w ≤ x k + 2 * w)
    have h4 : (L + 2) * (x k + 2 * w - (x k - 2 * w)) = e / 2 := by linear_combination 4 * hwL
    rw [h4] at hlen
    refine ⟨p k (x k - 2 * w), p k (x k + 2 * w), hpm k hk.le (by linarith), by linarith,
      by linarith, (closure_moved_subset (y := x k - w) (z := x k + w) (hpm k hk.le)
        (hs k hk.le) (hs (k + 1) hk) fun t ht ↦ ?_).trans
          (image_mono (Icc_subset_Ioo (hpm k hk.le (by linarith)) (hpm k hk.le (by linarith))))⟩
    simp only [p, hstep k t ⟨ht.1, by linarith [ht.2]⟩]
  · have hlen := hlip k hk hab.le
    have hlt : (L + 2) * (b - a) < e := by
      rwa [lt_div_iff₀' hL2] at hδ
    exact ⟨p k a, p k b, hpm k hk hab, by linarith, by linarith,
      ProperArc.map_ofTurnIoo _ (hpm k hk) (hp k).continuous (hs k hk) hab hb (by linarith)⟩

/-- Every proper arc is carried to an arc shorter than `ε` by a circle diffeomorphism.
`module: circle-fragmentation.shrink` -/
theorem exists_circleDiffeo_shrink (K : ProperArc) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : circleDiffeoGroup) (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a < ε ∧
      K.map g.val = ProperArc.ofTurnIoo a b hab hb := by
  obtain ⟨a, b, hab, hb, rfl⟩ := K.exists_eq_ofTurnIoo
  obtain ⟨F, h, -, hF, hh, hm, hdil, -⟩ := exists_circleDiffeo_dilation
    (a := a - (a + 1 - b) / 2) (u := a) (c := a) (v := b) (b := b + (a + 1 - b) / 2)
    (by linarith) le_rfl hab.le (by linarith) (by linarith)
  let s : Ioc (0 : ℝ) 1 := ⟨min 1 (ε / 2), lt_min one_pos (by positivity), min_le_left _ _⟩
  have hs : s.val ≤ ε / 2 := min_le_right _ _
  have ha' : F s a = a := by rw [hdil _ _ ⟨le_rfl, hab.le⟩]; ring
  have hb' : F s b = a + s * (b - a) := hdil _ _ ⟨hab.le, le_rfl⟩
  have hlt : s.val * (b - a) < s := mul_lt_of_lt_one_right s.2.1 (by linarith)
  exact ⟨h s, F s a, F s b, hm s hab, by linarith [s.2.2], by linarith,
    ProperArc.map_ofTurnIoo _ (hm s) (hF.comp (contDiff_const.prodMk contDiff_id)).continuous
      (hh s) hab hb (by linarith [s.2.2])⟩

end CftAnyons
