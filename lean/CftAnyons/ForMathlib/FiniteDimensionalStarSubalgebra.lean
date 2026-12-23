/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CftAnyons.ForMathlib.CfcFiniteSpectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.LinearAlgebra.Complex.Module

/-!
# A criterion for a C⋆-algebra to be finite-dimensional

A closed star subalgebra `R` of a unital C⋆-algebra is finite-dimensional if there is a bound on the
number of positive elements of `R` of norm at least one whose sum is at most one.

The bound makes the spectrum of every self-adjoint element of `R` finite. So a largest family of
orthogonal nonzero projections of `R` consists of minimal projections `e` with `e R e = ℂ e`, its
sum is one, and every `e R e'` has dimension at most one.
-/

@[expose] public section

/-- Among the finite sets with a given property and a bounded number of elements there is one with
the largest number of elements. -/
theorem Finset.exists_forall_card_le {α : Type*} {P : Finset α → Prop} (h₀ : ∃ s, P s) {n : ℕ}
    (hn : ∀ s, P s → s.card ≤ n) : ∃ s, P s ∧ ∀ t, P t → t.card ≤ s.card := by
  obtain ⟨s, hs, hmin⟩ := (measure fun s : Finset α ↦ n - s.card).wf.has_min {s | P s} h₀
  refine ⟨s, hs, fun t ht ↦ ?_⟩
  have h : ¬n - t.card < n - s.card := hmin t ht
  have := hn t ht
  have := hn s hs
  omega

/-- A nonzero projection in a C⋆-ring has norm one. -/
theorem IsStarProjection.norm_eq_one {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] {p : A}
    (hp : IsStarProjection p) (h₀ : p ≠ 0) : ‖p‖ = 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
  exact (mul_eq_left₀ (norm_ne_zero_iff.2 h₀)).1 h.symm

namespace StarSubalgebra

variable {A : Type*} [CStarAlgebra A] {R : StarSubalgebra ℂ A}

/-- A finite set of nonzero pairwise orthogonal projections of `R`. -/
private structure IsOrtho (R : StarSubalgebra ℂ A) (s : Finset A) : Prop where
  mem : ∀ e ∈ s, e ∈ R
  proj : ∀ e ∈ s, IsStarProjection e
  ne_zero : ∀ e ∈ s, e ≠ 0
  ortho : ∀ e ∈ s, ∀ f ∈ s, e ≠ f → e * f = 0

private theorem IsOrtho.insert [DecidableEq A] {s : Finset A} (hs : IsOrtho R s) {p : A}
    (hp : IsStarProjection p) (hpR : p ∈ R) (h₀ : p ≠ 0) (h : ∀ e ∈ s, p * e = 0) :
    IsOrtho R (insert p s) ∧ p ∉ s := by
  have h' e (he : e ∈ s) : e * p = 0 := by
    simpa [hp.isSelfAdjoint.star_eq, (hs.proj e he).isSelfAdjoint.star_eq] using
      congr(star $(h e he))
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun hps ↦ h₀ (by simpa [hp.isIdempotentElem.eq] using h p hps)⟩
  · simpa using ⟨hpR, hs.mem⟩
  · simpa using ⟨hp, hs.proj⟩
  · exact Finset.forall_mem_insert _ _ _ |>.2 ⟨h₀, hs.ne_zero⟩
  · intro e he f hf hef
    rcases Finset.mem_insert.1 he with rfl | he₁ <;> rcases Finset.mem_insert.1 hf with rfl | hf₁
    · exact absurd rfl hef
    · exact h f hf₁
    · exact h' e he₁
    · exact hs.ortho e he₁ f hf₁ hef

private theorem IsOrtho.sum_mul {s : Finset A} (hs : IsOrtho R s) {e : A} (he : e ∈ s) :
    (∑ f ∈ s, f) * e = e := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem e he fun f hf hfe ↦ hs.ortho f hf e he hfe,
    (hs.proj e he).isIdempotentElem.eq]

private theorem IsOrtho.isStarProjection_sum {s : Finset A} (hs : IsOrtho R s) :
    IsStarProjection (∑ e ∈ s, e) where
  isSelfAdjoint := isSelfAdjoint_sum s fun e he ↦ (hs.proj e he).isSelfAdjoint
  isIdempotentElem := by
    rw [IsIdempotentElem, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ hs.sum_mul he

/-- Every element of a self-adjoint corner of `R` is scalar if the spectra are finite and the corner
has only trivial projections. -/
private theorem exists_eq_smul_of_isSelfAdjoint [IsClosed (R : Set A)] {e : A}
    (hfin : ∀ a ∈ R, IsSelfAdjoint a → (spectrum ℝ a).Finite)
    (hmin : ∀ p ∈ R, IsStarProjection p → Commute e p → p * e = 0 ∨ p * e = e)
    {a : A} (ha : a ∈ R) (hsa : IsSelfAdjoint a) (hea : e * a = a) (hae : a * e = a) :
    ∃ z : ℂ, a = z • e := by
  classical
  have hσ := hfin a ha hsa
  let χ (t : ℝ) : ℝ → ℝ := Pi.single t 1
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ a) := hσ.continuousOn g
  have hproj t : IsStarProjection (cfc (χ t) a) := by
    refine ⟨?_, cfc_predicate _ a⟩
    rw [IsIdempotentElem, ← cfc_mul _ _ a (hc _) (hc _)]
    congr 1
    ext s
    by_cases hs : s = t <;> simp [χ, hs]
  have hsum : a = ∑ t ∈ hσ.toFinset, t • cfc (χ t) a := by
    simp_rw [← cfc_smul _ _ a (hc _)]
    rw [← cfc_sum _ a _ fun t _ ↦ hc _]
    nth_rw 1 [← cfc_id' ℝ a]
    refine cfc_congr fun s hs ↦ ?_
    simp [χ, Pi.single_apply, hσ.mem_toFinset.2 hs]
  have hex t : ∃ r : ℝ, cfc (χ t) a * e = r • e := by
    have hcomm : Commute e (cfc (χ t) a) :=
      Commute.cfc_of_finite_spectrum hσ (hea.trans hae.symm) _
    rcases hmin _ (cfc_mem (𝕜' := ℂ) (χ t) ha) (hproj t) hcomm with h | h
    · exact ⟨0, by rw [h, zero_smul]⟩
    · exact ⟨1, by rw [h, one_smul]⟩
  choose r hr using hex
  refine ⟨((∑ t ∈ hσ.toFinset, t * r t : ℝ) : ℂ), ?_⟩
  rw [Complex.coe_smul, Finset.sum_smul]
  nth_rw 1 [← hae, hsum]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_mul_assoc, hr, smul_smul]

variable [PartialOrder A] [StarOrderedRing A]

omit [StarOrderedRing A] in
/-- The bound on families of positive elements for families over an arbitrary finite set. -/
private theorem card_le_of_fin {n : ℕ}
    (hn : ∀ (k : ℕ) (h : Fin k → A), (∀ i, h i ∈ R) → (∀ i, 0 ≤ h i) → (∀ i, 1 ≤ ‖h i‖) →
      ∑ i, h i ≤ 1 → k ≤ n)
    {ι : Type*} (s : Finset ι) (h : ι → A) (hR : ∀ i ∈ s, h i ∈ R) (h₀ : ∀ i ∈ s, 0 ≤ h i)
    (h₁ : ∀ i ∈ s, 1 ≤ ‖h i‖) (hs : ∑ i ∈ s, h i ≤ 1) : s.card ≤ n := by
  refine hn s.card (fun i ↦ h (s.equivFin.symm i)) (fun i ↦ hR _ (s.equivFin.symm i).2)
    (fun i ↦ h₀ _ (s.equivFin.symm i).2) (fun i ↦ h₁ _ (s.equivFin.symm i).2) ?_
  rwa [Equiv.sum_comp s.equivFin.symm fun x : s ↦ h x, Finset.sum_coe_sort s h]

/-- The bound on families of positive elements makes the spectra of self-adjoint elements finite. -/
private theorem finite_spectrum_of_card_le [IsClosed (R : Set A)] {n : ℕ}
    (hn : ∀ (k : ℕ) (h : Fin k → A), (∀ i, h i ∈ R) → (∀ i, 0 ≤ h i) → (∀ i, 1 ≤ ‖h i‖) →
      ∑ i, h i ≤ 1 → k ≤ n)
    {a : A} (ha : a ∈ R) (hsa : IsSelfAdjoint a) : (spectrum ℝ a).Finite := by
  by_contra hinf
  obtain ⟨t, hts, ht⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
  -- half of a distance that separates the points of `t`
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * δ < |x - y| := by
    have h : ∀ᶠ δ : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2 * δ < |x - y| := by
      refine (Filter.eventually_all_finset t).2 fun x _ ↦
        (Filter.eventually_all_finset t).2 fun y _ ↦ ?_
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · have hc : Filter.Tendsto (fun δ : ℝ ↦ 2 * δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [hc.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 hxy))] with δ hδ _
        exact hδ
    obtain ⟨δ, h, hδ⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  let g (x s : ℝ) : ℝ := max 0 (1 - |s - x| / δ)
  have hg x : Continuous (g x) := by fun_prop
  have hg₀ x s : 0 ≤ g x s := le_max_left _ _
  have hg₁ x s : g x s ≤ 1 :=
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (s - x)) hδ.le])
  have hgx {x s} (h : g x s ≠ 0) : |s - x| < δ := by
    by_contra hle
    exact h (max_eq_left (by linarith [(one_le_div hδ).2 (not_lt.1 hle)]))
  have hsum s : ∑ x ∈ t, g x s ≤ 1 := by
    by_cases h : ∃ x ∈ t, g x s ≠ 0
    · obtain ⟨x, hx, hxs⟩ := h
      rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx ↦ ?_]
      · exact hg₁ x s
      · by_contra hys
        have h₁ := abs_sub_le y s x
        rw [abs_sub_comm y s] at h₁
        linarith [hsep y hy x hx hyx, hgx hxs, hgx hys]
    · push Not at h
      rw [Finset.sum_eq_zero h]
      exact zero_le_one
  have h := card_le_of_fin hn t (fun x ↦ cfc (g x) a) (fun x _ ↦ cfc_mem (𝕜' := ℂ) (g x) ha)
    (fun x _ ↦ cfc_nonneg fun s _ ↦ hg₀ x s) (fun x hx ↦ ?_) ?_
  · omega
  · have h := norm_apply_le_norm_cfc (g x) a (hts hx) (hg x).continuousOn
    simpa [g] using h
  · rw [← cfc_sum _ a t fun x _ ↦ (hg x).continuousOn]
    exact cfc_le_one _ a fun s _ ↦ by simpa using hsum s

/-- A closed star subalgebra `R` of a unital C⋆-algebra is finite-dimensional if there is a bound on
the number of positive elements of `R` of norm at least one with a sum of at most one. -/
theorem finiteDimensional_of_card_le (hR : IsClosed (R : Set A)) {n : ℕ}
    (hn : ∀ (k : ℕ) (h : Fin k → A), (∀ i, h i ∈ R) → (∀ i, 0 ≤ h i) → (∀ i, 1 ≤ ‖h i‖) →
      ∑ i, h i ≤ 1 → k ≤ n) :
    FiniteDimensional ℂ R := by
  classical
  have hfin a (ha : a ∈ R) (hsa : IsSelfAdjoint a) := finite_spectrum_of_card_le hn ha hsa
  -- a largest family of orthogonal projections
  obtain ⟨s, hs, hmax⟩ := Finset.exists_forall_card_le (P := IsOrtho R)
    ⟨∅, by simp, by simp, by simp, by simp⟩ (n := n) fun s hs ↦
      card_le_of_fin hn s id hs.mem (fun e he ↦ (hs.proj e he).nonneg)
        (fun e he ↦ ((hs.proj e he).norm_eq_one (hs.ne_zero e he)).ge)
        hs.isStarProjection_sum.le_one
  have hone : ∑ e ∈ s, e = 1 := by
    by_contra h
    obtain ⟨h₁, h₂⟩ := hs.insert hs.isStarProjection_sum.one_sub
      (sub_mem (one_mem R) (sum_mem hs.mem)) (sub_ne_zero.2 (Ne.symm h)) fun e he ↦ by
        rw [sub_mul, one_mul, hs.sum_mul he, sub_self]
    have := hmax _ h₁
    rw [Finset.card_insert_of_notMem h₂] at this
    omega
  -- its members are minimal
  have hmin e (he : e ∈ s) p (hpR : p ∈ R) (hp : IsStarProjection p) (hep : Commute e p) :
      p * e = 0 ∨ p * e = e := by
    by_contra! h
    have hee := (hs.proj e he).isIdempotentElem.eq
    have hq : IsStarProjection (p * e) := hp.mul (hs.proj e he) hep.symm
    have hpe : p * e * e = p * e := by rw [mul_assoc, hee]
    have hs' : IsOrtho R (s.erase e) :=
      ⟨fun f hf ↦ hs.mem f (Finset.mem_of_mem_erase hf),
        fun f hf ↦ hs.proj f (Finset.mem_of_mem_erase hf),
        fun f hf ↦ hs.ne_zero f (Finset.mem_of_mem_erase hf), fun f hf g hg ↦
          hs.ortho f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg)⟩
    have hef f (hf : f ∈ s.erase e) : e * f = 0 :=
      hs.ortho e he f (Finset.mem_of_mem_erase hf) (Finset.ne_of_mem_erase hf).symm
    obtain ⟨h₁, h₁'⟩ := hs'.insert hq (mul_mem hpR (hs.mem e he)) h.1 fun f hf ↦ by
      rw [mul_assoc, hef f hf, mul_zero]
    obtain ⟨h₂, h₂'⟩ := h₁.insert (hq.sub_of_mul_eq_left (hs.proj e he) hpe)
      (sub_mem (hs.mem e he) (mul_mem hpR (hs.mem e he))) (sub_ne_zero.2 h.2.symm) fun f hf ↦ by
        rcases Finset.mem_insert.1 hf with rfl | hf
        · rw [sub_mul, hq.isIdempotentElem.eq, ← mul_assoc, hep.eq, hpe, sub_self]
        · rw [sub_mul, mul_assoc, hef f hf, mul_zero, sub_zero]
    have := hmax _ h₂
    rw [Finset.card_insert_of_notMem h₂', Finset.card_insert_of_notMem h₁',
      Finset.card_erase_of_mem he] at this
    have := Finset.card_pos.2 ⟨e, he⟩
    omega
  -- the corners are scalar
  have hcorner e (he : e ∈ s) x (hx : x ∈ R) : ∃ z : ℂ, e * x * e = z • e := by
    have hee := (hs.proj e he).isIdempotentElem.eq
    have hse := (hs.proj e he).isSelfAdjoint.star_eq
    have hsa x (hx : x ∈ R) (hx' : IsSelfAdjoint x) : ∃ z : ℂ, e * x * e = z • e := by
      refine exists_eq_smul_of_isSelfAdjoint hfin (hmin e he)
        (mul_mem (mul_mem (hs.mem e he) hx) (hs.mem e he)) ?_ ?_ ?_
      · rw [isSelfAdjoint_iff, star_mul, star_mul, hse, hx'.star_eq, mul_assoc]
      · rw [← mul_assoc, ← mul_assoc, hee]
      · rw [mul_assoc, hee]
    have hre : (realPart x : A) ∈ R := by
      rw [realPart_apply_coe, ← Complex.coe_smul]
      exact R.smul_mem (add_mem hx (star_mem hx)) _
    have him : (imaginaryPart x : A) ∈ R := by
      rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
      exact R.smul_mem (R.smul_mem (sub_mem hx (star_mem hx)) _) _
    obtain ⟨u, hu⟩ := hsa _ hre (realPart x).2
    obtain ⟨v, hv⟩ := hsa _ him (imaginaryPart x).2
    refine ⟨u + Complex.I * v, ?_⟩
    nth_rw 1 [← realPart_add_I_smul_imaginaryPart x]
    rw [mul_add, add_mul, hu, mul_smul_comm, smul_mul_assoc, hv, smul_smul, add_smul]
  -- the off-diagonal corners have dimension at most one
  have hoff e (he : e ∈ s) f (hf : f ∈ s) : ∃ y, ∀ z ∈ R, ∃ w : ℂ, e * z * f = w • y := by
    by_cases h : ∃ x ∈ R, e * x * f ≠ 0
    · obtain ⟨x, hx, hy⟩ := h
      have hff := (hs.proj f hf).isIdempotentElem.eq
      have hsf := (hs.proj f hf).isSelfAdjoint.star_eq
      have hse := (hs.proj e he).isSelfAdjoint.star_eq
      have heR := hs.mem e he
      have hfR := hs.mem f hf
      obtain ⟨μ, hμ⟩ := hcorner f hf (star x * e * e * x)
        (mul_mem (mul_mem (mul_mem (star_mem hx) heR) heR) hx)
      have hyy : star (e * x * f) * (e * x * f) = μ • f := by
        rw [← hμ]
        simp only [star_mul, hse, hsf, mul_assoc]
      have hμ₀ : μ ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hyy
        exact hy (star_mul_self_eq_zero.1 hyy)
      refine ⟨e * x * f, fun z hz ↦ ?_⟩
      obtain ⟨w, hw⟩ := hcorner e he (z * f * f * star x)
        (mul_mem (mul_mem (mul_mem hz hfR) hfR) (star_mem hx))
      have hzy : e * z * f * star (e * x * f) = w • e := by
        rw [← hw]
        simp only [star_mul, hse, hsf, mul_assoc]
      refine ⟨μ⁻¹ * w, ?_⟩
      have hee := (hs.proj e he).isIdempotentElem.eq
      calc e * z * f = μ⁻¹ • (e * z * f * (μ • f)) := by
            rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ₀, one_smul, mul_assoc (e * z), hff]
        _ = μ⁻¹ • (w • e * (e * x * f)) := by rw [← hyy, ← mul_assoc, hzy]
        _ = (μ⁻¹ * w) • (e * x * f) := by
            rw [smul_mul_assoc, smul_smul, ← mul_assoc, ← mul_assoc, hee]
    · push Not at h
      exact ⟨0, fun z hz ↦ ⟨0, by rw [h z hz, smul_zero]⟩⟩
  choose! y hy using hoff
  have hle : R.toSubalgebra.toSubmodule ≤
      Submodule.span ℂ ((fun q : A × A ↦ y q.1 q.2) '' (s ×ˢ s : Finset (A × A))) := by
    intro x hx
    have hx' : x = ∑ e ∈ s, ∑ f ∈ s, e * x * f := by
      calc x = (∑ e ∈ s, e) * x * ∑ f ∈ s, f := by rw [hone, one_mul, mul_one]
        _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hx']
    refine sum_mem fun e he ↦ sum_mem fun f hf ↦ ?_
    obtain ⟨w, hw⟩ := hy e he f hf x hx
    rw [hw]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(e, f), by simp [he, hf], rfl⟩)
  have := FiniteDimensional.span_of_finite ℂ
    ((s ×ˢ s).finite_toSet.image fun q : A × A ↦ y q.1 q.2)
  exact Submodule.finiteDimensional_of_le hle

end StarSubalgebra
