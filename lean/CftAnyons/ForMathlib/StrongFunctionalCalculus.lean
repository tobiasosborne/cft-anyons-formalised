/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Strong convergence of the continuous functional calculus -/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped Topology

/-- Restricting a continuous function from a compact set to the spectrum before applying the
continuous functional calculus is contractive. -/
theorem norm_cfcHomSuperset_le {A : Type*} [CStarAlgebra A] {a : A} (ha : IsStarNormal a)
    {s : Set ℂ} [CompactSpace s] (hs : spectrum ℂ a ⊆ s) (f : C(s, ℂ)) :
    ‖cfcHomSuperset ha hs f‖ ≤ ‖f‖ := by
  rw [cfcHomSuperset_apply, norm_cfcHom _ _ ha]
  exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ f.norm_coe_le_norm ⟨x, hs x.2⟩

namespace ContinuousLinearMap

variable {ι : Type*} {l : Filter ι} {H : ι → Type*} {K : Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Strong convergence of self-adjoint operators with spectra in a common compact set gives
strong convergence of their continuous functional calculi on converging vectors, uniformly
on compact sets of functions. The embeddings identify the stage vectors with limit-space vectors. -/
theorem eventually_norm_cfcHomSuperset_sub_lt (J : ∀ i, H i →ₗᵢ[ℂ] K)
    (L : ∀ i, K →L[ℂ] H i) (hJ : ∀ w, Tendsto (fun i ↦ J i (L i w)) l (𝓝 w))
    {T : ∀ i, H i →L[ℂ] H i} {X : K →L[ℂ] K}
    (hT : ∀ i, IsSelfAdjoint (T i)) (hX : IsSelfAdjoint X)
    {s : Set ℂ} [CompactSpace s] (hsT : ∀ i, spectrum ℂ (T i) ⊆ s)
    (hsX : spectrum ℂ X ⊆ s)
    (h : ∀ w, Tendsto (fun i ↦ J i (T i (L i w))) l (𝓝 (X w)))
    (y : ∀ i, H i) (y₀ : K) (hy : Tendsto (fun i ↦ J i (y i)) l (𝓝 y₀))
    {𝒦 : Set C(s, ℂ)} (h𝒦 : IsCompact 𝒦) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ g ∈ 𝒦,
      ‖J i (cfcHomSuperset (hT i).isStarNormal (hsT i) g (y i)) -
        cfcHomSuperset hX.isStarNormal hsX g y₀‖ < ε := by
  let A i := cfcHomSuperset (hT i).isStarNormal (hsT i)
  let B := cfcHomSuperset hX.isStarNormal hsX
  have nA i f : ‖A i f‖ ≤ ‖f‖ := norm_cfcHomSuperset_le _ _ _
  have nB f : ‖B f‖ ≤ ‖f‖ := norm_cfcHomSuperset_le _ _ _
  let F (z : ∀ i, H i) (z₀ : K) i f := J i (A i f (z i)) - B f z₀
  have hnorm (z : ∀ i, H i) (z₀ : K) (hz : Tendsto (fun i ↦ J i (z i)) l (𝓝 z₀)) :
      ∀ᶠ i in l, ∀ f g, dist (F z z₀ i f) (F z z₀ i g) ≤
        (2 * ‖z₀‖ + 1) * dist f g := by
    filter_upwards [hz.norm.eventually_lt_const (show ‖z₀‖ < ‖z₀‖ + 1 by linarith)] with i hi f g
    simp only [LinearIsometry.norm_map] at hi
    have he : F z z₀ i f - F z z₀ i g = F z z₀ i (f - g) := by
      simp only [F, map_sub, sub_apply]
      abel
    rw [dist_eq_norm, he, dist_eq_norm]
    have ha := ((A i (f - g)).le_opNorm (z i)).trans
      (mul_le_mul_of_nonneg_right (nA i (f - g)) (norm_nonneg _))
    have hb := ((B (f - g)).le_opNorm z₀).trans
      (mul_le_mul_of_nonneg_right (nB (f - g)) (norm_nonneg _))
    simp only [F]
    calc
      _ ≤ ‖A i (f - g) (z i)‖ + ‖B (f - g) z₀‖ := by
        simpa only [LinearIsometry.norm_map] using
          norm_sub_le (J i (A i (f - g) (z i))) (B (f - g) z₀)
      _ ≤ ‖f - g‖ * ‖z i‖ + ‖f - g‖ * ‖z₀‖ := add_le_add ha hb
      _ = (‖z i‖ + ‖z₀‖) * ‖f - g‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let P (f : C(s, ℂ)) := ∀ (z : ∀ i, H i) (z₀ : K),
    Tendsto (fun i ↦ J i (z i)) l (𝓝 z₀) →
    Tendsto (fun i ↦ J i (A i f (z i))) l (𝓝 (B f z₀))
  have hid : P (.restrict s (.id ℂ)) := by
    intro z z₀ hz
    dsimp only [A, B]
    simp only [cfcHomSuperset_id]
    have he : Tendsto (fun i ↦ J i (T i (z i)) - J i (T i (L i z₀))) l (𝓝 0) := by
      obtain ⟨C, hC⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace s))
        |>.isBounded.exists_norm_le
      have hC' : ∀ i, ‖T i‖ ≤ max 0 C := by
        intro i
        rw [← cfc_id ℂ (T i) (hT i).isStarNormal]
        exact norm_cfc_le (le_max_left _ _) fun w hw ↦ (hC w (hsT i hw)).trans (le_max_right _ _)
      have hv : Tendsto (fun i ↦ ‖J i (z i) - J i (L i z₀)‖) l (𝓝 0) := by
        simpa using (hz.sub (hJ z₀)).norm
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
        (by simpa using hv.const_mul (max 0 C))
      rw [← map_sub, LinearIsometry.norm_map, ← map_sub]
      have hbound := ((T i).le_opNorm (z i - L i z₀)).trans
        (mul_le_mul_of_nonneg_right (hC' i) (norm_nonneg _))
      simpa only [← map_sub, LinearIsometry.norm_map] using hbound
    simpa only [sub_add_cancel, zero_add] using he.add (h z₀)
  have hall (f : C(s, ℂ)) : P f := by
    induction f using ContinuousMap.induction_on_of_compact with
    | const r =>
      intro z z₀ hz
      change Tendsto (fun i ↦ J i (A i (algebraMap ℂ C(s, ℂ) r) (z i))) l
        (𝓝 (B (algebraMap ℂ C(s, ℂ) r) z₀))
      simpa only [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, map_one, smul_apply,
        one_apply_eq_self, map_smul] using hz.const_smul r
    | id => exact hid
    | star_id =>
      intro z z₀ hz
      dsimp only [A, B]
      simpa only [A, B, map_star, cfcHomSuperset_id, (hT _).star_eq, hX.star_eq] using hid z z₀ hz
    | add f g hf hg =>
      intro z z₀ hz
      simpa only [map_add, add_apply] using (hf z z₀ hz).add (hg z z₀ hz)
    | mul f g hf hg =>
      intro z z₀ hz
      simpa only [map_mul, mul_apply_eq_comp] using hf (fun i ↦ A i g (z i)) (B g z₀) (hg z z₀ hz)
    | frequently f hf =>
      intro z z₀ hz
      have hD : f ∈ closure {g | P g} := mem_closure_iff_frequently.mpr hf
      have ht : Tendsto (fun i ↦ F z z₀ i f) l (𝓝 0) := by
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        let d := ε / (2 * (2 * ‖z₀‖ + 1))
        have hd : 0 < d := by positivity
        obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hD d hd
        have hg' : Tendsto (fun i ↦ F z z₀ i g) l (𝓝 0) := by
          simpa only [F, sub_self] using (hg z z₀ hz).sub_const (B g z₀)
        filter_upwards [hnorm z z₀ hz, Metric.tendsto_nhds.mp hg' (ε / 2) (by positivity)]
          with i hi hgi
        calc
          _ ≤ dist (F z z₀ i f) (F z z₀ i g) + dist (F z z₀ i g) 0 :=
            dist_triangle _ _ _
          _ < (2 * ‖z₀‖ + 1) * d + ε / 2 := by
            exact add_lt_add_of_le_of_lt ((hi f g).trans
              (mul_le_mul_of_nonneg_left hfg.le (by positivity))) hgi
          _ = ε := by dsimp [d]; field_simp; ring
      simpa only [F, sub_add_cancel, zero_add] using ht.add_const (B f z₀)
  intro ε hε
  let d := ε / (2 * (2 * ‖y₀‖ + 1))
  have hd : 0 < d := by positivity
  obtain ⟨V, -, hV, hcover⟩ := h𝒦.finite_cover_balls hd
  have hclose : ∀ᶠ i in l, ∀ g ∈ V, ‖F y y₀ i g‖ < ε / 2 := by
    refine hV.eventually_all.mpr fun g _ ↦ ?_
    simpa only [dist_eq_norm, F] using (Metric.tendsto_nhds.mp (hall g y y₀ hy)) (ε / 2)
      (by positivity)
  filter_upwards [hnorm y y₀ hy, hclose] with i hi hclose g hg
  obtain ⟨q, hq, hdist⟩ := mem_iUnion₂.mp (hcover hg)
  change ‖F y y₀ i g‖ < ε
  calc
    _ ≤ dist (F y y₀ i g) (F y y₀ i q) + ‖F y y₀ i q‖ := by
      rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
    _ < (2 * ‖y₀‖ + 1) * d + ε / 2 := by
      exact add_lt_add_of_le_of_lt ((hi g q).trans
        (mul_le_mul_of_nonneg_left hdist.le (by positivity))) (hclose q hq)
    _ = ε := by dsimp [d]; field_simp; ring

end ContinuousLinearMap
