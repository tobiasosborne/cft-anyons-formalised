/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BottomEnergy
public import CftAnyons.ForMathlib.LoewnerForm
public import CftAnyons.Results.Carrier.BottomEnergies
public import CftAnyons.Results.Carrier.SpectralGap

/-!
# Ordered eigenvalues under the Loewner order and under compression

Module `eigenvalue-compression`. The bottom energies `bottomEnergy T j` of a self-adjoint operator
on a finite-dimensional space are monotone in the Loewner order, do not decrease under compression
by an isometry and transform affinely. Together these give the one-step comparison of the
refinement argument at the first power. A gap of the quadratic form above a zero vector is the same
as a gap of the bottom energies.

All statements follow from two bounds by dimension count: `bottomEnergy T j ≤ c` if the form of `T`
is at most `c` on a subspace of dimension larger than `j`, and `g ≤ bottomEnergy T j` if the form is
at least `g` on a subspace of codimension at most `j`.

## Main results

* `CftAnyons.bottomEnergy_mono`: monotonicity in the Loewner order.
* `CftAnyons.bottomEnergy_le_bottomEnergy_compression`: compression by an isometry.
* `CftAnyons.bottomEnergy_smul_add`: the bottom energies of `a T + b`.
* `CftAnyons.one_add_bottomEnergy_le_of_compression_le`: the refinement step.
* `CftAnyons.gap_form_iff_bottomEnergy`: the gap of the form and of the bottom energies.
* `CftAnyons.le_bottomEnergy_of_form_ge_of_inner_eq_zero`: a form bound in codimension one.
-/

@[expose] public section

open Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

section Count

variable {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {j : ℕ}
include hT

/-- The order statement for a natural number below the dimension. -/
private theorem bottomEnergy_le_iff (hj : j < finrank ℂ H) (c : ℝ) :
    bottomEnergy T j ≤ c ↔ j < finrank ℂ (spectralSubspaceLE T c) :=
  (bottomEnergy_spec T hT ⟨j, hj⟩).1 c

/-- A subspace on which the form is at most `c` has at most the dimension of the spectral subspace
below `c`. -/
private theorem finrank_le_finrank_spectralSubspaceLE {c : ℝ} {V : Submodule ℂ H}
    (hV : ∀ x ∈ V, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2) :
    finrank ℂ V ≤ finrank ℂ (spectralSubspaceLE T c) := by
  have hdisj : Disjoint V (spectralSubspaceLE T c)ᗮ :=
    Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦
      (hV x hx).not_gt (lt_re_inner_of_mem_orthogonal_spectralSubspaceLE T hT c x hx' h0)
  have := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have := (spectralSubspaceLE T c).finrank_add_finrank_orthogonal
  omega

/-- Upper bound: the form is at most `c` on a subspace of dimension larger than `j`. -/
private theorem bottomEnergy_le_of_form_le {c : ℝ} {V : Submodule ℂ H} (hj : j < finrank ℂ V)
    (hV : ∀ x ∈ V, RCLike.re ⟪x, T x⟫_ℂ ≤ c * ‖x‖ ^ 2) : bottomEnergy T j ≤ c :=
  (bottomEnergy_le_iff hT (hj.trans_le V.finrank_le) c).2
    (hj.trans_le (finrank_le_finrank_spectralSubspaceLE hT hV))

/-- Lower bound: the form is at least `g` on a subspace of codimension at most `j`. -/
private theorem le_bottomEnergy_of_form_ge {g : ℝ} {V : Submodule ℂ H} (hj : j < finrank ℂ H)
    (hVj : finrank ℂ H ≤ finrank ℂ V + j)
    (hV : ∀ x ∈ V, g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) : g ≤ bottomEnergy T j := by
  refine le_of_forall_lt fun c hc ↦ lt_of_not_ge fun h ↦ ?_
  rw [bottomEnergy_le_iff hT hj] at h
  have hdisj : Disjoint V (spectralSubspaceLE T c) := by
    refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦ ?_
    have h1 := (hV x hx).trans (re_inner_le_of_mem_spectralSubspaceLE T hT c x hx')
    have := mul_lt_mul_of_pos_right hc (pow_pos (norm_pos_iff.2 h0) 2)
    linarith
  have := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  omega

/-- The form is at most `bottomEnergy T j` on a subspace of dimension larger than `j`. -/
private theorem lt_finrank_spectralSubspaceLE_bottomEnergy (hj : j < finrank ℂ H) :
    j < finrank ℂ (spectralSubspaceLE T (bottomEnergy T j)) :=
  (bottomEnergy_le_iff hT hj _).1 le_rfl

end Count

/-- The bottom energies are monotone in the Loewner order.
`module: eigenvalue-compression.monotone` -/
theorem bottomEnergy_mono (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : A ≤ B) (j : ℕ) (hj : j < finrank ℂ H) : bottomEnergy A j ≤ bottomEnergy B j := by
  refine bottomEnergy_le_of_form_le hA (lt_finrank_spectralSubspaceLE_bottomEnergy hB hj)
    fun x hx ↦ le_trans ?_ (re_inner_le_of_mem_spectralSubspaceLE B hB _ x hx)
  have := (ContinuousLinearMap.le_def.1 h).re_inner_nonneg_right x
  rwa [sub_apply, inner_sub_right, map_sub, sub_nonneg] at this

/-- An isometry is injective. -/
private theorem injective_of_adjoint_comp_self {W : K →L[ℂ] H} (hW : W† ∘L W = 1) :
    Function.Injective (W : K →ₗ[ℂ] H) :=
  Function.LeftInverse.injective (g := W†) (DFunLike.congr_fun hW)

/-- The bottom energies do not decrease under compression by an isometry.
`module: eigenvalue-compression.compression` -/
theorem bottomEnergy_le_bottomEnergy_compression (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (W : K →L[ℂ] H) (hW : W† ∘L W = 1) (j : ℕ) (hj : j < finrank ℂ K) :
    bottomEnergy T j ≤ bottomEnergy (W† ∘L T ∘L W) j := by
  have hC : IsSelfAdjoint (W† ∘L T ∘L W) := hT.adjoint_conj W
  have hnorm := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self W).2 hW
  refine bottomEnergy_le_of_form_le hT
    (V := (spectralSubspaceLE (W† ∘L T ∘L W) (bottomEnergy (W† ∘L T ∘L W) j)).map
      (W : K →ₗ[ℂ] H)) ?_ ?_
  · rw [← (Submodule.equivMapOfInjective _ (injective_of_adjoint_comp_self hW) _).finrank_eq]
    exact lt_finrank_spectralSubspaceLE_bottomEnergy hC hj
  · rintro _ ⟨x, hx, rfl⟩
    have h := re_inner_le_of_mem_spectralSubspaceLE _ hC _ x hx
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] at h
    rw [ContinuousLinearMap.coe_coe, hnorm]
    exact h

/-- Real affine combinations with the identity are self-adjoint. -/
private theorem isSelfAdjoint_smul_add {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (a b : ℝ) :
    IsSelfAdjoint (a • T + b • (1 : H →L[ℂ] H)) :=
  (ContinuousLinearMap.isSelfAdjoint_real_smul a hT).add
    (ContinuousLinearMap.isSelfAdjoint_real_smul b (IsSelfAdjoint.one _))

omit [FiniteDimensional ℂ H] in
/-- The form of `a T + b`. -/
private theorem re_inner_smul_add_apply (T : H →L[ℂ] H) (a b : ℝ) (x : H) :
    RCLike.re ⟪x, (a • T + b • (1 : H →L[ℂ] H)) x⟫_ℂ =
      a * RCLike.re ⟪x, T x⟫_ℂ + b * ‖x‖ ^ 2 := by
  rw [add_apply, inner_add_right, map_add,
    ContinuousLinearMap.re_inner_real_smul_apply, ContinuousLinearMap.re_inner_real_smul_one_apply]

/-- One half of the affine rule. -/
private theorem bottomEnergy_smul_add_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {a : ℝ} (b : ℝ)
    (ha : 0 ≤ a) {j : ℕ} (hj : j < finrank ℂ H) :
    bottomEnergy (a • T + b • (1 : H →L[ℂ] H)) j ≤ a * bottomEnergy T j + b := by
  refine bottomEnergy_le_of_form_le (isSelfAdjoint_smul_add hT a b)
    (lt_finrank_spectralSubspaceLE_bottomEnergy hT hj) fun x hx ↦ ?_
  rw [re_inner_smul_add_apply]
  have := mul_le_mul_of_nonneg_left (re_inner_le_of_mem_spectralSubspaceLE T hT _ x hx) ha
  linarith

/-- The bottom energies of `a T + b` for real `a ≥ 0` and `b`.
`module: eigenvalue-compression.affine` -/
theorem bottomEnergy_smul_add (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (a b : ℝ) (ha : 0 ≤ a)
    (j : ℕ) (hj : j < finrank ℂ H) :
    bottomEnergy (a • T + b • (1 : H →L[ℂ] H)) j = a * bottomEnergy T j + b := by
  have hS := isSelfAdjoint_smul_add hT a b
  refine le_antisymm (bottomEnergy_smul_add_le hT b ha hj) ?_
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_mul, zero_add]
    refine le_bottomEnergy_of_form_ge hS (V := ⊤) hj (by simp) fun x _ ↦ ?_
    rw [re_inner_smul_add_apply, zero_mul, zero_add]
  · have h := bottomEnergy_smul_add_le hS (-(a⁻¹ * b)) (inv_nonneg.2 ha) hj
    have hT' : a⁻¹ • (a • T + b • (1 : H →L[ℂ] H)) + (-(a⁻¹ * b)) • (1 : H →L[ℂ] H) = T := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha'.ne', one_smul, neg_smul,
        add_neg_cancel_right]
    rw [hT'] at h
    have h' := mul_le_mul_of_nonneg_left h ha
    rw [mul_add, mul_neg, mul_inv_cancel_left₀ ha'.ne', mul_inv_cancel_left₀ ha'.ne'] at h'
    linarith

/-- One refinement step at the first power: a bound of the compression of `1 + B` by
`(1 + ε) (1 + D)` gives the same bound for the ordered eigenvalues. Neither `B` nor `D` is assumed
positive. `module: eigenvalue-compression.step` -/
theorem one_add_bottomEnergy_le_of_compression_le (D : K →L[ℂ] K) (hD : IsSelfAdjoint D)
    (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (W : K →L[ℂ] H) (hW : W† ∘L W = 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : W† ∘L (1 + B) ∘L W ≤ (1 + ε) • (1 + D)) (j : ℕ) (hj : j < finrank ℂ K) :
    1 + bottomEnergy B j ≤ (1 + ε) * (1 + bottomEnergy D j) := by
  have hjH : j < finrank ℂ H := hj.trans_le
    (LinearMap.finrank_le_finrank_of_injective (injective_of_adjoint_comp_self hW))
  have hS : IsSelfAdjoint (1 + B) := (IsSelfAdjoint.one _).add hB
  have hR : IsSelfAdjoint ((1 + ε) • (1 + D)) :=
    ContinuousLinearMap.isSelfAdjoint_real_smul _ ((IsSelfAdjoint.one _).add hD)
  have h1 := bottomEnergy_smul_add B hB 1 1 zero_le_one j hjH
  have h2 := bottomEnergy_smul_add D hD (1 + ε) (1 + ε) (by positivity) j hj
  rw [one_smul, one_smul, add_comm B] at h1
  rw [← smul_add, add_comm D] at h2
  have h3 := bottomEnergy_le_bottomEnergy_compression (1 + B) hS W hW j hj
  have h4 := bottomEnergy_mono _ _ (hS.adjoint_conj W) hR h j hj
  linarith

/-- If the form of `D` is at least `g` on the vectors orthogonal to one vector `v`, then all bottom
energies except the lowest are at least `g`. `module: eigenvalue-compression.codim_one` -/
theorem le_bottomEnergy_of_form_ge_of_inner_eq_zero (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (v : H)
    (g : ℝ) (h : ∀ x, ⟪v, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : j < finrank ℂ H) : g ≤ bottomEnergy D j := by
  refine le_bottomEnergy_of_form_ge hD (V := (ℂ ∙ v)ᗮ) hj ?_ fun x hx ↦
    h x (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hx)
  have h1 : finrank ℂ (ℂ ∙ v) ≤ 1 := by simpa using finrank_span_le_card (R := ℂ) ({v} : Set H)
  have := (ℂ ∙ v).finrank_add_finrank_orthogonal
  omega

section Gap

variable {D : H →L[ℂ] H} (hD : IsSelfAdjoint D) {Ω : H} (hΩ : ‖Ω‖ = 1) (hDΩ : D Ω = 0) {g : ℝ}
include hD hΩ hDΩ

/-- A zero vector and a nonnegative form on its orthogonal complement give the lowest energy `0`. -/
private theorem bottomEnergy_zero_eq_zero (hg : 0 ≤ g)
    (h : ∀ x, ⟪Ω, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) : bottomEnergy D 0 = 0 := by
  have hΩ0 : Ω ≠ 0 := norm_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  have hpos : 0 < finrank ℂ H := Module.finrank_pos_iff_exists_ne_zero.2 ⟨Ω, hΩ0⟩
  refine le_antisymm (bottomEnergy_le_of_form_le hD (V := ℂ ∙ Ω) ?_ fun x hx ↦ ?_)
    (le_bottomEnergy_of_form_ge hD (V := ⊤) hpos (by simp) fun x _ ↦ ?_)
  · rw [finrank_span_singleton hΩ0]
    exact one_pos
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [hDΩ]
  · set y := x - ⟪Ω, x⟫_ℂ • Ω with hy
    have hΩy : ⟪Ω, y⟫_ℂ = 0 := by
      rw [hy, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
      simp
    have hDy : D y = D x := by rw [hy, map_sub, map_smul, hDΩ, smul_zero, sub_zero]
    have hΩD : ⟪Ω, D x⟫_ℂ = 0 := by
      have : ⟪D Ω, x⟫_ℂ = ⟪Ω, D x⟫_ℂ := hD.isSymmetric Ω x
      rw [← this, hDΩ, inner_zero_left]
    have hxy : ⟪x, D x⟫_ℂ = ⟪y, D y⟫_ℂ := by
      rw [hDy, hy, inner_sub_left, inner_smul_left, hΩD, mul_zero, sub_zero]
    rw [zero_mul, hxy]
    exact (by positivity : 0 ≤ g * ‖y‖ ^ 2).trans (h y hΩy)

/-- A gap of the bottom energies above a zero vector gives the gap of the form. -/
private theorem form_ge_of_le_bottomEnergy (hg : 0 < g)
    (h : ∀ j, 1 ≤ j → j < finrank ℂ H → g ≤ bottomEnergy D j) (x : H) (hx : ⟪Ω, x⟫_ℂ = 0) :
    g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ := by
  have hΩ0 : Ω ≠ 0 := norm_ne_zero_iff.1 (hΩ ▸ one_ne_zero)
  by_contra! hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hlt
  have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx0) 2
  -- a level `0 ≤ c < g` that the form does not exceed at `x`
  set c := max 0 (RCLike.re ⟪x, D x⟫_ℂ / ‖x‖ ^ 2)
  have hcg : c < g := max_lt hg ((div_lt_iff₀ hxpos).2 hlt)
  have hdim : finrank ℂ (spectralSubspaceLE D c) ≤ 1 := by
    by_contra! h1
    have hH : 1 < finrank ℂ H := h1.trans_le (Submodule.finrank_le _)
    exact hcg.not_ge ((h 1 le_rfl hH).trans ((bottomEnergy_le_iff hD hH c).2 h1))
  have hmem : Ω ∈ spectralSubspaceLE D c := by
    refine eigenspace_le_spectralSubspaceLE D (le_max_left _ _) (End.mem_eigenspace_iff.2 ?_)
    simpa using hDΩ
  have hspan : (ℂ ∙ Ω) = spectralSubspaceLE D c :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 hmem)
      (by rwa [finrank_span_singleton hΩ0])
  have hxE : x ∈ (spectralSubspaceLE D c)ᗮ :=
    hspan ▸ Submodule.mem_orthogonal_singleton_iff_inner_right.2 hx
  exact (lt_re_inner_of_mem_orthogonal_spectralSubspaceLE D hD c x hxE hx0).not_ge
    ((div_le_iff₀ hxpos).1 (le_max_right _ _))

end Gap

/-- For a self-adjoint `D` with a unit zero vector `Ω` and `g > 0`, the form of `D` is at least `g`
on the orthogonal complement of `Ω` exactly when all bottom energies except the lowest are at least
`g`. In that case the lowest one is `0`. `module: eigenvalue-compression.gap` -/
theorem gap_form_iff_bottomEnergy (D : H →L[ℂ] H) (hD : IsSelfAdjoint D) (Ω : H) (hΩ : ‖Ω‖ = 1)
    (hDΩ : D Ω = 0) (g : ℝ) (hg : 0 < g) :
    ((∀ x, ⟪Ω, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) ↔
        ∀ j, 1 ≤ j → j < finrank ℂ H → g ≤ bottomEnergy D j) ∧
      ((∀ x, ⟪Ω, x⟫_ℂ = 0 → g * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, D x⟫_ℂ) → bottomEnergy D 0 = 0) :=
  ⟨⟨le_bottomEnergy_of_form_ge_of_inner_eq_zero D hD Ω g,
    form_ge_of_le_bottomEnergy hD hΩ hDΩ hg⟩, bottomEnergy_zero_eq_zero hD hΩ hDΩ hg.le⟩

end CftAnyons
