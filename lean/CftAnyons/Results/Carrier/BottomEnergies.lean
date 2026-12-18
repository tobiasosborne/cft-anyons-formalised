/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BottomEnergy
public import CftAnyons.Results.Carrier.LowBandAngles
public import CftAnyons.Results.Carrier.LowBandCompression
public import CftAnyons.Results.Carrier.SpectralGap

/-!
# The bottom energies of a perturbed low band

Module `bottom-energies`. The bottom energies `bottomEnergy T j` of a self-adjoint operator on a
finite-dimensional space are its eigenvalues in increasing order. They move by at most `‖X - Y‖`
under a perturbation (Weyl's inequality), and the bottom energies of a reducing band below the
rest of the spectrum are those of the compressed operator. In the low-band setting the bottom
energies of `A + B` are those of `U† B U` up to `8 β ^ 2 / Γ`.

Weyl's inequality follows from a dimension count in the spectral subspaces: a nonzero vector of the
spectral subspace of `X` below `c` orthogonal to that of `Y` below `c + ε` contradicts
`‖X - Y‖ ≤ ε`.

## Main results

* `CftAnyons.bottomEnergy_spec`: the bottom energies are the eigenvalues in increasing order.
* `CftAnyons.abs_bottomEnergy_sub_le`: Weyl's inequality.
* `CftAnyons.abs_bottomEnergy_sub_le_of_band`: the bottom energies of a reducing band.
* `CftAnyons.LowBand.abs_bottomEnergy_sub_le`: the bottom energies of a perturbed low band.
-/

@[expose] public section

open Module
open scoped InnerProduct InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The dimension of the spectral subspace below `c` counts the eigenvalues at most `c`. -/
private theorem finrank_spectralSubspaceLE {T : H →L[ℂ] H} (hT : (T : H →ₗ[ℂ] H).IsSymmetric)
    (c : ℝ) : finrank ℂ (spectralSubspaceLE T c) =
      Finset.card {i | hT.eigenvalues rfl i ≤ c} := by
  classical
  set b := hT.eigenvectorBasis rfl
  have hspan : spectralSubspaceLE T c = Submodule.span ℂ
      (Set.range fun i : {i // hT.eigenvalues rfl i ≤ c} ↦ b i) := by
    ext x
    rw [mem_spectralSubspaceLE_iff hT rfl, show (Set.range fun i : {i // hT.eigenvalues rfl i ≤ c} ↦
      b i) = b.toBasis '' {i | hT.eigenvalues rfl i ≤ c} by rw [Set.image_eq_range]; rfl,
      Module.Basis.mem_span_image]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · by_contra hc
      exact (Finsupp.mem_support_iff.1 hi) (by simpa using h i (lt_of_not_ge hc))
    · by_contra hx
      exact hi.not_ge (h (Finsupp.mem_support_iff.2 (by simpa using hx)))
  have hli : LinearIndependent ℂ (fun i : {i // hT.eigenvalues rfl i ≤ c} ↦ b i) :=
    b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Fintype.card_subtype]

/-- The dimension of the spectral subspace below `c` exceeds `j` exactly when the `j`-th eigenvalue
from below is at most `c`. -/
private theorem lt_finrank_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {j : ℕ}
    (hj : j < finrank ℂ H) (c : ℝ) :
    j < finrank ℂ (spectralSubspaceLE T c) ↔
      hT.isSymmetric.eigenvalues rfl (Fin.rev ⟨j, hj⟩) ≤ c := by
  classical
  rw [finrank_spectralSubspaceLE hT.isSymmetric]
  set μ := hT.isSymmetric.eigenvalues rfl
  set r : Fin (finrank ℂ H) := Fin.rev ⟨j, hj⟩
  have hr : (r : ℕ) = finrank ℂ H - (j + 1) := Fin.val_rev _
  have hanti := hT.isSymmetric.eigenvalues_antitone rfl
  constructor
  · intro h
    by_contra hc
    have hsub : ({i | μ i ≤ c} : Finset _) ⊆ Finset.Ioi r := fun i hi ↦ by
      rw [Finset.mem_filter_univ] at hi
      rw [Finset.mem_Ioi]
      by_contra hir
      exact hc ((hanti (not_lt.1 hir)).trans hi)
    have := (Finset.card_le_card hsub).trans_eq (Fin.card_Ioi r)
    omega
  · intro h
    have hsub : Finset.Ici r ⊆ ({i | μ i ≤ c} : Finset _) := fun i hi ↦ by
      rw [Finset.mem_filter_univ]
      exact (hanti (Finset.mem_Ici.1 hi)).trans h
    have := (Fin.card_Ici r).symm.trans_le (Finset.card_le_card hsub)
    omega

/-- For `j` below the dimension, `bottomEnergy T j ≤ c` exactly when the spectral subspace below
`c` has dimension larger than `j`, and `bottomEnergy T j` is the `j`-th eigenvalue from below.
`module: bottom-energies.order` -/
theorem bottomEnergy_spec (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (j : Fin (finrank ℂ H)) :
    (∀ c, bottomEnergy T j ≤ c ↔ (j : ℕ) < finrank ℂ (spectralSubspaceLE T c)) ∧
      bottomEnergy T j = hT.isSymmetric.eigenvalues rfl j.rev := by
  have hset : {c | (j : ℕ) < finrank ℂ (spectralSubspaceLE T c)} =
      Set.Ici (hT.isSymmetric.eigenvalues rfl j.rev) := by
    ext c
    exact lt_finrank_iff hT j.isLt c
  have heq : bottomEnergy T j = hT.isSymmetric.eigenvalues rfl j.rev := by
    rw [bottomEnergy, hset, csInf_Ici]
  refine ⟨fun c ↦ ?_, heq⟩
  rw [heq, ← Set.mem_Ici, ← hset, Set.mem_ofPred_eq]

/-- The order statement for a natural number below the dimension. -/
private theorem bottomEnergy_le_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {j : ℕ}
    (hj : j < finrank ℂ H) (c : ℝ) :
    bottomEnergy T j ≤ c ↔ j < finrank ℂ (spectralSubspaceLE T c) :=
  (bottomEnergy_spec T hT ⟨j, hj⟩).1 c

/-- A perturbation by at most `ε` shifts the spectral subspaces by at most `ε` in dimension. -/
private theorem finrank_le_finrank {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    {c ε : ℝ} (h : ‖X - Y‖ ≤ ε) :
    finrank ℂ (spectralSubspaceLE X c) ≤ finrank ℂ (spectralSubspaceLE Y (c + ε)) := by
  have hdisj : Disjoint (spectralSubspaceLE X c) (spectralSubspaceLE Y (c + ε))ᗮ := by
    refine Submodule.disjoint_def.2 fun x hx hx' ↦ by_contra fun h0 ↦ ?_
    have h1 := lt_re_inner_of_mem_orthogonal_spectralSubspaceLE Y hY (c + ε) x hx' h0
    have h2 := re_inner_le_of_mem_spectralSubspaceLE X hX c x hx
    have h3 : RCLike.re ⟪x, Y x⟫_ℂ - RCLike.re ⟪x, X x⟫_ℂ ≤ ε * ‖x‖ ^ 2 := by
      rw [← map_sub, ← inner_sub_right, ← ContinuousLinearMap.sub_apply']
      refine (re_inner_le_norm _ _).trans ?_
      calc ‖x‖ * ‖(Y - X) x‖ ≤ ‖x‖ * (‖Y - X‖ * ‖x‖) := by gcongr; exact (Y - X).le_opNorm x
        _ ≤ ‖x‖ * (ε * ‖x‖) := by gcongr; rwa [norm_sub_rev]
        _ = ε * ‖x‖ ^ 2 := by ring
    linarith
  have := Submodule.finrank_add_finrank_le_of_disjoint hdisj
  have := (spectralSubspaceLE Y (c + ε)).finrank_add_finrank_orthogonal
  omega

/-- One half of Weyl's inequality. -/
private theorem bottomEnergy_le_add {X Y : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hY : IsSelfAdjoint Y) {j : ℕ} (hj : j < finrank ℂ H) :
    bottomEnergy Y j ≤ bottomEnergy X j + ‖X - Y‖ := by
  rw [bottomEnergy_le_iff hY hj]
  exact ((bottomEnergy_le_iff hX hj _).1 le_rfl).trans_le (finrank_le_finrank hX hY le_rfl)

/-- Weyl's inequality: the bottom energies move by at most the norm of the perturbation.
`module: bottom-energies.weyl` -/
theorem abs_bottomEnergy_sub_le (X Y : H →L[ℂ] H) (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (j : ℕ) (hj : j < finrank ℂ H) : |bottomEnergy X j - bottomEnergy Y j| ≤ ‖X - Y‖ := by
  have h1 := bottomEnergy_le_add hX hY hj
  have h2 := bottomEnergy_le_add hY hX hj
  rw [norm_sub_rev] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

section Band

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]
  {T : H →L[ℂ] H} {W : K →L[ℂ] H}

/-- An eigenvector of `T` with an eigenvalue below `lam` lies in the range of `W`, and `W† x` is an
eigenvector of the compression `W† T W` with the same eigenvalue. -/
private theorem eigenspace_le_map (hW : W† ∘L W = 1) (hc : Commute T (W ∘L W†)) {lam : ℝ}
    (hlam : ∀ x ∈ W.rangeᗮ, lam * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) {μ : ℝ} (hμ : μ < lam) :
    Module.End.eigenspace (T : H →ₗ[ℂ] H) (μ : ℂ) ≤
      (Module.End.eigenspace ((W† ∘L T ∘L W : K →L[ℂ] K) : K →ₗ[ℂ] K) (μ : ℂ)).map
        (W : K →ₗ[ℂ] H) := by
  intro x hx
  have hx' : T x = (μ : ℂ) • x := Module.End.mem_eigenspace_iff.1 hx
  have hWW (v : K) : (W†) (W v) = v := DFunLike.congr_fun hW v
  set P := W ∘L W†
  have hTP : T (P x) = (μ : ℂ) • P x := by
    have hc' : T ∘L P = P ∘L T := hc.eq
    rw [← ContinuousLinearMap.comp_apply, hc', ContinuousLinearMap.comp_apply, hx', map_smul]
  -- the component of `x` orthogonal to the range of `W` vanishes
  have hy : x - P x ∈ W.rangeᗮ := by
    rintro _ ⟨v, rfl⟩
    rw [ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.adjoint_inner_right, map_sub]
    simp [P, hWW]
  have hy0 : x - P x = 0 := by
    by_contra h0
    have h1 := hlam _ hy
    have h2 : RCLike.re ⟪x - P x, T (x - P x)⟫_ℂ = μ * ‖x - P x‖ ^ 2 := by
      rw [map_sub, hx', hTP, ← smul_sub, inner_smul_right, inner_self_eq_norm_sq_to_K]
      exact_mod_cast RCLike.re_ofReal_mul (K := ℂ) μ _
    have : 0 < ‖x - P x‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    nlinarith
  have hxP : x = W ((W†) x) := sub_eq_zero.1 hy0
  refine ⟨(W†) x, ?_, hxP.symm⟩
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
  change (W†) (T (W ((W†) x))) = (μ : ℂ) • (W†) x
  rw [← hxP, hx', map_smul]

/-- `T W = W C` for the compression `C = W† T W`. -/
private theorem apply_eq_compression (hW : W† ∘L W = 1) (hc : Commute T (W ∘L W†)) (v : K) :
    T (W v) = W ((W† ∘L T ∘L W) v) := by
  have hWW : (W†) (W v) = v := DFunLike.congr_fun hW v
  calc T (W v) = T ((W ∘L W†) (W v)) := by simp [hWW]
    _ = (W ∘L W†) (T (W v)) := by
      have hc' : T ∘L (W ∘L W†) = (W ∘L W†) ∘L T := hc.eq
      rw [← ContinuousLinearMap.comp_apply, hc', ContinuousLinearMap.comp_apply]
    _ = W ((W† ∘L T ∘L W) v) := rfl

/-- Below `lam`, the spectral subspace of `T` is the image under `W` of that of the compression. -/
private theorem spectralSubspaceLE_eq_map (hW : W† ∘L W = 1) (hc : Commute T (W ∘L W†))
    {lam : ℝ} (hlam : ∀ x ∈ W.rangeᗮ, lam * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) {c : ℝ}
    (hcl : c < lam) :
    spectralSubspaceLE T c = (spectralSubspaceLE (W† ∘L T ∘L W) c).map (W : K →ₗ[ℂ] H) := by
  rw [spectralSubspaceLE, spectralSubspaceLE]
  simp_rw [Submodule.map_iSup]
  refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (iSup₂_le fun μ hμ ↦ ?_)
  · exact (eigenspace_le_map hW hc hlam (hμ.trans_lt hcl)).trans (le_iSup₂_of_le μ hμ le_rfl)
  · refine le_iSup₂_of_le μ hμ ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hv
    rw [Module.End.mem_eigenspace_iff]
    change T (W v) = (μ : ℂ) • W v
    rw [apply_eq_compression hW hc]
    exact (congrArg W hv).trans (map_smul _ _ _)

/-- If `T` commutes with the range projection of an isometry `W`, is at least `lam` on the
orthogonal complement of the range, and the compression `W† T W` is within `ε` of `K₀`, then the
bottom energies of `T` and `K₀` below `lam - ε` differ by at most `ε`.
`module: bottom-energies.band` -/
theorem abs_bottomEnergy_sub_le_of_band (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (W : K →L[ℂ] H)
    (hW : W† ∘L W = 1) (hc : Commute T (W ∘L W†)) (lam : ℝ)
    (hlam : ∀ x ∈ W.rangeᗮ, lam * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ) (K₀ : K →L[ℂ] K)
    (hK₀ : IsSelfAdjoint K₀) (ε : ℝ) (hε : ‖W† ∘L T ∘L W - K₀‖ ≤ ε) (j : ℕ)
    (hj : j < finrank ℂ K) (hjl : bottomEnergy K₀ j + ε < lam) :
    |bottomEnergy T j - bottomEnergy K₀ j| ≤ ε := by
  set C := W† ∘L T ∘L W
  have hC : IsSelfAdjoint C := hT.adjoint_conj W
  have hinj : Function.Injective (W : K →ₗ[ℂ] H) :=
    Function.LeftInverse.injective (g := W†) (DFunLike.congr_fun hW)
  have hjH : j < finrank ℂ H := hj.trans_le (LinearMap.finrank_le_finrank_of_injective hinj)
  have hd (c : ℝ) (hcl : c < lam) :
      finrank ℂ (spectralSubspaceLE T c) = finrank ℂ (spectralSubspaceLE C c) := by
    rw [spectralSubspaceLE_eq_map hW hc hlam hcl]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have hweyl := (abs_bottomEnergy_sub_le C K₀ hC hK₀ j hj).trans hε
  have ha : bottomEnergy C j < lam := by
    linarith [(abs_sub_le_iff.1 hweyl).1]
  have hb : bottomEnergy T j ≤ bottomEnergy C j := by
    rw [bottomEnergy_le_iff hT hjH, hd _ ha]
    exact (bottomEnergy_le_iff hC hj _).1 le_rfl
  have hb' : bottomEnergy C j ≤ bottomEnergy T j := by
    rw [bottomEnergy_le_iff hC hj, ← hd _ (hb.trans_lt ha)]
    exact (bottomEnergy_le_iff hT hjH _).1 le_rfl
  rwa [le_antisymm hb hb']

/-- The bottom energies of a self-adjoint operator are at most its norm. -/
private theorem bottomEnergy_le_norm {T : K →L[ℂ] K} (hT : IsSelfAdjoint T) {j : ℕ}
    (hj : j < finrank ℂ K) : bottomEnergy T j ≤ ‖T‖ := by
  rw [bottomEnergy_le_iff hT hj]
  have htop : spectralSubspaceLE (0 : K →L[ℂ] K) 0 = ⊤ := by
    refine eq_top_iff.2 ((le_of_eq ?_).trans (eigenspace_le_spectralSubspaceLE _ le_rfl))
    simp [Module.End.eigenspace_zero]
  have h := finrank_le_finrank (IsSelfAdjoint.zero _) hT (c := 0) le_rfl
  rw [htop, finrank_top, zero_sub, norm_neg, zero_add] at h
  exact hj.trans_le h

end Band

/-- In the low-band setting the bottom energies of `A + B` are those of the compressed
perturbation `U† B U` up to `8 β ^ 2 / Γ`. `module: bottom-energies.low_band` -/
theorem LowBand.abs_bottomEnergy_sub_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] {U : K →L[ℂ] H} {A B : H →L[ℂ] H} {β Γ : ℝ}
    (h : LowBand U A B β Γ) (j : ℕ) (hj : j < finrank ℂ K) :
    |bottomEnergy (A + B) j - bottomEnergy (U† ∘L B ∘L U) j| ≤ 8 * β ^ 2 / Γ := by
  have hβ := h.nonneg
  have hΓ := h.gap_pos
  have h4 := h.four_mul_lt
  have hc' : β < Γ - β := by linarith
  obtain ⟨-, hV, hVV⟩ := h.polarIsometry_spec le_rfl hc'
  set Q := (spectralSubspaceLE (A + B) β).starProjection
  set V := polarIsometry U Q
  have hrange : V.range = spectralSubspaceLE (A + B) β := by
    rw [← Submodule.range_starProjection (spectralSubspaceLE (A + B) β)]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨V v, ?_⟩
      have h1 : (V ∘L V†) (V v) = V v := by
        rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply (V†) V, hV,
          one_apply_eq_self]
      rw [hVV] at h1
      exact h1
    · rintro _ ⟨y, rfl⟩
      refine ⟨(V†) y, ?_⟩
      change (V ∘L V†) y = (Q : H →L[ℂ] H) y
      rw [hVV]
  have hK₀ : IsSelfAdjoint (U† ∘L B ∘L U) := h.isSelfAdjoint.adjoint_conj U
  have hnorm : ‖U† ∘L B ∘L U‖ ≤ β := by
    have hU := ContinuousLinearMap.norm_le_one_of_adjoint_comp_self h.adjoint_comp_self
    have hU' : ‖U†‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_mul hU' (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      zero_le_one).trans ?_
    rw [one_mul]
    exact (mul_le_mul h.norm_le hU (norm_nonneg _) hβ).trans_eq (mul_one β)
  have hε : 8 * β ^ 2 / Γ ≤ 2 * β := by
    rw [div_le_iff₀ hΓ]
    nlinarith
  refine abs_bottomEnergy_sub_le_of_band (A + B) h.isSelfAdjoint_add V hV ?_ (Γ - β) ?_ _ hK₀ _
    (h.norm_compression_sub_le le_rfl hc') j hj ?_
  · rw [hVV]
    exact commute_starProjection_spectralSubspaceLE _ h.isSelfAdjoint_add β
  · intro x hx
    rw [hrange] at hx
    exact h.le_re_inner le_rfl hc' x hx
  · linarith [(bottomEnergy_le_norm hK₀ hj).trans hnorm]

end CftAnyons
