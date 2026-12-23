/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.NetDynamics
public import CftAnyons.Defs.StripUnitary
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.Results.Limits.SmearedProbe
import CftAnyons.Results.Nets.MajoranaHeat

/-! # The heat of a tensor product

A heat has a Hilbert basis of eigenvectors with energies `E i ≥ 0`, of which only the vacuum has
energy zero. So the tensor product of two heats is a heat, with energies `E i + E' j`, and its
unitary evolution is the tensor product of the two evolutions.
-/

@[expose] public section

universe u

open scoped CftAnyons InnerProductSpace

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Eigenbasis

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The eigenspace of an operator for a real eigenvalue. -/
private def realEigenspace (X : H →L[ℂ] H) (y : ℝ) : Submodule ℂ H :=
  (X - (y : ℂ) • 1).ker

private theorem mem_realEigenspace {X : H →L[ℂ] H} {y : ℝ} {ξ : H} :
    ξ ∈ realEigenspace X y ↔ X ξ = (y : ℂ) • ξ := by
  simp [realEigenspace, sub_eq_zero]

variable [CompleteSpace H]

/-- Eigenspaces of a self-adjoint operator for different eigenvalues are orthogonal. -/
private theorem orthogonalFamily_realEigenspace {X : H →L[ℂ] H} (hX : IsSelfAdjoint X) :
    OrthogonalFamily ℂ (fun y ↦ realEigenspace X y) fun y ↦ (realEigenspace X y).subtypeₗᵢ := by
  intro y z hyz ξ η
  have h : ⟪X ξ, (η : H)⟫_ℂ = ⟪(ξ : H), X η⟫_ℂ := hX.isSymmetric ξ η
  rw [mem_realEigenspace.mp ξ.2, mem_realEigenspace.mp η.2, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left fun h ↦ hyz (Complex.ofReal_injective h)

/-- A self-adjoint operator whose eigenvectors for real eigenvalues span a dense subspace has a
Hilbert basis of eigenvectors. A unit eigenvector can be taken as a member. -/
private theorem exists_hilbertBasis_eigenvectors {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hd : Dense (Submodule.span ℂ {ζ : H | ∃ y : ℝ, X ζ = (y : ℂ) • ζ} : Set H)) {Ω : H}
    (hΩ : ‖Ω‖ = 1) {y₀ : ℝ} (hy₀ : X Ω = (y₀ : ℂ) • Ω) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (o : ι) (y : ι → ℝ), b o = Ω ∧
      ∀ i, X (b i) = (y i : ℂ) • b i := by
  have hc (y : ℝ) : CompleteSpace (realEigenspace X y) :=
    (ContinuousLinearMap.isClosed_ker (X - (y : ℂ) • 1)).completeSpace_coe
  have hs (y : ℝ) : Orthonormal ℂ
      ((↑) : {ξ : realEigenspace X y | (ξ : H) = Ω} → realEigenspace X y) := by
    refine ⟨fun ξ ↦ ?_, fun ξ η h ↦ (h (Subtype.ext (Subtype.ext (ξ.2.trans η.2.symm)))).elim⟩
    exact (congrArg norm ξ.2).trans hΩ
  choose w c hw hcoe using fun y ↦ (hs y).exists_hilbertBasis_extension
  have hon := (orthogonalFamily_realEigenspace hX).orthonormal_sigma_orthonormal
    fun y ↦ (c y).orthonormal
  obtain ⟨b, hb⟩ := hon.exists_hilbertBasis fun η hη ↦ by
    have h0 : innerSL ℂ η = 0 := by
      refine ContinuousLinearMap.ext_on hd ?_
      rintro ξ ⟨y, hξ⟩
      have hsum := ((c y).hasSum_repr ⟨ξ, mem_realEigenspace.mpr hξ⟩).mapL
        (innerSL ℂ η ∘L (realEigenspace X y).subtypeL)
      refine hsum.unique (hasSum_zero.congr_fun fun j ↦ ?_)
      have hj : ⟪η, (c y j : H)⟫_ℂ = 0 := inner_eq_zero_symm.mp (hη ⟨y, j⟩)
      simp [hj]
    exact inner_self_eq_zero.mp congr($h0 η)
  refine ⟨Σ y, w y, b, ⟨y₀, ⟨Ω, mem_realEigenspace.mpr hy₀⟩, hw y₀ rfl⟩, Sigma.fst, ?_,
    fun i ↦ ?_⟩
  · simp [hb, hcoe]
  · rw [hb]
    exact mem_realEigenspace.mp (c i.1 i.2).2

omit [CompleteSpace H] in
/-- The diagonal of an operator of finite trace norm in a Hilbert basis is summable. -/
private theorem summable_of_extendedTraceNorm_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H)
    {A : H →L[ℂ] H} (hA : extendedTraceNorm A ≠ ⊤) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, A (b i) = (a i : ℂ) • b i) : Summable a := by
  refine summable_of_sum_le (c := (extendedTraceNorm A).toReal) ha fun J ↦ ?_
  let e : Fin J.card → H := fun k ↦ b (J.equivFin.symm k)
  have he : Orthonormal ℂ e :=
    b.orthonormal.comp _ (Subtype.val_injective.comp J.equivFin.symm.injective)
  have hle : ∑ k, ‖⟪e k, A (e k)⟫_ℂ‖ₑ ≤ extendedTraceNorm A :=
    le_iSup_of_le _ <| le_iSup_of_le e <| le_iSup_of_le e <| le_iSup_of_le he <|
      le_iSup_of_le he le_rfl
  have hk (k : Fin J.card) : ‖⟪e k, A (e k)⟫_ℂ‖ₑ = ENNReal.ofReal (a (J.equivFin.symm k)) := by
    rw [hb, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 k, ← ofReal_norm]
    simp [abs_of_nonneg (ha _)]
  simp_rw [hk] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ha _, J.equivFin.symm.sum_comp (fun i ↦ a i),
    Finset.sum_coe_sort J a] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hA).mp hle

end Eigenbasis

/-- Every family of phases is the diagonal of a unitary operator. -/
private theorem exists_unitary_apply_eq_smul {ι : Type*} (b : HilbertBasis ι ℂ H) (θ : ι → ℝ) :
    ∃ V : unitary (H →L[ℂ] H), ∀ i,
      (V : H →L[ℂ] H) (b i) = Complex.exp (θ i * Complex.I) • b i := by
  have hn (θ : ι → ℝ) (i : ι) : ‖Complex.exp (θ i * Complex.I)‖ ≤ 1 :=
    (Complex.norm_exp_ofReal_mul_I _).le
  obtain ⟨V, hV⟩ := b.exists_apply_eq_smul zero_le_one (hn θ)
  obtain ⟨W, hW⟩ := b.exists_apply_eq_smul zero_le_one (hn fun i ↦ -θ i)
  have hstar : star V = W := b.ext_clm fun i ↦ b.ext_inner fun j ↦ by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hV, hW,
      inner_smul_left, inner_smul_right, ← Complex.exp_conj]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [b.orthonormal.2 h]
  refine ⟨⟨V, Unitary.mem_iff.mpr ⟨?_, ?_⟩⟩, hV⟩ <;> rw [hstar] <;>
    refine b.ext_clm fun i ↦ ?_ <;>
    simp [hV, hW, smul_smul, ← Complex.exp_add]

/-- A heat has a Hilbert basis of eigenvectors with eigenvalues `exp (-E i)`. The vacuum is a member
of the basis and the only one of energy zero. `module: tensor-heat.eigenbasis` -/
theorem NetDynamics.exists_hilbertBasis {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (h : NetDynamics Ω R X) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (o : ι) (E : ι → ℝ), b o = Ω ∧ (∀ i, 0 ≤ E i) ∧
      (∀ i, E i = 0 ↔ i = o) ∧
      (∀ t : ℝ, 0 < t → Summable fun i ↦ Real.exp (-(t * E i))) ∧
      ∀ i, X (b i) = (Real.exp (-E i) : ℂ) • b i := by
  have hX := IsSelfAdjoint.of_nonneg h.nonneg
  have hT : extendedTraceNorm X ≠ ⊤ := by
    simpa [CFC.rpow_one X h.nonneg] using h.extendedTraceNorm_rpow_ne_top 1 one_pos
  obtain ⟨ι, b, o, y, ho, hy⟩ := exists_hilbertBasis_eigenvectors hX
    ((dense_span_eigenvectors_of_extendedTraceNorm X h.nonneg h.le_one h.injective hT).mono
      (Submodule.span_mono (by rintro ζ ⟨y, -, -, hζ⟩; exact ⟨y, hζ⟩)))
    h.norm_vacuum (y₀ := 1) (by simp [h.apply_vacuum])
  have hinner (A : H →L[ℂ] H) (i : ι) (z : ℝ) (hz : A (b i) = (z : ℂ) • b i) :
      (⟪b i, A (b i)⟫_ℂ).re = z := by
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hy0 (i : ι) : 0 < y i := by
    refine lt_of_le_of_ne ?_ fun h0 ↦ ?_
    · rw [← hinner X i _ (hy i)]
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp h.nonneg).re_inner_nonneg_right (b i)
    · have h1 := hy i
      rw [← h0, Complex.ofReal_zero, zero_smul] at h1
      exact b.orthonormal.ne_zero i (h.injective (h1.trans (map_zero X).symm))
  have hy1 (i : ι) : y i ≤ 1 := by
    rw [← sub_nonneg, ← hinner (1 - X) i (1 - y i) (by simp [hy, sub_smul])]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (sub_nonneg.mpr h.le_one)).re_inner_nonneg_right (b i)
  have hexp (i : ι) : Real.exp (-(-Real.log (y i))) = y i := by rw [neg_neg, Real.exp_log (hy0 i)]
  refine ⟨ι, b, o, fun i ↦ -Real.log (y i), ho,
    fun i ↦ neg_nonneg.mpr (Real.log_nonpos (hy0 i).le (hy1 i)), fun i ↦ ⟨fun hi ↦ ?_, ?_⟩,
    fun t ht ↦ ?_, fun i ↦ by rw [hexp, hy]⟩
  · have h1 : y i = 1 := by
      rw [← hexp i, show -Real.log (y i) = 0 from hi, neg_zero, Real.exp_zero]
    obtain ⟨z, hz⟩ := h.eq_smul_vacuum_of_apply_eq (b i) (by simp [hy, h1])
    by_contra hne
    have h2 : ⟪b i, b o⟫_ℂ = 0 := b.orthonormal.2 hne
    rw [ho, hz, inner_smul_left, inner_self_eq_norm_sq_to_K, h.norm_vacuum] at h2
    apply b.orthonormal.ne_zero i
    rw [hz, show z = 0 by simpa using h2, zero_smul]
  · rintro rfl
    have h1 := hy i
    rw [ho, h.apply_vacuum] at h1
    have h2 : (y i : ℂ) = 1 := by
      have hΩ : Ω ≠ 0 := norm_ne_zero_iff.mp (by simp [h.norm_vacuum])
      exact smul_left_injective ℂ hΩ (by simpa using h1.symm)
    simp [Complex.ofReal_eq_one.mp h2]
  · refine summable_of_extendedTraceNorm_ne_top b (h.extendedTraceNorm_rpow_ne_top t ht)
      (fun i ↦ (Real.exp_pos _).le) fun i ↦ ?_
    rw [ContinuousLinearMap.rpow_apply_of_apply_eq_smul_of_nonneg h.nonneg ht.le (hy i),
      Real.rpow_def_of_pos (hy0 i)]
    ring_nf

/-- The tensor product of two heats is a heat for the tensor product of the vacua and of the
rotations. `module: tensor-heat.main` -/
theorem NetDynamics.tensor {Ω : H} {Ω' : K} {R : ℝ → unitary (H →L[ℂ] H)}
    {S : ℝ → unitary (K →L[ℂ] K)} {T : ℝ → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} {X : H →L[ℂ] H}
    {Y : K →L[ℂ] K} (hX : NetDynamics Ω R X) (hY : NetDynamics Ω' S Y)
    (hT : ∀ x, (T x : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (R x : H →L[ℂ] H) (S x)) :
    NetDynamics (HilbertTensor.tmul Ω Ω') T (HilbertTensor.map X Y) := by
  obtain ⟨ι, b, o, E, ho, hE, hEo, hEs, hXb⟩ := hX.exists_hilbertBasis
  obtain ⟨κ, c, o', F, ho', hF, hFo, hFs, hYc⟩ := hY.exists_hilbertBasis
  choose W hW using fun t : ℝ ↦
    exists_unitary_apply_eq_smul (b.tensor c) fun p ↦ t * (E p.1 + F p.2)
  obtain ⟨Z, hZ, hdyn, -⟩ := exists_heat_of_hilbertBasis (b.tensor c) (o, o')
    (fun p ↦ E p.1 + F p.2) (fun p ↦ add_nonneg (hE _) (hF _))
    (fun p ↦ by rw [add_eq_zero_iff_of_nonneg (hE _) (hF _), hEo, hFo, Prod.ext_iff])
    (fun t ht ↦ by
      refine ((hEs t ht).mul_of_nonneg (hFs t ht) (fun _ ↦ (Real.exp_pos _).le)
        fun _ ↦ (Real.exp_pos _).le).congr fun p ↦ ?_
      rw [← Real.exp_add]
      ring_nf) W fun t p ↦ by simpa using hW t p
  have hZXY : Z = HilbertTensor.map X Y := (b.tensor c).ext_clm fun ⟨i, j⟩ ↦ by
    rw [hZ, HilbertBasis.tensor_apply, HilbertTensor.map_tmul, hXb, hYc]
    simp [smul_smul, neg_add_rev, Real.exp_add, mul_comm]
  rw [hZXY, HilbertBasis.tensor_apply, ho, ho'] at hdyn
  refine { hdyn with rotation_comp := fun x ↦ ?_ }
  rw [hT, ← HilbertTensor.map_comp, ← HilbertTensor.map_comp, hX.rotation_comp, hY.rotation_comp]

/-- The evolution of a tensor product of two heats is the tensor product of the evolutions.
`module: tensor-heat.evolution` -/
theorem NetDynamics.stripUnitary_map {Ω : H} {Ω' : K} {R : ℝ → unitary (H →L[ℂ] H)}
    {S : ℝ → unitary (K →L[ℂ] K)} {X : H →L[ℂ] H} {Y : K →L[ℂ] K} (hX : NetDynamics Ω R X)
    (hY : NetDynamics Ω' S Y) (t : ℝ) :
    stripUnitary (HilbertTensor.map X Y) t =
      HilbertTensor.map (stripUnitary X t) (stripUnitary Y t) := by
  obtain ⟨ι, b, -, E, -, -, -, -, hXb⟩ := hX.exists_hilbertBasis
  obtain ⟨κ, c, -, F, -, -, -, -, hYc⟩ := hY.exists_hilbertBasis
  have hXY := hX.tensor hY (T := fun x ↦ ⟨_, HilbertTensor.map_mem_unitary (R x).2 (S x).2⟩)
    fun _ ↦ rfl
  refine (b.tensor c).ext_clm fun ⟨i, j⟩ ↦ ?_
  have hZ : HilbertTensor.map X Y (HilbertTensor.tmul (b i) (c j)) =
      ((Real.exp (-E i) * Real.exp (-F j) : ℝ) : ℂ) • HilbertTensor.tmul (b i) (c j) := by
    rw [HilbertTensor.map_tmul, hXb, hYc]
    simp [smul_smul, mul_comm]
  rw [HilbertBasis.tensor_apply, HilbertTensor.map_tmul,
    stripUnitary_apply_of_apply_eq_smul _ hXY.nonneg hXY.le_one hXY.injective _ (by positivity) _
      hZ,
    stripUnitary_apply_of_apply_eq_smul _ hX.nonneg hX.le_one hX.injective _ (Real.exp_pos _) _
      (hXb i),
    stripUnitary_apply_of_apply_eq_smul _ hY.nonneg hY.le_one hY.injective _ (Real.exp_pos _) _
      (hYc j), ← Real.exp_add, Real.log_exp, Real.log_exp, Real.log_exp, map_smul, map_smul,
    smul_apply, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end CftAnyons
