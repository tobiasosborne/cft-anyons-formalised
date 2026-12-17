/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DGamma
public import CftAnyons.ForMathlib.ExteriorPowerMap
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The filled band and its transfer -/

@[expose] public noncomputable section

open exteriorPower Function Module Module.End Set.powersetCard
open scoped InnerProductSpace

namespace CftAnyons.Modes

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem sum_lt_sum_of_band {ι : Type*} {I J : Finset ι}
    (l : ι → ℝ) (hc : I.card = J.card) (hne : I ≠ J)
    (hl : ∀ i ∈ I, ∀ j ∉ I, l i < l j) :
    ∑ i ∈ I, l i < ∑ j ∈ J, l j := by
  classical
  have hn : (I \ J).Nonempty := by
    refine Finset.sdiff_nonempty.mpr fun h ↦ hne ?_
    exact Finset.eq_of_subset_of_card_le h hc.ge
  have hcard := Finset.card_sdiff_comm (s := I) (t := J) hc
  have hm : (J \ I).Nonempty := Finset.card_pos.mp (by rw [← hcard]; exact Finset.card_pos.mpr hn)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (I \ J) l hn
  have h₁ : ∑ j ∈ I \ J, l j ≤ ∑ _j ∈ I \ J, l i :=
    Finset.sum_le_sum hmax
  have h₂ : ∑ _j ∈ J \ I, l i < ∑ j ∈ J \ I, l j :=
    Finset.sum_lt_sum_of_nonempty hm fun j hj ↦ hl i (Finset.mem_sdiff.mp hi).1 j
      (Finset.mem_sdiff.mp hj).2
  simp only [Finset.sum_const, hcard] at h₁ h₂
  have hh := h₁.trans_lt h₂
  rw [← sub_pos, ← Finset.sum_sdiff_sub_sum_sdiff]
  exact sub_pos.mpr hh

private theorem coord_apply_of_diagonal {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) (L : V →ₗ[ℂ] V) (l : ι → ℂ) (h : ∀ i, L (b i) = l i • b i)
    (x : V) (i : ι) : b.coord i (L x) = l i * b.coord i x := by
  classical
  have he : b.coord i ∘ₗ L = l i • b.coord i := by
    refine b.ext fun j ↦ ?_
    simp only [LinearMap.comp_apply, h, map_smul, smul_eq_mul, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, LinearMap.smul_apply]
    split_ifs with hji
    · simp [hji]
    · simp
  exact LinearMap.congr_fun he x

private theorem card_tail {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n - r ≤ i.val).card = r := by
  by_cases h : r = 0
  · subst r
    simp [show ∀ i : Fin n, ¬n ≤ i.val from fun i ↦ i.isLt.not_ge]
  have hi : n - r < n := by omega
  have heq : (Finset.univ.filter fun i : Fin n ↦ n - r ≤ i.val) = Finset.Ici ⟨n - r, hi⟩ := by
    ext i
    simp [Fin.le_def]
  rw [heq, Fin.card_Ici]
  exact Nat.sub_sub_self hr

private theorem starProjection_span_basis (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E)
    (I : Finset (Fin (finrank ℂ E))) (i : Fin (finrank ℂ E)) :
    (Submodule.span ℂ (b '' (I : Set (Fin (finrank ℂ E))))).starProjection (b i) =
      (if i ∈ I then (1 : ℂ) else 0) • b i := by
  let U := Submodule.span ℂ (b '' (I : Set (Fin (finrank ℂ E))))
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi, one_smul]
    exact U.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rw [ite_eq_right hi, zero_smul, Submodule.starProjection_apply_eq_zero_iff]
    rw [U.mem_orthogonal']
    have hker : U ≤ LinearMap.ker (innerₛₗ ℂ (b i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply,
        orthonormal_iff_ite.mp b.orthonormal]
      have hne : i ≠ j := fun he ↦ hi (he.symm ▸ hj)
      rw [ite_eq_right hne]
    exact fun y hy ↦ hker hy

private theorem ground_of_basis (h : E →ₗ[ℂ] E)
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E)
    (l : Fin (finrank ℂ E) → ℝ) (hb : ∀ i, h (b i) = (l i : ℂ) • b i)
    (r : ℕ) (I : Set.powersetCard (Fin (finrank ℂ E)) r)
    (hsep : ∀ i ∈ I.1, ∀ j ∉ I.1, l i < l j)
    (U : Submodule ℂ E) (hU : U = Submodule.span ℂ (b '' (I.1 : Set _))) :
    let τ := LinearMap.trace ℂ E (h ∘ₗ U.starProjection.toLinearMap)
    τ = (τ.re : ℂ) ∧ IsLeast {t : ℝ | HasEigenvalue (dGamma r h) (t : ℂ)} τ.re ∧
      eigenspace (dGamma r h) τ = (exteriorPower.map r U.subtype).range ∧
      finrank ℂ (eigenspace (dGamma r h) τ) = 1 := by
  subst U
  intro τ
  let U := Submodule.span ℂ (b '' (I.1 : Set (Fin (finrank ℂ E))))
  let A : Module.End ℂ (⋀[ℂ]^r E) := dGamma r h
  let w := b.toBasis.exteriorPower r
  let μ (J : Set.powersetCard (Fin (finrank ℂ E)) r) := ∑ i ∈ J.1, l i
  have hμ (J) : A (w J) = (μ J : ℂ) • w J := by
    simp only [w, exteriorPower.coe_basis, b.coe_toBasis, ιMulti_family, A]
    have hJ : ∑ i ∈ J.1, l i = ∑ i, l (ofFinEmbEquiv.symm J i) := by
      conv_lhs => rw [← J.1.map_orderEmbOfFin_univ J.2, Finset.sum_map]
      rfl
    change dGamma r h _ = ((∑ i ∈ J.1, l i : ℝ) : ℂ) • _
    rw [hJ, Complex.ofReal_sum]
    exact dGamma_ιMulti_of_smul (fun i ↦ hb (ofFinEmbEquiv.symm J i))
  have hmin (J) (hJ : J ≠ I) : μ I < μ J :=
    sum_lt_sum_of_band l (I.2.trans J.2.symm) (Subtype.coe_injective.ne hJ.symm) hsep
  have ht : τ = (μ I : ℂ) := by
    rw [show τ = LinearMap.trace ℂ E (h ∘ₗ U.starProjection.toLinearMap) from rfl,
      LinearMap.trace_eq_sum_inner _ b, Complex.ofReal_sum]
    have hI : Finset.univ.filter (fun i ↦ i ∈ I.1) = I.1 := by ext i; simp
    rw [← hI, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, starProjection_span_basis b I.1 i]
    by_cases hi : i ∈ I.1
    · rw [ite_eq_left hi, one_smul, hb, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.norm_eq_one, ite_eq_left hi]
      simp
    · simp [hi]
  have he (z : ℂ) (x : ⋀[ℂ]^r E) (hx : x ∈ A.eigenspace z) (J) :
      ((μ J : ℂ) - z) * w.coord J x = 0 := by
    rw [mem_eigenspace_iff] at hx
    have hc := coord_apply_of_diagonal w A (fun K ↦ (μ K : ℂ)) hμ x J
    rw [hx, map_smul, smul_eq_mul] at hc
    rw [sub_mul, ← hc, sub_self]
  have hleast : IsLeast {t : ℝ | A.HasEigenvalue (t : ℂ)} (μ I) := by
    refine ⟨hasEigenvalue_of_hasEigenvector
      (hasEigenvector_iff.mpr ⟨mem_eigenspace_iff.mpr (hμ I), w.ne_zero I⟩), ?_⟩
    intro z hz
    obtain ⟨x, hx⟩ := (show A.HasEigenvalue (z : ℂ) from hz).exists_hasEigenvector
    have hxe := hasEigenvector_iff.mp hx
    have hcoord : ∃ J, w.coord J x ≠ 0 := by
      by_contra! h
      exact hxe.2 (w.ext_elem (by simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply]
        using h))
    obtain ⟨J, hJ⟩ := hcoord
    have hz' := sub_eq_zero.mp ((mul_eq_zero.mp (he z x hxe.1 J)).resolve_right hJ)
    have hzμ := Complex.ofReal_injective hz'
    change μ I ≤ z
    rw [← hzμ]
    by_cases hJI : J = I
    · simp [hJI]
    · exact (hmin J hJI).le
  have hw : A.eigenspace (μ I : ℂ) = ℂ ∙ w I := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_span_singleton]
      refine ⟨w.coord I x, ?_⟩
      rw [← w.sum_repr x, Finset.sum_eq_single I]
      · simp
      · intro J _ hJ
        have hn : (μ J : ℂ) - (μ I : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (hmin J hJ).ne')
        have hc := (mul_eq_zero.mp (he _ x hx J)).resolve_left hn
        rw [← Basis.coord_apply, hc, zero_smul]
      · simp
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr (hμ I)))
  have hp : (exteriorPower.map r U.starProjection.toLinearMap) =
      (w.coord I).smulRight (w I) := by
    apply w.ext
    intro J
    have hmap : exteriorPower.map r U.starProjection.toLinearMap (w J) =
        (∏ i ∈ J.1, if i ∈ I.1 then (1 : ℂ) else 0) • w J := by
      simpa only [w, exteriorPower.coe_basis, b.coe_toBasis] using
        map_ιMulti_family_of_smul (A := U.starProjection.toLinearMap)
          (fun i ↦ starProjection_span_basis b I.1 i) J
    rw [hmap]
    by_cases hJI : J = I
    · subst J
      simp [Finset.prod_eq_one]
    · have hnot : ¬J.1 ⊆ I.1 :=
        fun h ↦ hJI (Subtype.ext (Finset.eq_of_subset_of_card_le h (I.2.trans J.2.symm).le))
      obtain ⟨j, hj, hj'⟩ := Finset.not_subset.mp hnot
      rw [Finset.prod_eq_zero hj (ite_eq_right hj'), zero_smul]
      simp [hJI]
  have hrange : (exteriorPower.map r U.subtype).range = ℂ ∙ w I := by
    have hs : Surjective U.orthogonalProjectionOnto.toLinearMap := by
      intro v
      exact ⟨v, U.orthogonalProjectionOnto_mem_subspace_eq_self v⟩
    have hr := LinearMap.range_comp_of_range_eq_top (exteriorPower.map r U.subtype)
      (LinearMap.range_eq_top.mpr (map_surjective (n := r) hs))
    rw [← map_comp] at hr
    change (exteriorPower.map r U.starProjection.toLinearMap).range = _ at hr
    rw [hp, LinearMap.range_smulRight_apply] at hr
    · exact hr.symm
    · intro hzero
      have hh := LinearMap.congr_fun hzero (w I)
      simp at hh
  rw [ht, Complex.ofReal_re, hw, hrange, finrank_span_singleton (w.ne_zero I)]
  exact ⟨rfl, hleast, rfl, rfl⟩

/-- For a gapped lowest band, the least eigenvalue on the filled exterior power is
the trace of the Hamiltonian times the band projection. Its eigenspace is the
one-dimensional image of the top exterior power of the band. Eigenvalues of the
one-body operator are indexed in decreasing order, with multiplicity.
`module: band-transfer.filled_band` -/
theorem dGamma_ground_eq_wedge_band (h : E →ₗ[ℂ] E) (hh : h.IsSymmetric)
    (r : ℕ) (hr : r ≤ finrank ℂ E)
    (hgap : ∀ (hr₀ : 0 < r) (hr₁ : r < finrank ℂ E),
      hh.eigenvalues rfl ⟨finrank ℂ E - r, by omega⟩ <
        hh.eigenvalues rfl ⟨finrank ℂ E - r - 1, by omega⟩) :
    let U := Submodule.span ℂ
      (hh.eigenvectorBasis rfl '' {i | finrank ℂ E - r ≤ i.val})
    let τ := LinearMap.trace ℂ E (h ∘ₗ U.starProjection.toLinearMap)
    τ = (τ.re : ℂ) ∧ IsLeast {t : ℝ | HasEigenvalue (dGamma r h) (t : ℂ)} τ.re ∧
      eigenspace (dGamma r h) τ = (exteriorPower.map r U.subtype).range ∧
      finrank ℂ (eigenspace (dGamma r h) τ) = 1 := by
  let I := ofCard (card_tail hr)
  have hsep (i) (hi : i ∈ I.1) (j) (hj : j ∉ I.1) :
      hh.eigenvalues rfl i < hh.eigenvalues rfl j := by
    have hi' : finrank ℂ E - r ≤ i.val := (Finset.mem_filter.mp hi).2
    have hj' : j.val < finrank ℂ E - r :=
      lt_of_not_ge (fun hj' ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩))
    have hr₀ : 0 < r := by have := i.isLt; omega
    have hr₁ : r < finrank ℂ E := by omega
    exact (hh.eigenvalues_antitone rfl (show (⟨finrank ℂ E - r, by omega⟩ : Fin _) ≤ i
      from hi')).trans_lt ((hgap hr₀ hr₁).trans_le
        (hh.eigenvalues_antitone rfl (show j ≤ (⟨finrank ℂ E - r - 1, by omega⟩ : Fin _)
          from Fin.le_def.mpr (show j.val ≤ finrank ℂ E - r - 1 by omega))))
  have he : (I.1 : Set (Fin (finrank ℂ E))) = {i | finrank ℂ E - r ≤ i.val} := by
    ext i
    change i ∈ Finset.univ.filter _ ↔ _
    simp
  have hspan : Submodule.span ℂ (hh.eigenvectorBasis rfl '' (I.1 : Set _)) =
      Submodule.span ℂ (hh.eigenvectorBasis rfl '' {i | finrank ℂ E - r ≤ i.val}) := by rw [he]
  intro U
  exact ground_of_basis h (hh.eigenvectorBasis rfl) (hh.eigenvalues rfl)
    (hh.apply_eigenvectorBasis rfl) r I hsep U hspan.symm

/-- An isometry matching the two gapped bands carries the source ground space onto the
target ground space under the exterior power of the isometry. `module: band-transfer.transfer` -/
theorem extMap_ground_eq_ground (hN : E →ₗ[ℂ] E) (hM : F →ₗ[ℂ] F)
    (hNsym : hN.IsSymmetric) (hMsym : hM.IsSymmetric)
    (r : ℕ) (hrN : r ≤ finrank ℂ E) (hrM : r ≤ finrank ℂ F)
    (hNgap : ∀ (hr₀ : 0 < r) (hr₁ : r < finrank ℂ E),
      hNsym.eigenvalues rfl ⟨finrank ℂ E - r, by omega⟩ <
        hNsym.eigenvalues rfl ⟨finrank ℂ E - r - 1, by omega⟩)
    (hMgap : ∀ (hr₀ : 0 < r) (hr₁ : r < finrank ℂ F),
      hMsym.eigenvalues rfl ⟨finrank ℂ F - r, by omega⟩ <
        hMsym.eigenvalues rfl ⟨finrank ℂ F - r - 1, by omega⟩)
    (S : E →ₗᵢ[ℂ] F) :
    let U := Submodule.span ℂ
      (hNsym.eigenvectorBasis rfl '' {i | finrank ℂ E - r ≤ i.val})
    let V := Submodule.span ℂ
      (hMsym.eigenvectorBasis rfl '' {i | finrank ℂ F - r ≤ i.val})
    let τN := LinearMap.trace ℂ E (hN ∘ₗ U.starProjection.toLinearMap)
    let τM := LinearMap.trace ℂ F (hM ∘ₗ V.starProjection.toLinearMap)
    U.map S.toLinearMap = V →
      (eigenspace (dGamma r hN) τN).map (exteriorPower.map r S.toLinearMap) =
        eigenspace (dGamma r hM) τM := by
  intro U V τN τM hS
  have hN' : eigenspace (dGamma r hN) τN = (exteriorPower.map r U.subtype).range :=
    (dGamma_ground_eq_wedge_band hN hNsym r hrN hNgap).2.2.1
  have hM' : eigenspace (dGamma r hM) τM = (exteriorPower.map r V.subtype).range :=
    (dGamma_ground_eq_wedge_band hM hMsym r hrM hMgap).2.2.1
  let T := S.toLinearMap.restrict (p := U) (q := V) (fun u hu ↦ hS ▸ Submodule.mem_map_of_mem hu)
  have hT : Surjective T := by
    intro v
    have hv : (v : F) ∈ U.map S.toLinearMap := hS.symm ▸ v.2
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp hv
    exact ⟨⟨u, hu⟩, Subtype.ext he⟩
  have he : S.toLinearMap ∘ₗ U.subtype = V.subtype ∘ₗ T := rfl
  rw [hN', hM', ← LinearMap.range_comp, ← map_comp, he, map_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (map_surjective (n := r) hT))

end CftAnyons.Modes
