/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.EvenDuality
import CftAnyons.Results.Nets.MajoranaDuality.Contraction
import CftAnyons.Results.Nets.MajoranaDuality.WeakLimit
import CftAnyons.Results.Nets.MajoranaOneParticle
import CftAnyons.Results.Nets.SpinorMobius

/-!
# Haag duality of the even part of the real free fermion
-/

@[expose] public section

open Filter OnePoint Set
open scoped Topology

namespace CftAnyons

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The space of a proper arc is a standard subspace. -/
private theorem exists_standardSubspace_arc (I : ProperArc) :
    ∃ K : StandardSubspace (lp (fun _ : ℕ ↦ ℂ) 2),
      K.toClosedSubmodule = majoranaSpace (I : Set (OnePoint ℝ)) :=
  exists_standardSubspace_majoranaSpace (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty)
    I.property.2.2

/-- **Haag duality** of the even part of the real free fermion.
`module: majorana-duality.haag` -/
theorem isHaagDual_of_algebras_eq (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsHaagDual := by
  intro I
  obtain ⟨K, hK⟩ := exists_standardSubspace_arc I
  have h := evenAlgebra_commutant hc hj K
  rw [hK, majoranaSpace_arc_orthogonal] at h
  rw [hA, hA]
  exact h.symm

/-! ### Strong additivity -/

private theorem majoranaSpace_subset {S T : Set (OnePoint ℝ)} (h : S ⊆ T) :
    majoranaSpace S ≤ majoranaSpace T :=
  majoranaSpace_mono (by simp [sdiff_eq_empty.mpr h])

/-- The spaces of two proper arcs are not orthogonal for the complex inner product. -/
private theorem exists_inner_ne_zero (I J : ProperArc) :
    ∃ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∃ y ∈ majoranaSpace (J : Set (OnePoint ℝ)),
      (inner ℂ x y : ℂ) ≠ 0 := by
  by_contra! h
  obtain ⟨K, hK⟩ := exists_standardSubspace_arc I
  obtain ⟨L, hL⟩ := exists_standardSubspace_arc J
  have hzero : ∀ y ∈ majoranaSpace (J : Set (OnePoint ℝ)), y = 0 := fun y hy ↦ by
    refine K.dense_span.eq_zero_of_inner_right ℂ fun x hx ↦ ?_
    refine Submodule.mem_orthogonal_singleton_iff_inner_left.mp
      (Submodule.span_le.mpr (fun x hx ↦ ?_) hx : x ∈ (ℂ ∙ y)ᗮ)
    rw [hK] at hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h x hx y hy)
  have hsingle : (lp.single 2 0 1 : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := by
    refine L.dense_span.eq_zero_of_inner_right ℂ fun x hx ↦ ?_
    have : Submodule.span ℂ (L.toClosedSubmodule : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ≤ ⊥ := by
      rw [Submodule.span_le, hL]
      exact fun y hy ↦ hzero y hy
    rw [(Submodule.mem_bot ℂ).mp (this hx), inner_zero_left]
  have := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) hsingle
  simp at this

/-- If a point is removed from an arc, an operator that commutes with the even algebras of the two
remaining arcs commutes with the even algebra of the arc. -/
private theorem mem_evenAlgebra_commutant_of_cut (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {I I₁ I₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I)
    (hI : (I : Set (OnePoint ℝ)) \ {p} = (I₁ : Set (OnePoint ℝ)) ∪ I₂) {T : H →L[ℂ] H}
    (h₁ : T ∈ (evenAlgebra c j (majoranaSpace (I₁ : Set (OnePoint ℝ)))).commutant)
    (h₂ : T ∈ (evenAlgebra c j (majoranaSpace (I₂ : Set (OnePoint ℝ)))).commutant) :
    T ∈ (evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))).commutant := by
  obtain ⟨g, hg, hgU⟩ := exists_mobius_contraction hp hI
  obtain ⟨u, -, -, hu, -⟩ := exists_spinor_mobius
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := exists_inner_ne_zero I₁ I₂
  let v (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
    (u (g n) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) x
  have hinner (n x y) : inner ℂ (v n x) (v n y) = inner ℂ x y :=
    Unitary.inner_map_map (u (g n)) x y
  have hnorm (n x) : ‖v n x‖ ≤ ‖x‖ := (Unitary.norm_map (u (g n)) x).le
  -- The vectors `v n x` live on the image of the arc under `g n`.
  have hv {J : ProperArc} {x : lp (fun _ : ℕ ↦ ℂ) 2}
      (hx : x ∈ majoranaSpace (J : Set (OnePoint ℝ))) (n : ℕ) :
      v n x ∈ majoranaSpace (((g n : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • J :
        ProperArc) : Set (OnePoint ℝ)) := by
    rw [coe_mobius_smul_arc]
    exact (hu (g n) J x).mpr hx
  have hvJ {J : ProperArc} (hJ : ∀ n, (g n : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • J ≤ J)
      {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace (J : Set (OnePoint ℝ))) (n : ℕ) :
      v n x ∈ majoranaSpace (J : Set (OnePoint ℝ)) := majoranaSpace_subset (hJ n) (hv hx n)
  -- They tend weakly to zero, since the arcs shrink to a point outside of `J`.
  have hlim {J : ProperArc} (hJI : J ≤ I) (hpJ : p ∉ J)
      (hJ : ∀ n, (g n : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ) • J ≤ J)
      {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ∈ majoranaSpace (J : Set (OnePoint ℝ)))
      (k : lp (fun _ : ℕ ↦ ℂ) 2) : Tendsto (fun n ↦ (inner ℂ k (v n x)).re) atTop (𝓝 0) := by
    refine tendsto_re_inner_zero (hvJ hJ hx) (hnorm · x) (fun k hk ε hε ↦ ?_) k
    obtain ⟨L, hL, y, hy, hky⟩ := exists_mem_majoranaSpace_compactlyInside J hk hε
    refine ⟨y, hky, ?_⟩
    filter_upwards [hgU (L.compl : Set (OnePoint ℝ)) L.compl.isOpen (by
      rw [ProperArc.coe_compl, interior_compl]
      exact fun h ↦ hpJ (hL h))] with n hn
    have h := majoranaSpace_subset ((mobius_smul_mono _ hJI).trans hn) (hv hx n)
    rw [← majoranaSpace_arc_orthogonal] at h
    exact ClosedSubmodule.mem_orthogonal_iff_re.mp h y hy
  have hpI : p ∉ (I₁ : Set (OnePoint ℝ)) ∪ I₂ := fun h ↦ (hI.symm.subset h).2 rfl
  have hle : (I₁ : Set (OnePoint ℝ)) ∪ I₂ ⊆ I := hI.symm.subset.trans sdiff_subset
  have hunit {x : lp (fun _ : ℕ ↦ ℂ) 2} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hT := mem_evenAlgebra_union_commutant_of_tendsto (l := atTop) hc (hj.apply_mem_range hc)
    ((majoranaSpace (I₁ : Set (OnePoint ℝ))).smul_mem ‖x₁‖⁻¹ hx₁)
    ((majoranaSpace (I₂ : Set (OnePoint ℝ))).smul_mem ‖x₂‖⁻¹ hx₂)
    (hunit fun h ↦ hne (by rw [h, inner_zero_left]))
    (hunit fun h ↦ hne (by rw [h, inner_zero_right]))
    (hvJ (fun n ↦ (hg n).1) hx₁) (hvJ (fun n ↦ (hg n).2) hx₂) (hnorm · x₁) (hnorm · x₂) hne
    (tendsto_const_nhds.congr fun n ↦ (hinner n x₁ x₂).symm)
    (hlim (subset_union_left.trans hle) (fun h ↦ hpI (.inl h)) (fun n ↦ (hg n).1) hx₁)
    (hlim (subset_union_right.trans hle) (fun h ↦ hpI (.inr h)) (fun n ↦ (hg n).2) hx₂) h₁ h₂
  have hspan : majoranaSpace (I : Set (OnePoint ℝ)) ≤ (Submodule.span ℝ
      ((majoranaSpace (I₁ : Set (OnePoint ℝ)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∪
        majoranaSpace (I₂ : Set (OnePoint ℝ)))).closure := by
    refine (majoranaSpace_mono (T := I₁ ∪ I₂) ?_).trans ?_
    · rw [← hI, sdiff_sdiff_right_self]
      exact (finite_singleton p).subset inter_subset_right
    · rw [majoranaSpace_union I₁.measurableSet_turns]
      exact sup_le (fun x hx ↦ subset_closure (Submodule.subset_span (.inl hx)))
        fun x hx ↦ subset_closure (Submodule.subset_span (.inr hx))
  have hmono := evenAlgebra_mono hc j hspan
  rw [VonNeumannAlgebra.mem_commutant_iff] at hT ⊢
  exact fun a ha ↦ hT a (hmono ha)

/-- **Strong additivity** of the even part of the real free fermion.
`module: majorana-duality.additive` -/
theorem isStronglyAdditive_of_algebras_eq (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    A.IsStronglyAdditive := by
  intro I I₁ I₂ p hp hI
  have hle : (I₁ : Set (OnePoint ℝ)) ∪ I₂ ⊆ I := hI.symm.subset.trans sdiff_subset
  refine Subset.antisymm (fun a ha T hT ↦ ?_) ?_
  · have hT₁ (J : ProperArc) (hJ : (A.algebras J : Set (H →L[ℂ] H)) ⊆
        (A.algebras I₁ : Set (H →L[ℂ] H)) ∪ A.algebras I₂) : T ∈ (A.algebras J).commutant :=
      VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ hT b (hJ hb)
    have h₁ := hT₁ I₁ subset_union_left
    have h₂ := hT₁ I₂ subset_union_right
    rw [hA] at h₁ h₂
    have := mem_evenAlgebra_commutant_of_cut hc hj hp hI h₁ h₂
    rw [← hA, VonNeumannAlgebra.mem_commutant_iff] at this
    exact (this a ha).symm
  · rw [← (A.algebras I).centralizer_centralizer]
    exact centralizer_subset (centralizer_subset (union_subset
      (A.algebras.monotone (subset_union_left.trans hle))
      (A.algebras.monotone (subset_union_right.trans hle))))

/-! ### The dual algebra of two arcs -/

/-- Let `M` be an arc in the finite chart. An operator that commutes with the even algebras of all
bounded arcs in `M` commutes with the even algebra of `M`. -/
private theorem mem_evenAlgebra_commutant_of_bounded (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {M : ProperArc} {S : Set ℝ} (hS : S.OrdConnected)
    (hM : (M : Set (OnePoint ℝ)) = (↑) '' S) {T : H →L[ℂ] H}
    (hT : ∀ K : ProperArc, K.IsBounded → K ≤ M →
      T ∈ (evenAlgebra c j (majoranaSpace (K : Set (OnePoint ℝ)))).commutant) :
    T ∈ (evenAlgebra c j (majoranaSpace (M : Set (OnePoint ℝ)))).commutant := by
  let W : Set (lp (fun _ : ℕ ↦ ℂ) 2) :=
    {x | ∃ J : ProperArc, J.CompactlyInside M ∧ x ∈ majoranaSpace (J : Set (OnePoint ℝ))}
  -- An arc compactly inside `M` is a bounded interval with both ends in `S`.
  have hends {J : ProperArc} (hJ : J.CompactlyInside M) : ∃ a b : ℝ, a ∈ S ∧ b ∈ S ∧ a < b ∧
      (J : Set (OnePoint ℝ)) = (↑) '' Ioo a b := by
    have hJb : J.IsBounded := fun h ↦ by simpa [hM] using hJ h
    obtain ⟨a, b, hab, rfl⟩ := hJb.eq_ofIoo
    rw [ProperArc.CompactlyInside, hM, ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo hab,
      image_subset_image_iff OnePoint.coe_injective] at hJ
    exact ⟨a, b, hJ (left_mem_Icc.mpr hab.le), hJ (right_mem_Icc.mpr hab.le), hab,
      ProperArc.coe_ofIoo a b hab⟩
  have hW : T ∈ (evenAlgebra c j W).commutant := by
    refine (mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc) W T).mpr ?_
    rintro f ⟨J, hJ, hf⟩ g ⟨J', hJ', hg⟩
    obtain ⟨a, b, ha, hb, hab, hJab⟩ := hends hJ
    obtain ⟨a', b', ha', hb', hab', hJab'⟩ := hends hJ'
    have hlt : min a a' < max b b' := (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _))
    have hK : ProperArc.ofIoo _ _ hlt ≤ M := by
      change (ProperArc.ofIoo _ _ hlt : Set (OnePoint ℝ)) ⊆ M
      rw [ProperArc.coe_ofIoo, hM]
      refine image_mono (Ioo_subset_Icc_self.trans (hS.out ?_ ?_))
      · exact (min_choice a a').elim (fun h ↦ h.symm ▸ ha) fun h ↦ h.symm ▸ ha'
      · exact (max_choice b b').elim (fun h ↦ h.symm ▸ hb) fun h ↦ h.symm ▸ hb'
    refine (mem_evenAlgebra_commutant_iff hc (hj.apply_mem_range hc) _ T).mp
      (hT _ (ProperArc.isBounded_ofIoo _ _ hlt) hK) f (majoranaSpace_subset ?_ hf) g
      (majoranaSpace_subset ?_ hg)
    · rw [hJab, ProperArc.coe_ofIoo]
      exact image_mono (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _))
    · rw [hJab', ProperArc.coe_ofIoo]
      exact image_mono (Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _))
  have hmono : evenAlgebra c j (majoranaSpace (M : Set (OnePoint ℝ))) ≤ evenAlgebra c j W := by
    refine evenAlgebra_mono hc j fun x hx ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨J, hJ, y, hy, hxy⟩ := exists_mem_majoranaSpace_compactlyInside M hx hε
    exact ⟨y, Submodule.subset_span ⟨J, hJ, hy⟩, by rwa [dist_eq_norm]⟩
  rw [VonNeumannAlgebra.mem_commutant_iff] at hW ⊢
  exact fun a ha ↦ hW a (hmono ha)

/-- The complement of two bounded intervals of the real line consists of the interval between them
and the complement of their convex hull. -/
private theorem compl_closure_union {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h : b₁ < a₂) (h₂ : a₂ < b₂) :
    (closure ((ProperArc.ofIoo a₁ b₁ h₁ : Set (OnePoint ℝ)) ∪ ProperArc.ofIoo a₂ b₂ h₂))ᶜ =
      (ProperArc.ofIoo b₁ a₂ h : Set (OnePoint ℝ)) ∪
        (ProperArc.ofIoo a₁ b₂ (h₁.trans (h.trans h₂))).compl := by
  rw [closure_union, ProperArc.coe_compl, interior_compl]
  simp only [ProperArc.coe_ofIoo]
  rw [ProperArc.closure_image_coe_Ioo h₁, ProperArc.closure_image_coe_Ioo h₂,
    ProperArc.closure_image_coe_Ioo (h₁.trans (h.trans h₂))]
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe x =>
    simp only [mem_compl_iff, mem_union, OnePoint.coe_injective.mem_set_image, mem_Icc, mem_Ioo]
    grind

/-- The dual algebra of two bounded arcs, for the left arc first. -/
private theorem exists_gaps_twoArcDual_of_lt (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h : b₁ < a₂) (h₂ : a₂ < b₂) :
    ∃ I₃ I₄ : ProperArc, I₃.IsBounded ∧
      (closure ((ProperArc.ofIoo a₁ b₁ h₁ : Set (OnePoint ℝ)) ∪ ProperArc.ofIoo a₂ b₂ h₂))ᶜ =
        (I₃ : Set (OnePoint ℝ)) ∪ I₄ ∧
      Disjoint (closure (I₃ : Set (OnePoint ℝ))) (closure (I₄ : Set (OnePoint ℝ))) ∧
      ∀ x, x ∈ A.twoArcDual (.ofIoo a₁ b₁ h₁) (.ofIoo a₂ b₂ h₂) ↔
        (∀ a ∈ A.algebras I₃, Commute a x) ∧ ∀ a ∈ A.algebras I₄, Commute a x := by
  have h₀ : a₁ < b₂ := h₁.trans (h.trans h₂)
  have hgap := compl_closure_union h₁ h h₂
  have hdisj : Disjoint (closure (ProperArc.ofIoo b₁ a₂ h : Set (OnePoint ℝ)))
      (closure ((ProperArc.ofIoo a₁ b₂ h₀).compl : Set (OnePoint ℝ))) := by
    refine disjoint_compl_right.mono (?_ : _ ⊆ (ProperArc.ofIoo a₁ b₂ h₀ : Set (OnePoint ℝ)))
      (closure_minimal (ProperArc.disjoint_compl _).subset_compl_left
        (ProperArc.isOpen _).isClosed_compl)
    rw [ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo h, ProperArc.coe_ofIoo]
    exact image_mono (Icc_subset_Ioo h₁ h₂)
  -- An arc misses the two arcs if and only if it lies in one of the gaps.
  have hmiss (K : ProperArc) : (Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a₁ b₁ h₁) ∧
      Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a₂ b₂ h₂)) ↔
        K ≤ ProperArc.ofIoo b₁ a₂ h ∨ K ≤ (ProperArc.ofIoo a₁ b₂ h₀).compl := by
    rw [← disjoint_union_right]
    constructor
    · intro hK
      have hsub := (hK.closure_right K.isOpen).subset_compl_right
      rw [hgap] at hsub
      exact K.isConnected.isPreconnected.subset_or_subset (ProperArc.isOpen _) (ProperArc.isOpen _)
        (hdisj.mono subset_closure subset_closure) hsub
    · intro hK
      have hsub : (K : Set (OnePoint ℝ)) ⊆ (ProperArc.ofIoo b₁ a₂ h : Set (OnePoint ℝ)) ∪
          (ProperArc.ofIoo a₁ b₂ h₀).compl :=
        hK.elim (subset_union_of_subset_left · _) (subset_union_of_subset_right · _)
      rw [← hgap] at hsub
      exact (disjoint_compl_left.mono_left hsub).mono_right subset_closure
  refine ⟨.ofIoo b₁ a₂ h, (ProperArc.ofIoo a₁ b₂ h₀).compl, ProperArc.isBounded_ofIoo _ _ h, hgap,
    hdisj, fun x ↦ ?_⟩
  rw [CircleNet.mem_twoArcDual_iff]
  constructor
  · intro hx
    refine ⟨hx _ (ProperArc.isBounded_ofIoo _ _ h) ((hmiss _).mpr (.inl le_rfl)).1
      ((hmiss _).mpr (.inl le_rfl)).2, ?_⟩
    have hcut := coe_compl_ofIoo_diff_infty a₁ b₂ h₀
    rw [← coe_compl_mobiusTranslate_smul_positiveHalfLine,
      ← coe_mobiusTranslate_smul_positiveHalfLine] at hcut
    have hsub := hcut.symm.subset.trans sdiff_subset
    have hray {M : ProperArc} {S : Set ℝ} (hS : S.OrdConnected)
        (hM : (M : Set (OnePoint ℝ)) = (↑) '' S) (hMI : M ≤ (ProperArc.ofIoo a₁ b₂ h₀).compl) :
        x ∈ (evenAlgebra c j (majoranaSpace (M : Set (OnePoint ℝ)))).commutant := by
      refine mem_evenAlgebra_commutant_of_bounded hc hj hS hM fun K hK hKM ↦ ?_
      have hKm := (hmiss K).mpr (.inr (hKM.trans hMI))
      rw [← hA]
      exact VonNeumannAlgebra.mem_commutant_iff.mpr (hx K hK hKm.1 hKm.2)
    have := mem_evenAlgebra_commutant_of_cut hc hj (infty_mem_compl_ofIoo a₁ b₂ h₀) hcut
      (hray ordConnected_Iio (coe_compl_mobiusTranslate_smul_positiveHalfLine a₁)
        (subset_union_left.trans hsub))
      (hray ordConnected_Ioi (coe_mobiusTranslate_smul_positiveHalfLine b₂)
        (subset_union_right.trans hsub))
    rw [← hA] at this
    exact VonNeumannAlgebra.mem_commutant_iff.mp this
  · rintro ⟨hx₃, hx₄⟩ K - hK₁ hK₂ a ha
    rcases (hmiss K).mp ⟨hK₁, hK₂⟩ with hK | hK
    · exact hx₃ a (A.algebras.monotone hK ha)
    · exact hx₄ a (A.algebras.monotone hK ha)

/-- **The dual algebra of two arcs**: the complement of two bounded arcs with disjoint closures
consists of two arcs with disjoint closures, and the dual algebra is the commutant of the algebras
of these two arcs. `module: majorana-duality.two_arcs` -/
theorem exists_gaps_twoArcDual (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ I₃ I₄ : ProperArc, I₃.IsBounded ∧
      (closure ((I₁ : Set (OnePoint ℝ)) ∪ I₂))ᶜ = (I₃ : Set (OnePoint ℝ)) ∪ I₄ ∧
      Disjoint (closure (I₃ : Set (OnePoint ℝ))) (closure (I₄ : Set (OnePoint ℝ))) ∧
      ∀ x, x ∈ A.twoArcDual I₁ I₂ ↔
        (∀ a ∈ A.algebras I₃, Commute a x) ∧ ∀ a ∈ A.algebras I₄, Commute a x := by
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := h₁.eq_ofIoo
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := h₂.eq_ofIoo
  have hlt : b₁ < a₂ ∨ b₂ < a₁ := by
    by_contra! hle
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo hab₁,
      ProperArc.closure_image_coe_Ioo hab₂, disjoint_image_iff OnePoint.coe_injective] at h
    exact disjoint_left.mp h
      (⟨le_max_left _ _, max_le hab₁.le hle.1⟩ : max a₁ a₂ ∈ Icc a₁ b₁)
      ⟨le_max_right _ _, max_le hle.2 hab₂.le⟩
  rcases hlt with hlt | hlt
  · exact exists_gaps_twoArcDual_of_lt hc hj hA hab₁ hlt hab₂
  · obtain ⟨I₃, I₄, hI₃, hgap, hdisj, hx⟩ :=
      exists_gaps_twoArcDual_of_lt hc hj hA hab₂ hlt hab₁
    refine ⟨I₃, I₄, hI₃, by rw [union_comm, hgap], hdisj, fun x ↦ Iff.trans ?_ (hx x)⟩
    simp only [CircleNet.mem_twoArcDual_iff]
    exact forall₂_congr fun _ _ ↦ ⟨fun h h₁ h₂ ↦ h h₂ h₁, fun h h₁ h₂ ↦ h h₂ h₁⟩

end CftAnyons
