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

end CftAnyons
