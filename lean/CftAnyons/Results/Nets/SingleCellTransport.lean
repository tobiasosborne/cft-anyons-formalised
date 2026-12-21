/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism
import CftAnyons.ForMathlib.VonNeumannAlgebra
import CftAnyons.Results.Nets.NormalExtension
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Transport on one cell of a strongly additive circle net -/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace CircleNet

private theorem ofIoo_le_of_endpoints {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    (hca : c ≤ a) (hbd : b ≤ d) : ProperArc.ofIoo a b hab ≤ ProperArc.ofIoo c d hcd := by
  change (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo c d hcd
  simpa only [ProperArc.coe_ofIoo] using
    Set.image_mono (f := OnePoint.some) (Set.Ioo_subset_Ioo hca hbd)

private theorem centralizer_ofIoo_split (A : CircleNet H) (hSA : A.IsStronglyAdditive)
    {l x r : ℝ} (hlx : l < x) (hxr : x < r) :
    Set.centralizer (A.algebras (ProperArc.ofIoo l r (hlx.trans hxr)) : Set (H →L[ℂ] H)) =
      Set.centralizer (A.algebras (ProperArc.ofIoo l x hlx) : Set (H →L[ℂ] H)) ∩
      Set.centralizer (A.algebras (ProperArc.ofIoo x r hxr) : Set (H →L[ℂ] H)) := by
  rw [hSA _ _ _ (OnePoint.some x) ?_ ?_, Set.centralizer_centralizer_centralizer,
    Set.centralizer_union]
  · change OnePoint.some x ∈ (ProperArc.ofIoo l r (hlx.trans hxr) : Set (OnePoint ℝ))
    rw [ProperArc.coe_ofIoo]
    exact ⟨x, ⟨hlx, hxr⟩, rfl⟩
  · simp only [ProperArc.coe_ofIoo, ← Set.image_union,
      Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton hlx.le hxr.le,
      Set.image_sdiff OnePoint.coe_injective, Set.image_singleton]

private theorem localRep_norm_le {A : CircleNet H} {U : Set ProperArc}
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocallyNormalRep U ρ)
    {I : ProperArc} (hI : I ∈ U) {b : H →L[ℂ] H} (hb : b ∈ A.algebras I) :
    ‖ρ b‖ ≤ ‖b‖ := by
  let M := (A.algebras I).toStarSubalgebra
  let _ : CStarAlgebra M :=
    StarSubalgebra.cstarAlgebra M (h_closed := (A.algebras I).isClosed)
  let f : M →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun x ↦ ρ x
      map_one' := hρ.map_one
      map_zero' := by simpa using hρ.map_smul I hI 0 1 (one_mem _)
      map_add' := fun x y ↦ hρ.map_add I hI x x.property y y.property
      map_mul' := fun x y ↦ hρ.map_mul I hI x x.property y y.property
      commutes' := fun z ↦ by
        change ρ (z • 1) = algebraMap ℂ (H →L[ℂ] H) z
        rw [hρ.map_smul I hI z 1 (one_mem _), hρ.map_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ hρ.map_star I hI x x.property }
  exact NonUnitalStarAlgHom.norm_apply_le f (⟨b, hb⟩ : M)

/-- Transport off the enlarged cell implements the localised endomorphism in the pasted
representation by conjugation on the selected copy. `module: single-cell-transport.transport` -/
theorem singleCell_transport
    (A : CircleNet H) (hSA : A.IsStronglyAdditive)
    (ι : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K)) (lam : (H →L[ℂ] H) → (K →L[ℂ] K))
    (hlam : A.IsLocallyNormalRep {J | J.IsBounded} lam)
    (x₁ x₂ x₃ x₄ : ℝ) (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) (h₃₄ : x₃ < x₄)
    (hcore : ∀ a ∈ A.algebras (ProperArc.ofIoo x₂ x₃ h₂₃), lam a = ι a)
    (hmid₁ : ∀ a ∈ A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂),
      ∀ v ∈ (A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂)).commutant, Commute (lam a) (ι v))
    (hmid₂ : ∀ a ∈ A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄),
      ∀ v ∈ (A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄)).commutant, Commute (lam a) (ι v))
    (hout : ∀ (c d : ℝ) (hcd : c < d), Disjoint (Set.Ioo c d) (Set.Ioo x₁ x₄) →
      ∀ a ∈ A.algebras (ProperArc.ofIoo c d hcd), ∀ v : H →L[ℂ] H, Commute (lam a) (ι v))
    (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (hρ : A.IsLocalisedIn ρ (ProperArc.ofIoo x₂ x₃ h₂₃))
    (u : H →L[ℂ] H) (hu : u ∈ unitary (H →L[ℂ] H))
    (huK : ∀ a ∈ A.algebras (ProperArc.ofIoo x₁ (x₄) (h₁₂.trans (h₂₃.trans h₃₄))),
      u * ρ a * star u = a)
    (c d : ℝ) (hcd : c < d) (a : H →L[ℂ] H) (ha : a ∈ A.algebras (ProperArc.ofIoo c d hcd)) :
    ι (star u) * lam a * star (ι (star u)) = lam (ρ a) := by
  let C := ProperArc.ofIoo x₂ x₃ h₂₃
  let E := ProperArc.ofIoo x₁ x₄ (h₁₂.trans (h₂₃.trans h₃₄))
  have hCE : C ≤ E := ofIoo_le_of_endpoints h₁₂.le h₃₄.le
  let T : unitary (K →L[ℂ] K) := ⟨ι (star u), Unitary.map_mem ι (Unitary.star_mem hu)⟩
  let conj := Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) T
  have hTstar : star (T : K →L[ℂ] K) = ι u := by simp [T, ← map_star]
  have htransport (b : H →L[ℂ] H) (hb : b ∈ A.algebras E) :
      ρ b = star u * b * u := by
    have hl := congrArg (fun z ↦ star u * z * u) (huK b hb)
    calc
      ρ b = (star u * u) * ρ b * (star u * u) := by
        rw [Unitary.star_mul_self_of_mem hu, one_mul, mul_one]
      _ = star u * (u * ρ b * star u) * u := by simp only [mul_assoc]
      _ = star u * b * u := hl
  have hcoreEq : EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras C : Set (H →L[ℂ] H)) := by
    intro b hb
    have hρb := hρ.endo C hρ.bounded le_rfl b hb
    change (T : K →L[ℂ] K) * lam b * star (T : K →L[ℂ] K) = lam (ρ b)
    rw [hTstar, hcore b hb, hcore _ hρb, htransport b (A.algebras.monotone hCE hb)]
    change ι (star u) * ι b * ι u = ι (star u * b * u)
    simp only [map_mul]
  have hfixed {J : ProperArc} (hJ : J.IsBounded)
      (hd : Disjoint (J : Set (OnePoint ℝ)) C)
      (hcomm : ∀ b ∈ A.algebras J, Commute (lam b) (ι (star u))) :
      EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras J : Set (H →L[ℂ] H)) := by
    intro b hb
    change (T : K →L[ℂ] K) * lam b * star (T : K →L[ℂ] K) = lam (ρ b)
    rw [hρ.localised J hJ hd b hb]
    exact (commute_unitary_iff_star_right_conjugate T.property).mp (hcomm b hb).symm
  have hmidEq {J : ProperArc} (hJ : J.IsBounded) (hJE : J ≤ E)
      (hd : Disjoint (J : Set (OnePoint ℝ)) C)
      (hmid : ∀ b ∈ A.algebras J,
        ∀ v ∈ (A.algebras J).commutant, Commute (lam b) (ι v)) :
      EqOn (conj ∘ lam) (lam ∘ ρ) (A.algebras J : Set (H →L[ℂ] H)) := by
    refine hfixed hJ hd fun b hb ↦ hmid b hb _ ?_
    change star u ∈ ((A.algebras J).commutant : Set (H →L[ℂ] H))
    rw [VonNeumannAlgebra.coe_commutant, Set.mem_centralizer_iff]
    intro v hv
    have he := htransport v (A.algebras.monotone hJE hv)
    rw [hρ.localised J hJ hd v hv] at he
    exact ((commute_unitary_iff_star_right_conjugate (Unitary.star_mem hu)).mpr
      (by simpa only [star_star] using he.symm)).symm
  have ofIoo_disjoint {l r s t : ℝ} {hlr : l < r} {hst : s < t}
      (hd : Disjoint (Ioo l r) (Ioo s t)) :
      Disjoint (ProperArc.ofIoo l r hlr : Set (OnePoint ℝ)) (ProperArc.ofIoo s t hst) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
    exact Set.disjoint_image_of_injective OnePoint.coe_injective hd
  have disjointIoo {l r s t : ℝ} (hrs : r ≤ s) : Disjoint (Ioo l r) (Ioo s t) :=
    Set.disjoint_left.mpr fun _ hy hz ↦ (hy.2.trans_le hrs).not_gt hz.1
  have houtEq {l r : ℝ} (hlr : l < r) (hd : Disjoint (Ioo l r) (Ioo x₁ x₄)) :
      EqOn (conj ∘ lam) (lam ∘ ρ)
        (A.algebras (ProperArc.ofIoo l r hlr) : Set (H →L[ℂ] H)) :=
    hfixed (ProperArc.isBounded_ofIoo l r hlr)
      ((ofIoo_disjoint hd).mono_right hCE) fun b hb ↦ hout l r hlr hd b hb _
  let l := min c x₁ - 1
  let r := max d x₄ + 1
  have hlc : l < c := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  have hl₁ : l < x₁ := (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
  have hdr : d < r := (le_max_left _ _).trans_lt (lt_add_one _)
  have h₄r : x₄ < r := (le_max_right _ _).trans_lt (lt_add_one _)
  have h₃r := h₃₄.trans h₄r
  have h₂r := h₂₃.trans h₃r
  have h₁r := h₁₂.trans h₂r
  let G := ProperArc.ofIoo l r (hl₁.trans h₁r)
  have hG : G ∈ {J | J.IsBounded} := ProperArc.isBounded_ofIoo _ _ _
  have hCG : C ≤ G :=
    ofIoo_le_of_endpoints (hl₁.trans h₁₂).le h₃r.le
  let M := A.algebras G
  let S : Set (H →L[ℂ] H) :=
    (A.algebras (ProperArc.ofIoo l x₁ hl₁) : Set (H →L[ℂ] H)) ∪
    ((A.algebras (ProperArc.ofIoo x₁ x₂ h₁₂) : Set (H →L[ℂ] H)) ∪
    ((A.algebras C : Set (H →L[ℂ] H)) ∪
    ((A.algebras (ProperArc.ofIoo x₃ x₄ h₃₄) : Set (H →L[ℂ] H)) ∪
    (A.algebras (ProperArc.ofIoo x₄ r h₄r) : Set (H →L[ℂ] H)))))
  have hgen : Set.centralizer (Set.centralizer S) = (M : Set (H →L[ℂ] H)) := by
    have hsplit : Set.centralizer (M : Set (H →L[ℂ] H)) = Set.centralizer S := by
      simp only [M, G, S, C, Set.centralizer_union,
        centralizer_ofIoo_split A hSA hl₁ h₁r, centralizer_ofIoo_split A hSA h₁₂ h₂r,
        centralizer_ofIoo_split A hSA h₂₃ h₃r, centralizer_ofIoo_split A hSA h₃₄ h₄r]
    rw [← hsplit, M.centralizer_centralizer]
  have hS : EqOn (conj ∘ lam) (lam ∘ ρ) S := by
    have hleft := houtEq hl₁ (disjointIoo le_rfl)
    have hright := houtEq h₄r (disjointIoo le_rfl).symm
    have hmidLeft := hmidEq (ProperArc.isBounded_ofIoo _ _ h₁₂)
      (ofIoo_le_of_endpoints le_rfl (h₂₃.trans h₃₄).le)
      (ofIoo_disjoint (disjointIoo le_rfl)) hmid₁
    have hmidRight := hmidEq (ProperArc.isBounded_ofIoo _ _ h₃₄)
      (ofIoo_le_of_endpoints (h₁₂.trans h₂₃).le le_rfl)
      (ofIoo_disjoint (disjointIoo le_rfl).symm) hmid₂
    exact hleft.union (hmidLeft.union (hcoreEq.union (hmidRight.union hright)))
  have hρM : MapsTo ρ (M : Set (H →L[ℂ] H)) M := hρ.endo G hG hCG
  have hQ : IsNormalOn (M : Set (H →L[ℂ] H)) (lam ∘ ρ) :=
    (hlam.normal G hG).comp (hρ.rep.normal G hG)
      fun R ↦ ⟨R, fun b hb hbr ↦ ⟨hρM hb, (localRep_norm_le hρ.rep hG hb).trans hbr⟩⟩
  have hF : IsNormalOn (M : Set (H →L[ℂ] H)) (conj ∘ lam) :=
    (hlam.normal G hG).mul (T : K →L[ℂ] K) (star (T : K →L[ℂ] K))
  have hagree := CftAnyons.eqOn_of_eqOn_generating M (conj ∘ lam) (lam ∘ ρ) hF hQ
    (fun b hb e he ↦ by simp only [Function.comp_apply, hlam.map_add G hG b hb e he, map_add])
    (fun b hb e he ↦ by
      simp only [Function.comp_apply, hρ.rep.map_add G hG b hb e he,
        hlam.map_add G hG _ (hρM hb) _ (hρM he)])
    (fun z b hb ↦ by simp only [Function.comp_apply, hlam.map_smul G hG z b hb, map_smul])
    (fun z b hb ↦ by
      simp only [Function.comp_apply, hρ.rep.map_smul G hG z b hb,
        hlam.map_smul G hG z _ (hρM hb)])
    (fun b hb e he ↦ by simp only [Function.comp_apply, hlam.map_mul G hG b hb e he, map_mul])
    (fun b hb e he ↦ by
      simp only [Function.comp_apply, hρ.rep.map_mul G hG b hb e he,
        hlam.map_mul G hG _ (hρM hb) _ (hρM he)])
    (fun b hb ↦ by simp only [Function.comp_apply, hlam.map_star G hG b hb, map_star])
    (fun b hb ↦ by
      simp only [Function.comp_apply, hρ.rep.map_star G hG b hb, hlam.map_star G hG _ (hρM hb)])
    (by simp only [Function.comp_apply, hρ.rep.map_one, hlam.map_one, map_one])
    S (hgen ▸ Set.subset_centralizer_centralizer) hgen hS
  have haM : a ∈ M := A.algebras.monotone (ofIoo_le_of_endpoints hlc.le hdr.le) ha
  exact hagree haM

end CircleNet
end CftAnyons
