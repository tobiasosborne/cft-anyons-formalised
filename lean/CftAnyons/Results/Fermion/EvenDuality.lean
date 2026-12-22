/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.Results.Fermion.AlternatingStandardSubspace
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# Duality of the even algebras of a standard subspace

Let `(c, Ω)` be a Fock representation of `h` on `F` with creation operators `a*(f)`.
-/

@[expose] public section

open Complex ContinuousLinearMap ClosedSubmodule Submodule

namespace CftAnyons

variable {h F H : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The words `a*(s₁) ⋯ a*(sₘ) Ω` of length `m` in the creation operators of elements of `S`. -/
private def creationWords (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (S : Set h) : ℕ → Set F
  | 0 => {Ω}
  | m + 1 => {v | ∃ s ∈ S, ∃ u ∈ creationWords c Ω S m, fieldCreation c s u = v}

/-! ### Degree induction -/

section degree

variable [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)

omit [CompleteSpace F] in
private theorem creationWords_mono {S S' : Set h} (hS : S ⊆ S') (m : ℕ) :
    creationWords c Ω S m ⊆ creationWords c Ω S' m := by
  induction m with
  | zero => exact subset_rfl
  | succ m ih =>
    rintro _ ⟨s, hs, u, hu, rfl⟩
    exact ⟨s, hS hs, u, ih hu, rfl⟩

include hc

/-- If the inner products `⟪f, s⟫`, `s ∈ S`, are scalars in `𝕜`, then `a(f)` maps the `𝕜`-span of
the words of length `m + 1` into the `𝕜`-span of the words of length `m`. -/
private theorem fieldAnnihilation_mem_span_creationWords {𝕜 : Type*} [Ring 𝕜] [Module 𝕜 F]
    [LinearMap.CompatibleSMul F F 𝕜 ℂ] {S : Set h} {f : h}
    (hf : ∀ s ∈ S, ∀ u : F, ∃ r : 𝕜, (inner ℂ f s : ℂ) • u = r • u) (m : ℕ) :
    ∀ u ∈ span 𝕜 (creationWords c Ω S (m + 1)),
      fieldAnnihilation c f u ∈ span 𝕜 (creationWords c Ω S m) := by
  have key (m : ℕ) (hm : ∀ u ∈ creationWords c Ω S (m + 1),
      fieldAnnihilation c f u ∈ span 𝕜 (creationWords c Ω S m)) :
      ∀ u ∈ span 𝕜 (creationWords c Ω S (m + 1)),
        fieldAnnihilation c f u ∈ span 𝕜 (creationWords c Ω S m) :=
    span_le (p := (span 𝕜 (creationWords c Ω S m)).comap
      ((fieldAnnihilation c f).toLinearMap.restrictScalars 𝕜)) |>.mpr hm
  induction m with
  | zero =>
    refine key 0 ?_
    rintro _ ⟨s, hs, u, hu, rfl⟩
    obtain rfl : u = Ω := hu
    obtain ⟨r, hr⟩ := hf s hs u
    rw [hc.fieldAnnihilation_fieldCreation_apply, hr, hc.fieldAnnihilation_vacuum, map_zero,
      sub_zero]
    exact smul_mem _ _ (subset_span rfl)
  | succ m ih =>
    refine key (m + 1) ?_
    rintro _ ⟨s, hs, u, hu, rfl⟩
    obtain ⟨r, hr⟩ := hf s hs u
    rw [hc.fieldAnnihilation_fieldCreation_apply, hr]
    refine sub_mem (smul_mem _ _ (subset_span hu)) ?_
    exact span_le (p := (span 𝕜 (creationWords c Ω S (m + 1))).comap
      ((fieldCreation c s).toLinearMap.restrictScalars 𝕜)) |>.mpr
        (fun v hv ↦ subset_span ⟨s, hs, v, hv, rfl⟩) (ih _ (subset_span hu))

/-- If the inner products of `S` and `S'` are real, then so are those of words of equal length. -/
private theorem im_inner_creationWords {S S' : Set h}
    (hS : ∀ s ∈ S, ∀ s' ∈ S', (inner ℂ s s').im = 0) (m : ℕ) :
    ∀ u ∈ creationWords c Ω S m, ∀ v ∈ span ℝ (creationWords c Ω S' m),
      (inner ℂ u v).im = 0 := by
  induction m with
  | zero =>
    rintro _ rfl v hv
    obtain ⟨r, rfl⟩ := mem_span_singleton.mp hv
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]
    simp
  | succ m ih =>
    rintro _ ⟨s, hs, u, hu, rfl⟩ v hv
    rw [hc.inner_fieldCreation_left]
    refine ih u hu _ (fieldAnnihilation_mem_span_creationWords hc (fun s' hs' w ↦
      ⟨(inner ℂ s s').re, ?_⟩) m v hv)
    rw [← Complex.coe_smul]
    congr 1
    exact Complex.ext rfl (hS s hs s' hs')

/-- A closed complex subspace that contains the words of length `m` in a set with dense complex span
contains all words of length `m`. -/
private theorem creationWords_univ_subset {S : Set h} (hS : Dense (span ℂ S : Set h)) (m : ℕ)
    {K : Submodule ℂ F} (hK : IsClosed (K : Set F)) (hSK : creationWords c Ω S m ⊆ K) :
    creationWords c Ω Set.univ m ⊆ K := by
  induction m generalizing K with
  | zero => exact hSK
  | succ m ih =>
    rintro _ ⟨x, -, u, hu, rfl⟩
    -- first the last `m` letters, then the first letter
    have h₁ : ∀ s ∈ S, fieldCreation c s u ∈ K := fun s hs ↦
      ih (K := K.comap (fieldCreation c s).toLinearMap) (hK.preimage (fieldCreation c s).continuous)
        (fun v hv ↦ hSK ⟨s, hs, v, hv, rfl⟩) hu
    have h₂ : ∀ y ∈ span ℂ S, fieldCreation c y u ∈ K := fun y hy ↦ by
      induction hy using span_induction with
      | mem s hs => exact h₁ s hs
      | zero => simp
      | add f g _ _ hf hg => simpa using add_mem hf hg
      | smul z f _ hf => simpa using K.smul_mem z hf
    have h₃ : IsClosed {y | fieldCreation c y u ∈ K} := hK.preimage
      ((continuous_fieldCreation hc.isSelfAdjoint hc.mul_self).clm_apply continuous_const)
    exact closure_minimal (fun y hy ↦ h₂ y hy) h₃ (hS x)

/-- The antilinear map `T` with `⟪T u, x⟫ = ⟪ζ, a*(x) Q u⟫`. -/
private theorem exists_antilinear [CompleteSpace h] (ζ : F) (Q : F →L[ℂ] F) :
    ∃ T : F →L⋆[ℂ] h, ∀ u x, inner ℂ (T u) x = inner ℂ ζ (fieldCreation c x (Q u)) := by
  let C : h →L[ℂ] (F →L[ℂ] F) := LinearMap.mkContinuous
    { toFun := fieldCreation c
      map_add' := fieldCreation_add c
      map_smul' := fieldCreation_smul c } 1 fun f ↦ by
        simpa using norm_fieldCreation_le hc.isSelfAdjoint hc.mul_self f
  let B : F →L[ℂ] (h →L[ℂ] ℂ) := (compL ℂ h F ℂ (innerSL ℂ ζ)) ∘L C.flip ∘L Q
  refine ⟨((InnerProductSpace.toDual ℂ h).symm.toContinuousLinearEquiv :
    (h →L[ℂ] ℂ) →L⋆[ℂ] h).comp B, fun u x ↦ ?_⟩
  exact InnerProductSpace.toDual_symm_apply

/-- **Degree induction.** Let `K` be a standard subspace with symplectic complement `K'`. If
`⟪ζ, u⟫` is imaginary for the words `u` of length `m` in `K` and real for those in `K'`, then `ζ` is
orthogonal to all words of length `m`. -/
private theorem inner_creationWords_eq_zero [CompleteSpace h] (K : StandardSubspace h) (m : ℕ) :
    ∀ ζ : F, (∀ u ∈ creationWords c Ω K.toClosedSubmodule m, (inner ℂ ζ u).re = 0) →
      (∀ u ∈ creationWords c Ω K.symplComp.toClosedSubmodule m, (inner ℂ ζ u).im = 0) →
      ∀ u ∈ creationWords c Ω Set.univ m, inner ℂ ζ u = 0 := by
  induction m with
  | zero => exact fun ζ h₁ h₂ u hu ↦ Complex.ext (h₁ u hu) (h₂ u hu)
  | succ m ih =>
    intro ζ h₁ h₂
    set E := creationWords c Ω K.toClosedSubmodule m
    set E' := creationWords c Ω K.symplComp.toClosedSubmodule m
    let A := (span ℝ E).closure
    let B := (span ℝ E').closure
    let D := (span ℂ (creationWords c Ω Set.univ m)).topologicalClosure
    have : CompleteSpace D := (span ℂ _).isClosed_topologicalClosure.completeSpace_coe
    obtain ⟨T, hT⟩ := exists_antilinear hc ζ D.starProjection
    have hTD {u : F} (hu : u ∈ creationWords c Ω Set.univ m) (x : h) :
        inner ℂ (T u) x = inner ℂ ζ (fieldCreation c x u) := by
      rw [hT, starProjection_eq_self_iff.mpr (le_topologicalClosure _ (subset_span hu))]
    have hT₀ {u : F} (hu : ∀ v ∈ creationWords c Ω Set.univ m, inner ℂ u v = 0) : T u = 0 := by
      have hu' : u ∈ Dᗮ := by
        rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
        intro v hv
        refine Submodule.mem_orthogonal_singleton_iff_inner_right.mp
          (span_le (p := (ℂ ∙ u)ᗮ).mpr (fun w hw ↦ ?_) hv) |> inner_eq_zero_symm.mp
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hu w hw)
      refine ext_inner_right ℂ fun x ↦ ?_
      rw [hT, (D.starProjection_apply_eq_zero_iff).mpr hu', map_zero, inner_zero_right,
        inner_zero_left]
    have hE {u : F} (hu : u ∈ E) : u ∈ A := le_topologicalClosure _ (subset_span hu)
    have hE' {u : F} (hu : u ∈ E') : u ∈ B := le_topologicalClosure _ (subset_span hu)
    have hKK' : ∀ s ∈ K.toClosedSubmodule, ∀ s' ∈ K.symplComp.toClosedSubmodule,
        (inner ℂ s s').im = 0 := fun s hs s' hs' ↦ mem_symplComp_iff.mp hs' s hs
    have hBA : B ≤ A.symplComp := closure_le.mpr fun z hz ↦
      mem_symplComp_closure_span_iff.mpr fun y hy ↦ im_inner_creationWords hc hKK' m y hy z hz
    have hA : A ⊓ A.mulI = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hy, hy'⟩ ↦ ?_
      have hy' := mem_mulI_iff'.mp hy'
      -- `⟪y, z⟫` is real and imaginary for `z` in `E'`
      have h₀ : ∀ z ∈ creationWords c Ω Set.univ m, z ∈ (ℂ ∙ y)ᗮ :=
        creationWords_univ_subset hc K.symplComp.dense_span m (isClosed_orthogonal _) fun z hz ↦ by
          refine Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (Complex.ext ?_ ?_)
          · simpa [inner_smul_left] using mem_symplComp_iff.mp (hBA (hE' hz)) _ hy'
          · exact mem_symplComp_iff.mp (hBA (hE' hz)) _ hy
      have h₁ : A ≤ ⟨(ℂ ∙ y)ᗮ.restrictScalars ℝ, isClosed_orthogonal (ℂ ∙ y)⟩ :=
        closure_le.mpr (span_le.mpr fun z hz ↦ h₀ z (creationWords_mono (Set.subset_univ _) m hz))
      exact inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h₁ hy))
    -- `T` maps a closed real span into a closed real subspace if it does so on the set
    have hspan (X : Set F) (N : ClosedSubmodule ℝ h) (hX : ∀ u ∈ X, T u ∈ N) :
        ∀ u ∈ (span ℝ X).closure, T u ∈ N := by
      let N' : ClosedSubmodule ℝ F :=
        { carrier := {u | T u ∈ N}
          add_mem' := fun ha hb ↦ by simpa using N.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := fun r u hu ↦ by
            have : T ((r : ℂ) • u) = r • T u := by rw [map_smulₛₗ, conj_ofReal, Complex.coe_smul]
            rw [Complex.coe_smul] at this
            change T (r • u) ∈ N
            exact this ▸ N.smul_mem r hu
          isClosed' := N.isClosed.preimage T.continuous }
      exact fun u hu ↦ (closure_le.mpr (span_le.mpr hX) : _ ≤ N') hu
    have hTA : ∀ u ∈ A, T u ∈ K.toClosedSubmoduleᗮ := hspan _ _ fun u hu ↦
      mem_orthogonal_iff_re.mpr fun x hx ↦ by
        rw [← inner_conj_symm, conj_re, hTD (creationWords_mono (Set.subset_univ _) m hu)]
        exact h₁ _ ⟨x, hx, u, hu, rfl⟩
    have hTB : ∀ u ∈ B, T u ∈ K.toClosedSubmodule := hspan _ _ fun u hu ↦ by
      rw [← ClosedSubmodule.symplComp_symplComp_eq (S := K.toClosedSubmodule), mem_symplComp_iff]
      intro x hx
      rw [← inner_conj_symm, conj_im, hTD (creationWords_mono (Set.subset_univ _) m hu),
        neg_eq_zero]
      exact h₂ _ ⟨x, hx, u, hu, rfl⟩
    have hTA' : ∀ u ∈ A.symplComp, T u ∈ K.toClosedSubmodule := by
      intro u hu
      have : CompleteSpace B.toSubmodule := B.isClosed.completeSpace_coe
      let b := B.toSubmodule.starProjection u
      have hb : b ∈ B := B.toSubmodule.starProjection_apply_mem u
      have hz : u - b ∈ Bᗮ := B.toSubmodule.sub_starProjection_mem_orthogonal u
      -- `i (u - b)` satisfies the hypotheses in degree `m`
      have h₀ : T (u - b) = 0 := hT₀ fun v hv ↦ by
        have := ih (I • (u - b)) (fun y hy ↦ ?_) (fun y hy ↦ ?_) v hv
        · simpa [inner_smul_left] using this
        · have := mem_symplComp_iff.mp (A.symplComp.toSubmodule.sub_mem hu (hBA hb)) y (hE hy)
          rw [← inner_conj_symm, conj_im, neg_eq_zero] at this
          rw [inner_smul_left]
          simpa using this
        · have := mem_orthogonal_iff_re.mp hz y (hE' hy)
          rw [← inner_conj_symm, conj_re] at this
          rw [inner_smul_left]
          simpa using this
      rw [map_sub, sub_eq_zero] at h₀
      exact h₀ ▸ hTB b hb
    have hTK := antilinear_eq_zero_of_orthogonal A hA K.toClosedSubmodule T hTA hTA'
    rintro _ ⟨x, -, u, hu, rfl⟩
    have : T u = 0 := creationWords_univ_subset hc K.dense_span m
      (K := LinearMap.ker (T : F →ₛₗ[starRingEnd ℂ] h)) (isClosed_singleton.preimage T.continuous)
      (fun v hv ↦ hTK v (le_sup_left (a := A) (hE hv))) hu
    rw [← hTD hu, this, inner_zero_left]

end degree

end CftAnyons
