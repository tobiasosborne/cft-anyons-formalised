/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fermion.FockRepresentationRules
public import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Second quantisation of an isometry, and the basis of occupied modes

Let `(c, Ω)` be a Fock representation of `h` on `F`. An isometry `u : h → h₂`, which need not be
onto, is implemented by exactly one isometry of the Fock spaces that maps vacuum to vacuum, and this
isometry restricts to the even parts. For a Hilbert basis `e` of `h` with a linearly ordered index
set the words `a*(e i₁) ⋯ a*(e iₖ) Ω`, `i₁ < ⋯ < iₖ`, are a Hilbert basis of `F`.

## Main results

* `CftAnyons.IsFockRep.existsUnique_linearIsometry`: second quantisation of an isometry.
* `CftAnyons.IsEvenPart.existsUnique_linearIsometry`: its restriction to the even parts.
* `CftAnyons.IsFockRep.exists_occupationBasis`: the ordered words are a Hilbert basis.
* `CftAnyons.IsFockRep.finiteDimensional_evenPart`: finitely many modes give a finite dimension.
-/

@[expose] public section

open ContinuousLinearMap Submodule

namespace CftAnyons

universe v

/-! ### Second quantisation of an isometry -/

/-- Second quantisation: an isometry `u : h → h₂`, which need not be onto, is implemented by exactly
one isometry `F → F₂` that maps vacuum to vacuum. `module: fock-isometry.isometry` -/
theorem IsFockRep.existsUnique_linearIsometry
    {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}
    (hc : IsFockRep c Ω) (hc₂ : IsFockRep c₂ Ω₂)
    (u : h →ₗᵢ[ℂ] h₂) :
    ∃! U : F →ₗᵢ[ℂ] F₂, U Ω = Ω₂ ∧ ∀ f x, U (c f x) = c₂ (u f) (U x) := by
  obtain ⟨R, hΩ, hR, hin⟩ := hc.exists_pairs hc₂ u
  let e₁ : R →ₗ[ℂ] F := LinearMap.fst ℂ F F₂ ∘ₗ R.subtype
  let e₂ : R →ₗ[ℂ] F₂ := LinearMap.snd ℂ F F₂ ∘ₗ R.subtype
  have h₁ : DenseRange e₁ := hc.dense_of_forall_mem (W := LinearMap.range e₁) ⟨⟨_, hΩ⟩, rfl⟩ (by
    rintro f _ ⟨p, rfl⟩
    exact ⟨⟨_, hR f p p.2⟩, rfl⟩)
  have hn (p : R) : ‖e₂ p‖ = ‖e₁ p‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (e₁ p)]
    exact congrArg (fun z : ℂ ↦ √(RCLike.re z)) (hin p p.2 p p.2).symm
  let U := e₂.extendOfIsometry h₁ hn
  have hU (p : F × F₂) (hp : p ∈ R) : U p.1 = p.2 := e₂.extendOfIsometry_eq h₁ hn ⟨p, hp⟩
  have hUc (f x) : U (c f x) = c₂ (u f) (U x) := by
    refine h₁.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun p ↦ ?_
    exact (hU _ (hR f p p.2)).trans (congrArg (c₂ (u f)) (hU p p.2).symm)
  refine ⟨U, ⟨hU _ hΩ, hUc⟩, fun V hV ↦ LinearIsometry.ext fun x ↦ ?_⟩
  exact DFunLike.congr_fun (hc.ext_of_intertwine (V := V.toContinuousLinearMap)
    (W := U.toContinuousLinearMap) (hV.1.trans (hU _ hΩ).symm) (fun f ↦ c₂ (u f)) hV.2 hUc) x

/-- An operator that intertwines two fields and maps `Ω` to `Ω₂` maps the vectors `T Ω` with `T` in
the even algebra of the first field to vectors of the same form for the second field. -/
private theorem exists_even_apply_eq {h h₂ F F₂ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {u : h → h₂} {U : F →L[ℂ] F₂}
    (hUc : ∀ f x, U (c f x) = c₂ (u f) (U x)) {T : F →L[ℂ] F}
    (hT : T ∈ Algebra.adjoin ℂ {T : F →L[ℂ] F | ∃ f g, T = c f * c g}) :
    ∃ T₂ ∈ Algebra.adjoin ℂ {T : F₂ →L[ℂ] F₂ | ∃ f g, T = c₂ f * c₂ g},
      ∀ x, U (T x) = T₂ (U x) := by
  induction hT using Algebra.adjoin_induction with
  | mem T hT =>
    obtain ⟨f, g, rfl⟩ := hT
    exact ⟨_, Algebra.subset_adjoin ⟨u f, u g, rfl⟩, fun x ↦ by simp [hUc]⟩
  | algebraMap z =>
    exact ⟨_, algebraMap_mem _ z, fun x ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add S T _ _ hS hT =>
    obtain ⟨S₂, hS₂, hS⟩ := hS
    obtain ⟨T₂, hT₂, hT⟩ := hT
    exact ⟨_, add_mem hS₂ hT₂, fun x ↦ by simp [hS, hT]⟩
  | mul S T _ _ hS hT =>
    obtain ⟨S₂, hS₂, hS⟩ := hS
    obtain ⟨T₂, hT₂, hT⟩ := hT
    exact ⟨_, mul_mem hS₂ hT₂, fun x ↦ by simp [hS, hT]⟩

/-- The second quantisation of an isometry restricts to the even parts.
`module: fock-isometry.even` -/
theorem IsEvenPart.existsUnique_linearIsometry
    {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}
    {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {j : H →ₗᵢ[ℂ] F} {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj : IsEvenPart c Ω j) (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    (u : h →ₗᵢ[ℂ] h₂) {U : F →ₗᵢ[ℂ] F₂} (hU : U Ω = Ω₂) (hUc : ∀ f x, U (c f x) = c₂ (u f) (U x)) :
    ∃! V : H →ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x) := by
  have hr (x : H) : U (j x) ∈ LinearMap.range j₂.toLinearMap := by
    refine hj₂.symm.subset (map_mem_closure U.continuous (hj.subset ⟨x, rfl⟩) ?_)
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨T₂, hT₂, h⟩ := exists_even_apply_eq (U := U.toContinuousLinearMap) hUc hT
    exact ⟨T₂, hT₂, (congrArg T₂ hU).symm.trans (h Ω).symm⟩
  let V : H →ₗ[ℂ] H₂ := (LinearEquiv.ofInjective j₂.toLinearMap j₂.injective).symm.toLinearMap ∘ₗ
    (U.toLinearMap ∘ₗ j.toLinearMap).codRestrict _ hr
  have hV (x : H) : j₂ (V x) = U (j x) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j₂.toLinearMap j₂.injective).apply_symm_apply
      ⟨U (j x), hr x⟩)
  refine ⟨⟨V, fun x ↦ ?_⟩, hV, fun W hW ↦ LinearIsometry.ext fun x ↦ ?_⟩
  · rw [← j₂.norm_map, hV, U.norm_map, j.norm_map]
  · exact j₂.injective ((hW x).trans (hV x).symm)

namespace IsFockRep

/-! ### The basis of occupied modes -/

section word

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {ι : Type*}

section orthonormal

variable {e : ι → h} (he : Orthonormal ℂ e)

include hc he

/-- The number operator `a*ᵢ aᵢ` is `1` on a word that contains `i` and `0` on the others. -/
private theorem number_word [DecidableEq ι] (i : ι) (l : List ι) :
    fieldCreation c (e i) (fieldAnnihilation c (e i)
      ((l.map fun i ↦ fieldCreation c (e i)).prod Ω)) =
        if i ∈ l then (l.map fun i ↦ fieldCreation c (e i)).prod Ω else 0 := by
  induction l with
  | nil => simp [hc.fieldAnnihilation_vacuum]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hc.fieldAnnihilation_fieldCreation_apply]
    have hanti (x : F) : fieldCreation c (e i) (fieldCreation c (e k) x) =
        -fieldCreation c (e k) (fieldCreation c (e i) x) :=
      eq_neg_of_add_eq_zero_left
        (DFunLike.congr_fun (fieldCreation_anticomm hc.mul_self (e i) (e k)) x)
    rw [map_sub, map_smul, hanti, sub_neg_eq_add, ih]
    by_cases hik : i = k
    · subst hik
      have hsq (x : F) : fieldCreation c (e i) (fieldCreation c (e i) x) = 0 :=
        DFunLike.congr_fun (fieldCreation_mul_self hc.mul_self (e i)) x
      have h₀ : fieldCreation c (e i)
          (if i ∈ l then (l.map fun i ↦ fieldCreation c (e i)).prod Ω else 0) = 0 := by
        rw [← ih, hsq]
      simp [h₀, inner_self_eq_norm_sq_to_K, he.1 i]
    · simp [he.2 hik, hik, apply_ite (fieldCreation c (e k))]

/-- A word without repetition is a unit vector. -/
private theorem norm_sorted_word {l : List ι} (hl : l.Nodup) :
    ‖(l.map fun i ↦ fieldCreation c (e i)).prod Ω‖ = 1 := by
  classical
  induction l with
  | nil => simpa using hc.norm_vacuum
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [← ih hl, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)
        ((l.map fun i ↦ fieldCreation c (e i)).prod Ω),
      hc.inner_fieldCreation_left, hc.fieldAnnihilation_fieldCreation_apply,
      hc.number_word he, ite_eq_right hi, inner_self_eq_norm_sq_to_K, he.1 i]
    simp

end orthonormal

include hc in
/-- The word of `S` in increasing order is a multiple of the vector of `S` in every Hilbert basis on
which the operators that implement diagonal unitaries of `h` act by the products of the
eigenvalues. -/
private theorem exists_word_eq_smul [LinearOrder ι]
    (e : HilbertBasis ι ℂ h) {b : HilbertBasis (Finset ι) ℂ F}
    (hb : ∀ (u : h →ₗ[ℂ] h) (z : ι → ℂ) (U : F →L[ℂ] F), (∀ i, u (e i) = z i • e i) → U Ω = Ω →
      (∀ f, U * c f = c (u f) * U) → ∀ S, U (b S) = (∏ i ∈ S, z i) • b S) (S : Finset ι) :
    ∃ ζ : ℂ, ((S.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω = ζ • b S := by
  set w := ((S.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω with hw
  suffices h : ∀ T, T ≠ S → inner ℂ (b T) w = 0 by
    refine ⟨inner ℂ (b S) w, b.repr.injective (lp.ext (funext fun T ↦ ?_))⟩
    rw [b.repr_apply_apply, b.repr_apply_apply, inner_smul_right]
    obtain rfl | hT := eq_or_ne T S
    · simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 T]
    · rw [h T hT, b.orthonormal.2 hT, mul_zero]
  intro T hT
  -- the reflection at a mode `i` that lies in one of the two sets only has different eigenvalues
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ S) := by
    by_contra! h
    exact hT (Finset.ext h)
  let r : h ≃ₗᵢ[ℂ] h := (ℂ ∙ e i)ᗮ.reflection
  let z (k : ι) : ℂ := if k = i then -1 else 1
  have hr (k : ι) : r (e k) = z k • e k := by
    by_cases hk : k = i
    · simp [r, z, hk, reflection_orthogonalComplement_singleton_eq_neg]
    · simpa [r, z, hk] using reflection_mem_subspace_eq_self
        (mem_orthogonal_singleton_iff_inner_right.mpr (e.orthonormal.2 (Ne.symm hk)))
  obtain ⟨U, ⟨hUΩ, hUc⟩, -⟩ := hc.existsUnique_equiv hc r
  have hUb := hb r.toLinearMap z (U : F →L[ℂ] F) hr hUΩ
    (fun f ↦ ContinuousLinearMap.ext (hUc f)) T
  have hUw : U w = (∏ k ∈ S, z k) • w := by
    have hl (l : List ι) : U ((l.map fun i ↦ fieldCreation c (e i)).prod Ω) =
        (l.map z).prod • (l.map fun i ↦ fieldCreation c (e i)).prod Ω := by
      induction l with
      | nil => simp [hUΩ]
      | cons k l ih =>
        have h₁ := map_fieldCreation (V := (U : F →L[ℂ] F)) (u := r.toLinearMap) hUc (e k)
          ((l.map fun i ↦ fieldCreation c (e i)).prod Ω)
        have h₂ : r.toLinearMap (e k) = z k • e k := hr k
        rw [h₂, fieldCreation_smul] at h₁
        rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.map_cons, List.prod_cons,
          mul_smul, ← map_smul, ← ih]
        exact h₁
    rw [hw, hl, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.prod]
  have h₁ := U.inner_map_map (b T) w
  rw [show U (b T) = _ from hUb, hUw, inner_smul_left, inner_smul_right, Finset.prod_ite_eq',
    Finset.prod_ite_eq'] at h₁
  by_cases hiT : i ∈ T <;> by_cases hiS : i ∈ S <;>
    simp_all [neg_eq_iff_add_eq_zero, ← two_mul]

end word

/-- The basis of occupied modes: for a Hilbert basis `e` of `h` with a linearly ordered index set
the words `a*(e i₁) ⋯ a*(e iₖ) Ω` of the finite sets `S = {i₁ < ⋯ < iₖ}` are a Hilbert basis of `F`.
The number operator of the mode `i` is `1` on the word of `S` if `i ∈ S` and `0` otherwise. The even
part contains the words of the even `S` and is orthogonal to the others.
`module: fock-isometry.basis` -/
theorem exists_occupationBasis
    {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {ι : Type*} [LinearOrder ι]
    (e : HilbertBasis ι ℂ h) :
    ∃ b : HilbertBasis (Finset ι) ℂ F,
      (∀ S, b S = ((S.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω) ∧
      (∀ S i, fieldCreation c (e i) (fieldAnnihilation c (e i) (b S)) = if i ∈ S then b S else 0) ∧
      ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j → ∀ S : Finset ι,
          (Even S.card → b S ∈ Set.range j) ∧
          (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ) := by
  obtain ⟨b, -, hbj, hb⟩ := exists_occupation_basis.{_, _, _, v} hc e
  choose ζ hζ using hc.exists_word_eq_smul e hb
  have hn (S : Finset ι) : ‖ζ S‖ = 1 := by
    simpa [hζ, norm_smul, b.orthonormal.1 S] using hc.norm_sorted_word e.orthonormal
      (S.sort_nodup (· ≤ ·))
  have ho : Orthonormal ℂ fun S ↦ ζ S • b S :=
    ⟨fun S ↦ by simp [norm_smul, hn, b.orthonormal.1 S],
      fun S T hST ↦ by simp [inner_smul_left, inner_smul_right, b.orthonormal.2 hST]⟩
  have hd : ⊤ ≤ (span ℂ (Set.range fun S ↦ ζ S • b S)).topologicalClosure := by
    rw [← b.dense_span]
    refine topologicalClosure_mono (span_le.mpr ?_)
    rintro _ ⟨S, rfl⟩
    have hS : ζ S ≠ 0 := norm_ne_zero_iff.mp (by simp [hn])
    exact (smul_mem_iff _ hS).mp (subset_span ⟨S, rfl⟩)
  refine ⟨.mk ho hd, fun S ↦ by simp [hζ], fun S i ↦ ?_, fun j hj S ↦ ?_⟩
  · have h := hc.number_word e.orthonormal i (S.sort (· ≤ ·))
    simp only [hζ, Finset.mem_sort] at h
    simpa only [HilbertBasis.coe_mk] using h
  · rw [HilbertBasis.coe_mk]
    exact ⟨fun h ↦ smul_mem (LinearMap.range j.toLinearMap) _ ((hbj j hj S).1 h),
      fun h ↦ smul_mem _ _ ((hbj j hj S).2 h)⟩

/-- A Fock representation of a finite-dimensional space is finite dimensional, and so is every space
with an isometry into it, as an even part. `module: fock-isometry.finite` -/
theorem finiteDimensional_evenPart
    {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} [FiniteDimensional ℂ h] (hc : IsFockRep c Ω)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : H →ₗᵢ[ℂ] F) :
    FiniteDimensional ℂ H := by
  have : CompleteSpace h := FiniteDimensional.completeSpace ℂ h
  obtain ⟨b, -⟩ := exists_occupationBasis.{0} hc (stdOrthonormalBasis ℂ h).toHilbertBasis
  have : FiniteDimensional ℂ (span ℂ (Set.range b)) := .span_of_finite ℂ (Set.finite_range b)
  have hF : span ℂ (Set.range b) = ⊤ := by
    rw [← b.dense_span, (isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq]
  have : FiniteDimensional ℂ F := .of_basis (.mk b.orthonormal.linearIndependent hF.ge)
  exact .of_injective j.toLinearMap j.injective

end IsFockRep

end CftAnyons
