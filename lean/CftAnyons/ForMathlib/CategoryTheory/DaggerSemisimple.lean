/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Positive
public import CftAnyons.Defs.SemisimpleCategory
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Semisimplicity from a positive adjoint

Let `E` be a `ℂ`-linear category with a conjugate linear adjoint, finite-dimensional hom spaces and
a positive faithful functional on every endomorphism algebra. Then the projection onto the kernel of
a morphism is an endomorphism, and positive endomorphisms have square roots. If in addition every
projection splits and finite orthogonal sums exist, `E` is semisimple.

The functional `τ` need not be a trace. The form `τ (y ≫ x†)` is an inner product on the
endomorphisms of `X`, for which composition with a self-adjoint `h` on the right is symmetric. So
`𝟙 X` is a sum of eigenvectors `e a` of this operator, and these are orthogonal projections with
`e a ≫ h = a • e a`. The kernel projection of `f` is `e 0` for `h = f ≫ f†`, and the square root of
`h` is `∑ a, √a • e a`.

## Main results

* `CategoryTheory.daggerPositive_of_functional`: the adjoint is positive.
* `CategoryTheory.simple_of_forall_smul_id`: an object with only scalar endomorphisms is simple.
* `CategoryTheory.exists_orthogonal_decomposition_of_dagger`: every object is an orthogonal direct
  sum of simple objects.
* `CategoryTheory.isSemisimpleCategory_of_dagger`: `E` is semisimple.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits
open scoped DaggerCategory ComplexOrder

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear ℂ E] [DaggerCategory E]
  [DaggerPreadditive E] [DaggerLinear ℂ E]

/-- A complex number is nonnegative if its product with a positive number is. -/
private theorem nonneg_of_mul_nonneg_of_pos {a t : ℂ} (ht : 0 < t) (h : 0 ≤ a * t) : 0 ≤ a := by
  have h₁ := mul_nonneg h (RCLike.inv_pos_of_pos ht).le
  rwa [mul_inv_cancel_right₀ ht.ne'] at h₁

/-- For an inner product given as a core on a finite-dimensional space, the eigenspaces of a
symmetric operator span the space. -/
private theorem iSup_eigenspace_eq_top_of_core {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (c : InnerProductSpace.Core ℂ V) (T : Module.End ℂ V)
    (hT : ∀ x y, c.inner (T x) y = c.inner x (T y)) : ⨆ a, T.eigenspace a = ⊤ := by
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := .ofCore c.toCore
  have hT' : T.IsSymmetric := hT
  exact Submodule.orthogonal_eq_bot_iff.1 hT'.orthogonalComplement_iSup_eigenspaces_eq_bot

/-- A functional that is nonnegative on all `f ≫ f†` gives a Hermitian form. -/
private theorem star_functional_comp_dagger {X Y : E} (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (hτ : ∀ f : X ⟶ Y, 0 ≤ τ (f ≫ f†)) (x y : X ⟶ Y) : star (τ (x ≫ y†)) = τ (y ≫ x†) := by
  have him (f : X ⟶ Y) : (τ (f ≫ f†)).im = 0 := (Complex.nonneg_iff.1 (hτ f)).2.symm
  have h₁ := him (x + y)
  have h₂ := him (x + Complex.I • y)
  simp only [DaggerPreadditive.dagger_add, DaggerLinear.dagger_smul, Preadditive.add_comp,
    Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, map_add, map_smul, smul_eq_mul,
    Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, him, Complex.star_def,
    Complex.conj_I, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at h₁ h₂
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- The functional `τ` as an inner product on the endomorphisms of `X`. -/
private noncomputable abbrev functionalCore {X : E} (τ : (X ⟶ X) →ₗ[ℂ] ℂ)
    (hτ : ∀ f : X ⟶ X, 0 ≤ τ (f ≫ f†)) (hτ₀ : ∀ f : X ⟶ X, τ (f ≫ f†) = 0 → f = 0) :
    InnerProductSpace.Core ℂ (X ⟶ X) where
  inner x y := τ (y ≫ x†)
  conj_inner_symm x y := star_functional_comp_dagger τ hτ x y
  re_inner_nonneg x := (Complex.nonneg_iff.1 (hτ x)).1
  add_left x y z := by simp
  smul_left x y r := by simp
  definite x := hτ₀ x

/-- The spectral decomposition of a self-adjoint endomorphism `h`: the identity is a finite sum of
orthogonal projections `e a` with `e a ≫ h = a • e a`. -/
private theorem exists_spectral_projections {X : E} [FiniteDimensional ℂ (X ⟶ X)]
    (τ : (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ f : X ⟶ X, 0 ≤ τ (f ≫ f†))
    (hτ₀ : ∀ f : X ⟶ X, τ (f ≫ f†) = 0 → f = 0) (h : X ⟶ X) (hh : h† = h) :
    ∃ e : ℂ →₀ (X ⟶ X), (∀ a, e a ≫ h = a • e a) ∧ ∑ a ∈ e.support, e a = 𝟙 X ∧
      (∀ a, (e a)† = e a) ∧ (∀ a, e a ≫ e a = e a) ∧ ∀ a b, a ≠ b → e a ≫ e b = 0 := by
  have htop := iSup_eigenspace_eq_top_of_core (functionalCore τ hτ hτ₀)
    (Linear.rightComp ℂ X h) fun x y ↦ by
      change τ (y ≫ (x ≫ h)†) = τ ((y ≫ h) ≫ x†)
      simp [hh]
  obtain ⟨e, he, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (𝟙 X)).1
    (htop ▸ Submodule.mem_top)
  replace he (a : ℂ) : e a ≫ h = a • e a := Module.End.mem_eigenspace_iff.1 (he a)
  replace hsum : ∑ a ∈ e.support, e a = 𝟙 X := hsum
  have hreal (a : ℂ) : star a • (e a)† = a • (e a)† := by
    by_cases ha : e a = 0
    · simp [ha]
    have h₁ : a * τ (e a ≫ (e a)†) = star a * τ (e a ≫ (e a)†) := by
      calc
        a * τ (e a ≫ (e a)†) = τ ((e a ≫ h) ≫ (e a)†) := by simp [he]
        _ = τ (e a ≫ (e a ≫ h)†) := by simp [hh]
        _ = star a * τ (e a ≫ (e a)†) := by simp [he]
    exact congrArg (· • (e a)†) (mul_right_cancel₀ (fun h₀ ↦ ha (hτ₀ _ h₀)) h₁).symm
  have hadj (a : ℂ) : h ≫ (e a)† = a • (e a)† := by
    rw [← hreal, ← DaggerLinear.dagger_smul, ← he, DaggerCategory.dagger_comp, hh]
  have horth (a b : ℂ) (hab : a ≠ b) : e a ≫ (e b)† = 0 := by
    have h₁ : a • (e a ≫ (e b)†) = b • (e a ≫ (e b)†) := by
      rw [← Linear.smul_comp, ← he, Category.assoc, hadj, Linear.comp_smul]
    rw [← sub_eq_zero, ← sub_smul] at h₁
    exact (smul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 hab)
  have hself (a : ℂ) : e a ≫ (e a)† = e a := by
    have hsum' : ∑ b ∈ e.support, (e b)† = 𝟙 X := by
      rw [← DaggerCategory.dagger_sum, hsum, DaggerCategory.dagger_id]
    conv_rhs => rw [← Category.comp_id (e a), ← hsum', Preadditive.comp_sum]
    refine (Finset.sum_eq_single a (fun b _ hb ↦ horth a b hb.symm) fun ha ↦ ?_).symm
    simp [Finsupp.notMem_support_iff.1 ha]
  have hdag (a : ℂ) : (e a)† = e a := by
    conv_lhs => rw [← hself a]
    simpa using hself a
  refine ⟨e, he, hsum, hdag, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · simpa only [hdag] using hself a
  · simpa only [hdag] using horth a b hab

/-- The projection onto the kernel of a morphism. The functional `τ` is not assumed to be a
trace. -/
theorem exists_kernel_projection (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0) {X Y : E} (f : X ⟶ Y) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ p† = p ∧ p ≫ f = 0 ∧
      ∀ {Z : E} (g : Z ⟶ X), g ≫ f = 0 → g ≫ p = g := by
  have := hfin X X
  obtain ⟨e, he, hsum, hdag, hidem, horth⟩ := exists_spectral_projections (τ X) hτ hτ₀
    (f ≫ f†) (by simp)
  refine ⟨e 0, hidem 0, hdag 0, hτ₀ _ ?_, fun {Z} g hg ↦ ?_⟩
  · have h₁ : (e 0 ≫ f) ≫ (e 0 ≫ f)† = (e 0 ≫ f ≫ f†) ≫ (e 0)† := by simp
    rw [h₁, he, zero_smul, zero_comp, map_zero]
  · have h₁ (a : ℂ) (ha : a ≠ 0) : g ≫ e a = 0 := by
      -- the adjoint of `e a ≫ (f ≫ f†) = a • e a` moves the eigenvalue to the other side
      have h₂ : (f ≫ f†) ≫ e a = star a • e a := by
        simpa [hdag] using congrArg DaggerCategory.dagger (he a)
      have h₃ : star a • (g ≫ e a) = 0 := by
        rw [← Linear.comp_smul, ← h₂, Category.assoc, reassoc_of% hg, zero_comp]
      exact (smul_eq_zero.1 h₃).resolve_left (star_ne_zero.2 ha)
    conv_rhs => rw [← Category.comp_id g, ← hsum, Preadditive.comp_sum]
    refine (Finset.sum_eq_single 0 (fun a _ ha ↦ h₁ a ha) fun h₀ ↦ ?_).symm
    simp [Finsupp.notMem_support_iff.1 h₀]

/-- With a positive faithful functional on the endomorphisms of every object, the adjoint is
positive: `f ≫ f†` has a square root in the endomorphisms of its source. -/
theorem daggerPositive_of_functional (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0) : DaggerPositive E := by
  refine ⟨fun {X Y} f hf ↦ hτ₀ f (by rw [hf, map_zero]), fun {X Y} f ↦ ?_⟩
  have := hfin X X
  obtain ⟨e, he, hsum, hdag, hidem, horth⟩ := exists_spectral_projections (τ X) hτ hτ₀
    (f ≫ f†) (by simp)
  have hnonneg (a : ℂ) (ha : a ∈ e.support) : 0 ≤ a := by
    have h₁ : 0 < τ X (e a ≫ (e a)†) :=
      (hτ _).lt_of_ne' fun h₀ ↦ Finsupp.mem_support_iff.1 ha (hτ₀ _ h₀)
    have h₂ : a * τ X (e a ≫ (e a)†) = τ X ((e a ≫ f) ≫ (e a ≫ f)†) := by
      rw [← smul_eq_mul, ← map_smul, ← Linear.smul_comp, ← he]
      simp
    exact nonneg_of_mul_nonneg_of_pos h₁ (h₂ ▸ hτ _)
  have hsq (a : ℂ) (ha : a ∈ e.support) : (√a.re : ℂ) * √a.re = a := by
    obtain ⟨h₁, h₂⟩ := Complex.nonneg_iff.1 (hnonneg a ha)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h₁]
    exact Complex.ext rfl h₂
  refine ⟨∑ a ∈ e.support, (√a.re : ℂ) • e a, ?_⟩
  calc
    (∑ a ∈ e.support, (√a.re : ℂ) • e a) ≫ (∑ a ∈ e.support, (√a.re : ℂ) • e a)†
      = ∑ a ∈ e.support, a • e a := by
        rw [Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [DaggerCategory.dagger_sum, Preadditive.comp_sum,
          Finset.sum_eq_single_of_mem a ha fun b _ hb ↦ by
            simp [-Complex.coe_smul, hdag, horth a b hb.symm]]
        simp [-Complex.coe_smul, hdag, hidem, smul_smul, hsq a ha]
    _ = f ≫ f† := by
        simp only [← he, ← Preadditive.sum_comp, hsum, Category.id_comp]

omit [DaggerLinear ℂ E] in
/-- An object with a nonzero identity whose endomorphisms are the multiples of the identity is
simple, in a linear category with a positive adjoint. -/
theorem simple_of_forall_smul_id [DaggerPositive E] {X : E} (hX : 𝟙 X ≠ 0)
    (h : ∀ x : X ⟶ X, ∃ c : ℂ, x = c • 𝟙 X) : Simple X := by
  refine ⟨fun {W} m _ ↦ ⟨fun _ hm ↦ hX ?_, fun hm ↦ ?_⟩⟩
  · exact (IsIso.inv_hom_id m).symm.trans ((congrArg (inv m ≫ ·) hm).trans comp_zero)
  · obtain ⟨c, hc⟩ := h (m† ≫ m)
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact hm (DaggerCategory.dagger_comp_eq_zero_iff.1 (by rw [hc, zero_smul]))
    have : IsSplitEpi m := ⟨⟨c⁻¹ • m†, by rw [Linear.smul_comp, hc, inv_smul_smul₀ hc₀]⟩⟩
    exact isIso_of_mono_of_isSplitEpi m

/-- An object that has an endomorphism which is not a multiple of the identity has a projection
different from `0` and from the identity. -/
private theorem exists_nontrivial_projection {X : E} [FiniteDimensional ℂ (X ⟶ X)]
    (τ : (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ f : X ⟶ X, 0 ≤ τ (f ≫ f†))
    (hτ₀ : ∀ f : X ⟶ X, τ (f ≫ f†) = 0 → f = 0) (x : X ⟶ X) (hx : ∀ c : ℂ, x ≠ c • 𝟙 X) :
    ∃ p : X ⟶ X, p ≫ p = p ∧ p† = p ∧ p ≠ 0 ∧ p ≠ 𝟙 X := by
  -- the real or the imaginary part of `x` is not a multiple of the identity
  obtain ⟨h, hh, hc⟩ : ∃ h : X ⟶ X, h† = h ∧ ∀ c : ℂ, h ≠ c • 𝟙 X := by
    by_contra! H
    obtain ⟨a, ha⟩ := H (x + x†) (by simp [add_comm])
    obtain ⟨b, hb⟩ := H (Complex.I • (x - x†)) (by simp [smul_sub, neg_add_eq_sub])
    refine hx ((2 : ℂ)⁻¹ * (a - Complex.I * b)) ?_
    rw [mul_smul, sub_smul, mul_smul, ← ha, ← hb, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℂ x, inv_smul_smul₀ two_ne_zero]
  obtain ⟨e, he, hsum, hdag, hidem, -⟩ := exists_spectral_projections τ hτ hτ₀ h hh
  by_contra! H
  have hsupp : e.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h₀
    rw [h₀, Finset.sum_empty] at hsum
    exact hc 0 (by rw [← Category.id_comp h, ← hsum]; simp)
  obtain ⟨a, ha⟩ := hsupp
  have h₁ := H (e a) (hidem a) (hdag a) (Finsupp.mem_support_iff.1 ha)
  exact hc a (by simpa [h₁] using he a)

omit [DaggerPreadditive E] [DaggerLinear ℂ E] in
/-- The range of an isometry whose projection is not the identity has fewer endomorphisms. -/
private theorem finrank_end_lt {X Y : E} [FiniteDimensional ℂ (X ⟶ X)] (v : Y ⟶ X)
    (hv : v ≫ v† = 𝟙 Y) (hv₁ : v† ≫ v ≠ 𝟙 X) :
    Module.finrank ℂ (Y ⟶ Y) < Module.finrank ℂ (X ⟶ X) := by
  let F : (Y ⟶ Y) →ₗ[ℂ] (X ⟶ X) := Linear.rightComp ℂ X v ∘ₗ Linear.leftComp ℂ Y (v†)
  have hF (y : Y ⟶ Y) : F y = (v† ≫ y) ≫ v := rfl
  have hinj : Function.Injective F := fun y z hyz ↦ by
    simpa [hF, hv, reassoc_of% hv] using v ≫= hyz =≫ v†
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine Submodule.finrank_lt fun htop ↦ hv₁ ?_
  obtain ⟨y, hy⟩ := LinearMap.range_eq_top.1 htop (𝟙 X)
  rw [← Category.id_comp (v† ≫ v), ← hy, hF]
  simp [reassoc_of% hv]

/-- The orthogonal decomposition into simple objects, by induction on the dimension of the
endomorphisms and with an arbitrary finite index type. -/
private theorem exists_orthogonal_decomposition_aux
    (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0)
    (hsplit : ∀ {X : E} (p : X ⟶ X), p ≫ p = p → p† = p →
      ∃ (Y : E) (v : Y ⟶ X), v ≫ v† = 𝟙 Y ∧ v† ≫ v = p) (d : ℕ) (X : E)
    (hd : Module.finrank ℂ (X ⟶ X) = d) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → E) (u : ∀ i, S i ⟶ X), (∀ i, Simple (S i)) ∧
      (∀ i, u i ≫ (u i)† = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 X := by
  induction d using Nat.strong_induction_on generalizing X with
  | _ d ih =>
  subst hd
  have := hfin X X
  have := daggerPositive_of_functional hfin τ hτ hτ₀
  by_cases hX : 𝟙 X = 0
  · exact ⟨Empty, inferInstance, Empty.elim, fun i ↦ i.elim, fun i ↦ i.elim, fun i ↦ i.elim,
      fun i ↦ i.elim, by simp [hX]⟩
  by_cases H : ∀ x : X ⟶ X, ∃ c : ℂ, x = c • 𝟙 X
  · exact ⟨Unit, inferInstance, fun _ ↦ X, fun _ ↦ 𝟙 X, fun _ ↦ simple_of_forall_smul_id hX H,
      by simp, fun i j hij ↦ absurd rfl hij, by simp⟩
  push Not at H
  obtain ⟨x, hx⟩ := H
  obtain ⟨p, hp₁, hp₂, hp₃, hp₄⟩ := exists_nontrivial_projection (τ X) hτ hτ₀ x hx
  obtain ⟨Y, v, hv₁, hv₂⟩ := hsplit p hp₁ hp₂
  obtain ⟨Z, w, hw₁, hw₂⟩ := hsplit (𝟙 X - p)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, hp₁]) (by simp [hp₂])
  have hvw : v ≫ w† = 0 := by
    have h₁ : v ≫ w† = v ≫ (v† ≫ v) ≫ (w† ≫ w) ≫ w† := by
      simp [reassoc_of% hv₁, hw₁]
    rw [h₁, hv₂, hw₂]
    simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hp₁]
  have hwv : w ≫ v† = 0 := by simpa using congrArg DaggerCategory.dagger hvw
  obtain ⟨ι, _, S, a, hS, ha₁, ha₂, ha₃⟩ :=
    ih _ (finrank_end_lt v hv₁ (by rwa [hv₂])) Y rfl
  obtain ⟨κ, _, T, b, hT, hb₁, hb₂, hb₃⟩ :=
    ih _ (finrank_end_lt w hw₁ (by simpa [hw₂] using hp₃)) Z rfl
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim S T,
    Sum.rec (fun i ↦ a i ≫ v) (fun k ↦ b k ≫ w), ?_, ?_, ?_, ?_⟩
  · rintro (i | k)
    exacts [hS i, hT k]
  · rintro (i | k)
    · simp [reassoc_of% hv₁, ha₁]
    · simp [reassoc_of% hw₁, hb₁]
  · rintro (i | k) (j | l) hne
    · change (a i ≫ v) ≫ (a j ≫ v)† = 0
      simp [reassoc_of% hv₁, ha₂ i j fun h ↦ hne (congrArg _ h)]
    · change (a i ≫ v) ≫ (b l ≫ w)† = 0
      simp [reassoc_of% hvw]
    · change (b k ≫ w) ≫ (a j ≫ v)† = 0
      simp [reassoc_of% hwv]
    · change (b k ≫ w) ≫ (b l ≫ w)† = 0
      simp [reassoc_of% hw₁, hb₂ k l fun h ↦ hne (congrArg _ h)]
  · calc
      _ = v† ≫ (∑ i, (a i)† ≫ a i) ≫ v + w† ≫ (∑ k, (b k)† ≫ b k) ≫ w := by
        simp [Fintype.sum_sum_type, Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by simp [ha₃, hb₃, hv₂, hw₂]

/-- In a linear category with a positive adjoint, finite-dimensional hom spaces and split
projections, every object is an orthogonal direct sum of simple objects. Orthogonal sums of given
objects are not needed for this. -/
theorem exists_orthogonal_decomposition_of_dagger
    (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0)
    (hsplit : ∀ {X : E} (p : X ⟶ X), p ≫ p = p → p† = p →
      ∃ (Y : E) (v : Y ⟶ X), v ≫ v† = 𝟙 Y ∧ v† ≫ v = p) (X : E) :
    ∃ (n : ℕ) (S : Fin n → E) (u : ∀ i, S i ⟶ X), (∀ i, Simple (S i)) ∧
      (∀ i, u i ≫ (u i)† = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → u i ≫ (u j)† = 0) ∧
      ∑ i, (u i)† ≫ u i = 𝟙 X := by
  obtain ⟨ι, _, S, u, hS, hu₁, hu₂, hu₃⟩ :=
    exists_orthogonal_decomposition_aux hfin τ hτ hτ₀ hsplit _ X rfl
  let i := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, S ∘ i, fun k ↦ u (i k), fun k ↦ hS _, fun k ↦ hu₁ _,
    fun k l hkl ↦ hu₂ _ _ (i.injective.ne hkl), ?_⟩
  rw [← hu₃]
  exact i.sum_comp fun k ↦ (u k)† ≫ u k

/-- Orthogonal isometries and their adjoints as a bicone. -/
private noncomputable def orthogonalBicone {ι : Type*} {A : ι → E} {B : E} (v : ∀ i, A i ⟶ B)
    (hv₁ : ∀ i, v i ≫ (v i)† = 𝟙 (A i)) (hv₂ : ∀ i j, i ≠ j → v i ≫ (v j)† = 0) : Bicone A where
  pt := B
  π i := (v i)†
  ι := v
  ι_π i j := by
    split_ifs with h
    · subst h; simpa using hv₁ i
    · exact hv₂ i j h

/-- A linear category with a positive adjoint, finite-dimensional hom spaces, split projections and
finite orthogonal sums is semisimple. -/
theorem isSemisimpleCategory_of_dagger (hfin : ∀ X Y : E, FiniteDimensional ℂ (X ⟶ Y))
    (τ : ∀ X : E, (X ⟶ X) →ₗ[ℂ] ℂ) (hτ : ∀ {X Y : E} (f : X ⟶ Y), 0 ≤ τ X (f ≫ f†))
    (hτ₀ : ∀ {X Y : E} (f : X ⟶ Y), τ X (f ≫ f†) = 0 → f = 0)
    (hsplit : ∀ {X : E} (p : X ⟶ X), p ≫ p = p → p† = p →
      ∃ (Y : E) (v : Y ⟶ X), v ≫ v† = 𝟙 Y ∧ v† ≫ v = p)
    (hsum : ∀ (n : ℕ) (A : Fin n → E), ∃ (B : E) (v : ∀ i, A i ⟶ B), (∀ i, v i ≫ (v i)† = 𝟙 (A i)) ∧
      (∀ i j, i ≠ j → v i ≫ (v j)† = 0) ∧ ∑ i, (v i)† ≫ v i = 𝟙 B) :
    IsSemisimpleCategory E := by
  have hker : HasKernels E := ⟨fun {X Y} f ↦ by
    obtain ⟨p, hp₁, hp₂, hpf, hp⟩ := exists_kernel_projection hfin τ hτ hτ₀ f
    obtain ⟨K, v, hv₁, hv₂⟩ := hsplit p hp₁ hp₂
    have hvf : v ≫ f = 0 := by
      rw [← Category.id_comp (v ≫ f), ← hv₁, Category.assoc, reassoc_of% hv₂, hpf, comp_zero]
    exact ⟨⟨⟨KernelFork.ofι v hvf, KernelFork.IsLimit.ofι v hvf (fun g _ ↦ g ≫ v†)
      (fun g hg ↦ by rw [Category.assoc, hv₂, hp g hg])
      (fun g _ m hm ↦ by rw [← hm, Category.assoc, hv₁, Category.comp_id])⟩⟩⟩⟩
  have hbi : HasFiniteBiproducts E := ⟨fun n ↦ ⟨fun A ↦ by
    obtain ⟨B, v, hv₁, hv₂, hv₃⟩ := hsum n A
    exact hasBiproduct_of_total
      (orthogonalBicone v hv₁ hv₂) hv₃⟩⟩
  refine ⟨fun X ↦ ?_⟩
  obtain ⟨n, S, u, hS, hu₁, hu₂, hu₃⟩ :=
    exists_orthogonal_decomposition_of_dagger hfin τ hτ hτ₀ hsplit X
  exact ⟨n, S, hS, ⟨biproduct.uniqueUpToIso S (isBilimitOfTotal
    (orthogonalBicone u hu₁ hu₂) hu₃)⟩⟩

end CategoryTheory
