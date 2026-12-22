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
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.RealCommutantCriterion

/-!
# Duality of the even algebras of a standard subspace

Let `(c, Ω)` be a Fock representation of `h` on `F` with creation operators `a*(f)`, `j` an
even part and `V` a standard subspace of `h`. The commutant of the even algebra of `V` is the even
algebra of the real orthogonal complement of `V`.

The proof uses no modular theory. By Rieffel's criterion it suffices that no nonzero vector is real
orthogonal to `a ω` and to `i b ω` for self-adjoint `a` and `b` in the two algebras. The vectors
`a ω` and `b ω` contain, up to a power of `i`, the words of even length in the creation operators of
`V` and of its complement. An induction on the length of the words, `inner_creationWords_eq_zero`,
shows that such a vector is orthogonal to all words of even length.

## Main result

* `CftAnyons.evenAlgebra_commutant`: `𝓔(V)' = 𝓔(Vᗮ)`.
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

/-! ### Words of field operators with prescribed adjoint -/

section words

variable [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The complex span of the products `c v₁ ⋯ c vᵣ` of vectors of `V` with `r` of the parity
of `k`. -/
private def fieldWords (c : h →ₗ[ℝ] (F →L[ℂ] F)) (V : Set h) (k : ℕ) : Submodule ℂ (F →L[ℂ] F) :=
  span ℂ {w | ∃ l : List h, (∀ v ∈ l, v ∈ V) ∧ l.length % 2 = k % 2 ∧ (l.map c).prod = w}

omit [CompleteSpace F] in
private theorem fieldWords_congr {V : Set h} {k k' : ℕ} (hk : k % 2 = k' % 2) :
    fieldWords c V k = fieldWords c V k' := by
  simp [fieldWords, hk]

omit [CompleteSpace F] in
private theorem mul_mem_fieldWords {V : Set h} {v : h} (hv : v ∈ V) (k : ℕ) :
    ∀ w ∈ fieldWords c V k, c v * w ∈ fieldWords c V (k + 1) :=
  span_le (p := (fieldWords c V (k + 1)).comap (LinearMap.mulLeft ℂ (c v))).mpr <| by
    rintro _ ⟨l, hl, hlk, rfl⟩
    exact subset_span ⟨v :: l, by simpa [hv] using hl, by simp [Nat.add_mod, hlk], by simp⟩

/-- The graded commutator of a field operator with a word in the fields of `V` is a combination of
words in the fields of `V` of the other parity. -/
private theorem gradedCommutator_mem_fieldWords (hc : IsFockRep c Ω) {V : Set h} (g : h) (k : ℕ) :
    ∀ w ∈ fieldWords c V k, c g * w - (-1 : ℂ) ^ k • (w * c g) ∈ fieldWords c V (k + 1) := by
  have key (l : List h) (hl : ∀ v ∈ l, v ∈ V) : c g * (l.map c).prod -
      (-1 : ℂ) ^ l.length • ((l.map c).prod * c g) ∈ fieldWords c V (l.length + 1) := by
    induction l with
    | nil => simp
    | cons v l ih =>
      have hl' : ∀ w ∈ l, w ∈ V := fun w hw ↦ hl w (List.mem_cons_of_mem v hw)
      have h₁ := mul_mem_fieldWords (hl v List.mem_cons_self) _ _ (ih hl')
      have h₂ : (l.map c).prod ∈ fieldWords c V (l.length + 1 + 1) :=
        subset_span ⟨l, hl', by simp [Nat.add_assoc], rfl⟩
      convert sub_mem (smul_mem _ ((2 * (inner ℂ g v).re : ℝ) : ℂ) h₂) h₁ using 1
      rw [List.map_cons, List.prod_cons, ← mul_assoc, eq_sub_of_add_eq (hc.anticomm g v),
        List.length_cons, pow_succ, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, one_mul,
        mul_assoc, mul_assoc]
      module
  refine span_le (p := (fieldWords c V (k + 1)).comap (LinearMap.mulLeft ℂ (c g) -
    (-1 : ℂ) ^ k • LinearMap.mulRight ℂ (c g))).mpr ?_
  rintro _ ⟨l, hl, hlk, rfl⟩
  have hs : (-1 : ℂ) ^ k = (-1) ^ l.length := by
    rw [neg_one_pow_eq_pow_mod_two, ← hlk, ← neg_one_pow_eq_pow_mod_two]
  have h₁ := key l hl
  rw [fieldWords_congr (k' := k + 1) (by simp [Nat.add_mod, hlk]), ← hs] at h₁
  exact h₁

/-- A word of length `k` in the creation operators of `V` is the value on the vacuum of a
combination `w` of products of fields of `V` with `w† = (-1) ^ (k (k - 1) / 2) w`. -/
private theorem exists_fieldWord (hc : IsFockRep c Ω) {V : Set h} (k : ℕ) :
    ∀ u ∈ creationWords c Ω V k, ∃ w ∈ fieldWords c V k,
      star w = (-1 : ℂ) ^ (k * (k - 1) / 2) • w ∧ w Ω = u := by
  induction k with
  | zero =>
    rintro _ rfl
    exact ⟨1, subset_span ⟨[], by simp⟩, by simp, rfl⟩
  | succ k ih =>
    rintro _ ⟨v, hv, u, hu, rfl⟩
    obtain ⟨w, hw, hws, hwu⟩ := ih u hu
    set ε : ℂ := (-1) ^ (k * (k - 1) / 2)
    set s : ℂ := (-1) ^ k
    have hε : (-1 : ℂ) ^ ((k + 1) * (k + 1 - 1) / 2) = s * ε := by
      rw [Nat.triangle_succ, pow_add, mul_comm]
    have hs : s * s = 1 := by simp [s, ← mul_pow]
    have hs' : (starRingEnd ℂ) s = s := by simp [s]
    refine ⟨(2⁻¹ : ℂ) • (c v * w + s • (w * c v)) -
      (I / 2) • (c (I • v) * w - s • (w * c (I • v))), ?_, ?_, ?_⟩
    · have h₁ := mul_mem_fieldWords hv k w hw
      have h₂ := gradedCommutator_mem_fieldWords hc v k w hw
      have h₃ := gradedCommutator_mem_fieldWords hc (I • v) k w hw
      have h₄ : c v * w + s • (w * c v) = (2 : ℂ) • (c v * w) - (c v * w - s • (w * c v)) := by
        module
      exact h₄ ▸ sub_mem (smul_mem _ _ (sub_mem (smul_mem _ _ h₁) h₂)) (smul_mem _ _ h₃)
    · rw [hε]
      simp only [star_sub, star_add, star_smul, star_mul, hws, (hc.isSelfAdjoint _).star_eq,
        mul_smul_comm, smul_mul_assoc, RCLike.star_def, hs', map_inv₀, map_div₀, conj_I, map_ofNat]
      match_scalars
      · linear_combination (-(ε / 2)) * hs
      · ring
      · linear_combination (-(I * ε / 2)) * hs
      · ring
    · have h₁ : (2⁻¹ : ℂ) • (c v * w + s • (w * c v)) -
          (I / 2) • (c (I • v) * w - s • (w * c (I • v))) =
          fieldCreation c v * w + s • (w * fieldAnnihilation c v) := by
        simp only [fieldCreation, fieldAnnihilation, smul_mul_assoc, mul_smul_comm, sub_mul,
          mul_add]
        module
      rw [h₁]
      simp [hwu, hc.fieldAnnihilation_vacuum]

end words

/-! ### Vacuum vectors of self-adjoint elements -/

section vacuum

variable [CompleteSpace F] [CompleteSpace H] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}
  (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)

include hc hj

/-- A combination of even words in the fields of `V` restricts to an element of the even algebra. -/
private theorem exists_restriction {V : Set h} : ∀ w ∈ fieldWords c V 0,
    ∃ X ∈ evenAlgebra c j V, ∀ x, w (j x) = j (X x) := by
  have hword (l : List h) : (∀ v ∈ l, v ∈ V) → l.length % 2 = 0 →
      ∃ X ∈ evenAlgebra c j V, ∀ x, (l.map c).prod (j x) = j (X x) := by
    induction l using List.twoStepInduction with
    | nil => exact fun _ _ ↦ ⟨1, one_mem _, fun x ↦ rfl⟩
    | singleton v => simp
    | cons_cons v w l ih _ =>
      intro hl hr
      obtain ⟨X, hX, hXl⟩ := ih (fun x hx ↦ hl x (by simp [hx])) (by simpa [Nat.add_assoc] using hr)
      refine ⟨_, mul_mem (generator_mem_evenAlgebra c j (hl v (by simp)) (hl w (by simp))) hX,
        fun x ↦ ?_⟩
      refine Eq.trans ?_ (apply_adjoint_generator (hj.apply_mem_range hc) v w (X x)).symm
      simp [hXl]
  intro w hw
  induction hw using span_induction with
  | mem w hw => obtain ⟨l, hl, hr, rfl⟩ := hw; exact hword l hl hr
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add w w' _ _ h₁ h₂ =>
    obtain ⟨X, hX, hXw⟩ := h₁
    obtain ⟨X', hX', hXw'⟩ := h₂
    exact ⟨X + X', add_mem hX hX', by simp [hXw, hXw']⟩
  | smul z w _ h₁ =>
    obtain ⟨X, hX, hXw⟩ := h₁
    exact ⟨z • X, (evenAlgebra c j V).toStarSubalgebra.smul_mem hX z, by simp [hXw]⟩

/-- Up to the factor `i ^ n` a word of length `2 n` in the creation operators of `V` is the value of
a self-adjoint element of the even algebra on the vacuum. -/
private theorem exists_isSelfAdjoint {ω : H} (hω : j ω = Ω) {V : Set h} (n : ℕ) :
    ∀ u ∈ creationWords c Ω V (2 * n),
      ∃ b ∈ evenAlgebra c j V, IsSelfAdjoint b ∧ j (b ω) = I ^ n • u := by
  intro u hu
  obtain ⟨w, hw, hws, hwu⟩ := exists_fieldWord hc _ u hu
  rw [fieldWords_congr (k := 2 * n) (k' := 0) (by simp)] at hw
  obtain ⟨X, hX, hXw⟩ := exists_restriction hc hj w hw
  have hε : (-1 : ℂ) ^ (2 * n * (2 * n - 1) / 2) = (-1) ^ n := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    cases n with
    | zero => rfl
    | succ n => rw [mul_comm, pow_mul, Odd.neg_one_pow ⟨n, by omega⟩]
  have hXs : star X = (-1 : ℂ) ^ n • X := by
    ext x
    refine _root_.ext_inner_right ℂ fun y ↦ ?_
    calc inner ℂ (star X x) y = inner ℂ (j x) (w (j y)) := by
          rw [star_eq_adjoint, adjoint_inner_left, hXw, j.inner_map_map]
      _ = inner ℂ (star w (j x)) (j y) := by rw [star_eq_adjoint, adjoint_inner_left]
      _ = inner ℂ (((-1 : ℂ) ^ n • X) x) y := by
          rw [hws, hε, smul_apply, hXw, ← map_smul, j.inner_map_map, smul_apply]
  refine ⟨I ^ n • X, (evenAlgebra c j V).toStarSubalgebra.smul_mem hX _, ?_, ?_⟩
  · rw [IsSelfAdjoint, star_smul, hXs, smul_smul, star_pow, ← mul_pow]
    simp
  · rw [smul_apply, map_smul, ← hXw, hω, hwu]

omit [CompleteSpace H] in
/-- A vector of the even part that is orthogonal to all words of even length in the creation
operators is zero. -/
private theorem eq_zero_of_inner_creationWords (y : H)
    (hy : ∀ n, ∀ u ∈ creationWords c Ω Set.univ (2 * n), inner ℂ (j y) u = 0) : y = 0 := by
  let G (r : ℕ) : Submodule ℂ F :=
    span ℂ {u | ∃ m, m % 2 = r % 2 ∧ u ∈ creationWords c Ω Set.univ m}
  have hG (f : h) (r : ℕ) : ∀ x ∈ G r, c f x ∈ G (r + 1) := by
    refine span_le (p := (G (r + 1)).comap (c f).toLinearMap).mpr ?_
    rintro u ⟨m, hm, hu⟩
    change c f u ∈ G (r + 1)
    rw [← fieldAnnihilation_add_fieldCreation c f, add_apply]
    refine add_mem ?_ (subset_span ⟨m + 1, by simp [Nat.add_mod, hm], f, trivial, u, hu, rfl⟩)
    cases m with
    | zero =>
      obtain rfl : u = Ω := hu
      rw [hc.fieldAnnihilation_vacuum]
      exact zero_mem _
    | succ m =>
      have h₁ := fieldAnnihilation_mem_span_creationWords hc (𝕜 := ℂ) (S := Set.univ) (f := f)
        (fun s _ u ↦ ⟨_, rfl⟩) m u (subset_span hu)
      have h₂ : creationWords c Ω Set.univ m ⊆
          {u | ∃ m, m % 2 = (r + 1) % 2 ∧ u ∈ creationWords c Ω Set.univ m} :=
        fun v hv ↦ ⟨m, by omega, hv⟩
      exact span_mono h₂ h₁
  have hG₂ : G 2 = G 0 := by simp [G]
  have hle : Set.range j ⊆ (G 0).topologicalClosure :=
    hj.range_subset (isClosed_topologicalClosure _)
      (le_topologicalClosure _ (subset_span ⟨0, rfl, rfl⟩)) fun f g x hx ↦
        map_mem_closure (f := c f * c g) (c f * c g).continuous hx fun x hx ↦ by
          rw [← hG₂]
          exact hG f 1 _ (hG g 0 x hx)
  have hy' : (G 0).topologicalClosure ≤ (ℂ ∙ j y)ᗮ := by
    refine topologicalClosure_minimal _ (span_le.mpr ?_) (isClosed_orthogonal _)
    rintro u ⟨m, hm, hu⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hy n u hu)
  have h₀ := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hy' (hle ⟨y, rfl⟩))
  rwa [inner_self_eq_zero, map_eq_zero_iff _ j.injective] at h₀

end vacuum

/-- The words of `i S`. -/
private theorem smul_mem_creationWords {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {S S' : Set h}
    (hS : ∀ s ∈ S, I • s ∈ S') (m : ℕ) :
    ∀ u ∈ creationWords c Ω S m, I ^ m • u ∈ creationWords c Ω S' m := by
  induction m with
  | zero =>
    rintro _ rfl
    rw [pow_zero, one_smul]
    rfl
  | succ m ih =>
    rintro _ ⟨s, hs, u, hu, rfl⟩
    refine ⟨I • s, hS s hs, _, ih u hu, ?_⟩
    rw [fieldCreation_smul, smul_apply, map_smul, smul_smul, pow_succ']

/-- **Duality.** The commutant of the even algebra of a standard subspace is the even algebra of its
real orthogonal complement. `module: even-duality.duality` -/
theorem evenAlgebra_commutant [CompleteSpace h] [CompleteSpace F] [CompleteSpace H]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    (V : StandardSubspace h) : (evenAlgebra c j V.toClosedSubmodule).commutant =
      evenAlgebra c j (V.toClosedSubmoduleᗮ : ClosedSubmodule ℝ h) := by
  obtain ⟨ω, hω⟩ := hj.vacuum_mem_range
  have hcomm : ∀ b ∈ evenAlgebra c j (V.toClosedSubmoduleᗮ : ClosedSubmodule ℝ h),
      b ∈ (evenAlgebra c j V.toClosedSubmodule).commutant := fun b hb ↦
    VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ evenAlgebra_commute hc
      (hj.apply_mem_range hc) (fun f hf g hg ↦ mem_orthogonal_iff_re.mp hg f hf) a ha b hb
  refine ((eq_commutant_iff_forall_inner_eq_zero _ _ hcomm ω
    (dense_evenAlgebra_vacuum hc hj V.dense_span hω)).mpr fun ξ h₁ h₂ ↦ ?_).symm
  refine eq_zero_of_inner_creationWords hc hj ξ fun n u hu ↦ ?_
  -- the vector `ζ = (-i) ^ n j ξ` satisfies the hypotheses of the degree induction
  have hζ (u : F) : inner ℂ ((-I) ^ n • j ξ) u = inner ℂ (j ξ) (I ^ n • u) := by
    rw [inner_smul_left, inner_smul_right]
    simp
  have h₀ := inner_creationWords_eq_zero hc V (2 * n) ((-I) ^ n • j ξ) (fun u hu ↦ ?_)
    (fun u hu ↦ ?_) u hu
  · rw [hζ, inner_smul_right] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ I_ne_zero)
  · obtain ⟨b, hb, hbs, hbu⟩ := exists_isSelfAdjoint hc hj hω n u hu
    rw [hζ, ← hbu, j.inner_map_map]
    exact h₁ b hb hbs
  · have hu' := smul_mem_creationWords (S' := (V.toClosedSubmoduleᗮ : ClosedSubmodule ℝ h))
      (fun s hs ↦ ?_) _ u hu
    · obtain ⟨b, hb, hbs, hbu⟩ := exists_isSelfAdjoint hc hj hω n _ hu'
      have h₃ := h₂ b hb hbs
      rw [← j.inner_map_map, hbu, smul_comm, inner_smul_right, ← hζ, pow_mul, I_sq] at h₃
      generalize inner ℂ ((-I) ^ n • j ξ) u = z at h₃ ⊢
      rcases neg_one_pow_eq_or ℂ n with h | h <;> simpa [h] using h₃
    · have hs' : s ∈ V.toClosedSubmodule.symplComp := hs
      rw [← mulI_orthogonal_eq_symplComp, mem_mulI_iff', neg_smul] at hs'
      simpa using V.toClosedSubmoduleᗮ.toSubmodule.neg_mem hs'

end CftAnyons
