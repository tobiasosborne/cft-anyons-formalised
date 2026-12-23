/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# Vectors with a component along the vacuum, and fields in a real orthonormal basis

Let `G ≠ 0` be a vector of a Fock representation on which every annihilation operator acts as some
creation operator. Then `G` is not orthogonal to the vacuum: the inner product of `G` with a word in
`n` creation operators is one with a combination of words with `n - 2` of them.
-/

public section

open Complex ContinuousLinearMap Finset
open scoped ComplexConjugate InnerProductSpace

namespace CftAnyons

/-! ### Vectors with a component along the vacuum -/

section fock

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

/-- The span of the words with fewer than `n` creation operators. -/
private noncomputable def shortWords (c : h →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (n : ℕ) : Submodule ℂ F :=
  Submodule.span ℂ ((fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) '' {l | l.length < n})

variable [CompleteSpace F]

/-- An annihilation operator maps a word to a combination of shorter words. -/
private theorem fieldAnnihilation_word_mem (hc : IsFockRep c Ω) (g : h) (l : List h) :
    fieldAnnihilation c g ((l.map (fieldCreation c)).prod Ω) ∈ shortWords c Ω l.length := by
  induction l with
  | nil => simp [hc.fieldAnnihilation_vacuum]
  | cons f l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hc.fieldAnnihilation_fieldCreation_apply]
    refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, by simp, rfl⟩)) ?_
    have hle : shortWords c Ω l.length ≤
        (shortWords c Ω (f :: l).length).comap (fieldCreation c f).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨l', hl', rfl⟩
      exact Submodule.subset_span ⟨f :: l', by simpa using hl', by simp⟩
    exact hle ih

/-- Let `G` be a vector on which every annihilation operator acts as some creation operator. If `G`
is orthogonal to the vacuum, then `G = 0`. Auxiliary to `module: ising-chain-vacua.antiperiodic`. -/
theorem IsFockRep.eq_zero_of_fieldAnnihilation_eq (hc : IsFockRep c Ω) {G : F}
    (hG : ∀ f, ∃ g, fieldAnnihilation c f G = fieldCreation c g G) (hΩ : ⟪Ω, G⟫_ℂ = 0) : G = 0 := by
  have hword (n : ℕ) : ∀ l : List h, l.length = n →
      ⟪(l.map (fieldCreation c)).prod Ω, G⟫_ℂ = 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro (_ | ⟨f, l⟩) hl
      · simpa using hΩ
      obtain ⟨g, hg⟩ := hG f
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, hc.inner_fieldCreation_left, hg,
        ← inner_conj_symm, hc.inner_fieldCreation_left, inner_conj_symm]
      have hle : shortWords c Ω l.length ≤ (ℂ ∙ G)ᗮ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨l', hl', rfl⟩
        have hl'' : l'.length < l.length := hl'
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
          (ih _ (by simp at hl; omega) l' rfl)
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp
        (hle (fieldAnnihilation_word_mem hc g l))
  refine hc.dense_span_words.eq_zero_of_inner_right ℂ fun x hx ↦ ?_
  have hle : Submodule.span ℂ (Set.range fun l : List h ↦ (l.map (fieldCreation c)).prod Ω) ≤
      (ℂ ∙ G)ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hword _ l rfl)
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hx)

end fock

/-! ### Fields in a real orthonormal basis -/

section basis

variable {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- The expansion in a finite family that is orthonormal for the real part of the inner product and
spans over the real numbers. Auxiliary to `module: ising-chain-vacua.antiperiodic`. -/
theorem sum_re_inner_smul {n : ℕ} {s : ℕ → h}
    (ho : ∀ x < n, ∀ y < n, (⟪s x, s y⟫_ℂ).re = if x = y then 1 else 0)
    (hs : Submodule.span ℝ (s '' Set.Iio n) = ⊤) (f : h) :
    ∑ x ∈ range n, (⟪s x, f⟫_ℂ).re • s x = f := by
  have hf : f ∈ Submodule.span ℝ (s '' Set.Iio n) := hs ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨y, hy, rfl⟩ := hf
    rw [sum_congr rfl fun x hx ↦ by rw [ho x (mem_range.mp hx) y hy]]
    simp [show y < n from hy]
  | zero => simp
  | add f g _ _ hf hg => simp only [inner_add_right, add_re, add_smul, sum_add_distrib, hf, hg]
  | smul t f _ hf =>
    have ht (x : ℕ) : (⟪s x, t • f⟫_ℂ).re = t * (⟪s x, f⟫_ℂ).re := by
      rw [← Complex.coe_smul, inner_smul_right, re_ofReal_mul]
    simp only [ht, mul_smul, ← smul_sum, hf]

variable {n : ℕ} {s : ℕ → h} (hs : ∀ f, ∑ x ∈ range n, (⟪s x, f⟫_ℂ).re • s x = f)
  (c : h →ₗ[ℝ] (F →L[ℂ] F)) (f : h) (ξ : F)

include hs

private theorem field_apply_eq_sum :
    c f ξ = ∑ x ∈ range n, ((⟪s x, f⟫_ℂ).re : ℂ) • c (s x) ξ := by
  conv_lhs => rw [← hs f]
  simp [map_sum, sum_apply]

/-- The annihilation operators in a real orthonormal basis. `db: field-annihilation` -/
theorem fieldAnnihilation_apply_eq_sum :
    fieldAnnihilation c f ξ = (2⁻¹ : ℂ) • ∑ x ∈ range n, ⟪f, s x⟫_ℂ • c (s x) ξ := by
  rw [fieldAnnihilation, smul_apply, add_apply, smul_apply, field_apply_eq_sum hs,
    field_apply_eq_sum hs, smul_sum, ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
  rw [smul_smul, ← add_smul, ← inner_conj_symm f (s x), inner_smul_right]
  congr 1
  generalize ⟪s x, f⟫_ℂ = z
  apply Complex.ext <;> simp

/-- The creation operators in a real orthonormal basis. `db: field-creation` -/
theorem fieldCreation_apply_eq_sum :
    fieldCreation c f ξ = (2⁻¹ : ℂ) • ∑ x ∈ range n, ⟪s x, f⟫_ℂ • c (s x) ξ := by
  rw [fieldCreation, smul_apply, sub_apply, smul_apply, field_apply_eq_sum hs,
    field_apply_eq_sum hs, smul_sum, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
  rw [smul_smul, ← sub_smul, inner_smul_right]
  congr 1
  apply Complex.ext <;> simp

end basis

end CftAnyons
