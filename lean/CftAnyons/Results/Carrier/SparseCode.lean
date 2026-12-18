/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparsePrefixSpace
public import CftAnyons.Defs.WordShift
public import CftAnyons.Results.Carrier.SparsePrefixes
public import Mathlib.Analysis.InnerProductSpace.Orthogonal

/-!
# The sparse code, its prefix spaces and its shift

Module `sparse-code`. The sparse prefix spaces `sparsePrefixSpace n R V k` decrease with `k`, and
the sparse code `sparsePrefixSpace n R V (n * R)` has dimension `R * d ^ n`. The code is the
orthogonal sum of `R` copies of the space of spin words, one for each offset, and the word shift
of the ring restricts to a unitary of the code that moves each copy to the next one.

## Main results

* `CftAnyons.sparsePrefixSpace_spec`: the order, the first and the last prefix spaces, and the
  dimension of the code.
* `CftAnyons.exists_sparseEmbedding`: the isometries `E s` onto the copies, and the shift `T`.
-/

@[expose] public section

open Module
open scoped InnerProductSpace

namespace CftAnyons

variable {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- The words of a sparse prefix space. -/
private theorem sparsePrefixSpace_eq_span (k : ℕ) :
    sparsePrefixSpace n R V k = Submodule.span ℂ ((fun w ↦ EuclideanSpace.single w 1) ''
      {w | ∃ (s : Fin R) (x : Fin n → V), ∀ t : Fin (n * R), (t : ℕ) < k →
        w t = sparseWord s x t}) := by
  rw [sparsePrefixSpace]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨w, rfl, h⟩
    exact ⟨w, h, rfl⟩
  · rintro ⟨w, h, rfl⟩
    exact ⟨w, rfl, h⟩

/-- The sparse code is spanned by the basis vectors of the sparse words. -/
private theorem sparseCode_eq_span :
    sparsePrefixSpace n R V (n * R) = Submodule.span ℂ (Set.range
      fun p : Fin R × (Fin n → V) ↦ EuclideanSpace.single (sparseWord p.1 p.2) (1 : ℂ)) := by
  rw [sparsePrefixSpace]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨w, rfl, s, x, h⟩
    exact ⟨s, x, by rw [show w = sparseWord s x from funext fun t ↦ h t t.isLt]⟩
  · rintro ⟨s, x, rfl⟩
    exact ⟨_, rfl, s, x, fun _ _ ↦ rfl⟩

/-- The basis vector of a sparse word lies in the sparse code. -/
private theorem single_mem_sparseCode (s : Fin R) (x : Fin n → V) :
    EuclideanSpace.single (sparseWord s x) (1 : ℂ) ∈ sparsePrefixSpace n R V (n * R) := by
  rw [sparseCode_eq_span]
  exact Submodule.subset_span ⟨(s, x), rfl⟩

/-- The sparse prefix spaces decrease, the first one is everything when there are two offsets and a
spin letter, the intersection of those from length `2` on is the code, and the code has dimension
`R * d ^ n`. `module: sparse-code.spaces` -/
theorem sparsePrefixSpace_spec (n R : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (hn : 1 ≤ n) :
    Antitone (sparsePrefixSpace n R V) ∧
    (2 ≤ R → 1 ≤ Fintype.card V → sparsePrefixSpace n R V 1 = ⊤) ∧
    (2 ≤ n * R → ⨅ k : Fin (n * R - 1), sparsePrefixSpace n R V (k + 2) =
      sparsePrefixSpace n R V (n * R)) ∧
    finrank ℂ (sparsePrefixSpace n R V (n * R)) = R * Fintype.card V ^ n := by
  have hanti : Antitone (sparsePrefixSpace n R V) := fun k l hkl ↦ by
    rw [sparsePrefixSpace_eq_span, sparsePrefixSpace_eq_span]
    refine Submodule.span_mono (Set.image_mono fun w ⟨s, x, h⟩ ↦ ⟨s, x, fun t ht ↦ ?_⟩)
    exact h t (ht.trans_le hkl)
  refine ⟨hanti, fun hR hd ↦ ?_, fun hN ↦ ?_, ?_⟩
  · rw [eq_top_iff]
    intro v _
    rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr v]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have hpos : 0 < n * R := Nat.mul_pos hn (by omega)
    obtain ⟨s, x, h⟩ := (sparsePrefix_restrict (V := V) (R := R) hn).2.2 hR hd (w ⟨0, hpos⟩)
    refine ⟨w, EuclideanSpace.basisFun_apply _ _ w, s, x, fun t ht ↦ ?_⟩
    obtain rfl : t = ⟨0, hpos⟩ := Fin.ext (Nat.lt_one_iff.1 ht)
    exact congrFun h 0
  · refine le_antisymm (iInf_le_of_le ⟨n * R - 2, by omega⟩ ?_) (le_iInf fun k ↦ hanti ?_)
    · exact le_of_eq (congrArg _ (by simp only; omega))
    · have := k.isLt
      omega
  · rw [sparseCode_eq_span, finrank_span_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_pi_const]
    have hinj := (card_sparseWords (R := R) (V := V) hn).1
    simpa [Function.comp_def] using
      (EuclideanSpace.basisFun (Fin (n * R) → Option V) ℂ).toBasis.linearIndependent.comp _ hinj

/-- The basis vectors `EuclideanSpace.single x 1` of the spin words. -/
private noncomputable def wordBasis (n : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    Basis (Fin n → V) ℂ (EuclideanSpace ℂ (Fin n → V)) :=
  (EuclideanSpace.basisFun (Fin n → V) ℂ).toBasis

private theorem wordBasis_apply (x : Fin n → V) :
    wordBasis n V x = EuclideanSpace.single x 1 := by
  simp [wordBasis]

private theorem orthonormal_wordBasis : Orthonormal ℂ (wordBasis n V) := by
  simp [wordBasis]

/-- The linear map that sends the spin word `x` to the sparse word with offset `s` and spins `x`. -/
private noncomputable def offsetLinear (s : Fin R) :
    EuclideanSpace ℂ (Fin n → V) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V) :=
  (wordBasis n V).constr ℂ fun x ↦ EuclideanSpace.single (sparseWord s x) (1 : ℂ)

private theorem orthonormal_offsetLinear (hn : 1 ≤ n) (s : Fin R) :
    Orthonormal ℂ (offsetLinear (V := V) s ∘ wordBasis n V) := by
  have hinj : Function.Injective (sparseWord (V := V) (n := n) s) := fun x y h ↦
    congrArg Prod.snd ((card_sparseWords (R := R) (V := V) hn).1
      (a₁ := (s, x)) (a₂ := (s, y)) h)
  have h : offsetLinear (V := V) s ∘ wordBasis n V =
      (fun w ↦ EuclideanSpace.single w (1 : ℂ)) ∘ sparseWord s :=
    funext fun x ↦ Basis.constr_basis _ _ _ x
  rw [h]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ hinj

/-- The isometry into the ambient space that sends the spin word `x` to the sparse word with offset
`s` and spins `x`. -/
private noncomputable def offsetMap (hn : 1 ≤ n) (s : Fin R) :
    EuclideanSpace ℂ (Fin n → V) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V) :=
  (offsetLinear (n := n) (V := V) s).isometryOfOrthonormal (v := wordBasis n V)
    orthonormal_wordBasis (orthonormal_offsetLinear hn s)

private theorem offsetMap_single (hn : 1 ≤ n) (s : Fin R) (x : Fin n → V) :
    offsetMap hn s (EuclideanSpace.single x 1) = EuclideanSpace.single (sparseWord s x) 1 := by
  rw [offsetMap, LinearMap.coe_isometryOfOrthonormal, ← wordBasis_apply, offsetLinear,
    Basis.constr_basis]

private theorem range_offsetMap (hn : 1 ≤ n) (s : Fin R) :
    LinearMap.range (offsetMap (V := V) hn s).toLinearMap = Submodule.span ℂ
      (Set.range fun x : Fin n → V ↦ EuclideanSpace.single (sparseWord s x) (1 : ℂ)) := by
  rw [offsetMap, LinearMap.isometryOfOrthonormal_toLinearMap, offsetLinear, Basis.constr_range]

private theorem offsetMap_mem (hn : 1 ≤ n) (s : Fin R) (x : EuclideanSpace ℂ (Fin n → V)) :
    offsetMap hn s x ∈ sparsePrefixSpace n R V (n * R) := by
  have h : LinearMap.range (offsetMap (V := V) hn s).toLinearMap ≤
      sparsePrefixSpace n R V (n * R) := by
    rw [range_offsetMap]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 fun x ↦ single_mem_sparseCode s x)
  exact h (LinearMap.mem_range_self _ x)

/-- The isometry onto the copy with offset `s` in the sparse code. -/
private noncomputable def sparseEmbedding (hn : 1 ≤ n) (s : Fin R) :
    EuclideanSpace ℂ (Fin n → V) →ₗᵢ[ℂ] sparsePrefixSpace n R V (n * R) where
  toLinearMap := LinearMap.codRestrict _ (offsetMap hn s).toLinearMap (offsetMap_mem hn s)
  norm_map' x := by
    rw [← Submodule.norm_coe]
    exact (offsetMap hn s).norm_map x

/-- The word shift maps the sparse code onto itself. -/
private theorem map_wordShift_sparseCode :
    (sparsePrefixSpace n R V (n * R)).map (wordShift (n * R) (Option V)).toLinearEquiv.toLinearMap =
      sparsePrefixSpace n R V (n * R) := by
  have hrange : Set.range (fun p : Fin R × (Fin n → V) ↦
      EuclideanSpace.single (sparseWord p.1 p.2) (1 : ℂ)) =
      (fun w ↦ EuclideanSpace.single w (1 : ℂ)) ''
        Set.range (fun p : Fin R × (Fin n → V) ↦ sparseWord p.1 p.2) := by
    rw [← Set.range_comp]
    rfl
  rw [sparseCode_eq_span, Submodule.map_span, hrange, ← Set.image_comp]
  congr 1
  have himage := (sparseWords_shift (n := n) (R := R) (V := V)).2.image_eq
  conv_rhs => rw [← himage, ← Set.image_comp]
  refine Set.image_congr fun w _ ↦ ?_
  exact wordShift_single w

/-- The restriction of the word shift to the sparse code. -/
private noncomputable def codeShift (n R : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    sparsePrefixSpace n R V (n * R) ≃ₗᵢ[ℂ] sparsePrefixSpace n R V (n * R) :=
  ((wordShift (n * R) (Option V)).submoduleMap _).trans
    (LinearIsometryEquiv.ofEq _ _ map_wordShift_sparseCode)

/-- The sparse code is the orthogonal sum of `R` isometric copies of the space of spin words, and
the word shift restricts to a unitary `T` of the code that moves each copy to the next one and
rotates the spin word when the offset wraps around. `module: sparse-code.embedding` -/
theorem exists_sparseEmbedding (n R : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (hn : 1 ≤ n) :
    let D := sparsePrefixSpace n R V (n * R)
    ∃ (E : Fin R → EuclideanSpace ℂ (Fin n → V) →ₗᵢ[ℂ] D) (T : D ≃ₗᵢ[ℂ] D),
      (∀ s x, (E s (EuclideanSpace.single x 1) : EuclideanSpace ℂ (Fin (n * R) → Option V)) =
        EuclideanSpace.single (sparseWord s x) 1) ∧
      (∀ v, (T v : EuclideanSpace ℂ (Fin (n * R) → Option V)) = wordShift (n * R) (Option V) v) ∧
      (∀ s r, s ≠ r → ∀ x y, ⟪E s x, E r y⟫_ℂ = 0) ∧ ⨆ s, (E s).toLinearMap.range = ⊤ ∧
      ∀ (s : Fin R) (x), T (E s x) =
        if h : (s : ℕ) + 1 < R then E ⟨s + 1, h⟩ x else E ⟨0, s.pos⟩ (wordShift n V x) := by
  intro D
  refine ⟨sparseEmbedding hn, codeShift n R V, fun s x ↦ offsetMap_single hn s x,
    fun v ↦ rfl, fun s r hsr x y ↦ ?_, ?_, fun s x ↦ ?_⟩
  · -- the copies are orthogonal
    rw [Submodule.coe_inner]
    have hinj := (card_sparseWords (R := R) (V := V) hn).1
    refine Submodule.IsOrtho.inner_eq ?_ (u := offsetMap hn s x)
      (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ y)
    rw [range_offsetMap, range_offsetMap, Submodule.isOrtho_span]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hne : sparseWord s a ≠ sparseWord r b := fun h ↦
      hsr (congrArg Prod.fst (hinj (a₁ := (s, a)) (a₂ := (r, b)) h))
    simp [EuclideanSpace.inner_single_left, hne]
  · -- the copies span the code
    rw [eq_top_iff]
    rintro ⟨v, hv⟩ -
    have hv' : v ∈ Submodule.span ℂ (Set.range fun p : Fin R × (Fin n → V) ↦
        EuclideanSpace.single (sparseWord p.1 p.2) (1 : ℂ)) := by
      rw [← sparseCode_eq_span]
      exact hv
    have hgen : (Set.range fun p : Fin R × (Fin n → V) ↦
        EuclideanSpace.single (sparseWord p.1 p.2) (1 : ℂ)) ⊆
        (⨆ s, LinearMap.range (sparseEmbedding (V := V) hn s).toLinearMap).map D.subtype := by
      rintro _ ⟨⟨s, x⟩, rfl⟩
      exact ⟨sparseEmbedding hn s (EuclideanSpace.single x 1),
        Submodule.mem_iSup_of_mem s (LinearMap.mem_range_self _ _), offsetMap_single hn s x⟩
    obtain ⟨y, hy, hyv⟩ := Submodule.span_le.2 hgen hv'
    obtain rfl : y = ⟨v, hv⟩ := Subtype.ext hyv
    exact hy
  · -- the shift moves each copy to the next one
    have key (r : Fin R) (z : EuclideanSpace ℂ (Fin n → V) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → V))
        (hz : ∀ a, (sparseEmbedding hn r (z (EuclideanSpace.single a 1)) : EuclideanSpace ℂ _) =
          EuclideanSpace.single (sparseWord s a ∘ (finRotate (n * R)).symm) 1) :
        codeShift n R V (sparseEmbedding hn s x) = sparseEmbedding hn r (z x) := by
      have h := (wordBasis n V).ext_linearIsometry (f₁ := (codeShift n R V).toLinearIsometry.comp
        (sparseEmbedding hn s)) (f₂ := (sparseEmbedding hn r).comp z) fun a ↦ by
          refine Subtype.ext ?_
          change wordShift (n * R) (Option V) (offsetMap hn s (wordBasis n V a)) =
            (sparseEmbedding hn r (z (wordBasis n V a)) : EuclideanSpace ℂ _)
          rw [wordBasis_apply, hz]
          exact (congrArg (wordShift (n * R) (Option V)) (offsetMap_single hn s a)).trans
            (wordShift_single _)
      exact congrArg (· x) h
    have hshift := (sparseWords_shift (n := n) (R := R) (V := V)).1 s
    split_ifs with h
    · refine key _ (LinearIsometry.id) fun a ↦ ?_
      rw [LinearIsometry.id_apply, hshift a, dite_eq_left h]
      exact offsetMap_single hn _ a
    · refine key _ (wordShift n V).toLinearIsometry fun a ↦ ?_
      rw [LinearIsometryEquiv.coe_toLinearIsometry, wordShift_single, hshift a, dite_eq_right h]
      exact offsetMap_single hn _ _

end CftAnyons
