/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.HilbertSchmidtSum
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-!
# Hilbert bases indexed by a sum type

## Main results

* `Orthonormal.exists_hilbertBasis`: a total orthonormal family is a Hilbert basis.
* `Orthonormal.exists_hilbertBasis_sum`: an orthonormal family extends to a Hilbert basis.
* `HilbertBasis.exists_prod`: the Hilbert basis of a Hilbert direct sum.
* `Orthonormal.exists_isometryEquiv_prod`: the Hilbert hotel on an orthonormal family, an isometry
  of `E` onto `E ⊕ F`.
* `HilbertBasis.exists_real`: if `e` is a Hilbert basis of a complex Hilbert space, then the vectors
  `e i` and `I • e i` together are a Hilbert basis for the real inner product of
  `ClosedSubmodule`.
-/

@[expose] public section

open Submodule

section RCLike

variable {𝕜 ι κ E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- A vector orthogonal to a Hilbert basis is zero. -/
theorem HilbertBasis.eq_zero_of_inner_eq_zero (b : HilbertBasis ι 𝕜 E) {x : E}
    (h : ∀ i, inner 𝕜 (b i) x = 0) : x = 0 := by
  simpa [h] using (b.tsum_eNorm_inner_sq x).symm

/-- Two vectors with the same coefficients in a Hilbert basis are equal. -/
theorem HilbertBasis.ext_inner (b : HilbertBasis ι 𝕜 E) {x y : E}
    (h : ∀ i, inner 𝕜 (b i) x = inner 𝕜 (b i) y) : x = y :=
  sub_eq_zero.mp <| b.eq_zero_of_inner_eq_zero fun i ↦ by rw [inner_sub_right, h, sub_self]

/-- An orthonormal family to which only zero is orthogonal is a Hilbert basis. -/
theorem Orthonormal.exists_hilbertBasis [CompleteSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v)
    (h : ∀ x, (∀ i, inner 𝕜 (v i) x = 0) → x = 0) : ∃ b : HilbertBasis ι 𝕜 E, ⇑b = v :=
  ⟨.mkOfOrthogonalEqBot hv <| eq_bot_iff.mpr fun x hx ↦
    h x fun i ↦ hx _ (subset_span ⟨i, rfl⟩), HilbertBasis.coe_mkOfOrthogonalEqBot hv _⟩

/-- An orthonormal family in a Hilbert space extends to a Hilbert basis. -/
theorem Orthonormal.exists_hilbertBasis_sum [CompleteSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) :
    ∃ (w : Set E) (b : HilbertBasis (ι ⊕ w) 𝕜 E), ∀ i, b (.inl i) = v i := by
  classical
  obtain ⟨w, b, hw, hb⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  have hi : Function.Injective v := hv.linearIndependent.injective
  let σ : ι ⊕ ↥(w \ Set.range v) → w :=
    Sum.elim (fun i ↦ ⟨v i, hw ⟨i, rfl⟩⟩) fun x ↦ ⟨x, x.2.1⟩
  have hσ : Function.Bijective σ := by
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · refine Function.Injective.sumElim (fun i j h ↦ hi congr(($h : E)))
        (fun x y h ↦ Subtype.ext congr(($h : E))) fun i x h ↦ x.2.2 ⟨i, congr(($h : E))⟩
    · by_cases h : x ∈ Set.range v
      · obtain ⟨i, rfl⟩ := h
        exact ⟨.inl i, rfl⟩
      · exact ⟨.inr ⟨x, hx, h⟩, rfl⟩
  obtain ⟨c, hc⟩ := (b.orthonormal.comp σ hσ.injective).exists_hilbertBasis fun x hx ↦
    b.eq_zero_of_inner_eq_zero (hσ.surjective.forall.mpr hx)
  exact ⟨_, c, fun i ↦ by simp [hc, hb, σ]⟩

/-- The vectors `(b i, 0)` and `(0, c j)` are a Hilbert basis of the Hilbert direct sum. -/
theorem HilbertBasis.exists_prod (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∃ d : HilbertBasis (ι ⊕ κ) 𝕜 (WithLp 2 (E × F)),
      (∀ i, d (.inl i) = .toLp 2 (b i, 0)) ∧ ∀ j, d (.inr j) = .toLp 2 (0, c j) := by
  classical
  have := b.completeSpace
  have := c.completeSpace
  let v : ι ⊕ κ → WithLp 2 (E × F) := Sum.elim (fun i ↦ .toLp 2 (b i, 0)) fun j ↦ .toLp 2 (0, c j)
  have hv : Orthonormal 𝕜 v := by
    have hb := orthonormal_iff_ite.mp b.orthonormal
    have hc := orthonormal_iff_ite.mp c.orthonormal
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j) <;> simp [v, hb, hc]
  obtain ⟨d, hd⟩ := hv.exists_hilbertBasis fun x hx ↦ by
    have h₁ : x.fst = 0 := b.eq_zero_of_inner_eq_zero fun i ↦ by simpa [v] using hx (.inl i)
    have h₂ : x.snd = 0 := c.eq_zero_of_inner_eq_zero fun j ↦ by simpa [v] using hx (.inr j)
    exact WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)
  exact ⟨d, fun i ↦ by simp [hd, v], fun j ↦ by simp [hd, v]⟩

/-- The Hilbert hotel. An orthonormal family `v` in `E` and a Hilbert basis `f` of `F` with a
bijection `σ` of the indices of `v` with those of `v` and `f` together give an isometry of `E` onto
`E ⊕ F` that moves only the span of `v`. -/
theorem Orthonormal.exists_isometryEquiv_prod [CompleteSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v)
    (f : HilbertBasis κ 𝕜 F) (σ : ι ≃ ι ⊕ κ) :
    ∃ T : E ≃ₗᵢ[𝕜] WithLp 2 (E × F),
      (∀ i, T (v i) = Sum.elim (fun j ↦ .toLp 2 (v j, 0)) (fun k ↦ .toLp 2 (0, f k)) (σ i)) ∧
      ∀ x, (∀ i, inner 𝕜 (v i) x = 0) → T x = .toLp 2 (x, 0) := by
  have := f.completeSpace
  obtain ⟨w, b, hb⟩ := hv.exists_hilbertBasis_sum
  obtain ⟨d, hd, hd'⟩ := b.exists_prod f
  let τ : ι ⊕ w ≃ (ι ⊕ w) ⊕ κ := (σ.sumCongr (.refl w)).trans <|
    (Equiv.sumAssoc ι κ w).trans <| ((Equiv.refl ι).sumCongr (.sumComm κ w)).trans
      (Equiv.sumAssoc ι w κ).symm
  obtain ⟨c, hc⟩ := (d.orthonormal.comp τ τ.injective).exists_hilbertBasis fun x hx ↦
    d.eq_zero_of_inner_eq_zero (τ.surjective.forall.mpr hx)
  let T := b.repr.trans c.repr.symm
  have hT (k) : T (b k) = d (τ k) := by
    classical
    simp only [T, LinearIsometryEquiv.trans_apply, b.repr_self, c.repr_symm_single, hc,
      Function.comp_apply]
  have hTv (i) : T (v i) =
      Sum.elim (fun j ↦ .toLp 2 (v j, 0)) (fun k ↦ .toLp 2 (0, f k)) (σ i) := by
    rw [← hb, hT]
    rcases h : σ i with j | k <;> simp [τ, h, hd, hd', hb]
  refine ⟨T, hTv, fun x hx ↦ c.ext_inner fun k ↦ ?_⟩
  have hc' : c k = T (b k) := by rw [hT, hc, Function.comp_apply]
  rw [hc', T.inner_map_map]
  rcases k with i | j
  · rw [hb, hx, hTv]
    rcases σ i with j | k <;> simp [hx]
  · simp [hT, τ, hd]

end RCLike

open scoped ClosedSubmodule in
/-- If `e` is a Hilbert basis of a complex Hilbert space, then the vectors `e i` and `I • e i` are a
Hilbert basis for the real inner product. -/
theorem HilbertBasis.exists_real {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) : ∃ b : HilbertBasis (ι ⊕ ι) ℝ H,
      (∀ i, b (.inl i) = e i) ∧ ∀ i, b (.inr i) = Complex.I • e i := by
  classical
  have := e.completeSpace
  let v : ι ⊕ ι → H := Sum.elim e fun i ↦ Complex.I • e i
  have hv : Orthonormal ℝ v := by
    have he := orthonormal_iff_ite.mp e.orthonormal
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j) <;>
      simp [v, he, ClosedSubmodule.inner_real_eq_re_inner, apply_ite Complex.re,
        apply_ite (Neg.neg : ℝ → ℝ)]
  obtain ⟨b, hb⟩ := hv.exists_hilbertBasis fun x hx ↦ e.eq_zero_of_inner_eq_zero fun i ↦
    Complex.ext (hx (.inl i)) <| by
      simpa [v, ClosedSubmodule.inner_real_eq_re_inner, inner_smul_left] using hx (.inr i)
  exact ⟨b, fun i ↦ by simp [hb, v], fun i ↦ by simp [hb, v]⟩
