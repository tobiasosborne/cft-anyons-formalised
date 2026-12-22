/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.ForMathlib.InvariantClosureProjection
import CftAnyons.ForMathlib.ProdL2Operators
import CftAnyons.ForMathlib.SelfAdjointParts

/-!
# A cyclic vector detects the commutant through real subspaces

Let `M` and `N` be commuting von Neumann algebras and `ω` a cyclic vector for `M`. Then `N` is the
commutant of `M` if and only if no nonzero vector is real orthogonal to `a ω` and to `i b ω` for all
self-adjoint `a ∈ M` and `b ∈ N`. The two steps are stated for a vector that need not be cyclic.
-/

@[expose] public section

open Complex ContinuousLinearMap WithLp

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `P` be a projection, `X` a subset of its range, and `⟪w, v⟫` real for `v ∈ X` and `w ∈ Y`.
If no nonzero vector of the range is real orthogonal to `X` and `i Y`, then vectors `η` and `θ` of
the range, with `η` real orthogonal to `X` and `θ` to `i Y`, are real orthogonal.
`module: real-commutant-criterion.pairing` -/
theorem re_inner_eq_zero_of_forall_eq_zero
    {P : H →L[ℂ] H} (hP : IsStarProjection P) {X Y : Set H} (hX : ∀ v ∈ X, P v = v)
    (hYX : ∀ v ∈ X, ∀ w ∈ Y, (inner ℂ w v).im = 0)
    (h₀ : ∀ ζ : H, P ζ = ζ → (∀ v ∈ X, (inner ℂ ζ v).re = 0) →
      (∀ w ∈ Y, (inner ℂ ζ w).im = 0) → ζ = 0)
    {η θ : H} (hη : P η = η) (hθ : P θ = θ) (hηX : ∀ v ∈ X, (inner ℂ η v).re = 0)
    (hθY : ∀ w ∈ Y, (inner ℂ θ w).im = 0) : (inner ℂ η θ).re = 0 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  have hre (u v : H) : inner ℝ u v = (inner ℂ u v).re := rfl
  have hPs (u v : H) : inner ℂ (P u) v = inner ℂ u (P v) := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, hP.isSelfAdjoint.star_eq]
  have him (u v : H) (h : (inner ℂ u v).im = 0) : (inner ℂ v u).im = 0 := by
    rw [← inner_conj_symm, conj_im, h, neg_zero]
  -- `W` is the real orthogonal complement of `i P Y`, and `u` is the component of `η` in `W`
  let W : Submodule ℝ H := (Submodule.span ℝ ((fun w ↦ I • P w) '' Y))ᗮ
  have hW (s : H) : s ∈ W ↔ ∀ w ∈ Y, (inner ℂ w (P s)).im = 0 := by
    simp only [W, Submodule.mem_orthogonal]
    refine ⟨fun h w hw ↦ ?_, fun h z hz ↦ ?_⟩
    · simpa [hre, hPs, inner_smul_left] using h _ (Submodule.subset_span ⟨w, hw, rfl⟩)
    · induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨w, hw, rfl⟩ := hz; simpa [hre, hPs, inner_smul_left] using h w hw
      | zero => exact inner_zero_left _
      | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
      | smul r z _ hz => rw [inner_smul_left, hz, mul_zero]
  let u := W.starProjection η
  have hu : ∀ s ∈ W, (inner ℂ (η - u) s).re = 0 := W.starProjection_inner_eq_zero η
  have hPu : P u = u := by
    have hPP (v : H) : P (P v) = P v := congr($hP.isIdempotentElem.eq v)
    have hz : η - u - P (η - u) = 0 := by
      refine (re_inner_self_nonpos (𝕜 := ℂ)).mp (le_of_eq ?_)
      have h := hu (η - u - P (η - u)) ((hW _).mpr fun w _ ↦ by simp [hPP])
      rwa [inner_sub_left (η - u), hPs, map_sub P (η - u), hPP, sub_self, inner_zero_right,
        sub_zero]
    simpa [hη, sub_eq_zero] using hz
  have hu₀ : u = 0 := by
    refine h₀ u hPu (fun v hv ↦ ?_) fun w hw ↦ him _ _ ?_
    · have := hu v ((hW v).mpr fun w hw ↦ by rw [hX v hv]; exact hYX v hv w hw)
      rw [inner_sub_left, sub_re, hηX v hv] at this
      linarith
    · rw [← hPu]
      exact (hW u).mp (W.starProjection_apply_mem η) w hw
  simpa [hu₀] using hu θ ((hW θ).mpr fun w hw ↦ by rw [hθ]; exact him _ _ (hθY w hw))

/-- The complex form of the local criterion. The projection onto the closed orbit of `(ω, ξ)` in two
copies of `H` has a corner in the commutant, and the second identity at that corner says that the
projection fixes `(ω, 0)` and annihilates `(ξ, 0)`. -/
private theorem eq_zero_of_mem_closure_of_forall_inner (M : VonNeumannAlgebra H) {ω ξ : H}
    (hξ : ξ ∈ closure ((fun a : H →L[ℂ] H ↦ a ω) '' (M : Set (H →L[ℂ] H))))
    (h₁ : ∀ a ∈ M, inner ℂ ξ (a ω) + inner ℂ ω (a ξ) = 0)
    (h₂ : ∀ c ∈ M.commutant, inner ℂ ξ (c ω) = inner ℂ ω (c ξ)) : ξ = 0 := by
  -- the diagonal action `δ` of `M` on two copies of `H`, and the projection `E` onto the closed
  -- orbit of `(ω, ξ)`
  choose δ hδ using fun a : H →L[ℂ] H ↦ exists_diag (𝕜 := ℂ) a a
  let U : Submodule ℂ (WithLp 2 (H × H)) := M.toStarSubalgebra.toSubalgebra.toSubmodule.map
    ((WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap ∘ₗ
      (ContinuousLinearMap.apply ℂ H ω).toLinearMap.prod
        (ContinuousLinearMap.apply ℂ H ξ).toLinearMap)
  have hmem : ∀ a ∈ M, toLp 2 (a ω, a ξ) ∈ U := fun a ha ↦ ⟨a, ha, rfl⟩
  have hinv : ∀ a ∈ M, ∀ v ∈ U, δ a v ∈ U := by
    rintro a ha _ ⟨b, hb, rfl⟩
    exact (hδ a (b ω) (b ξ)).symm ▸ hmem (a * b) (mul_mem ha hb)
  let E := U.topologicalClosure.starProjection
  have hE : ∀ a ∈ M, ∀ x y, E (toLp 2 (a x, a y)) = δ a (E (toLp 2 (x, y))) := by
    intro a ha x y
    rw [← hδ]
    refine U.starProjection_topologicalClosure_apply_comm (hinv a ha) ?_ _
    rw [show (δ a).adjoint = δ (star a) from
      ext_toLp fun x y ↦ by rw [adjoint_toLp_of_diag (hδ a), hδ, star_eq_adjoint]]
    exact hinv _ (star_mem ha)
  have hEs (v : WithLp 2 (H × H)) : inner ℂ (E v) (E v) = inner ℂ v (E v) := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ v)]
  have hωξ : E (toLp 2 (ω, ξ)) = toLp 2 (ω, ξ) :=
    Submodule.starProjection_eq_self_iff.mpr (U.le_topologicalClosure (hmem 1 (one_mem M)))
  have hξω : E (toLp 2 (ξ, ω)) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_closure,
      Submodule.mem_orthogonal']
    rintro _ ⟨a, ha, rfl⟩
    exact (prod_inner_apply _ _).trans (h₁ a ha)
  -- the corner `e` of `E` commutes with `M`
  let e : H →L[ℂ] H := (fstL 2 ℂ H H) ∘L E ∘L
    (prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L .inr ℂ H H
  have he (u v : H) : inner ℂ (toLp 2 (u, 0)) (E (toLp 2 (0, v))) = inner ℂ u (e v) := by
    rw [prod_inner_apply]
    simp [e]
  have heM : e ∈ M.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ by
    ext v
    have h := hE a ha 0 v
    rw [map_zero] at h
    exact (congrArg WithLp.fst (h.trans (hδ a _ _))).symm
  have hadd (u v : H) : E (toLp 2 (u, v)) = E (toLp 2 (u, 0)) + E (toLp 2 (0, v)) := by
    rw [← map_add, ← toLp_add]
    simp
  have hsum : ‖E (toLp 2 (ξ, 0))‖ ^ 2 + ‖toLp 2 (ω, 0) - E (toLp 2 (ω, 0))‖ ^ 2 = 0 := by
    have h₃ : inner ℂ (toLp 2 (ξ, 0)) (E (toLp 2 (ξ, 0))) = -inner ℂ ξ (e ω) := by
      rw [← he, ← inner_neg_right, ← eq_neg_of_add_eq_zero_left ((hadd ξ ω).symm.trans hξω)]
    have h₄ : inner ℂ (toLp 2 (ω, (0 : H))) (toLp 2 (ω, (0 : H))) =
        inner ℂ (toLp 2 (ω, 0)) (E (toLp 2 (ω, 0))) + inner ℂ ω (e ξ) := by
      rw [← he, ← inner_add_right, ← hadd, hωξ]
      simp [prod_inner_apply]
    have h₅ := Submodule.inner_starProjection_left_eq_right U.topologicalClosure
      (toLp 2 (ω, 0)) (toLp 2 (ω, 0))
    rw [← ofReal_inj]
    push_cast
    rw [← coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
      ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      hEs, hEs, h₃, h₄, h₅, h₂ e heM]
    ring
  obtain ⟨h₆, h₇⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
  rw [sq_eq_zero_iff, norm_eq_zero] at h₆ h₇
  -- `E` fixes `(a ω, 0)` for every `a` in `M`, so by continuity it fixes `(ξ, 0)`
  have hfix : ξ ∈ {v : H | E (toLp 2 (v, 0)) = toLp 2 (v, 0)} := by
    have hc : Continuous fun v : H ↦ toLp 2 (v, (0 : H)) :=
      (prod_continuous_toLp 2 H H).comp (by fun_prop)
    refine closure_minimal ?_ (isClosed_eq (E.continuous.comp hc) hc) hξ
    rintro _ ⟨a, ha, rfl⟩
    have h := hE a ha ω 0
    rwa [← sub_eq_zero.mp h₇, hδ, map_zero] at h
  exact congrArg WithLp.fst (hfix.symm.trans h₆)

/-- A vector `ξ` in the closure of `M ω` is zero if it is real orthogonal to `a ω` and to `i c ω`
for all self-adjoint `a` in `M` and `c` in its commutant.
`module: real-commutant-criterion.local` -/
theorem eq_zero_of_mem_closure_of_forall_inner_eq_zero
    (M : VonNeumannAlgebra H) {ω ξ : H}
    (hξ : ξ ∈ closure ((fun a : H →L[ℂ] H ↦ a ω) '' (M : Set (H →L[ℂ] H))))
    (hM : ∀ a ∈ M, IsSelfAdjoint a → (inner ℂ ξ (a ω)).re = 0)
    (hM' : ∀ c ∈ M.commutant, IsSelfAdjoint c → (inner ℂ ξ (c ω)).im = 0) : ξ = 0 := by
  refine eq_zero_of_mem_closure_of_forall_inner M hξ ?_ ?_
  · -- the real parts vanish, so the inner products are antisymmetric
    have hsa : ∀ a ∈ M, IsSelfAdjoint a → inner ℂ ξ (a ω) + inner ℂ ω (a ξ) = 0 := by
      intro a ha hs
      have hsym : inner ℂ (a ω) ξ = inner ℂ ω (a ξ) := hs.isSymmetric ω ξ
      rw [← hsym, ← inner_conj_symm (a ω), add_conj, hM a ha hs, mul_zero, ofReal_zero]
    intro a ha
    obtain ⟨b, hb, c, hc, hb', hc', rfl⟩ := VonNeumannAlgebra.exists_eq_add_I_smul ha
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    linear_combination hsa b hb hb' + I * hsa c hc hc'
  · -- the imaginary parts vanish, so the inner products are symmetric
    have hsa : ∀ c ∈ M.commutant, IsSelfAdjoint c → inner ℂ ξ (c ω) = inner ℂ ω (c ξ) := by
      intro c hc hs
      have hsym : inner ℂ (c ω) ξ = inner ℂ ω (c ξ) := hs.isSymmetric ω ξ
      rw [← hsym, ← inner_conj_symm (c ω), conj_eq_iff_im.mpr (hM' c hc hs)]
    intro a ha
    obtain ⟨b, hb, c, hc, hb', hc', rfl⟩ := VonNeumannAlgebra.exists_eq_add_I_smul ha
    simp only [add_apply, smul_apply, inner_add_right, inner_smul_right]
    linear_combination hsa b hb hb' + I * hsa c hc hc'

/-- Let `ω` be cyclic for `M`, and let `N` commute with `M`. Then `N` is the commutant of `M` if and
only if no nonzero vector is real orthogonal to `a ω` and to `i b ω` for all self-adjoint `a` in `M`
and `b` in `N`. `module: real-commutant-criterion.iff` -/
theorem eq_commutant_iff_forall_inner_eq_zero
    (M N : VonNeumannAlgebra H) (hN : ∀ b ∈ N, b ∈ M.commutant) (ω : H)
    (hω : Dense ((fun a : H →L[ℂ] H ↦ a ω) '' (M : Set (H →L[ℂ] H)))) :
    N = M.commutant ↔ ∀ ξ : H, (∀ a ∈ M, IsSelfAdjoint a → (inner ℂ ξ (a ω)).re = 0) →
      (∀ b ∈ N, IsSelfAdjoint b → (inner ℂ ξ (b ω)).im = 0) → ξ = 0 := by
  refine ⟨?_, fun h₀ ↦ ?_⟩
  · rintro rfl ξ
    exact eq_zero_of_mem_closure_of_forall_inner_eq_zero M (hω ξ)
  have hcomm {a b : H →L[ℂ] H} (ha : a ∈ M) (hb : b ∈ M.commutant) : Commute a b :=
    VonNeumannAlgebra.mem_commutant_iff.mp hb a ha
  have hMN {a : H →L[ℂ] H} (ha : a ∈ M) : a ∈ N.commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ (hcomm ha (hN b hb)).symm.eq
  -- the pairing with `P = 1`, for `i x ω` and `s ω`
  have h₁ : ∀ x ∈ M.commutant, IsSelfAdjoint x → ∀ s ∈ N.commutant, IsSelfAdjoint s →
      (inner ℂ (x ω) (s ω)).im = 0 := by
    intro x hx hx' s hs hs'
    have h := re_inner_eq_zero_of_forall_eq_zero (.one _)
      (X := {v | ∃ a ∈ M, IsSelfAdjoint a ∧ a ω = v})
      (Y := {w | ∃ b ∈ N, IsSelfAdjoint b ∧ b ω = w})
      (η := I • x ω) (θ := s ω) (fun _ _ ↦ rfl) ?_ ?_ rfl rfl ?_ ?_
    · simpa [inner_smul_left] using h
    · rintro _ ⟨a, ha, ha', rfl⟩ _ ⟨b, hb, hb', rfl⟩
      exact hb'.im_inner_apply_apply_eq_zero ha' (hcomm ha (hN b hb)).symm ω
    · exact fun ζ _ hX hY ↦ h₀ ζ (fun a ha ha' ↦ hX _ ⟨a, ha, ha', rfl⟩)
        fun b hb hb' ↦ hY _ ⟨b, hb, hb', rfl⟩
    · rintro _ ⟨a, ha, ha', rfl⟩
      simpa [inner_smul_left] using hx'.im_inner_apply_apply_eq_zero ha' (hcomm ha hx).symm ω
    · rintro _ ⟨b, hb, hb', rfl⟩
      exact hs'.im_inner_apply_apply_eq_zero hb'
        (VonNeumannAlgebra.mem_commutant_iff.mp hs b hb).symm ω
  refine SetLike.ext fun x ↦ ⟨hN x, fun hx ↦ ?_⟩
  rw [← N.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro s hs
  -- compare matrix coefficients between vectors `a ω` and `b ω`
  refine DFunLike.coe_injective (Continuous.ext_on hω (s * x).continuous (x * s).continuous ?_)
  rintro _ ⟨b, hb, rfl⟩
  refine hω.eq_of_inner_right ℂ ?_
  rintro _ ⟨a, ha, rfl⟩
  have h := VonNeumannAlgebra.inner_apply_apply_comm h₁ hx
    (mul_mem (mul_mem (hMN (star_mem ha)) hs) (hMN hb))
  have hxa (v : H) : x (star a v) = star a (x v) := congr($((hcomm (star_mem ha) hx).eq) v).symm
  have hxb : x (b ω) = b (x ω) := congr($((hcomm hb hx).eq) ω).symm
  simp only [mul_apply_eq_comp, hxa] at h
  simpa only [star_eq_adjoint, adjoint_inner_right, mul_apply_eq_comp, hxb] using h.symm

end CftAnyons
