/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fermion.ShaleStinespring
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Implementers are even or odd, and depend continuously on the map up to phases

Let `U` implement a real-linear isometry `R` between the one-particle spaces of two Fock
representations. Then `U` maps the even part onto the even part or into its orthogonal complement.
The first case holds if the square sum of the defects of `R` is below `4`, because then the vacua
overlap, and it holds along a connected family with one such member. The transition probabilities of
the implementers depend continuously on `R`.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter Topology
open scoped ENNReal

namespace CftAnyons.IsFockRep

variable {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}

/-- The inverse of an implementer of `R` implements the inverse of `R`.
`module: implementer-continuity.even_or_odd` -/
theorem implements_symm {R : h ≃ₗᵢ[ℝ] h₂} {U : F ≃ₗᵢ[ℂ] F₂}
    (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) (g : h₂) (y : F₂) :
    U.symm (c₂ g y) = c (R.symm g) (U.symm y) :=
  U.injective (by simp [hU])

/-- If `U` and `U₀` implement `R` and `R₀`, then `U₀⁻¹ U` implements `R₀⁻¹ R`.
`module: implementer-continuity.continuous` -/
theorem implements_trans_symm {R R₀ : h ≃ₗᵢ[ℝ] h₂} {U U₀ : F ≃ₗᵢ[ℂ] F₂}
    (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) (hU₀ : ∀ f x, U₀ (c f x) = c₂ (R₀ f) (U₀ x))
    (f : h) (x : F) : (U.trans U₀.symm) (c f x) =
      c ((R.trans R₀.symm) f) ((U.trans U₀.symm) x) := by
  simp [hU, implements_symm hU₀]

variable [CompleteSpace F] [CompleteSpace F₂]
  {H H₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

omit [CompleteSpace F] in
/-- The vacuum lies in the range of an even part. `db: fock-even-part` -/
theorem _root_.CftAnyons.IsEvenPart.vacuum_mem_range {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) :
    Ω ∈ Set.range j := by
  rw [hj]
  exact subset_closure ⟨1, one_mem _, rfl⟩

variable [CompleteSpace H] [CompleteSpace H₂]

omit [CompleteSpace F₂] [CompleteSpace H] [CompleteSpace H₂] in
/-- An implementer commutes or anticommutes with the parities. -/
private theorem exists_sign (hc : IsFockRep c Ω) {R : h ≃ₗᵢ[ℝ] h₂} {U : F ≃ₗᵢ[ℂ] F₂}
    (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) {P : F →L[ℂ] F} (hP : P * P = 1)
    (hPc : ∀ f, P * c f = -(c f * P)) {P₂ : F₂ →L[ℂ] F₂} (hP₂ : P₂ * P₂ = 1)
    (hPc₂ : ∀ f, P₂ * c₂ f = -(c₂ f * P₂)) :
    (∀ x, P₂ (U x) = U (P x)) ∨ ∀ x, P₂ (U x) = -U (P x) := by
  have hP' (x) : P (P x) = x := DFunLike.congr_fun hP x
  have hP₂' (x) : P₂ (P₂ x) = x := DFunLike.congr_fun hP₂ x
  have hPc' (f x) : P (c f x) = -c f (P x) := DFunLike.congr_fun (hPc f) x
  have hPc₂' (f x) : P₂ (c₂ f x) = -c₂ f (P₂ x) := DFunLike.congr_fun (hPc₂ f) x
  obtain ⟨z, hz⟩ := hc.eq_smul_one
    (T := (U.symm : F₂ →L[ℂ] F) ∘L P₂ ∘L (U : F →L[ℂ] F₂) ∘L P) fun f ↦
      ContinuousLinearMap.ext fun x ↦ by simp [hPc', hPc₂', hU, implements_symm hU]
  have hz' (x : F) : P₂ (U x) = z • U (P x) := by
    simpa [hP'] using congrArg U (DFunLike.congr_fun hz (P x))
  have hz₁ : z * z = 1 := by
    have h₁ := hP₂' (U Ω)
    rw [hz', map_smul, hz', hP', smul_smul] at h₁
    have hΩ : U Ω ≠ 0 := by
      rw [← norm_ne_zero_iff, U.norm_map, hc.norm_vacuum]
      exact one_ne_zero
    exact smul_left_injective ℂ hΩ (by simpa using h₁)
  rcases mul_self_eq_one_iff.1 hz₁ with rfl | rfl
  · exact .inl fun x ↦ by rw [hz', one_smul]
  · exact .inr fun x ↦ by rw [hz', neg_one_smul]

omit [CompleteSpace F] [CompleteSpace F₂] [CompleteSpace H] [CompleteSpace H₂] in
/-- A unitary that maps the range of `j` onto the range of `j₂` restricts to a unitary. -/
private theorem exists_restrict {j : H →ₗᵢ[ℂ] F} {j₂ : H₂ →ₗᵢ[ℂ] F₂} {U : F ≃ₗᵢ[ℂ] F₂}
    (h : ∀ x, U x ∈ Set.range j₂ ↔ x ∈ Set.range j) :
    ∃ V : H ≃ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x) := by
  choose V hV using fun x ↦ (h (j x)).2 ⟨x, rfl⟩
  let V' : H →ₗᵢ[ℂ] H₂ :=
    { toFun := V
      map_add' := fun x y ↦ j₂.injective (by simp [hV])
      map_smul' := fun z x ↦ j₂.injective (by simp [hV])
      norm_map' := fun x ↦ by
        change ‖V x‖ = ‖x‖
        rw [← j₂.norm_map, hV, U.norm_map, j.norm_map] }
  refine ⟨LinearIsometryEquiv.ofSurjective V' fun y ↦ ?_, hV⟩
  obtain ⟨x, hx⟩ := (h (U.symm (j₂ y))).1 (by simp)
  exact ⟨x, j₂.injective ((hV x).trans (by simp [hx]))⟩

/-- An implementer restricts to a unitary of the even parts, or it maps the even part into the
orthogonal complement of the even part. `module: implementer-continuity.even_or_odd` -/
theorem even_or_odd {h h₂ F F₂ H H₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    {R : h ≃ₗᵢ[ℝ] h₂} (U : F ≃ₗᵢ[ℂ] F₂) (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) :
    (∃ V : H ≃ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x)) ∨ ∀ x y, inner ℂ (j₂ y) (U (j x)) = 0 := by
  obtain ⟨P, -, hP, hPΩ, hPc⟩ := hc.exists_parity
  obtain ⟨P₂, -, hP₂, hPΩ₂, hPc₂⟩ := hc₂.exists_parity
  have hr := hc.mem_range_iff hj hPΩ hPc
  have hr₂ := hc₂.mem_range_iff hj₂ hPΩ₂ hPc₂
  refine (hc.exists_sign hU hP hPc hP₂ hPc₂).imp (fun h ↦ exists_restrict fun x ↦ ?_)
    fun h x y ↦ ?_
  · rw [(hr₂ _).1, (hr x).1, h, U.injective.eq_iff]
  · have h₁ := (hr₂ (U (j x))).2.2 (by rw [h, (hr (j x)).1.1 ⟨x, rfl⟩])
    exact h₁ (j₂ y) ⟨y, rfl⟩

/-- An implementer of a map whose defects have square sum below `4` restricts to a unitary of the
even parts. `module: implementer-continuity.small` -/
theorem even_of_tsum_lt {h h₂ F F₂ H H₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    {R : h ≃ₗᵢ[ℝ] h₂} {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hR : ∑' i, ‖R (e i) + Complex.I • R (Complex.I • e i)‖ₑ ^ 2 < 4)
    (U : F ≃ₗᵢ[ℂ] F₂) (hU : ∀ f x, U (c f x) = c₂ (R f) (U x)) :
    ∃ V : H ≃ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x) := by
  refine (hc.even_or_odd hc₂ hj hj₂ U hU).resolve_right fun h ↦ ?_
  obtain ⟨x, hx⟩ := hj.vacuum_mem_range
  obtain ⟨y, hy⟩ := hj₂.vacuum_mem_range
  have h₁ := hc.one_sub_norm_inner_sq_le hc₂ R U hU e
  rw [← hx, ← hy, h x y] at h₁
  have h₂ := ENNReal.mul_lt_mul_right (a := 4⁻¹) (by simp) (by simp) hR
  rw [ENNReal.inv_mul_cancel (by simp) (by simp)] at h₂
  exact absurd (h₁.trans_lt h₂) (by simp)

/-- The vectors on which a family of isometries converges to the identity form a closed set. -/
private theorem isClosed_setOf_tendsto {F : Type*} [SeminormedAddCommGroup F] {X : Type*}
    {l : Filter X} {T : X → F → F}
    (hT : ∀ s x y, ‖T s x - T s y‖ = ‖x - y‖) :
    IsClosed {x | Tendsto (fun s ↦ T s x) l (𝓝 x)} := by
  refine isClosed_of_closure_subset fun x hx ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hy (ε / 3) (by positivity)] with s hs
  have h₁ : dist (T s x) (T s y) = dist x y := by rw [dist_eq_norm, hT, dist_eq_norm]
  have h₂ := dist_triangle4 (T s x) (T s y) y x
  rw [h₁, dist_comm y x] at h₂
  linarith

/-- Unitaries that implement maps `S s` with `S s f → f` and defects tending to zero converge
strongly to the identity after multiplication by phases. `module: implementer-continuity.continuous`
-/
theorem exists_phase_tendsto (hc : IsFockRep c Ω) {X : Type*} {l : Filter X}
    (S : X → h ≃ₗᵢ[ℝ] h) (W : X → F ≃ₗᵢ[ℂ] F) (hW : ∀ s f x, W s (c f x) = c (S s f) (W s x))
    (hS : ∀ f, Tendsto (fun s ↦ S s f) l (𝓝 f)) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hd : Tendsto (fun s ↦ ∑' i, ‖S s (e i) + Complex.I • S s (Complex.I • e i)‖ₑ ^ 2) l (𝓝 0)) :
    ∃ z : X → ℂ, (∀ s, ‖z s‖ = 1) ∧ ∀ x, Tendsto (fun s ↦ z s • W s x) l (𝓝 x) := by
  choose z hz hza using fun s ↦ RCLike.exists_norm_eq_mul_self (inner ℂ Ω (W s Ω))
  refine ⟨z, hz, ?_⟩
  have hn (s) : ‖W s Ω‖ = 1 := by rw [(W s).norm_map, hc.norm_vacuum]
  have hle (s) : ‖inner ℂ Ω (W s Ω)‖ ≤ 1 := by
    simpa [hn, hc.norm_vacuum] using norm_inner_le_norm (𝕜 := ℂ) Ω (W s Ω)
  -- the overlap with the vacuum tends to one
  have h₁ : Tendsto (fun s ↦ 1 - ‖inner ℂ Ω (W s Ω)‖ ^ 2) l (𝓝 0) := by
    have h₂ : Tendsto (fun s ↦ ENNReal.ofReal (1 - ‖inner ℂ Ω (W s Ω)‖ ^ 2)) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
        fun s ↦ hc.one_sub_norm_inner_sq_le hc (S s) (W s) (hW s) e
      simpa using ENNReal.Tendsto.const_mul hd (a := 4⁻¹) (.inr (by simp))
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₂).congr fun s ↦ ?_
    exact ENNReal.toReal_ofReal (sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (hle s)))
  have hΩ : Tendsto (fun s ↦ z s • W s Ω) l (𝓝 Ω) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm (a := fun s ↦ √(2 * (1 - ‖inner ℂ Ω (W s Ω)‖ ^ 2))) (fun s ↦ ?_)
      (by simpa using (h₁.const_mul 2).sqrt)
    rw [norm_norm, norm_sub_rev]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← hza, norm_smul, hz, hn, hc.norm_vacuum]
    have := hle s
    have := norm_nonneg (inner ℂ Ω (W s Ω))
    simp only [RCLike.ofReal_re]
    nlinarith
  let E : Submodule ℂ F :=
    { carrier := {x | Tendsto (fun s ↦ z s • W s x) l (𝓝 x)}
      add_mem' := fun hx hy ↦ by simpa [smul_add] using Tendsto.add hx hy
      zero_mem' := by simpa using tendsto_const_nhds
      smul_mem' := fun a x hx ↦ by simpa [smul_comm a] using Tendsto.const_smul hx a }
  have hE : E = ⊤ := by
    refine hc.eq_top_of_forall_mem (isClosed_setOf_tendsto fun s x y ↦ ?_) hΩ fun f x hx ↦ ?_
    · rw [← smul_sub, ← map_sub, norm_smul, hz, one_mul, (W s).norm_map]
    · have h₃ : Tendsto (fun s ↦ c (S s f)) l (𝓝 (c f)) :=
        ((continuous_field hc.isSelfAdjoint hc.mul_self).tendsto f).comp (hS f)
      refine ((isBoundedBilinearMap_apply.continuous.tendsto (c f, x)).comp
        (h₃.prodMk_nhds hx)).congr fun s ↦ ?_
      simp [hW]
  exact fun x ↦ (hE ▸ Submodule.mem_top : x ∈ E)

/-- The transition probabilities of the implementers `U s` of `R s` are continuous at `s₀` if `R` is
strongly continuous there and the defects of `(R s₀)⁻¹ R s` tend to zero.
`module: implementer-continuity.continuous` -/
theorem continuousAt_norm_inner {h h₂ F F₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (_hc₂ : IsFockRep c₂ Ω₂)
    {X : Type*} [TopologicalSpace X] (R : X → h ≃ₗᵢ[ℝ] h₂) (U : X → F ≃ₗᵢ[ℂ] F₂)
    (hU : ∀ s f x, U s (c f x) = c₂ (R s f) (U s x)) (s₀ : X)
    (hR : ∀ f, ContinuousAt (fun s ↦ R s f) s₀) {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hd : Tendsto (fun s ↦ ∑' i, ‖(R s₀).symm (R s (e i)) +
      Complex.I • (R s₀).symm (R s (Complex.I • e i))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0))
    (ξ : F) (η : F₂) : ContinuousAt (fun s ↦ ‖inner ℂ η (U s ξ)‖) s₀ := by
  obtain ⟨z, hz, hlim⟩ := hc.exists_phase_tendsto (fun s ↦ (R s).trans (R s₀).symm)
    (fun s ↦ (U s).trans (U s₀).symm) (fun s ↦ implements_trans_symm (hU s) (hU s₀))
    (fun f ↦ by simpa [Function.comp_def] using ((R s₀).symm.continuous.tendsto _).comp (hR f)) e hd
  have h₁ (y : F₂) : inner ℂ ((U s₀).symm η) ((U s₀).symm y) = inner ℂ η y :=
    (U s₀).symm.inner_map_map η y
  have h₂ := ((tendsto_const_nhds (x := (U s₀).symm η)).inner (𝕜 := ℂ) (hlim ξ)).norm
  rw [← (U s₀).symm_apply_apply ξ, h₁, (U s₀).symm_apply_apply] at h₂
  refine h₂.congr fun s ↦ ?_
  rw [inner_smul_right, norm_mul, hz, one_mul]
  exact congrArg norm (h₁ _)

/-- Along a preconnected family of maps `R s` whose relative defects tend to zero, every implementer
restricts to a unitary of the even parts if one of the maps has defects of square sum below `4`.
`module: implementer-continuity.connected` -/
theorem even_of_preconnected {h h₂ F F₂ H H₂ : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₂ : H₂ →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (R : X → h ≃ₗᵢ[ℝ] h₂)
    {ι : Type*} (e : HilbertBasis ι ℂ h)
    (hd : ∀ s₀, Tendsto (fun s ↦ ∑' i, ‖(R s₀).symm (R s (e i)) +
      Complex.I • (R s₀).symm (R s (Complex.I • e i))‖ₑ ^ 2) (𝓝 s₀) (𝓝 0))
    {s₁ : X} (h₁ : ∑' i, ‖R s₁ (e i) + Complex.I • R s₁ (Complex.I • e i)‖ₑ ^ 2 < 4)
    (s : X) (U : F ≃ₗᵢ[ℂ] F₂) (hU : ∀ f x, U (c f x) = c₂ (R s f) (U x)) :
    ∃ V : H ≃ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x) := by
  let G : Set X := {s | ∃ U : F ≃ₗᵢ[ℂ] F₂, (∀ f x, U (c f x) = c₂ (R s f) (U x)) ∧
    ∃ V : H ≃ₗᵢ[ℂ] H₂, ∀ x, j₂ (V x) = U (j x)}
  -- membership in `G` is locally constant
  have hG (s₀ : X) : ∀ᶠ s in 𝓝 s₀, s ∈ G ↔ s₀ ∈ G := by
    filter_upwards [(hd s₀).eventually_lt_const (show (0 : ℝ≥0∞) < 4 by simp)] with s hs
    obtain ⟨W, hW⟩ := hc.exists_implementer_of_tsum_ne_top hc ((R s).trans (R s₀).symm) e
      (hs.trans ENNReal.coe_lt_top).ne
    obtain ⟨V, hV⟩ := hc.even_of_tsum_lt hc hj hj (R := (R s).trans (R s₀).symm) e hs W hW
    constructor
    · rintro ⟨U, hU, V', hV'⟩
      refine ⟨W.symm.trans U, fun f x ↦ ?_, V.symm.trans V', fun x ↦ ?_⟩
      · simp [implements_symm hW, hU]
      · have : W.symm (j x) = j (V.symm x) := W.injective (by simp [← hV])
        simp [this, hV']
    · rintro ⟨U, hU, V', hV'⟩
      exact ⟨W.trans U, fun f x ↦ by simp [hW, hU], V.trans V', fun x ↦ by simp [← hV, hV']⟩
  have hcl : IsClopen G := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_),
      isOpen_iff_mem_nhds.2 fun s₀ hs₀ ↦ ?_⟩
    · filter_upwards [hG s₀] with s hs using fun h ↦ hs₀ (hs.1 h)
    · filter_upwards [hG s₀] with s hs using hs.2 hs₀
  obtain ⟨U₁, hU₁⟩ := hc.exists_implementer_of_tsum_ne_top hc₂ (R s₁) e
    (h₁.trans ENNReal.coe_lt_top).ne
  have hs₁ : s₁ ∈ G := ⟨U₁, hU₁, hc.even_of_tsum_lt hc₂ hj hj₂ e h₁ U₁ hU₁⟩
  obtain ⟨U', hU', V', hV'⟩ := (hcl.eq_univ ⟨s₁, hs₁⟩ ▸ Set.mem_univ s : s ∈ G)
  obtain ⟨z, hz, hUz⟩ := hc.exists_eq_smul_of_implements hU' hU
  refine exists_restrict fun x ↦ ?_
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hmem (y : F₂) :
      z • y ∈ LinearMap.range j₂.toLinearMap ↔ y ∈ LinearMap.range j₂.toLinearMap :=
    Submodule.smul_mem_iff _ hz₀
  rw [hUz]
  refine (hmem _).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine ⟨V'.symm y, U'.injective ?_⟩
    rw [← hV', V'.apply_symm_apply]
    exact hy
  · rintro ⟨y, rfl⟩
    exact ⟨V' y, hV' y⟩

end CftAnyons.IsFockRep
