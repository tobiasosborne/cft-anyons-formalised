/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import CftAnyons.Defs.FieldAnnihilation
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules

/-!
# Weak limits of products of two field operators

Let `(c, Ω)` be a Fock representation of `h` on `F`. A bounded family of operators that commutes
with the field in the limit converges weakly to a scalar, the limit of its vacuum expectations. If
`x i` and `y i` are bounded families in `h` that tend weakly to zero for the real part of the inner
product, while `⟪x i, y i⟫` tends to `z`, then `c (x i) * c (y i)` is such a family, and it tends
weakly to `z`.

If all `x i` lie in `V` and all `y i` in `W`, then `c f₀ * c (x i)` and `c (y i) * c g₀` are
products of two fields of `V` and of two fields of `W`. So for `z ≠ 0` an operator that commutes
with the even algebras of `V` and of `W` commutes with that of `V ∪ W`.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace CftAnyons

variable {h F H ι : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {l : Filter ι}

/-- A bounded family of operators that commutes with the field in the limit and whose vacuum
expectations tend to zero tends weakly to zero. Auxiliary to
`module: localised-even-duality.additive`. -/
theorem IsFockRep.tendsto_inner_apply_zero (hc : IsFockRep c Ω) {Y : ι → F →L[ℂ] F} {C : ℝ}
    (hY : ∀ i, ‖Y i‖ ≤ C) (hcomm : ∀ f x, Tendsto (fun i ↦ Y i (c f x) - c f (Y i x)) l (𝓝 0))
    (hΩ : Tendsto (fun i ↦ inner ℂ Ω (Y i Ω)) l (𝓝 0)) (x y : F) :
    Tendsto (fun i ↦ inner ℂ x (Y i y)) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hC : 0 ≤ C := (norm_nonneg _).trans (hY hl.nonempty.some)
  -- The vacuum as the left vector: creation operators map to its orthogonal complement.
  have hvac (y : F) : Tendsto (fun i ↦ inner ℂ Ω (Y i y)) l (𝓝 0) := by
    refine tendsto_apply_of_bounded_of_dense_span (T := fun i ↦ innerSL ℂ Ω ∘L Y i) (S := 0)
      hc.dense_span_words hC (.of_forall fun i ↦ ?_) ?_ y
    · rw [sub_zero]
      refine (opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm, hc.norm_vacuum, one_mul]
      exact hY i
    · rintro _ ⟨w, rfl⟩
      cases w with
      | nil => simpa using hΩ
      | cons f w =>
        set v := (w.map (fieldCreation c)).prod Ω
        have h₁ := ((hcomm f v).sub ((hcomm (Complex.I • f) v).const_smul Complex.I)).const_smul
          (2⁻¹ : ℂ)
        have h₂ : Tendsto (fun i ↦ inner ℂ Ω (Y i (fieldCreation c f v) -
            fieldCreation c f (Y i v))) l (𝓝 0) := by
          rw [← inner_zero_right (𝕜 := ℂ) Ω]
          refine tendsto_const_nhds.inner ?_
          convert h₁ using 2
          · simp only [fieldCreation, smul_apply, sub_apply, map_smul, map_sub]
            module
          · simp
        refine h₂.congr fun i ↦ ?_
        have h₃ : inner ℂ Ω (fieldCreation c f (Y i v)) = 0 := by
          rw [← inner_conj_symm, hc.inner_fieldCreation_left, hc.fieldAnnihilation_vacuum]
          simp
        rw [inner_sub_right, h₃, sub_zero]
        simp [v]
  -- The left vectors with the claim are invariant under the field.
  let W : Submodule ℂ F :=
    { carrier := {x | ∀ y, Tendsto (fun i ↦ inner ℂ x (Y i y)) l (𝓝 0)}
      zero_mem' := fun y ↦ by simp
      add_mem' := fun {a b} ha hb y ↦ by simpa [inner_add_left] using (ha y).add (hb y)
      smul_mem' := fun z a ha y ↦ by
        simpa [inner_smul_left] using (ha y).mul_const (starRingEnd ℂ z) }
  have hW : Dense (W : Set F) := by
    refine hc.dense_of_forall_mem hvac fun f x (hx : ∀ y, _) y ↦ ?_
    have h₁ : Tendsto (fun i ↦ inner ℂ x (Y i (c f y) - c f (Y i y))) l (𝓝 0) := by
      rw [← inner_zero_right (𝕜 := ℂ) x]
      exact tendsto_const_nhds.inner (hcomm f y)
    have h₂ := (hx (c f y)).sub h₁
    rw [sub_zero] at h₂
    refine h₂.congr fun i ↦ ?_
    rw [inner_sub_right, sub_sub_cancel, ← adjoint_inner_left, (hc.isSelfAdjoint f).adjoint_eq]
  refine hW.tendsto_nhds_const_of_eventually_dist_le (f := fun i x ↦ inner ℂ x (Y i y))
    (K := C * ‖y‖) (by positivity) (.of_forall fun i a b ↦ ?_) (fun a ha ↦ ha y) x
  rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left, mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((Y i).le_of_opNorm_le (hY i) y) (norm_nonneg _))

/-- If the bounded families `x i` and `y i` tend weakly to zero for the real part of the inner
product and `⟪x i, y i⟫` tends to `z`, then the operators `c (x i) * c (y i)` tend weakly to `z`.
Auxiliary to `module: localised-even-duality.additive`. -/
theorem IsFockRep.tendsto_inner_field_mul (hc : IsFockRep c Ω) {x y : ι → h} {r s : ℝ}
    (hxr : ∀ i, ‖x i‖ ≤ r) (hys : ∀ i, ‖y i‖ ≤ s) {z : ℂ}
    (hz : Tendsto (fun i ↦ inner ℂ (x i) (y i)) l (𝓝 z))
    (hx : ∀ k, Tendsto (fun i ↦ (inner ℂ k (x i)).re) l (𝓝 0))
    (hy : ∀ k, Tendsto (fun i ↦ (inner ℂ k (y i)).re) l (𝓝 0)) (ξ η : F) :
    Tendsto (fun i ↦ inner ℂ ξ (c (x i) (c (y i) η))) l (𝓝 (z * inner ℂ ξ η)) := by
  have hzero {v : ι → h} {t : ℝ} (hvt : ∀ i, ‖v i‖ ≤ t) {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
      (w : F) : Tendsto (fun i ↦ ((2 * a i : ℝ) : ℂ) • c (v i) w) l (𝓝 0) := by
    have ha' : Tendsto (fun i ↦ ((2 * a i : ℝ) : ℂ)) l (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto _).comp (ha.const_mul 2)
      simpa [Function.comp_def] using this
    refine ha'.zero_smul_isBoundedUnder_le ⟨t * ‖w‖, eventually_map.2 (.of_forall fun i ↦ ?_)⟩
    exact (c (v i)).le_of_opNorm_le ((hc.norm_apply _).trans_le (hvt i)) w
  have key := hc.tendsto_inner_apply_zero (l := l) (Y := fun i ↦ c (x i) * c (y i) - z • 1)
    (C := r * s + ‖z‖) (fun i ↦ ?_) (fun f w ↦ ?_) ?_ ξ η
  · have h₁ := key.add_const (z * inner ℂ ξ η)
    rw [zero_add] at h₁
    refine h₁.congr fun i ↦ ?_
    simp [inner_sub_right, inner_smul_right]
  · refine (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ?_)
    · rw [hc.norm_apply, hc.norm_apply]
      exact mul_le_mul (hxr i) (hys i) (norm_nonneg _) ((norm_nonneg _).trans (hxr i))
    · rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) norm_id_le
  · have h₁ := (hzero hxr (hy f) w).sub (hzero hys (hx f) w)
    rw [sub_zero] at h₁
    refine h₁.congr fun i ↦ ?_
    have e₁ := DFunLike.congr_fun (hc.anticomm f (x i)) (c (y i) w)
    have e₂ := congrArg (c (x i)) (DFunLike.congr_fun (hc.anticomm f (y i)) w)
    simp only [add_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_add, map_smul]
      at e₁ e₂
    simp only [sub_apply, mul_apply_eq_comp, smul_apply, one_apply_eq_self, map_sub, map_smul]
    rw [← e₂, ← e₁]
    abel
  · have h₁ := hz.sub_const z
    rw [sub_self] at h₁
    refine h₁.congr fun i ↦ ?_
    rw [← hc.inner_apply, sub_apply, inner_sub_right, mul_apply_eq_comp,
      ← adjoint_inner_left (c (x i)), (hc.isSelfAdjoint _).adjoint_eq]
    simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]

/-- Let `x i ∈ V` and `y i ∈ W` be bounded families that tend weakly to zero for the real part of
the inner product, while `⟪x i, y i⟫` tends to `z ≠ 0`. An operator that commutes with the even
algebras of `V` and of `W` commutes with the even algebra of `V ∪ W`. Auxiliary to
`module: localised-even-duality.additive`. -/
theorem mem_evenAlgebra_union_commutant_of_tendsto [l.NeBot] (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : ∀ f g x, c f (c g (j x)) ∈ Set.range j) {V W : Set h} {f₀ g₀ : h}
    (hf₀ : f₀ ∈ V) (hg₀ : g₀ ∈ W) (hf : ‖f₀‖ = 1) (hg : ‖g₀‖ = 1) {x y : ι → h} {r s : ℝ}
    (hxV : ∀ i, x i ∈ V) (hyW : ∀ i, y i ∈ W) (hxr : ∀ i, ‖x i‖ ≤ r) (hys : ∀ i, ‖y i‖ ≤ s)
    {z : ℂ} (hz₀ : z ≠ 0) (hz : Tendsto (fun i ↦ inner ℂ (x i) (y i)) l (𝓝 z))
    (hx : ∀ k, Tendsto (fun i ↦ (inner ℂ k (x i)).re) l (𝓝 0))
    (hy : ∀ k, Tendsto (fun i ↦ (inner ℂ k (y i)).re) l (𝓝 0)) {T : H →L[ℂ] H}
    (hV : T ∈ (evenAlgebra c j V).commutant) (hW : T ∈ (evenAlgebra c j W).commutant) :
    T ∈ (evenAlgebra c j (V ∪ W)).commutant := by
  refine mem_evenAlgebra_union_commutant hc hj hf₀ hg₀ hf hg hV hW fun ζ ↦ ?_
  rw [mem_evenAlgebra_commutant_iff hc hj] at hV hW
  have heq (i : ι) : c f₀ (c (x i) (c (y i) (c g₀ (j (T ζ))))) =
      j (T (adjoint j.toContinuousLinearMap (c f₀ (c (x i) (c (y i) (c g₀ (j ζ))))))) := by
    rw [hW _ (hyW i) _ hg₀, hV _ hf₀ _ (hxV i), apply_adjoint_generator hj]
  have hlim (B : F →L[ℂ] F) (ξ η : F) : Tendsto (fun i ↦ inner ℂ ξ (B (c (x i) (c (y i) η)))) l
      (𝓝 (z * inner ℂ ξ (B η))) := by
    simpa only [adjoint_inner_left] using
      hc.tendsto_inner_field_mul hxr hys hz hx hy (adjoint B ξ) η
  refine ext_inner_left ℂ fun ξ ↦ mul_left_cancel₀ hz₀ ?_
  refine tendsto_nhds_unique (hlim (c f₀) ξ (c g₀ (j (T ζ)))) ?_
  refine (hlim (j.toContinuousLinearMap ∘L T ∘L adjoint j.toContinuousLinearMap ∘L c f₀) ξ
    (c g₀ (j ζ))).congr fun i ↦ ?_
  exact congrArg (inner ℂ ξ) (heq i).symm

open scoped ClosedSubmodule in
/-- A bounded family in a closed real subspace `K` tends weakly to zero for the real part of the
inner product if it is eventually orthogonal to vectors that are dense in `K`. Auxiliary to
`module: localised-even-duality.additive`. -/
theorem tendsto_re_inner_zero [CompleteSpace h] {K : ClosedSubmodule ℝ h} {v : ι → h} {r : ℝ}
    (hvK : ∀ i, v i ∈ K) (hvr : ∀ i, ‖v i‖ ≤ r)
    (hK : ∀ k ∈ K, ∀ ε > 0, ∃ y, ‖k - y‖ < ε ∧ ∀ᶠ i in l, (inner ℂ y (v i)).re = 0) (k : h) :
    Tendsto (fun i ↦ (inner ℂ k (v i)).re) l (𝓝 0) := by
  have h₁ : ∀ k ∈ K, Tendsto (fun i ↦ (inner ℂ k (v i)).re) l (𝓝 0) := fun k hk ↦ by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨y, hy, hyv⟩ := hK k hk (ε / (|r| + 1)) (by positivity)
    filter_upwards [hyv] with i hi
    rw [dist_zero_right, Real.norm_eq_abs, ← sub_zero (inner ℂ k (v i)).re, ← hi, ← Complex.sub_re,
      ← inner_sub_left]
    calc |(inner ℂ (k - y) (v i)).re| ≤ ‖k - y‖ * ‖v i‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ ‖k - y‖ * (|r| + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          linarith [hvr i, le_abs_self r]
      _ < ε := (lt_div_iff₀ (by positivity)).mp hy
  let Z : Submodule ℝ h := K.toSubmodule
  have : Z.HasOrthogonalProjection :=
    have : CompleteSpace Z := K.isClosed.completeSpace_coe
    inferInstance
  obtain ⟨p, hp, q, hq, rfl⟩ := Z.exists_add_mem_mem_orthogonal k
  refine (h₁ p hp).congr fun i ↦ ?_
  have : (inner ℂ q (v i)).re = 0 := Submodule.inner_left_of_mem_orthogonal (hvK i) hq
  rw [inner_add_left, Complex.add_re, this, add_zero]

end CftAnyons
