/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.UnitaryExponential
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Representations on an increasing union of Hilbert spaces

Isometries `j k : K k → G` with `j (k + 1) (V k ψ) = j k ψ` embed an increasing sequence of Hilbert
spaces into `G`. Let the union of the ranges be dense, and let representations `σ k` on `G` act on
the range of `j k` as representations `π k` on `K k`. Then `σ k y` and `j k ∘ π k y ∘ (j k)†` agree
asymptotically on every vector, uniformly for bounded `y`. A unitary that respects the embeddings
intertwines compatible representations. If phases that tend to one make the unitary groups of the
`K k` converge, then the groups converge without the phases, and so do the represented groups.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology
open NormedSpace (exp)

namespace StarAlgHom

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- A ⋆-homomorphism takes integer powers of a unitary to those of its image. -/
theorem map_coe_unitary_zpow (φ : A →⋆ₐ[ℂ] B) (u : unitary A) (n : ℤ) :
    φ ((u ^ n : unitary A) : A) =
      ((Unitary.map (StarMonoidHom.ofClass φ) u ^ n : unitary B) : B) := by
  rw [← map_zpow]; rfl

/-- The image of a unitary under a ⋆-homomorphism has norm at most one. -/
theorem norm_map_coe_unitary_le_one (φ : A →⋆ₐ[ℂ] B) (u : unitary A) : ‖φ (u : A)‖ ≤ 1 :=
  (NonUnitalStarAlgHom.norm_apply_le φ _).trans (CStarRing.norm_coe_unitary_le_one _)

end StarAlgHom

namespace LinearIsometry

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  {V : ∀ k, K k →ₗᵢ[ℂ] K (k + 1)} {j : ∀ k, K k →ₗᵢ[ℂ] G}

/-- The ranges of compatible isometries increase. -/
theorem exists_apply_eq_of_le (hj : ∀ k ψ, j (k + 1) (V k ψ) = j k ψ) {m k : ℕ} (hmk : m ≤ k)
    (ψ : K m) : ∃ φ : K k, j m ψ = j k φ := by
  induction k, hmk using Nat.le_induction with
  | base => exact ⟨ψ, rfl⟩
  | succ k _ ih => obtain ⟨φ, hφ⟩ := ih; exact ⟨V k φ, hφ.trans (hj k φ).symm⟩

variable [∀ k, CompleteSpace (K k)] [CompleteSpace G]

/-- An operator on `G` that acts on the range of `j k` as `T` acts on the earlier ranges as
`j k ∘ T ∘ (j k)†`. -/
theorem apply_eq_apply_adjoint_of_le (hj : ∀ k ψ, j (k + 1) (V k ψ) = j k ψ) {m k : ℕ}
    (hmk : m ≤ k) {S : G →L[ℂ] G} {T : K k →L[ℂ] K k} (hST : ∀ φ, S (j k φ) = j k (T φ))
    (ψ : K m) : S (j m ψ) = j k (T (adjoint (j k).toContinuousLinearMap (j m ψ))) := by
  obtain ⟨φ, hφ⟩ := exists_apply_eq_of_le hj hmk ψ
  have ha : adjoint (j k).toContinuousLinearMap (j k φ) = φ :=
    DFunLike.congr_fun (j k).adjoint_comp_self φ
  rw [hφ, hST, ha]

variable {𝔄 : ℕ → Type*} [∀ k, CStarAlgebra (𝔄 k)] {π : ∀ k, 𝔄 k →⋆ₐ[ℂ] (K k →L[ℂ] K k)}
  {σ : ∀ k, 𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)}

/-- On every vector the representation on `G` and the representation of stage `k` agree up to an
error that tends to zero, uniformly on bounded sets of the algebra of stage `k`. -/
theorem eventually_norm_rep_sub_lt (hj : ∀ k ψ, j (k + 1) (V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hσ : ∀ k a ψ, σ k a (j k ψ) = j k (π k a ψ))
    (M : ℝ) (ζ : G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ y : 𝔄 k, ‖y‖ ≤ M →
      ‖σ k y ζ - j k (π k y (adjoint (j k).toContinuousLinearMap ζ))‖ < ε := by
  have hpos : 0 < 2 * |M| + 1 := by positivity
  obtain ⟨_, ⟨_, ⟨m, rfl⟩, ψ, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hdense ζ)
    (ε / (2 * |M| + 1)) (div_pos hε hpos)
  filter_upwards [eventually_ge_atTop m] with k hk y hy
  change dist ζ (j m ψ) < _ at hd
  rw [dist_eq_norm] at hd
  have hM : ‖y‖ ≤ |M| := hy.trans (le_abs_self M)
  have ha : ‖adjoint (j k).toContinuousLinearMap‖ ≤ 1 :=
    (adjoint.norm_map _).trans_le (j k).norm_toContinuousLinearMap_le
  have e : σ k y ζ - j k (π k y (adjoint (j k).toContinuousLinearMap ζ)) =
      σ k y (ζ - j m ψ) - j k (π k y (adjoint (j k).toContinuousLinearMap (ζ - j m ψ))) := by
    simp only [map_sub, apply_eq_apply_adjoint_of_le hj hk (hσ k y) ψ]; abel
  have b1 : ‖σ k y (ζ - j m ψ)‖ ≤ |M| * ‖ζ - j m ψ‖ :=
    le_of_opNorm_le _ ((NonUnitalStarAlgHom.norm_apply_le (σ k) y).trans hM) _
  have b2 : ‖j k (π k y (adjoint (j k).toContinuousLinearMap (ζ - j m ψ)))‖ ≤
      |M| * ‖ζ - j m ψ‖ := by
    rw [(j k).norm_map]
    refine (le_of_opNorm_le _ ((NonUnitalStarAlgHom.norm_apply_le (π k) y).trans hM) _).trans ?_
    exact mul_le_mul_of_nonneg_left ((le_of_opNorm_le _ ha _).trans_eq (one_mul _)) (abs_nonneg _)
  have h3 : ‖ζ - j m ψ‖ * (2 * |M| + 1) < ε := (lt_div_iff₀ hpos).1 hd
  rw [e]
  refine (norm_sub_le _ _).trans_lt ?_
  nlinarith [norm_nonneg (ζ - j m ψ)]

/-- A unitary that respects the embeddings intertwines representations that act on every stage as
the stage representation and are compatible with maps `α k` between the algebras. -/
theorem map_rep_apply {G' : Type*} [NormedAddCommGroup G'] [InnerProductSpace ℂ G']
    [CompleteSpace G'] {j' : ∀ k, K k →ₗᵢ[ℂ] G'} {α : ∀ k, 𝔄 k →⋆ₐ[ℂ] 𝔄 (k + 1)}
    {σ' : ∀ k, 𝔄 k →⋆ₐ[ℂ] (G' →L[ℂ] G')} (hj : ∀ k ψ, j (k + 1) (V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hσ : ∀ k a ψ, σ k a (j k ψ) = j k (π k a ψ))
    (hσα : ∀ k a, σ (k + 1) (α k a) = σ k a) (hσ' : ∀ k a ψ, σ' k a (j' k ψ) = j' k (π k a ψ))
    (hσα' : ∀ k a, σ' (k + 1) (α k a) = σ' k a) (U : G ≃ₗᵢ[ℂ] G')
    (hU : ∀ k ψ, U (j k ψ) = j' k ψ) (k : ℕ) (a : 𝔄 k) (ζ : G) :
    U (σ k a ζ) = σ' k a (U ζ) := by
  have hcarry (l : ℕ) (hl : k ≤ l) : ∃ b : 𝔄 l, σ l b = σ k a ∧ σ' l b = σ' k a := by
    induction l, hl using Nat.le_induction with
    | base => exact ⟨a, rfl, rfl⟩
    | succ l _ ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      exact ⟨α l b, (hσα l b).trans hb, (hσα' l b).trans hb'⟩
  have hcl : IsClosed {ζ | U (σ k a ζ) = σ' k a (U ζ)} := isClosed_eq (by fun_prop) (by fun_prop)
  refine (hcl.closure_subset_iff.2 ?_) (hdense ζ)
  rintro _ ⟨_, ⟨m, rfl⟩, ψ, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_apply_eq_of_le hj (le_max_left m k) ψ
  obtain ⟨b, hb, hb'⟩ := hcarry (max m k) (le_max_right m k)
  change U (σ k a (j m ψ)) = σ' k a (U (j m ψ))
  rw [hφ, ← hb, ← hb', hσ, hU, hU, hσ']

/-- If the unitary groups of self-adjoint elements `h k`, taken in the stages and multiplied by
phases `exp (i t δ k)` with `δ k → 0`, converge on the vector `x` uniformly for `|t| ≤ T`, then so
do the groups without the phases, both in the stages and in the representation on `G`. -/
theorem eventually_norm_evolution_sub_lt (hj : ∀ k ψ, j (k + 1) (V k ψ) = j k ψ)
    (hdense : Dense (⋃ k, Set.range (j k))) (hσ : ∀ k a ψ, σ k a (j k ψ) = j k (π k a ψ))
    {h : ∀ k, 𝔄 k} (hh : ∀ k, IsSelfAdjoint (h k)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {T : ℝ} {x : G} {w : ℝ → G}
    (hw : ∀ ε > 0, ∀ᶠ k in atTop, ∀ t ∈ Set.Icc (-T) T,
      ‖j k ((Complex.exp (Complex.I * (t * δ k : ℝ)) • exp (((t : ℂ) * Complex.I) • π k (h k)))
        (adjoint (j k).toContinuousLinearMap x)) - w t‖ < ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ T →
      ‖j k (exp (((t : ℂ) * Complex.I) • π k (h k)) (adjoint (j k).toContinuousLinearMap x)) -
        w t‖ < ε ∧
      ‖σ k (exp (((t : ℂ) * Complex.I) • h k)) x - w t‖ < ε := by
  have hsm : Tendsto (fun k ↦ |T| * |δ k| * ‖x‖) atTop (𝓝 0) := by
    simpa using (hδ.abs.const_mul |T|).mul_const ‖x‖
  filter_upwards [hw (ε / 4) (by linarith),
    hsm.eventually_lt_const (show 0 < ε / 4 by linarith),
    eventually_norm_rep_sub_lt hj hdense hσ 1 x (half_pos hε)] with k h1 h2 h3 t ht
  set v := adjoint (j k).toContinuousLinearMap x with hv
  set U := exp (((t : ℂ) * Complex.I) • π k (h k)) with hU
  have hUv : ‖U v‖ ≤ ‖x‖ := by
    refine (U.le_of_opNorm_le (NormedSpace.norm_exp_I_smul_le_one ((hh k).map _) t) v).trans ?_
    rw [one_mul]
    exact (le_of_opNorm_le _ ((adjoint.norm_map _).trans_le
      (j k).norm_toContinuousLinearMap_le) _).trans_eq (one_mul _)
  have hA : ‖j k (U v) - w t‖ < ε / 2 := by
    have e : j k (U v) - w t = (j k ((Complex.exp (Complex.I * (t * δ k : ℝ)) • U) v) - w t) -
        (Complex.exp (Complex.I * (t * δ k : ℝ)) - 1) • j k (U v) := by
      rw [smul_apply, map_smul, sub_smul, one_smul]
      abel
    have h4 : ‖(Complex.exp (Complex.I * (t * δ k : ℝ)) - 1) • j k (U v)‖ ≤
        |T| * |δ k| * ‖x‖ := by
      rw [norm_smul, (j k).norm_map]
      refine mul_le_mul ((Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * δ k)).trans ?_) hUv
        (norm_nonneg _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) (abs_nonneg _)
    rw [e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h1 t (abs_le.1 ht)])
  refine ⟨hA.trans (half_lt_self hε), ?_⟩
  have h5 := h3 (exp (((t : ℂ) * Complex.I) • h k)) (NormedSpace.norm_exp_I_smul_le_one (hh k) t)
  rw [StarAlgHom.map_exp_smul (π k), ← hU] at h5
  exact (norm_sub_le_norm_sub_add_norm_sub _ (j k (U v)) _).trans_lt (by linarith)

end LinearIsometry
