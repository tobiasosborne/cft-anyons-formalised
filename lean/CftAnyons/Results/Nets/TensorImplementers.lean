/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TensorNet
import CftAnyons.ForMathlib.IsometryPhases
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.SmoothProjectiveContinuity

/-! # Implementers of diffeomorphisms on a tensor product of nets

The tensor products of local implementers implement the same homeomorphisms on the tensor product of
the nets, and projective continuity passes to them.
-/

@[expose] public section

open Filter Topology
open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem conj_mem_of_image_eq {M P : Set (H →L[ℂ] H)} {u : unitary (H →L[ℂ] H)}
    (h : (fun a : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H)) '' M = P) :
    (∀ a ∈ M, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ P) ∧
      ∀ c ∈ P, ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * c *
        star ((star u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ∈ M := by
  subst h
  refine ⟨fun a ha ↦ ⟨a, ha, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hu : star (u : H →L[ℂ] H) * u = 1 := Unitary.star_mul_self_of_mem u.2
  convert ha using 1
  simp only [Unitary.coe_star, star_star]
  calc _ = star (u : H →L[ℂ] H) * u * a * (star (u : H →L[ℂ] H) * u) := by simp only [mul_assoc]
    _ = a := by rw [hu, one_mul, mul_one]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem map_mul_map (a a' : H →L[ℂ] H) (b b' : K →L[ℂ] K) :
    HilbertTensor.map a b * HilbertTensor.map a' b' = HilbertTensor.map (a * a') (b * b') :=
  (HilbertTensor.map_comp a' b' a b).symm

omit [CompleteSpace H] [CompleteSpace K] in
private theorem map_smul_smul (x y : ℂ) (a : H →L[ℂ] H) (b : K →L[ℂ] K) :
    HilbertTensor.map (x • a) (y • b) = (x * y) • HilbertTensor.map a b := by
  apply HilbertTensor.ext_tmul
  intro ξ η
  simp [smul_smul, mul_comm]

/-- The tensor products of the local implementers of two nets are local implementers of the tensor
product of the nets. `module: tensor-implementers.main` -/
theorem LocalImplementers.tensor {A : CircleNet H} {B : CircleNet K}
    {G : Subgroup (OnePoint ℝ ≃ₜ OnePoint ℝ)} {U : G → unitary (H →L[ℂ] H)}
    {V : G → unitary (K →L[ℂ] K)} {W : G → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)}
    (hU : LocalImplementers A G U) (hV : LocalImplementers B G V)
    (hW : ∀ g, (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (U g : H →L[ℂ] H) (V g)) :
    LocalImplementers (A.tensor B) G W where
  covariant g I := by
    obtain ⟨hu, hu'⟩ := conj_mem_of_image_eq (hU.covariant g I)
    obtain ⟨hv, hv'⟩ := conj_mem_of_image_eq (hV.covariant g I)
    refine Set.Subset.antisymm ?_ fun T hT ↦ ?_
    · rintro _ ⟨T, hT, rfl⟩
      have := conj_mem_vonNeumannTensor (U g) (V g) hu hv hT
      rwa [← hW] at this
    · refine ⟨_, conj_mem_vonNeumannTensor (star (U g)) (star (V g)) hu' hv' hT, ?_⟩
      have hw : (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) * star (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) = 1 :=
        Unitary.mul_star_self_of_mem (W g).2
      have hs : HilbertTensor.map ((star (U g) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
          ((star (V g) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) = star (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) := by
        rw [hW, HilbertTensor.star_map, Unitary.coe_star, Unitary.coe_star]
      simp only [hs, star_star]
      calc _ = (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) * star (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) * T *
            ((W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) * star (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K)) := by
              simp only [mul_assoc]
        _ = T := by rw [hw, one_mul, mul_one]
  local_mem g I h := by
    have := mul_mem (map_one_right_mem_vonNeumannTensor (B.algebras I) (hU.local_mem g I h))
      (map_one_left_mem_vonNeumannTensor (A.algebras I) (hV.local_mem g I h))
    rwa [map_mul_map, mul_one, one_mul, ← hW] at this
  projective_mul g h := by
    obtain ⟨x, hx, hx'⟩ := hU.projective_mul g h
    obtain ⟨y, hy, hy'⟩ := hV.projective_mul g h
    exact ⟨x * y, by rw [norm_mul, hx, hy, one_mul], by
      rw [hW, hW, hW, map_mul_map, hx', hy', map_smul_smul]⟩

/-- Strong convergence of unitaries up to phases, from the moduli of the matrix elements. -/
private theorem exists_phase_tendsto {u : ℕ → unitary (H →L[ℂ] H)} {u₀ : unitary (H →L[ℂ] H)}
    (h : ∀ ξ η : H, Tendsto (fun k ↦ ‖inner ℂ η ((u k : H →L[ℂ] H) ξ)‖) atTop
      (𝓝 ‖inner ℂ η ((u₀ : H →L[ℂ] H) ξ)‖)) :
    ∃ z : ℕ → ℂ, (∀ k, ‖z k‖ = 1) ∧
      ∀ ξ, Tendsto (fun k ↦ z k • (u k : H →L[ℂ] H) ξ) atTop (𝓝 ((u₀ : H →L[ℂ] H) ξ)) :=
  LinearIsometry.exists_phase_tendsto_apply
    (v := fun k ↦ (Unitary.linearIsometryEquiv (u k)).toLinearIsometry)
    (u := (Unitary.linearIsometryEquiv u₀).toLinearIsometry) h

private theorem tendsto_bilinear {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (f : E →L[ℂ] F →L[ℂ] G) {x : ℕ → E} {y : ℕ → F} {x₀ : E} {y₀ : F}
    (h : Tendsto x atTop (𝓝 x₀)) (h' : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun k ↦ f (x k) (y k)) atTop (𝓝 (f x₀ y₀)) :=
  (f.continuous₂.tendsto (x₀, y₀)).comp (h.prodMk_nhds h')

omit [CompleteSpace H] [CompleteSpace K] in
/-- Tensor products of strongly convergent contractions converge strongly. -/
private theorem tendsto_map_apply {a : ℕ → H →L[ℂ] H} {b : ℕ → K →L[ℂ] K} {a₀ : H →L[ℂ] H}
    {b₀ : K →L[ℂ] K} (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ k, ‖b k‖ ≤ 1)
    (h : ∀ ξ, Tendsto (fun k ↦ a k ξ) atTop (𝓝 (a₀ ξ)))
    (h' : ∀ η, Tendsto (fun k ↦ b k η) atTop (𝓝 (b₀ η))) (ζ : H ⊗̂ K) :
    Tendsto (fun k ↦ HilbertTensor.map (a k) (b k) ζ) atTop (𝓝 (HilbertTensor.map a₀ b₀ ζ)) := by
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span
    (C := 1 + ‖HilbertTensor.map a₀ b₀‖) HilbertTensor.dense_span_tmul (by positivity)
    (.of_forall fun k ↦ ?_) ?_ ζ
  · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    exact (HilbertTensor.norm_map_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ha k)).trans (hb k))
  · rintro _ ⟨ξ, η, rfl⟩
    simp only [HilbertTensor.map_tmul]
    exact tendsto_bilinear HilbertTensor.tmul (h ξ) (h' η)

private theorem norm_smul_unitary_le {z : ℂ} (hz : ‖z‖ = 1) (u : unitary (H →L[ℂ] H)) :
    ‖z • (u : H →L[ℂ] H)‖ ≤ 1 := by
  rw [norm_smul, hz, one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦
    ((Unitary.linearIsometryEquiv u).norm_map ξ).trans_le (one_mul ‖ξ‖).ge

/-- The tensor products of two projectively continuous families of unitaries are projectively
continuous. `module: tensor-implementers.continuous` -/
theorem IsProjectivelyContinuous.tensor {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    {V : circleDiffeoGroup → unitary (K →L[ℂ] K)}
    {W : circleDiffeoGroup → unitary (H ⊗̂ K →L[ℂ] H ⊗̂ K)} (hU : IsProjectivelyContinuous U)
    (hV : IsProjectivelyContinuous V)
    (hW : ∀ g, (W g : H ⊗̂ K →L[ℂ] H ⊗̂ K) = HilbertTensor.map (U g : H →L[ℂ] H) (V g)) :
    IsProjectivelyContinuous W := by
  rw [isProjectivelyContinuous_iff_tendsto] at hU hV ⊢
  intro g g₀ f f₀ hf hf₀ hg hg₀ hlim ζ ω
  obtain ⟨x, hx, hx'⟩ := exists_phase_tendsto (hU g g₀ f f₀ hf hf₀ hg hg₀ hlim)
  obtain ⟨y, hy, hy'⟩ := exists_phase_tendsto (hV g g₀ f f₀ hf hf₀ hg hg₀ hlim)
  have h := tendsto_map_apply (a := fun k ↦ x k • (U (g k) : H →L[ℂ] H))
    (b := fun k ↦ y k • (V (g k) : K →L[ℂ] K)) (fun k ↦ norm_smul_unitary_le (hx k) _)
    (fun k ↦ norm_smul_unitary_le (hy k) _) hx' hy' ζ
  simp only [map_smul_smul, ← hW] at h
  refine ((tendsto_const_nhds (x := ω)).inner (𝕜 := ℂ) h).norm.congr fun k ↦ ?_
  rw [smul_apply, inner_smul_right, norm_mul, norm_mul, hx, hy, one_mul,
    one_mul]

end CftAnyons
