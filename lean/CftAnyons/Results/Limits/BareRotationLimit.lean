/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Convergence of integer powers of the stage rotations -/

@[expose] public section

open Filter ContinuousLinearMap
open scoped InnerProduct Topology

namespace CftAnyons

private theorem unitary_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : unitary (E →L[ℂ] E)) : Isometry (U : E →L[ℂ] E) :=
  (isometry_iff_adjoint_comp_self _).2 (Unitary.coe_star_mul_self U)

private theorem zpow_intertwines {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] (L : F →L[ℂ] E)
    (R : ℝ → F →L[ℂ] F) (hR0 : R 0 = 1) (hRadd : ∀ s t, R (s + t) = R s ∘L R t)
    (U : unitary (E →L[ℂ] E)) (s : ℝ) (hU : (U : E →L[ℂ] E) ∘L L = L ∘L R s)
    (q : ℤ) (x : F) : (↑(U ^ q) : E →L[ℂ] E) (L x) = L (R ((q : ℝ) * s) x) := by
  have hUx (v : F) : (U : E →L[ℂ] E) (L v) = L (R s v) :=
    DFunLike.congr_fun hU v
  induction q using Int.induction_on with
  | zero => simp [hR0]
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one]
    change (U : E →L[ℂ] E) ((↑(U ^ (i : ℤ)) : E →L[ℂ] E) (L x)) = _
    rw [ih, hUx]
    push_cast
    rw [add_mul, one_mul, hRadd, comp_apply]
  | pred i ih =>
    apply (unitary_isometry U).injective
    have hpow : U * U ^ (-(i : ℤ) - 1) = U ^ (-(i : ℤ)) := by
      calc
        U * U ^ (-(i : ℤ) - 1) = U ^ ((1 : ℤ) + (-(i : ℤ) - 1)) := by
          rw [zpow_add, zpow_one]
        _ = _ := by congr 1; omega
    rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, hpow, ih, hUx]
    have he := DFunLike.congr_fun (hRadd s ((-(i : ℤ) - 1 : ℤ) * s)) x
    simp only [comp_apply] at he
    rw [← show R (s + ((-(i : ℤ) - 1 : ℤ) : ℝ) * s) x = _ from he]
    congr 3
    push_cast
    ring

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

private theorem tendsto_emb_zpow_comparison
    (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : 𝓗 →ₗᵢ[ℂ] G) (Λ : ∀ k, 𝓗 →L[ℂ] K k)
    (hΛ : ∀ k, ‖Λ k‖ ≤ 1) (hJ : ∀ ξ, Tendsto (fun k ↦ j k (Λ k ξ)) atTop (𝓝 (J ξ)))
    (R : ℝ → 𝓗 →L[ℂ] 𝓗) (hR0 : R 0 = 1) (hRadd : ∀ s t, R (s + t) = R s ∘L R t)
    (hRcont : ∀ ξ, Continuous fun t ↦ R t ξ) (W : ∀ k, unitary (K k →L[ℂ] K k)) (s : ℕ → ℝ)
    (hW : ∀ k, (W k : K k →L[ℂ] K k) ∘L Λ k = Λ k ∘L R (s k)) (q : ℕ → ℤ) (u : ℝ)
    (hq : Tendsto (fun k ↦ (q k : ℝ) * s k) atTop (𝓝 u)) (ξ : 𝓗) :
    Tendsto (fun k ↦ j k ((↑(W k ^ q k) : K k →L[ℂ] K k) (Λ k ξ))) atTop (𝓝 (J (R u ξ))) := by
  have hR : Tendsto (fun k ↦ R ((q k : ℝ) * s k) ξ) atTop (𝓝 (R u ξ)) :=
    (hRcont ξ).continuousAt.tendsto.comp hq
  refine (hJ (R u ξ)).congr_dist (squeeze_zero (fun _ ↦ dist_nonneg) ?_
    (tendsto_iff_norm_sub_tendsto_zero.1 hR))
  intro k
  rw [zpow_intertwines (Λ k) R hR0 hRadd (W k) (s k) (hW k), dist_comm, dist_eq_norm,
    ← map_sub, LinearIsometry.norm_map, ← map_sub]
  exact (Λ k).le_of_opNorm_le (hΛ k) _ |>.trans_eq (one_mul _)

/-- Integer powers of an intertwined rotation converge on the physical vectors.
`module: bare-rotation-limit.actual` -/
theorem tendsto_emb_zpow_comp_adjoint
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)] [∀ k,
    CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace
    G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (j : ∀ k, K k →ₗᵢ[ℂ] G) (J :
    𝓗 →ₗᵢ[ℂ] G) (Λ : ∀ k, 𝓗 →L[ℂ] K k) (hΛ : ∀ k, ‖Λ k‖ ≤ 1) (hJ : ∀ ξ, Tendsto (fun k ↦ j k (Λ k
    ξ)) atTop (𝓝 (J ξ))) (R : ℝ → 𝓗 →L[ℂ] 𝓗) (hR0 : R 0 = 1) (hRadd : ∀ s t, R (s + t) = R s ∘L R t)
    (hRcont : ∀ ξ, Continuous fun t ↦ R t ξ) (W : ∀ k, unitary (K k →L[ℂ] K k)) (s : ℕ → ℝ) (hW : ∀
    k, (W k : K k →L[ℂ] K k) ∘L Λ k = Λ k ∘L R (s k)) (q : ℕ → ℤ) (u : ℝ) (hq : Tendsto (fun k ↦ (q
    k : ℝ) * s k) atTop (𝓝 u)) (ξ : 𝓗) : Tendsto (fun k ↦ j k (((W k ^ q k : unitary (K k →L[ℂ] K
    k)) : K k →L[ℂ] K k) (((j k).toContinuousLinearMap†) (J ξ)))) atTop (𝓝 (J (R u ξ))) := by
  refine (tendsto_emb_zpow_comparison j J Λ hΛ hJ R hR0 hRadd hRcont W s hW q u hq ξ).congr_dist
    (squeeze_zero (fun _ ↦ dist_nonneg) ?_ (tendsto_iff_norm_sub_tendsto_zero.1 (hJ ξ)))
  intro k
  rw [(j k).isometry.dist_eq, (unitary_isometry (W k ^ q k)).dist_eq, dist_eq_norm]
  have h : ((j k).toContinuousLinearMap†) (j k (Λ k ξ)) = Λ k ξ :=
    DFunLike.congr_fun (j k).adjoint_comp_self (Λ k ξ)
  have hnorm : ‖(j k).toContinuousLinearMap†‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using (j k).norm_toContinuousLinearMap_le
  simpa only [map_sub, h, one_mul] using
    ((j k).toContinuousLinearMap†).le_of_opNorm_le hnorm (j k (Λ k ξ) - J ξ)

/-- Uniformly bounded representatives of the powers converge on the physical vectors.
`module: bare-rotation-limit.represented` -/
theorem tendsto_represented_zpow
    {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)] [∀ k,
    CompleteSpace (K k)] {G 𝓗 : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace
    G] [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] (j : ∀ k, K k →ₗᵢ[ℂ] G) (J :
    𝓗 →ₗᵢ[ℂ] G) (Λ : ∀ k, 𝓗 →L[ℂ] K k) (hΛ : ∀ k, ‖Λ k‖ ≤ 1) (hJ : ∀ ξ, Tendsto (fun k ↦ j k (Λ k
    ξ)) atTop (𝓝 (J ξ))) (R : ℝ → 𝓗 →L[ℂ] 𝓗) (hR0 : R 0 = 1) (hRadd : ∀ s t, R (s + t) = R s ∘L R t)
    (hRcont : ∀ ξ, Continuous fun t ↦ R t ξ) (W : ∀ k, unitary (K k →L[ℂ] K k)) (s : ℕ → ℝ) (hW : ∀
    k, (W k : K k →L[ℂ] K k) ∘L Λ k = Λ k ∘L R (s k)) (q : ℕ → ℤ) (u : ℝ) (hq : Tendsto (fun k ↦ (q
    k : ℝ) * s k) atTop (𝓝 u)) (Y : ℕ → G →L[ℂ] G) (M : ℝ) (hY : ∀ k, ‖Y k‖ ≤ M) (hYW : ∀ k (ψ : K
    k), Y k (j k ψ) = j k (((W k ^ q k : unitary (K k →L[ℂ] K k)) : K k →L[ℂ] K k) ψ)) (ξ : 𝓗) :
    Tendsto (fun k ↦ Y k (J ξ)) atTop (𝓝 (J (R u ξ))) := by
  refine (tendsto_emb_zpow_comparison j J Λ hΛ hJ R hR0 hRadd hRcont W s hW q u hq ξ).congr_dist
    (squeeze_zero (fun _ ↦ dist_nonneg) ?_
      (by simpa only [mul_zero] using
        (tendsto_const_nhds (x := M)).mul (tendsto_iff_norm_sub_tendsto_zero.1 (hJ ξ))))
  intro k
  rw [← hYW, dist_eq_norm, ← map_sub]
  exact (Y k).le_of_opNorm_le (hY k) _

end CftAnyons
