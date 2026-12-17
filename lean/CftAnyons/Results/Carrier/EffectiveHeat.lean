/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.ExpPerturbation

/-! # Heat and evolution estimates on a reducing effective band -/

@[expose] public section

open ContinuousLinearMap NormedSpace
open scoped InnerProductSpace Topology

namespace CftAnyons

local instance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : CompleteSpace E :=
  FiniteDimensional.completeSpace ℂ E

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

private theorem norm_le_one_of_adjoint_comp_self (W : K →L[ℂ] H)
    (hW : W.adjoint ∘L W = 1) : ‖W‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [W.norm_map_iff_adjoint_comp_self.mpr hW x, one_mul]

private theorem comp_band_eq (T : H →L[ℂ] H) (W : K →L[ℂ] H) (hW : W.adjoint ∘L W = 1)
    (hc : Commute T (W ∘L W.adjoint)) :
    T ∘L W = W ∘L (W.adjoint ∘L T ∘L W) := by
  have hleft (x : K) : W.adjoint (W x) = x := DFunLike.congr_fun hW x
  ext x
  have h := DFunLike.congr_fun hc.eq (W x)
  change T (W (W.adjoint (W x))) = W (W.adjoint (T (W x))) at h
  simpa only [hleft, comp_apply] using h

private theorem exp_comp_band_eq (T : H →L[ℂ] H) (W : K →L[ℂ] H) (hW : W.adjoint ∘L W = 1)
    (hc : Commute T (W ∘L W.adjoint)) (z : ℂ) :
    exp (z • T) ∘L W = W ∘L exp (z • (W.adjoint ∘L T ∘L W)) := by
  apply exp_comp_eq_comp_exp
  ext x
  simpa only [comp_apply, smul_apply, map_smul] using
    congrArg (z • ·) (DFunLike.congr_fun (comp_band_eq T W hW hc) x)

private theorem traceNorm_comp_comp_le_of_le
    (A : K →L[ℂ] H) (X : K →L[ℂ] K) (B : H →L[ℂ] K) {a b c : ℝ}
    (hA : ‖A‖ ≤ a) (hX : traceNorm X ≤ b) (hB : ‖B‖ ≤ c) :
    traceNorm (A ∘L X ∘L B) ≤ a * b * c := by
  refine (traceNorm_comp_comp_le A X B).trans ?_
  have ha := (norm_nonneg A).trans hA
  have hx := traceNorm_nonneg X
  exact mul_le_mul (mul_le_mul hA hX hx ha) hB (norm_nonneg _) (mul_nonneg ha (hx.trans hX))

private theorem traceNorm_heat_complement_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (W : K →L[ℂ] H) (hW : W.adjoint ∘L W = 1) (hc : Commute T (W ∘L W.adjoint))
    (lam : ℝ) (hlam : ∀ x ∈ W.rangeᗮ, lam * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re)
    (t : ℝ) (ht : 0 ≤ t) :
    traceNorm (exp (-t • T) * (1 - W ∘L W.adjoint)) ≤
      ((Module.finrank ℂ H : ℝ) - Module.finrank ℂ K) * Real.exp (-t * lam) := by
  let N := W.rangeᗮ
  let J := N.subtypeL
  have hleft (x : K) : W.adjoint (W x) = x := DFunLike.congr_fun hW x
  have hinj : Function.Injective W := (W.isometry_iff_adjoint_comp_self.mpr hW).injective
  have hN (x : H) (hx : x ∈ N) : T x ∈ N := by
    change x ∈ W.rangeᗮ at hx
    change T x ∈ W.rangeᗮ
    rw [W.orthogonal_range, LinearMap.mem_ker, coe_coe] at hx ⊢
    have h := DFunLike.congr_fun hc.eq x
    change T (W (W.adjoint x)) = W (W.adjoint (T x)) at h
    rw [hx, map_zero, map_zero] at h
    exact hinj (by simpa only [map_zero] using h.symm)
  let S := T.restrict hN
  have hS : IsSelfAdjoint S := isSelfAdjoint_iff_isSymmetric.mpr <| fun x y ↦
    (isSelfAdjoint_iff_isSymmetric.mp hT) (x : H) (y : H)
  have hq : W.range.starProjection = W ∘L W.adjoint := by
    ext x
    refine W.range.eq_starProjection_of_mem_orthogonal ⟨W.adjoint x, rfl⟩ ?_
    rw [W.orthogonal_range, LinearMap.mem_ker, coe_coe, map_sub, comp_apply, hleft, sub_self]
  have hJ : J ∘L J.adjoint = 1 - W ∘L W.adjoint := by
    rw [show J.adjoint = N.orthogonalProjectionOnto from N.adjoint_subtypeL]
    change W.rangeᗮ.starProjection = _
    rw [Submodule.starProjection_orthogonal' W.range, hq]
  have hi : exp (-t • T) ∘L J = J ∘L exp (-t • S) := by
    apply exp_comp_eq_comp_exp
    ext x
    rfl
  have hdecomp : exp (-t • T) * (1 - W ∘L W.adjoint) = J ∘L exp (-t • S) ∘L J.adjoint := by
    change exp (-t • T) ∘L (1 - W ∘L W.adjoint) = _
    rw [← hJ, ← comp_assoc, hi, comp_assoc]
  have hSlam : lam • 1 ≤ S := by
    rw [le_def, isPositive_def']
    refine ⟨hS.sub ((IsSelfAdjoint.all lam).smul (by simp [isSelfAdjoint_iff])), fun x ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(S - lam • 1) x, x⟫_ℂ
    rw [inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
    rw [smul_apply, one_apply_eq_self, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    exact hlam x x.property
  have hn := norm_exp_neg_smul_le S hS (κ := -lam) (s := t) (by simpa using hSlam) ht
  have htr : traceNorm (exp (-t • S)) ≤ (Module.finrank ℂ N : ℝ) * Real.exp (-t * lam) := by
    let b := stdOrthonormalBasis ℂ N
    rw [traceNorm_exp_neg_smul S hS, LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
    calc
      _ ≤ ∑ _ : Fin (Module.finrank ℂ N), Real.exp (-t * lam) := by
        apply Finset.sum_le_sum
        intro i _
        have hv : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
        have hn' : ‖exp (-t • S)‖ ≤ Real.exp (-t * lam) := by simpa [mul_neg, neg_mul] using hn
        exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
          (by rw [hv, one_mul]; exact ((exp (-t • S)).le_opNorm _).trans (by simpa [hv] using hn')))
      _ = _ := by simp
  have hr := W.range.finrank_add_finrank_orthogonal
  have hrW := LinearMap.finrank_range_of_inj (f := (W : K →ₗ[ℂ] H)) hinj
  change Module.finrank ℂ W.range = Module.finrank ℂ K at hrW
  rw [hrW] at hr
  have hrN : (Module.finrank ℂ N : ℝ) = (Module.finrank ℂ H : ℝ) - Module.finrank ℂ K := by
    exact eq_sub_of_add_eq' (by exact_mod_cast hr)
  have hJnorm : ‖J‖ ≤ 1 := N.norm_subtypeL_le
  have hJadj : ‖J.adjoint‖ ≤ 1 := (LinearIsometryEquiv.norm_map adjoint _).trans_le hJnorm
  rw [hdecomp, ← hrN]
  simpa only [one_mul, mul_one] using traceNorm_comp_comp_le_of_le J _ J.adjoint hJnorm htr hJadj

/-- The heat error is bounded by the contribution from the orthogonal complement and the
two effective-band errors. `module: effective-heat.heat_bound` -/
theorem traceNorm_heat_sub_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (W : K →L[ℂ] H) (hW : W.adjoint ∘L W = 1) (hc : Commute T (W ∘L W.adjoint))
    (lam : ℝ) (hlam : ∀ x ∈ W.rangeᗮ, lam * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re)
    (K₀ : K →L[ℂ] K) (hK₀ : IsSelfAdjoint K₀) (ε κ η : ℝ)
    (hε : ‖W.adjoint ∘L T ∘L W - K₀‖ ≤ ε) (hκ : -κ • 1 ≤ K₀)
    (D : K →L[ℂ] H) (hD : ‖D‖ ≤ 1) (hη : ‖D - W‖ ≤ η) (t : ℝ) (ht : 0 ≤ t) :
    traceNorm (exp (-t • T) - D ∘L exp (-t • K₀) ∘L D.adjoint) ≤
      ((Module.finrank ℂ H : ℝ) - Module.finrank ℂ K) * Real.exp (-t * lam) +
      (t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * η * Real.exp (t * κ / 2)) *
        (LinearMap.trace ℂ K (exp (-(t / 2) • K₀) : K →L[ℂ] K)).re := by
  let Q := W ∘L W.adjoint
  let X := W.adjoint ∘L T ∘L W
  let E := exp (-t • T)
  let F := exp (-t • X)
  let G := exp (-t • K₀)
  let τ := (LinearMap.trace ℂ K (exp (-(t / 2) • K₀) : K →L[ℂ] K)).re
  have hX : IsSelfAdjoint X := hT.adjoint_conj W
  have hWn := norm_le_one_of_adjoint_comp_self W hW
  have hWa : ‖W.adjoint‖ ≤ 1 := (LinearIsometryEquiv.norm_map adjoint _).trans_le hWn
  have hη' : ‖W - D‖ ≤ η := norm_sub_rev W D ▸ hη
  have hηa : ‖(W - D).adjoint‖ ≤ η := (LinearIsometryEquiv.norm_map adjoint _).trans_le hη'
  have hε₀ := (norm_nonneg _).trans hε
  have h₀ : -(κ + ε) • 1 ≤ K₀ :=
    (smul_le_smul_of_nonneg_right (by linarith) zero_le_one).trans hκ
  have h₁ : -(κ + ε) • 1 ≤ X := calc
    _ = (-κ : ℝ) • (1 : K →L[ℂ] K) - ε • 1 := by
      simp only [neg_add, add_smul, neg_smul, sub_eq_add_neg]
    _ ≤ K₀ - ε • 1 := sub_le_sub_right hκ _
    _ ≤ X := sub_le_iff_le_add.mpr (le_add_smul_one_of_norm_sub_le X K₀ hX hK₀ hε)
  have hFG : traceNorm (F - G) ≤ t * ε * Real.exp (t * (κ / 2 + ε)) * τ := by
    have h := traceNorm_exp_neg_sub_le X K₀ hX hK₀ (κ + ε) ε t h₁ h₀ hε ht
    simpa only [show t * (κ + ε + ε) / 2 = t * (κ / 2 + ε) by ring] using h
  have hG : traceNorm G ≤ Real.exp (t * κ / 2) * τ := by
    let L := exp (-(t / 2) • K₀)
    have hL : G = L * L := by
      let : NormedAlgebra ℚ (K →L[ℂ] K) := .restrictScalars ℚ ℂ _
      dsimp [G, L]
      rw [← exp_add_of_commute (Commute.refl _), ← add_smul,
        show -(t / 2) + -(t / 2) = -t by ring]
    have hn := norm_exp_neg_smul_le K₀ hK₀ hκ (show 0 ≤ t / 2 by positivity)
    have hτ : traceNorm L = τ := traceNorm_exp_neg_smul K₀ hK₀ (t / 2)
    rw [hL]
    have h := traceNorm_comp_comp_le_of_le L L (1 : K →L[ℂ] K) hn hτ.le
      (norm_id_le (𝕜 := ℂ) (E := K))
    change traceNorm (L ∘L L) ≤ _
    simpa only [one_def, comp_id, mul_one, show t / 2 * κ = t * κ / 2 by ring] using h
  have hEF : E ∘L W = W ∘L F := exp_comp_band_eq T W hW hc ((-t : ℝ) : ℂ)
  have hEq : E - D ∘L G ∘L D.adjoint =
      E * (1 - Q) + W ∘L (F - G) ∘L W.adjoint +
        (W - D) ∘L G ∘L W.adjoint + D ∘L G ∘L (W - D).adjoint := by
    have hEQ : E * Q = W ∘L F ∘L W.adjoint := by
      change E ∘L (W ∘L W.adjoint) = _
      rw [← comp_assoc, hEF, comp_assoc]
    simp only [mul_sub, mul_one, comp_sub, sub_comp, map_sub adjoint, hEQ]
    abel
  have hb₀ := traceNorm_heat_complement_le T hT W hW hc lam hlam t ht
  have hb₁ := traceNorm_comp_comp_le_of_le W (F - G) W.adjoint hWn hFG hWa
  have hb₂ := traceNorm_comp_comp_le_of_le (W - D) G W.adjoint hη' hG hWa
  have hb₃ := traceNorm_comp_comp_le_of_le D G (W - D).adjoint hD hG hηa
  change traceNorm (E - D ∘L G ∘L D.adjoint) ≤ _
  rw [hEq]
  refine (traceNorm_add_le _ _).trans (add_le_add (traceNorm_add_le _ _) le_rfl) |>.trans
    (add_le_add (add_le_add (traceNorm_add_le _ _) le_rfl) le_rfl) |>.trans ?_
  simpa only [one_mul, mul_one] using
    (add_le_add (add_le_add (add_le_add hb₀ hb₁) hb₂) hb₃).trans_eq (by ring)

/-- Two unitary evolutions agree on the effective band up to the compression and embedding errors.
`module: effective-heat.evolution_bound` -/
theorem norm_evolution_sub_le (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (W : K →L[ℂ] H) (hW : W.adjoint ∘L W = 1) (hc : Commute T (W ∘L W.adjoint))
    (K₀ : K →L[ℂ] K) (hK₀ : IsSelfAdjoint K₀) (ε η : ℝ) (hε : ‖W.adjoint ∘L T ∘L W - K₀‖ ≤ ε)
    (D : K →L[ℂ] H) (_hD : ‖D‖ ≤ 1) (hη : ‖D - W‖ ≤ η) (t : ℝ) :
    ‖exp ((-(t : ℂ) * Complex.I) • T) ∘L D - D ∘L exp ((-(t : ℂ) * Complex.I) • K₀)‖ ≤
      2 * η + |t| * ε := by
  let X := W.adjoint ∘L T ∘L W
  let z := -(t : ℂ) * Complex.I
  let E := exp (z • T)
  let F := exp (z • X)
  let G := exp (z • K₀)
  have hE : E ∘L W = W ∘L F := exp_comp_band_eq T W hW hc z
  have hEq : E ∘L D - D ∘L G =
      E ∘L (D - W) + W ∘L (F - G) + (W - D) ∘L G := by
    simp only [comp_sub, sub_comp, hE]
    abel
  have hb₁ : ‖E ∘L (D - W)‖ ≤ η := (opNorm_comp_le _ _).trans <| by
    simpa only [one_mul] using mul_le_mul (norm_exp_neg_I_smul_le_one T hT t) hη
      (norm_nonneg _) zero_le_one
  have hFG := (norm_exp_neg_I_sub_le X K₀ (hT.adjoint_conj W) hK₀ t).trans
    (mul_le_mul_of_nonneg_left hε (abs_nonneg t))
  have hb₂ : ‖W ∘L (F - G)‖ ≤ |t| * ε := (opNorm_comp_le _ _).trans <| by
    simpa only [one_mul] using mul_le_mul (norm_le_one_of_adjoint_comp_self W hW) hFG
      (norm_nonneg _) zero_le_one
  have hη' : ‖W - D‖ ≤ η := norm_sub_rev W D ▸ hη
  have hb₃ : ‖(W - D) ∘L G‖ ≤ η := (opNorm_comp_le _ _).trans <| by
    simpa only [mul_one] using mul_le_mul hη' (norm_exp_neg_I_smul_le_one K₀ hK₀ t)
      (norm_nonneg _) ((norm_nonneg _).trans hη')
  change ‖E ∘L D - D ∘L G‖ ≤ _
  rw [hEq]
  calc
    _ ≤ (‖E ∘L (D - W)‖ + ‖W ∘L (F - G)‖) + ‖(W - D) ∘L G‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (η + |t| * ε) + η := add_le_add (add_le_add hb₁ hb₂) hb₃
    _ = _ := by ring

open Filter

/-- The effective-band heat approximation converges in trace norm at every positive time.
`module: effective-heat.heat_limit` -/
theorem tendsto_traceNorm_heat_sub
    {H K : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
    [∀ n, FiniteDimensional ℂ (H n)] [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (T : ∀ n, H n →L[ℂ] H n) (hT : ∀ n, IsSelfAdjoint (T n))
    (W : ∀ n, K n →L[ℂ] H n) (hW : ∀ n, (W n).adjoint ∘L W n = 1)
    (hc : ∀ n, Commute (T n) (W n ∘L (W n).adjoint))
    (lam : ℕ → ℝ)
    (hlam : ∀ n, ∀ x ∈ (W n).rangeᗮ, lam n * ‖x‖ ^ 2 ≤ (⟪x, T n x⟫_ℂ).re)
    (K₀ : ∀ n, K n →L[ℂ] K n) (hK₀ : ∀ n, IsSelfAdjoint (K₀ n))
    (D : ∀ n, K n →L[ℂ] H n) (hD : ∀ n, ‖D n‖ ≤ 1)
    (κ : ℝ) (hκ : ∀ n, -κ • 1 ≤ K₀ n)
    (htr : ∀ s : ℝ, 0 < s → ∃ C, ∀ n,
      (LinearMap.trace ℂ (K n) (exp (-s • K₀ n) : K n →L[ℂ] K n)).re ≤ C)
    (hε : Tendsto (fun n ↦ ‖(W n).adjoint ∘L T n ∘L W n - K₀ n‖) atTop (𝓝 0))
    (hη : Tendsto (fun n ↦ ‖D n - W n‖) atTop (𝓝 0))
    (hdim : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (Module.finrank ℂ (H n) : ℝ) * Real.exp (-t * lam n))
      atTop (𝓝 0)) :
    ∀ t : ℝ, 0 < t → Tendsto
      (fun n ↦ traceNorm (exp (-t • T n) - D n ∘L exp (-t • K₀ n) ∘L (D n).adjoint))
      atTop (𝓝 0) := by
  intro t ht
  obtain ⟨C, hC⟩ := htr (t / 2) (half_pos ht)
  let ε n := ‖(W n).adjoint ∘L T n ∘L W n - K₀ n‖
  let η n := ‖D n - W n‖
  let p n := t * ε n * Real.exp (t * (κ / 2 + ε n)) + 2 * η n * Real.exp (t * κ / 2)
  have h_exp : Tendsto (fun n ↦ Real.exp (t * (κ / 2 + ε n))) atTop
      (𝓝 (Real.exp (t * (κ / 2 + 0)))) :=
    (Real.continuous_exp.tendsto _).comp ((hε.const_add (κ / 2)).const_mul t)
  have hp : Tendsto p atTop (𝓝 0) := by
    simpa [p, ε, η] using ((hε.const_mul t).mul h_exp).add
      ((hη.const_mul 2).mul_const (Real.exp (t * κ / 2)))
  refine squeeze_zero (fun _ ↦ traceNorm_nonneg _) (fun n ↦ ?_)
    (by simpa only [zero_mul, add_zero] using (hdim t ht).add (hp.mul_const C))
  have hb := traceNorm_heat_sub_le (T n) (hT n) (W n) (hW n) (hc n) (lam n) (hlam n)
    (K₀ n) (hK₀ n) (ε n) κ (η n) le_rfl (hκ n) (D n) (hD n) le_rfl t ht.le
  refine hb.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (hC n) ?_))
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (Real.exp_nonneg _)
  · dsimp [p, ε, η]
    positivity

end CftAnyons
