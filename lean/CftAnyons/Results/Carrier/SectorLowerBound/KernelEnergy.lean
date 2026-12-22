/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.TensorOperator
public import CftAnyons.Results.Carrier.KernelMultiplicityBound

/-!
# The energy of the kernel vectors of the clock selector

The programs act on the last branch word of every path as `Z / δ ^ 2` times an energy of the spins
and vanish on all other path words. A kernel vector of the clock selector with one mark carries `δ`
times its idle component there, so its energy is that of its idle components. A nonpositive lower
bound of the energies of the spins is one for the programs on the kernel. Nothing is asked on the
dimension of the kernel.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace
open ContinuousLinearMap

namespace CftAnyons.Selector

/-- A lower bound of an operator is one for its product with the identity of a second factor. -/
theorem mul_norm_sq_le_re_inner_lTensor {E S : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] {K : S →L[ℂ] S} {r : ℝ} (hK : r • 1 ≤ K) (t : E ⊗[ℂ] S) :
    r * ‖t‖ ^ 2 ≤ (⟪t, K.toLinearMap.lTensor E t⟫_ℂ).re := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have : CompleteSpace (E ⊗[ℂ] S) := FiniteDimensional.completeSpace ℂ _
  have h : 0 ≤ TensorProduct.mapL (1 : E →L[ℂ] E) (K - r • 1) :=
    TensorProduct.mapL_nonneg zero_le_one (sub_nonneg.2 hK)
  have h₁ := (nonneg_iff_isPositive.1 h).re_inner_nonneg_right t
  have h₂ : TensorProduct.mapL (1 : E →L[ℂ] E) (K - r • 1) t =
      K.toLinearMap.lTensor E t - (r : ℂ) • t := by
    refine DFunLike.congr_fun (f := (TensorProduct.mapL (1 : E →L[ℂ] E) (K - r • 1)).toLinearMap)
      (g := K.toLinearMap.lTensor E - (r : ℂ) • LinearMap.id) (TensorProduct.ext' fun x y ↦ ?_) t
    simp [TensorProduct.tmul_sub, ← Complex.coe_smul]
  rw [h₂, inner_sub_right, map_sub, sub_nonneg] at h₁
  refine le_of_eq_of_le ?_ h₁
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact (Complex.re_ofReal_mul r ((‖t‖ ^ 2 : ℝ) : ℂ)).symm

private theorem inner_smul_smul_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : ℝ) (u v : E) :
    ⟪(a : ℂ) • u, (b : ℂ) • (a : ℂ) • v⟫_ℂ = ((a ^ 2 * b : ℝ) : ℂ) * ⟪u, v⟫_ℂ := by
  rw [inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

variable {Q : Type*} [Fintype Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ (F w)]
  [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]

/-- The energy of a kernel vector of the clock selector with one mark, if the programs act on the
last branch word of every path as `Z / δ ^ 2` times `K q` and vanish on all other path words, and
all `K q` have the lower bound `r`. -/
theorem mul_norm_sq_le_re_inner_blockDiag {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e}
    {β : ∀ e, F e.tgt →L[ℂ] M e}
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
    [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S] (hn : 2 ≤ n) (hδ : 0 < δ) {i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q}
    {j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q} {Y : Fin (n - 1) → Submodule ℂ S}
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) (n - 1) le_rfl Y)
    {κ : ∀ w, F w →L[ℂ] F w} {K : Q → S →L[ℂ] S} {r : ℝ} (hK : ∀ q, r • 1 ≤ K q)
    (hκ : ∀ q (j : Fin n) (k : Fin (n - 1)), (k : ℕ) + 2 = n →
      ∀ x : F (clockPathWord q j (.branch (Fin.castLE le_rfl k))),
        ((c q).branch j k (κ _ x) : F₀ q ⊗[ℂ] S) =
          (((1 + ((n : ℝ) + (n - 1 : ℕ)) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) •
            (K q).toLinearMap.lTensor (F₀ q) ((c q).branch j k x : F₀ q ⊗[ℂ] S))
    (hκ₀ : ∀ q (j : Fin n) (u : ClockStep n),
      (∀ k : Fin (n - 1), (k : ℕ) + 2 = n → u ≠ .branch k) → κ (clockPathWord q j u) = 0)
    {y : PiLp 2 F} (hy : ∀ w, y w ≠ 0 → markCount w = 1) (hy₀ : clockSelector δ α β y = 0) :
    r * ‖y‖ ^ 2 ≤ (⟪y, blockDiag κ y⟫_ℂ).re := by
  classical
  obtain ⟨hiff, hnorm⟩ := clockSelector_eq_zero_iff_idle δ α β hn hδ i₀ j₀ (n - 1) le_rfl Y c y hy
  obtain ⟨hlegal, hpath⟩ := hiff.1 hy₀
  set Z : ℝ := 1 + ((n : ℝ) + (n - 1 : ℕ)) * δ ^ 2 with hZ
  have hZ₀ : 0 ≤ Z := by positivity
  let k₀ : Fin (n - 1) := ⟨n - 2, by omega⟩
  have hk₀ : (k₀ : ℕ) + 2 = n := by simp only [k₀]; omega
  let W (p : Q × Fin n) : Fin n → ClockLetter Q n := clockPathWord p.1 p.2 (.branch k₀)
  have hW : Function.Injective W := fun p p' h ↦ by
    obtain ⟨h₁, h₂, -⟩ := path_inj h
    exact Prod.ext h₂ h₁
  -- only the last branch words contribute
  have hsum : (⟪y, blockDiag κ y⟫_ℂ).re = ∑ p, (⟪y (W p), κ (W p) (y (W p))⟫_ℂ).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine (Fintype.sum_of_injective W hW _ _ (fun w hw ↦ ?_) fun p ↦ rfl).symm
    rw [blockDiag_apply]
    by_cases h₀ : y w = 0
    · rw [h₀, inner_zero_left, Complex.zero_re]
    · obtain ⟨j, q, s, rfl⟩ := (isClockWord_iff_path hn (hy w h₀)).1 (hlegal w h₀)
      rw [hκ₀ q j s fun k hk hs ↦ hw ⟨(q, j), ?_⟩]
      · rw [zero_apply, inner_zero_right, Complex.zero_re]
      · rw [hs, show k = k₀ from Fin.ext (by omega)]
  rw [hnorm hy₀, hsum, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have ht := (hpath q j).2.2.2 k₀
  set t := (c q).idle j (y (clockPathWord q j .idle))
  have hin : ⟪y (W (q, j)), κ (W (q, j)) (y (W (q, j)))⟫_ℂ =
      ((Z : ℝ) : ℂ) * ⟪t, (K q).toLinearMap.lTensor (F₀ q) t⟫_ℂ := by
    change ⟪y (clockPathWord q j (.branch (Fin.castLE le_rfl k₀))),
      κ _ (y (clockPathWord q j (.branch (Fin.castLE le_rfl k₀))))⟫_ℂ = _
    have hu (x x') : ⟪((c q).branch j k₀ x : F₀ q ⊗[ℂ] S), (c q).branch j k₀ x'⟫_ℂ = ⟪x, x'⟫_ℂ := by
      have hs := ClockPathChart.inner_branch_symm_apply_apply ((c q).branch j k₀)
        ((c q).branch j k₀ x) ((c q).branch j k₀ x')
      rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply] at hs
      exact hs.symm
    rw [← hu, hκ q j k₀ hk₀, ht, map_smul]
    refine (inner_smul_smul_smul (E := F₀ q ⊗[ℂ] S) δ (Z / δ ^ 2) t _).trans ?_
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hδ.ne')]
  rw [hin, Complex.re_ofReal_mul, ← (LinearIsometryEquiv.norm_map ((c q).idle j) _)]
  have h := mul_norm_sq_le_re_inner_lTensor (hK q) t
  nlinarith

end CftAnyons.Selector
