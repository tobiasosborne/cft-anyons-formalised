/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector

/-! # The coherent clock state, its idle replacement and the rotation

The coherent idle embedding `D v = n^{-1/2} ∑_j p^j |j, f₀ ⊗ v⟩` of L10 (3) is close to the
coherent kernel vector `Ξ v = n^{-1/2} ∑_j p^j η_j ⊗ v`: both are isometries and
`‖D v - Ξ v‖² = 2 (1 - Z^{-1/2}) ‖v‖²` (`module: coherent-idle.distance`). Under K6, which says
how the rotation `U` moves the idle words, `U ^ l D = p⁻¹ ^ l D Sh ^ l` when `p ^ n θ = 1`
(`module: coherent-idle.rotation`), the exact idle identity (5) of L10.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace CftAnyons.Selector

noncomputable section

/-- The phases of the coherent idle state rotate into each other: `p ^ j s_j = p⁻¹ p ^ (j + 1)`,
with the seam factor `s_{n-1} = θ` absorbed by `p ^ n θ = 1`. -/
private theorem pow_mul_seam {n : ℕ} {p θ : ℂ} (hp : p ^ n * θ = 1) (j : Fin n) :
    p ^ (j : ℕ) * (if (j : ℕ) + 1 = n then θ else 1) = p⁻¹ * p ^ ((finRotate n j : Fin n) : ℕ) := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [zero_pow j.pos.ne'] at hp
  rw [val_finRotate]
  split_ifs with h
  · rw [h, Nat.mod_self, pow_zero, mul_one]
    have hpn : p ^ n = p ^ (j : ℕ) * p := by rw [← pow_succ, h]
    exact eq_inv_of_mul_eq_one_left (by linear_combination hp - θ * hpn)
  · rw [Nat.mod_eq_of_lt (by omega), pow_succ, mul_one, mul_comm (p ^ (j : ℕ)) p, ← mul_assoc,
      inv_mul_cancel₀ hp0, one_mul]

/-- Under K6 and `p ^ n θ = 1`, the rotation `U` acts on the coherent idle states as
`U ^ l D v = p⁻¹ ^ l D (Sh ^ l v)`, the exact idle identity (5) of L10.
`module: coherent-idle.rotation` -/
theorem rotation_idleEmbedding
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
    [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (z : Q) (f₀ : F₀ z) (θ p : ℂ) (hp : p ^ n * θ = 1) (U : PiLp 2 F ≃ₗᵢ[ℂ] PiLp 2 F)
    (Sh : S ≃ₗᵢ[ℂ] S)
    (hU : ∀ j (v : S),
      U (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ v))) =
      PiLp.single 2 (clockPathWord z (finRotate n j) .idle)
        ((c z).idle (finRotate n j) |>.symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ Sh v))))
    (l : ℕ) (v : S) :
    let D : S → PiLp 2 F := fun v ↦
      ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) •
      PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ v))
    (U ^ l) (D v) = p⁻¹ ^ l • D ((Sh ^ l) v) := by
  intro D
  have h1 (v : S) : U (D v) = p⁻¹ • D (Sh v) := by
    simp only [D, map_sum, map_smul, hU, PiLp.single_smul, smul_smul, Finset.smul_sum]
    refine Fintype.sum_equiv (finRotate n) _ _ fun j ↦ ?_
    congr 1
    rw [mul_assoc, pow_mul_seam hp j]
    ring
  induction l generalizing v with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, h1, map_smul, ih, smul_smul,
      pow_succ, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, mul_comm]

/-- The coherent idle state `D v` and the coherent kernel vector `Ξ v` are unit vectors times
`‖v‖` and differ by `‖D v - Ξ v‖² = 2 (1 - Z^{-1/2}) ‖v‖²`. `module: coherent-idle.distance` -/
theorem norm_idleEmbedding_sub
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)] [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)] [∀ q, FiniteDimensional ℂ (M₀ q)]
    [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀) (p : ℂ)
    (hp : ‖p‖ = 1)
    (hn : 1 ≤ n) (v : ↥(⨅ k, Y k)) :
    let Ξ : ↥(⨅ k, Y k) → PiLp 2 F := fun v ↦
      ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • (c z).kernelVec f₀ g₀ j v
    ‖(c z).idleEmbedding f₀ p v‖ = ‖v‖ ∧ ‖Ξ v‖ = ‖v‖ ∧
      ‖(c z).idleEmbedding f₀ p v - Ξ v‖ ^ 2 =
        2 * (1 - (1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ))) * ‖v‖ ^ 2 := by
  intro Ξ
  have hn0 : n ≠ 0 := by omega
  have hpp (j : ℕ) : starRingEnd ℂ p ^ j * p ^ j = 1 := by
    rw [← mul_pow, Complex.conj_mul', hp]
    simp
  have hnn : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.rpow_neg_half_mul_self (Nat.cast_nonneg n)]
    push_cast
    rfl
  have hsum (x : ℂ) : ∑ _j : Fin n, (n : ℂ)⁻¹ * x = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), one_mul]
  have hΞ : ⟪Ξ v, Ξ v⟫_ℂ = ⟪(v : S), v⟫_ℂ := by
    simp only [Ξ, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      ClockPathChart.inner_kernelVec _ _ _ hf₀ hg₀, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, map_mul, Complex.conj_ofReal, map_pow]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hsum ⟪(v : S), v⟫_ℂ)
    linear_combination (⟪(v : S), v⟫_ℂ * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * hpp j + ⟪(v : S), v⟫_ℂ * hnn
  have hDΞ : ⟪(c z).idleEmbedding f₀ p v, Ξ v⟫_ℂ =
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪(v : S), v⟫_ℂ := by
    simp only [Ξ, inner_sum, inner_smul_right,
      ClockPathChart.inner_idleEmbedding_kernelVec _ _ _ hf₀]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (hsum ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪(v : S), v⟫_ℂ))
    linear_combination ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ⟪(v : S), v⟫_ℂ * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * hpp j +
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪(v : S), v⟫_ℂ * hnn
  have hnΞ : ‖Ξ v‖ = ‖v‖ := by
    simp only [inner_self_eq_norm_sq_to_K] at hΞ
    have h' : ‖Ξ v‖ ^ 2 = ‖(v : S)‖ ^ 2 := by exact_mod_cast hΞ
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'
  refine ⟨(c z).norm_idleEmbedding f₀ hf₀ hp hn0 v, hnΞ, ?_⟩
  have hv : ‖(v : S)‖ = ‖v‖ := rfl
  rw [@norm_sub_sq ℂ, (c z).norm_idleEmbedding f₀ hf₀ hp hn0 v, hnΞ, hDΞ, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_self_eq_norm_sq, hv]
  ring

end

end CftAnyons.Selector
