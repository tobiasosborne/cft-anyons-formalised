/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.KernelMultiplicityBound.Kernel

/-!
# A lower bound of the selector Hamiltonian with a kernel of any dimension

`module: kernel-multiplicity-bound`. Every candidate `q` has a path chart for isometries `i₀ q` and
`j₀ q`, and nothing is assumed on the dimension of `{f | i₀ q f ∈ ran (j₀ q)}`. On words with one
mark the clock selector `C` splits into its illegal part, where it is at least `1`, and the clock
forms of the blocks `(q, j)`. This gives the kernel of `C` in coordinates and its gap. In the kernel
only the idle components meet a hop, which bounds the hopping `G` from below there. Splitting a
vector into its part in the one-mark kernel, the rest of its one-mark part and the other mark
counts gives a lower bound of `A₁ C + A₂ (G - b) + B`.

## Main results

* `CftAnyons.Selector.clockSelector_eq_zero_iff_idle`: the one-mark kernel, output `kernel`.
* `CftAnyons.Selector.le_clockSelector_of_orthogonal_ker`: the gap, output `gap`.
* `CftAnyons.Selector.le_markHopping_of_clockSelector_eq_zero`: the hopping on the kernel, output
  `hopping`.
* `CftAnyons.Selector.le_selectorHamiltonian`: the lower bound, output `bound`.
* `CftAnyons.Selector.exists_le_selectorHamiltonian`: the uniform lower bound, output `uniform`.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.Selector

noncomputable section

section Bound

/-- The matrix element of a self-adjoint operator between two vectors is bounded below when its form
lies between `0` and `4` on their span. -/
private theorem re_inner_ge_of_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (V : Submodule ℂ H)
    (h0 : ∀ z ∈ V, 0 ≤ RCLike.re ⟪z, T z⟫_ℂ) (h4 : ∀ z ∈ V, RCLike.re ⟪z, T z⟫_ℂ ≤ 4 * ‖z‖ ^ 2)
    {y r : H} (hy : y ∈ V) (hr : r ∈ V) : -(4 * ‖y‖ * ‖r‖) ≤ RCLike.re ⟪y, T r⟫_ℂ := by
  rcases (norm_nonneg y).eq_or_lt with hy0 | hy0
  · rw [eq_comm, norm_eq_zero] at hy0
    simp [hy0]
  rcases (norm_nonneg r).eq_or_lt with hr0 | hr0
  · rw [eq_comm, norm_eq_zero] at hr0
    simp [hr0]
  have hs : RCLike.re ⟪r, T y⟫_ℂ = RCLike.re ⟪y, T r⟫_ℂ := by
    rw [inner_re_symm]
    exact congrArg _ (hT.isSymmetric y r)
  have h := h0 _ (V.add_mem (V.smul_mem (‖r‖ : ℂ) hy) (V.smul_mem (‖y‖ : ℂ) hr))
  have hexp : RCLike.re ⟪(‖r‖ : ℂ) • y + (‖y‖ : ℂ) • r, T ((‖r‖ : ℂ) • y + (‖y‖ : ℂ) • r)⟫_ℂ =
      ‖r‖ ^ 2 * RCLike.re ⟪y, T y⟫_ℂ + 2 * (‖y‖ * ‖r‖) * RCLike.re ⟪y, T r⟫_ℂ +
        ‖y‖ ^ 2 * RCLike.re ⟪r, T r⟫_ℂ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      Complex.add_re] at hs ⊢
    rw [hs]
    ring
  rw [hexp] at h
  have h1 := mul_le_mul_of_nonneg_left (h4 y hy) (sq_nonneg ‖r‖)
  have h2 := mul_le_mul_of_nonneg_left (h4 r hr) (sq_nonneg ‖y‖)
  have h3 : 0 ≤ 2 * (‖y‖ * ‖r‖) * (4 * ‖y‖ * ‖r‖ + RCLike.re ⟪y, T r⟫_ℂ) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h3 (by positivity)]

/-- Completing the square: the cross terms between the kernel and its complement cost
`2 β² / Γ`. -/
private theorem quadratic_bound {Γ B A c₀ a t : ℝ} (hΓ : 0 < Γ) (hc₀ : 0 ≤ c₀)
    (h : 2 * (4 * A + B) ≤ Γ) :
    -(c₀ + 2 * (4 * A + B) ^ 2 / Γ) * (a ^ 2 + t ^ 2) ≤
      Γ * t ^ 2 + A * (-(8 * a * t) - 4 * t ^ 2) +
        (-c₀ * a ^ 2 - 2 * B * a * t - B * t ^ 2) := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * A + B = k * Γ := ⟨(4 * A + B) / Γ, (div_mul_cancel₀ _ hΓ.ne').symm⟩
  have hsq : 2 * (4 * A + B) ^ 2 / Γ = 2 * k ^ 2 * Γ := by
    rw [hk]
    field_simp
  rw [hsq]
  have hB : B = k * Γ - 4 * A := by linarith
  subst hB
  have h1 := mul_nonneg hΓ.le (sq_nonneg (t - 2 * k * a))
  have h2 := mul_nonneg (by linarith : 0 ≤ Γ - 2 * (k * Γ)) (sq_nonneg t)
  have h3 := mul_nonneg hc₀ (sq_nonneg t)
  have h4 := mul_nonneg (mul_nonneg (sq_nonneg k) hΓ.le) (sq_nonneg t)
  nlinarith

private theorem abs_re_inner_apply_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x y : H) : |RCLike.re ⟪x, T y⟫_ℂ| ≤ ‖T‖ * ‖x‖ * ‖y‖ :=
  (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
    nlinarith [mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg x)]

end Bound

/-- The lower bound of the selector Hamiltonian `A₁ C + A₂ (G - b) + B`, with a one-mark kernel of
any dimension. `module: kernel-multiplicity-bound.bound` -/
theorem le_selectorHamiltonian
    {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ
    (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ
    (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ
    (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
    (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (σ : ℝ) (hσ : 0 < σ)
    (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
    (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (hh : ∀ e, ‖h e‖ ≤ 1)
    (κ : ∀ w, F w →L[ℂ] F w) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hκ : ∀ y : PiLp 2 F, (∀ w, y w ≠ 0 → markCount w = 1) → clockSelector δ α β y = 0 →
      -c₀ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, blockDiag κ y⟫_ℂ)
    (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 ≤ A₂) :
    let b := 2 * (1 - (1 + ((n : ℝ) + m) * δ ^ 2)⁻¹)
    let Γ := A₁ * min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    let β₁ := 4 * A₂ + ‖blockDiag κ‖
    let Ksel := A₁ • clockSelector δ α β + A₂ • (markHopping p h - b • 1) + blockDiag κ
    2 * β₁ ≤ Γ → ∀ x : PiLp 2 F,
      min (A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - ‖blockDiag κ‖) (-(c₀ + 2 * β₁ ^ 2 / Γ)) * ‖x‖ ^ 2 ≤
        RCLike.re ⟪x, Ksel x⟫_ℂ := by
  intro b Γ β₁ Ksel hβ x
  classical
  have hZ : 1 ≤ 1 + ((n : ℝ) + m) * δ ^ 2 := le_add_of_nonneg_right (by positivity)
  have hb2 : b ≤ 2 := by
    have := inv_nonneg.mpr (zero_le_one.trans hZ)
    dsimp only [b]
    linarith
  have hΓ : 0 < Γ := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact mul_pos hA₁ (lt_min one_pos (by positivity))
  have hform (z : PiLp 2 F) := re_inner_selector (clockSelector δ α β) (markHopping p h)
    (blockDiag κ) A₁ A₂ b z
  have hCpos := nonneg_iff_isPositive.mp (clockSelector_nonneg δ α β)
  obtain ⟨V, hV⟩ := exists_markSector (F := F) (· = 1)
  -- the part with one mark
  have hone (z : PiLp 2 F) (hz : z ∈ V) :
      -(c₀ + 2 * β₁ ^ 2 / Γ) * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, Ksel z⟫_ℂ := by
    let N : Submodule ℂ (PiLp 2 F) := V ⊓ (clockSelector δ α β).ker
    let y := N.starProjection z
    let r := z - y
    have hyN : y ∈ N := N.starProjection_apply_mem z
    have hro : ∀ u ∈ N, ⟪u, r⟫_ℂ = 0 :=
      (N.mem_orthogonal r).mp (N.sub_starProjection_mem_orthogonal z)
    have hrV : r ∈ V := V.sub_mem hz hyN.1
    have hCy : clockSelector δ α β y = 0 := hyN.2
    have hzr : z = y + r := (add_sub_cancel y z).symm
    have hyr : ⟪y, r⟫_ℂ = 0 := hro y hyN
    have hnorm : ‖z‖ ^ 2 = ‖y‖ ^ 2 + ‖r‖ ^ 2 := by
      rw [hzr]
      simpa only [pow_two] using
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ hyr
    have hC : RCLike.re ⟪z, clockSelector δ α β z⟫_ℂ = RCLike.re ⟪r, clockSelector δ α β r⟫_ℂ := by
      have h0 : ⟪y, clockSelector δ α β r⟫_ℂ = 0 := by
        refine (hCpos.isSymmetric y r).symm.trans ?_
        change ⟪clockSelector δ α β y, r⟫_ℂ = 0
        rw [hCy, inner_zero_left]
      rw [hzr, map_add, hCy, zero_add, inner_add_left, h0, zero_add]
    have hgap := le_clockSelector_of_orthogonal_ker δ α β hn hδ hδ' i₀ j₀ m hm Y c σ hσ hi r
      ((hV r).mp hrV) fun u hu hu0 ↦ hro u ⟨(hV u).mpr hu, hu0⟩
    have hhop := le_markHopping_of_clockSelector_eq_zero δ α β hn hδ i₀ j₀ m hm Y c p hp h hh y
      ((hV y).mp hyN.1) hCy
    have hr0 := re_inner_markHopping_nonneg_of_one p hp h hh r ((hV r).mp hrV)
    have hcross := re_inner_ge_of_form (isSelfAdjoint_markHopping p h) V
      (fun u hu ↦ re_inner_markHopping_nonneg_of_one p hp h hh u ((hV u).mp hu))
      (fun u hu ↦ markHopping_le_of_one p hp h hh u ((hV u).mp hu)) hyN.1 hrV
    have hsymm : RCLike.re ⟪r, markHopping p h y⟫_ℂ = RCLike.re ⟪y, markHopping p h r⟫_ℂ := by
      rw [inner_re_symm]
      exact congrArg _ ((isSelfAdjoint_markHopping p h).isSymmetric y r)
    have hG : -(8 * ‖y‖ * ‖r‖) - 4 * ‖r‖ ^ 2 ≤
        RCLike.re ⟪z, markHopping p h z⟫_ℂ - b * ‖z‖ ^ 2 := by
      rw [hnorm, hzr]
      simp only [map_add, inner_add_left, inner_add_right, hsymm]
      nlinarith [sq_nonneg ‖r‖]
    have hB : -c₀ * ‖y‖ ^ 2 - 2 * ‖blockDiag κ‖ * ‖y‖ * ‖r‖ - ‖blockDiag κ‖ * ‖r‖ ^ 2 ≤
        RCLike.re ⟪z, blockDiag κ z⟫_ℂ := by
      have h1 := hκ y ((hV y).mp hyN.1) hCy
      have h2 := neg_le_of_abs_le (abs_re_inner_apply_le (blockDiag κ) y r)
      have h3 := neg_le_of_abs_le (abs_re_inner_apply_le (blockDiag κ) r y)
      have h4 := neg_le_of_abs_le (abs_re_inner_apply_le (blockDiag κ) r r)
      rw [hzr]
      simp only [map_add, inner_add_left, inner_add_right]
      linarith
    rw [hform, hC]
    refine ((congrArg _ hnorm).trans_le (quadratic_bound hΓ hc₀ hβ)).trans
      (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left hG hA₂)) hB)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgap hA₁.le
  -- the part with other mark counts
  have hoff (z : PiLp 2 F) (hz : ∀ w, z w ≠ 0 → markCount w ≠ 1) :
      (A₂ * (((n : ℝ) ^ 2)⁻¹ - b) - ‖blockDiag κ‖) * ‖z‖ ^ 2 ≤ RCLike.re ⟪z, Ksel z⟫_ℂ := by
    have hC := mul_nonneg hA₁.le (hCpos.re_inner_nonneg_right z)
    have hG := mul_le_mul_of_nonneg_left (le_markHopping_of_ne_one p hp h hh hn z hz) hA₂
    have hB := neg_le_of_abs_le (abs_re_inner_apply_le (blockDiag κ) z z)
    rw [hform]
    linarith
  let x₁ : PiLp 2 F := WithLp.toLp 2 fun w ↦ if markCount w = 1 then x w else 0
  let x₂ := x - x₁
  have h₁ (w) (hw : x₁ w ≠ 0) : markCount w = 1 := by by_contra h; simp [x₁, h] at hw
  have h₂ (w) (hw : x₂ w ≠ 0) : markCount w ≠ 1 := fun h ↦ by simp [x₂, x₁, h] at hw
  have hdisj {u v : PiLp 2 F} (hu : ∀ w, u w ≠ 0 → markCount w = 1)
      (hv : ∀ w, v w ≠ 0 → markCount w ≠ 1) : ⟪u, v⟫_ℂ = 0 :=
    PiLp.inner_eq_zero_of_disjoint fun w ↦ by
      by_cases hw : markCount w = 1
      · exact Or.inr (not_imp_comm.mp (hv w) (not_not.mpr hw))
      · exact Or.inl (not_imp_comm.mp (hu w) hw)
  have hx : x = x₁ + x₂ := (add_sub_cancel x₁ x).symm
  have h12 : ⟪x₁, Ksel x₂⟫_ℂ = 0 :=
    hdisj h₁ (selector_apply_ne_zero δ α β p h κ A₁ A₂ b (· ≠ 1) x₂ h₂)
  have h21 : ⟪x₂, Ksel x₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hdisj (selector_apply_ne_zero δ α β p h κ A₁ A₂ b (· = 1) x₁ h₁) h₂,
      map_zero]
  have hnorm : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    rw [hx]
    simpa only [pow_two] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) _ _ (hdisj h₁ h₂)
  have hsplit : RCLike.re ⟪x, Ksel x⟫_ℂ =
      RCLike.re ⟪x₁, Ksel x₁⟫_ℂ + RCLike.re ⟪x₂, Ksel x₂⟫_ℂ := by
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, h12, h21, add_zero,
      zero_add, map_add]
  rw [hnorm, hsplit, mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (hone x₁ ((hV x₁).mpr h₁)))
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hoff x₂ h₂))

/-- The estimates of the constants for `δ = n⁻²`, `A₁ = s⁵⁴`, `A₂ = s²⁰`, with
`a = σ² / (32 (1 + σ)²)`. -/
private theorem uniform_constants {σ ε a N M s B : ℝ} (hσ : 0 < σ) (hε : 0 < ε)
    (ha : a = σ ^ 2 / (32 * (1 + σ) ^ 2)) (hN8 : 8 ≤ N) (hN10 : 10 ≤ a * N)
    (hN50 : 50 ≤ a * ε * N) (hM₀ : 0 ≤ M) (hM : M ≤ N) (hs : N ≤ s) (hB₀ : 0 ≤ B)
    (hB : B ≤ s ^ 6) :
    let δ := (N ^ 2)⁻¹
    let b := 2 * (1 - (1 + (N + M) * δ ^ 2)⁻¹)
    let Γ := s ^ 54 * min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * (N + M) ^ 2))
    2 * (4 * s ^ 20 + B) ≤ Γ ∧ 2 * (4 * s ^ 20 + B) ^ 2 / Γ ≤ ε ∧
      0 ≤ s ^ 20 * ((N ^ 2)⁻¹ - b) - B := by
  intro δ b Γ
  have hN : 0 < N := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have ha0 : 0 < a := ha ▸ by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    nlinarith
  -- `Γ ≥ a s⁴⁸`
  have hΛ : a / N ^ 6 ≤ min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * (N + M) ^ 2)) := by
    refine le_min ((div_le_one (by positivity)).mpr
      (ha1.trans (one_le_pow₀ (by linarith)))) ?_
    have h1 : a / N ^ 6 = δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * (N + N) ^ 2) := by
      simp only [ha, δ]
      field_simp
      ring
    rw [h1]
    gcongr
  have hΓ : a * s ^ 48 ≤ Γ := by
    have h1 : a * s ^ 48 = s ^ 54 * (a / s ^ 6) := by
      field_simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hΛ) (by positivity)
    gcongr
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have hβ : 4 * s ^ 20 + B ≤ 5 * s ^ 20 := by
    linarith [pow_le_pow_right₀ hs1 (by norm_num : 6 ≤ 20)]
  have has : 10 ≤ a * s := hN10.trans (mul_le_mul_of_nonneg_left hs ha0.le)
  have hεs : 50 ≤ a * ε * s := hN50.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · calc 2 * (4 * s ^ 20 + B) ≤ 10 * s ^ 20 := by linarith
      _ ≤ a * s * s ^ 20 := by gcongr
      _ = a * s ^ 21 := by ring
      _ ≤ a * s ^ 48 := by gcongr; norm_num
      _ ≤ Γ := hΓ
  · rw [div_le_iff₀ hΓ0]
    calc 2 * (4 * s ^ 20 + B) ^ 2 ≤ 2 * (5 * s ^ 20) ^ 2 := by gcongr
      _ = 50 * s ^ 40 := by ring
      _ ≤ a * ε * s * s ^ 40 := by gcongr
      _ = ε * (a * s ^ 41) := by ring
      _ ≤ ε * (a * s ^ 48) := by gcongr; norm_num
      _ ≤ ε * Γ := by gcongr
  · have hb : b ≤ 4 / N ^ 3 := by
      have hz : (N + M) * δ ^ 2 ≤ 2 / N ^ 3 := by
        have h1 : 2 / N ^ 3 = (N + N) * δ ^ 2 := by
          simp only [δ]
          field_simp
          ring
        rw [h1]
        gcongr
      have hz0 : 0 ≤ (N + M) * δ ^ 2 := by positivity
      have h2 : 1 - (N + M) * δ ^ 2 ≤ (1 + (N + M) * δ ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg ((N + M) * δ ^ 2)]
      have h3 : 4 / N ^ 3 = 2 * (2 / N ^ 3) := by ring
      rw [h3]
      dsimp only [b]
      linarith
    have h4 : 4 / N ^ 3 ≤ (N ^ 2)⁻¹ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : (N ^ 2)⁻¹ / 2 * N ^ 3 = N / 2 := by field_simp
      linarith
    have h5 : (s ^ 2)⁻¹ / 2 ≤ (N ^ 2)⁻¹ - b := by
      have : (s ^ 2)⁻¹ ≤ (N ^ 2)⁻¹ := by gcongr
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ s ^ 20)
    have h7 : s ^ 20 * ((s ^ 2)⁻¹ / 2) = s ^ 6 * s ^ 12 / 2 := by field_simp
    have h8 : 2 ≤ s ^ 12 := by
      have := pow_le_pow_left₀ (by norm_num) (hN8.trans hs) 12
      norm_num at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ s ^ 6)]

-- The interface names the hypotheses of `le_selectorHamiltonian` inside the statement.
set_option linter.unusedVariables false in
/-- The lower bound `-(c₀ + ε)` of the selector Hamiltonian with `δ = n⁻²`, `A₁ = s⁵⁴` and
`A₂ = s²⁰`, uniformly in all data of size `n ≥ n₀`. Any `n₀` with `n₀ ≥ 8`,
`n₀ ≥ 320 (1 + σ)² / σ²` and `n₀ ≥ 1600 (1 + σ)² / (σ² ε)` works.
`module: kernel-multiplicity-bound.uniform` -/
theorem exists_le_selectorHamiltonian
    {σ : ℝ} (hσ : 0 < σ) {c₀ ε : ℝ} (hc₀ : 0 ≤ c₀) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ} {F :
    (Fin n → ClockLetter Q n) → Type*}
      [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)] [∀ w, FiniteDimensional ℂ
      (F w)]
      [∀ w, CompleteSpace (F w)]
      {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
      [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
      (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
      {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
      [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)] [∀ q, InnerProductSpace ℂ
      (M₀ q)]
      [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)] [∀ q, InnerProductSpace ℂ
      (G₀ q)]
      [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
      [FiniteDimensional ℂ S]
      (hn : n₀ ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
      (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
      (c : ∀ q, ClockPathChart ((n : ℝ) ^ 2)⁻¹ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
      (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
        σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
      (p : Q → ℂ) (hp : ∀ q, ‖p q‖ = 1) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
      (hh : ∀ e, ‖h e‖ ≤ 1) (κ : ∀ w, F w →L[ℂ] F w)
      (hκ : ∀ y : PiLp 2 F, (∀ w, y w ≠ 0 → markCount w = 1) →
        clockSelector ((n : ℝ) ^ 2)⁻¹ α β y = 0 →
        -c₀ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, blockDiag κ y⟫_ℂ)
      (s : ℝ),
      let δ : ℝ := ((n : ℝ) ^ 2)⁻¹
      let Z := 1 + ((n : ℝ) + m) * δ ^ 2
      let B := blockDiag κ
      let Ksel := s ^ 54 • clockSelector δ α β +
        s ^ 20 • (markHopping p h - (2 * (1 - Z⁻¹)) • 1) + B
      (n : ℝ) ≤ s → ‖B‖ ≤ s ^ 6 → ∀ x : PiLp 2 F,
        -(c₀ + ε) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, Ksel x⟫_ℂ := by
  obtain ⟨a, ha⟩ : ∃ a, a = σ ^ 2 / (32 * (1 + σ) ^ 2) := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ by positivity
  obtain ⟨n₀, h₀⟩ := exists_nat_ge (max 8 (max (10 / a) (50 / (a * ε))))
  refine ⟨n₀, ?_⟩
  intro Q _ _ n F _ _ _ _ M _ _ _ _ α β F₀ M₀ G₀ _ _ _ _ _ _ _ _ _ S _ _ _ hn i₀ j₀ m hm Y c hi
    p hp h hh κ hκ s δ Z B Ksel hs hB x
  have hn' : max 8 (max (10 / a) (50 / (a * ε))) ≤ (n : ℝ) := h₀.trans (by exact_mod_cast hn)
  obtain ⟨h8, h10, h50⟩ : (8 : ℝ) ≤ n ∧ 10 / a ≤ n ∧ 50 / (a * ε) ≤ n := by
    simpa only [max_le_iff] using hn'
  rw [div_le_iff₀' ha0] at h10
  rw [div_le_iff₀' (mul_pos ha0 hε)] at h50
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm.trans (Nat.sub_le n 1)
  have hs0 : 0 < s := by linarith
  obtain ⟨hβ, hsq, hoff⟩ := uniform_constants hσ hε ha h8 h10 h50 (Nat.cast_nonneg m) hmn hs
    (norm_nonneg (blockDiag κ)) hB
  have hbound := le_selectorHamiltonian δ α β (by exact_mod_cast (by linarith : (2 : ℝ) ≤ n))
    (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) i₀ j₀ m hm Y c σ hσ hi p hp
    h hh κ c₀ hc₀ hκ (s ^ 54) (s ^ 20) (by positivity) (by positivity) hβ x
  refine (mul_le_mul_of_nonneg_right (le_min ?_ ?_) (sq_nonneg ‖x‖)).trans hbound
  · linarith
  · linarith

end

end CftAnyons.Selector
