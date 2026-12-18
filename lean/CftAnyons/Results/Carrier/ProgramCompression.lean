/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector

/-! # The program compressed to the one-mark kernel

A block-diagonal program `B = blockDiag κ` does not mix the clock kernel vectors of different
mark positions, since these live on disjoint sets of words
(`module: program-compression.compression`). Its compression to the coherent kernel vector is the
average of the position blocks (`module: program-compression.coherent`). The position blocks are
computed in the two forms used by L14 (`module: program-compression.l14_form`), where the program
sits on the final head of the branch, and by L10 (`module: program-compression.l10_form`), where
it sits on the sweep words.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ} [Fintype Q] [DecidableEq Q] {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e} {q : Q}
  {F₀ M₀ G₀ S : Type*} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀] [NormedAddCommGroup G₀]
  [InnerProductSpace ℂ G₀] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : F₀ →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀} {m : ℕ} {hm : m ≤ n - 1}
  {Y : Fin m → Submodule ℂ S}
  (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀) (g₀ : G₀)

/-- A block-diagonal operator does not mix the kernel vectors of different sites. -/
private theorem inner_kernelVec_blockDiag_of_ne (κ : ∀ w, F w →L[ℂ] F w) {j j' : Fin n}
    (h : j ≠ j') (v v' : ↥(⨅ k, Y k)) :
    ⟪c.kernelVec f₀ g₀ j' v', blockDiag κ (c.kernelVec f₀ g₀ j v)⟫_ℂ = 0 := by
  refine PiLp.inner_eq_zero_of_disjoint fun w ↦ ?_
  by_cases hw : ∃ s, w = clockPathWord q j s
  · obtain ⟨s, rfl⟩ := hw
    exact .inl (c.kernelVec_apply_of_ne f₀ g₀ h s v')
  · simp only [not_exists] at hw
    exact .inr (by rw [blockDiag_apply, c.kernelVec_apply_of_forall_ne f₀ g₀ j v hw, map_zero])

end

/-- K5 for one position gives all matrix elements of a block-diagonal program between kernel
vectors: different positions do not mix. `module: program-compression.compression` -/
theorem inner_kernelVec_blockDiag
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
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (κ : ∀ w, F w →L[ℂ] F w) (Kpos : Fin n → S →L[ℂ] S)
    (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), Kpos j v⟫_ℂ) :
    ∀ j j' v v', ⟪(c z).kernelVec f₀ g₀ j' v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      if j = j' then ⟪(v' : S), Kpos j v⟫_ℂ else 0 := by
  intro j j' v v'
  split_ifs with h
  · subst h
    exact hκ j v v'
  · exact inner_kernelVec_blockDiag_of_ne (c z) f₀ g₀ κ h v v'

/-- L14 form of K5: a program that sits only on the final head of the branch, with matrix
elements `Z / δ²` times those of `K_j`, has the position block `K_j`.
`module: program-compression.l14_form` -/
theorem kernelVec_compression_of_head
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
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (_hf₀ : ‖f₀‖ = 1) (_hg₀ : j₀ z g₀ = i₀ z f₀) (hδ : 0 < δ)
    (κ : ∀ w, F w →L[ℂ] F w) (hn : 2 ≤ n) (hm' : m + 1 = n) (Kj : Fin n → S →L[ℂ] S)
    (h0 : ∀ j, κ (clockPathWord z j .idle) = 0 ∧ κ (clockPathWord z j .done) = 0 ∧
      ∀ y, κ (clockPathWord z j (.sweep y)) = 0)
    (h1 : ∀ j (k : Fin (n - 1)), k.val + 2 ≠ n → κ (clockPathWord z j (.branch k)) = 0)
    (hhead : ∀ j (k : Fin m), k.val + 2 = n → ∀ v v' : ↥(⨅ k, Y k),
      ⟪((c z).branch j k).symm ⟨(Y k).subtype.lTensor (F₀ z) (f₀ ⊗ₜ ⟨(v' : S), (iInf_le Y k) v'.2⟩),
          LinearMap.mem_range_self _ _⟩,
        κ _ (((c z).branch j k).symm
          ⟨(Y k).subtype.lTensor (F₀ z) (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
          LinearMap.mem_range_self _ _⟩)⟫_ℂ =
      (((1 + ((n : ℝ) + m) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) * ⟪(v' : S), Kj j v⟫_ℂ) :
    ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), Kj j v⟫_ℂ := by
  intro j v v'
  have hZ := Real.rpow_neg_half_mul_self (x := 1 + ((n : ℝ) + m) * δ ^ 2) (by positivity)
  have hZ' : (1 + ((n : ℝ) + m) * δ ^ 2) ≠ 0 := by positivity
  have hk : m - 1 < m := by omega
  rw [ClockPathChart.inner_kernelVec_left]
  simp only [blockDiag_apply, (h0 j).1, (h0 j).2.1, (h0 j).2.2, zero_apply, inner_zero_right,
    mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single (⟨m - 1, hk⟩ : Fin m) (fun b _ hb ↦ by
      rw [h1 j _ (fun h ↦ hb (Fin.ext (by simp only [Fin.val_castLE] at h; simp; omega))),
        zero_apply, inner_zero_right, mul_zero]) (by simp),
    ClockPathChart.kernelVec_apply_branch, map_smul, inner_smul_right,
    hhead j ⟨m - 1, hk⟩ (by simp only; omega)]
  have hr : (1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) * (δ *
      ((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) * δ * ((1 + ((n : ℝ) + m) * δ ^ 2) / δ ^ 2))) =
      1 := by
    rw [show ∀ a b c d : ℝ, a * (b * (a * b * (c / d))) = (a * a) * c * (b ^ 2 / d) by
      intros; ring, hZ, div_self (pow_ne_zero 2 hδ.ne'), inv_mul_cancel₀ hZ', one_mul]
  have hc : (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((δ : ℂ) *
      ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * δ *
        (((1 + ((n : ℝ) + m) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ))) = 1 := by
    exact_mod_cast hr
  linear_combination ⟪(v' : S), Kj j v⟫_ℂ * hc

/-- L10 form of K5: a program that sits only on the sweep words, with matrix elements `a` times
those of `k_{j,y}`, has the position block `(a δ² / Z) ∑_y k_{j,y}`.
`module: program-compression.l10_form` -/
theorem kernelVec_compression_of_sweep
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
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (_hf₀ : ‖f₀‖ = 1) (_hg₀ : j₀ z g₀ = i₀ z f₀)
    (κ : ∀ w, F w →L[ℂ] F w) (a : ℝ) (k : Fin n → Fin (n - 1) → S →L[ℂ] S)
    (h0 : ∀ j, κ (clockPathWord z j .idle) = 0 ∧ κ (clockPathWord z j .done) = 0 ∧
      ∀ k' : Fin (n - 1), k'.val < m → κ (clockPathWord z j (.branch k')) = 0)
    (hsweep : ∀ j y (v v' : ↥(⨅ k, Y k)),
      ⟪((c z).sweep j y).symm (i₀ z f₀ ⊗ₜ (v' : S)),
        κ _ (((c z).sweep j y).symm (i₀ z f₀ ⊗ₜ (v : S)))⟫_ℂ =
        (a : ℂ) * ⟪(v' : S), k j y v⟫_ℂ) :
    ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), ((a * δ ^ 2 / (1 + ((n : ℝ) + m) * δ ^ 2) : ℝ) : ℂ) • ∑ y, k j y v⟫_ℂ := by
  intro j v v'
  have hZ := Real.rpow_neg_half_mul_self (x := 1 + ((n : ℝ) + m) * δ ^ 2) (by positivity)
  have hb : ∀ b : Fin m, κ (clockPathWord z j (.branch (Fin.castLE hm b))) = 0 :=
    fun b ↦ (h0 j).2.2 _ (by simp)
  have hc : (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (((1 + ((n : ℝ) + m) * δ ^ 2)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast hZ
  rw [ClockPathChart.inner_kernelVec_left]
  simp only [blockDiag_apply, (h0 j).1, (h0 j).2.1, hb, zero_apply, inner_zero_right, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, ClockPathChart.kernelVec_apply_sweep, map_smul,
    inner_smul_right, hsweep, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  push_cast at hc ⊢
  linear_combination ((a : ℂ) * (δ : ℂ) ^ 2 * ⟪(v' : S), k j y v⟫_ℂ) * hc

/-- Under K5, the compression of a block-diagonal program to the coherent kernel vector
`Ξ v = n^{-1/2} ∑_j p^j η_j ⊗ v` is the average of the position blocks.
`module: program-compression.coherent` -/
theorem coherent_compression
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
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (κ : ∀ w, F w →L[ℂ] F w) (Kpos : Fin n → S →L[ℂ] S)
    (hκ : ∀ j v v', ⟪(c z).kernelVec f₀ g₀ j v', blockDiag κ ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ⟪(v' : S), Kpos j v⟫_ℂ) (p : ℂ) (hp : ‖p‖ = 1) :
    let Ξ : ↥(⨅ k, Y k) → PiLp 2 F := fun v ↦
      ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • (c z).kernelVec f₀ g₀ j v
    ∀ v v', ⟪Ξ v', blockDiag κ (Ξ v)⟫_ℂ = ⟪(v' : S), ((n : ℂ)⁻¹ • ∑ j, Kpos j) v⟫_ℂ := by
  intro Ξ v v'
  have hcomp := inner_kernelVec_blockDiag δ α β i₀ j₀ m hm Y c z f₀ g₀ κ Kpos hκ
  have hpp (j : ℕ) : starRingEnd ℂ p ^ j * p ^ j = 1 := by
    rw [← mul_pow, Complex.conj_mul', hp]
    simp
  have hnn : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.rpow_neg_half_mul_self (Nat.cast_nonneg n)]
    push_cast
    rfl
  simp only [Ξ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    hcomp, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, map_mul,
    Complex.conj_ofReal, map_pow, smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination (⟪(v' : S), Kpos j v⟫_ℂ * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * hpp j + ⟪(v' : S), Kpos j v⟫_ℂ * hnn

end CftAnyons.Selector
