/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Results.Carrier.SelectorSectors
public import CftAnyons.Results.Carrier.ClockGapSpin

/-! # The kernel and gap of the clock selector on one mark -/

@[expose] public section

open scoped TensorProduct InnerProductSpace BigOperators
open ContinuousLinearMap

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ}

variable [Fintype Q] [DecidableEq Q]
  {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
  [∀ w, InnerProductSpace ℂ (F w)] [∀ w, CompleteSpace (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)] [∀ e, CompleteSpace (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e}

section Chart

variable {q : Q} {E L G S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i : E →ₗᵢ[ℂ] L} {d : G →ₗᵢ[ℂ] L} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ClockPathChart δ α β q E L G S i d m hm Y)

private def blockForm (j : Fin n) (x : PiLp 2 F) : ℝ :=
  clockForm (i.rTensor S) (d.rTensor S) δ
    (c.idle j (x (clockPathWord q j .idle)))
    (fun y ↦ c.sweep j y (x (clockPathWord q j (.sweep y))))
    (c.done j (x (clockPathWord q j .done)))
    (fun k ↦ (c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S))

omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_nonneg (j : Fin n) (x : PiLp 2 F) : 0 ≤ blockForm c j x :=
  clockForm_nonneg _ _ _ _ _ _ _

private theorem tensor_eq_tmul_of_mem_range {D : Submodule ℂ S} {A : Submodule ℂ E}
    (f₀ : E) (hA : ∀ a : A, ∃ t : ℂ, (a : E) = t • f₀)
    {f : E ⊗[ℂ] S} (hf : f ∈ (TensorProduct.mapIncl A D).range) :
    ∃ v : D, f = f₀ ⊗ₜ (v : S) := by
  obtain ⟨x, rfl⟩ := hf
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
      obtain ⟨t, ht⟩ := hA a
      exact ⟨t • v, by simp [TensorProduct.mapIncl, ht, TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
      obtain ⟨v, hv⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨v + w, by simp [hv, hw, TensorProduct.tmul_add]⟩

variable [FiniteDimensional ℂ S]

private theorem zero_coordinates (hY : Antitone Y) (hδ : 0 < δ) (hn : 2 ≤ n) (f₀ : E) (g₀ : G)
    (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (f : E ⊗[ℂ] S) (u : Fin (n - 1) → L ⊗[ℂ] S) (g : G ⊗[ℂ] S)
    (w : ∀ k, ((Y k).subtype.lTensor E).range) :
    clockForm (i.rTensor S) (d.rTensor S) δ f u g (fun k ↦ (w k : E ⊗[ℂ] S)) = 0 ↔
      ∃ v : ↥(⨅ k, Y k), f = f₀ ⊗ₜ (v : S) ∧ (∀ y, u y = δ • (i f₀ ⊗ₜ (v : S))) ∧
        g = δ • (g₀ ⊗ₜ (v : S)) ∧ ∀ k, (w k : E ⊗[ℂ] S) = δ • (f₀ ⊗ₜ (v : S)) := by
  rw [ClockGapSpin.clockForm_eq_zero_iff i d hδ (by omega) Y hY]
  constructor
  · rintro ⟨hf, hg, hu, hw⟩
    obtain ⟨v, rfl⟩ := tensor_eq_tmul_of_mem_range f₀ (fun a ↦ by
      obtain ⟨b, hb⟩ := a.2
      exact hmatch a b hb.symm) hf
    refine ⟨v, rfl, fun y ↦ by simpa using hu y, (d.rTensor S).injective ?_, hw⟩
    rw [hg]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ), hg₀]
  · rintro ⟨v, rfl, hu, rfl, hw⟩
    refine ⟨⟨(⟨f₀, ⟨g₀, hg₀⟩⟩ : d.toLinearMap.range.comap i.toLinearMap) ⊗ₜ v, by simp⟩,
      ?_, ?_, hw⟩
    · simp [RCLike.real_smul_eq_coe_smul (K := ℂ), hg₀]
    · simpa using hu

private theorem inner_symm_apply_left {A B : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] (U : A ≃ₗᵢ[ℂ] B) (a : B) (b : A) :
    ⟪U.symm a, b⟫_ℂ = ⟪a, U b⟫_ℂ := by rw [← U.inner_map_map, U.apply_symm_apply]

omit [FiniteDimensional ℂ S] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem inner_kernel_coordinates (f₀ : E) (g₀ : G) (j : Fin n)
    (v : ↥(⨅ k, Y k)) (x : PiLp 2 F) :
    let a : ℝ := (1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ))
    ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ =
      (a : ℂ) * (⟪f₀ ⊗ₜ (v : S), c.idle j (x (clockPathWord q j .idle))⟫_ℂ +
        ∑ y, (δ : ℂ) * ⟪i f₀ ⊗ₜ (v : S), c.sweep j y (x (clockPathWord q j (.sweep y)))⟫_ℂ +
        (δ : ℂ) * ⟪g₀ ⊗ₜ (v : S), c.done j (x (clockPathWord q j .done))⟫_ℂ +
        ∑ k, (δ : ℂ) * ⟪f₀ ⊗ₜ (v : S), (c.branch j k
          (x (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S)⟫_ℂ) := by
  dsimp only
  rw [c.inner_kernelVec_left]
  congr 1
  have hI := inner_symm_apply_left (c.idle j) (f₀ ⊗ₜ (v : S)) (x _)
  have hS (y : Fin (n - 1)) := inner_symm_apply_left (c.sweep j y) (i f₀ ⊗ₜ (v : S)) (x _)
  have hD := inner_symm_apply_left (c.done j) (g₀ ⊗ₜ (v : S)) (x _)
  simp only [hI, hS, hD]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  nth_rw 1 [← (c.branch j k).symm_apply_apply (x (clockPathWord q j (.branch (Fin.castLE hm k))))]
  rw [ClockPathChart.inner_branch_symm_apply_apply]
  simp

omit [Fintype Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem blockForm_zero_iff (hδ : 0 < δ) (hn : 2 ≤ n) (f₀ : E) (g₀ : G)
    (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (j : Fin n) (x : PiLp 2 F) :
    blockForm c j x = 0 ↔
      ∃ v : ↥(⨅ k, Y k), ∀ s, x (clockPathWord q j s) =
        c.kernelVec f₀ g₀ j v (clockPathWord q j s) := by
  let a : ℂ := ((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne'
  let ker := c.kernelVec f₀ g₀ j
  have coords (v : ↥(⨅ k, Y k)) :
      c.idle j (ker v (clockPathWord q j .idle)) = f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S) ∧
      (∀ y, c.sweep j y (ker v (clockPathWord q j (.sweep y))) =
        δ • (i f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S))) ∧
      c.done j (ker v (clockPathWord q j .done)) = δ • (g₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S)) ∧
      ∀ k, (c.branch j k (ker v (clockPathWord q j (.branch (Fin.castLE hm k)))) : E ⊗[ℂ] S) =
        δ • (f₀ ⊗ₜ ((a • v : ↥(⨅ k, Y k)) : S)) := by
    simp only [ker, ClockPathChart.kernelVec_apply_idle, ClockPathChart.kernelVec_apply_sweep,
      ClockPathChart.kernelVec_apply_done, ClockPathChart.kernelVec_apply_branch, map_smul,
      LinearIsometryEquiv.apply_symm_apply, Submodule.coe_smul, TensorProduct.tmul_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul,
      LinearMap.lTensor_tmul, Submodule.coe_subtype, a]
    simp [mul_comm (δ : ℂ)]
  unfold blockForm
  rw [zero_coordinates c.antitone hδ hn f₀ g₀ hg₀ hmatch]
  constructor
  · rintro ⟨v, hf, hu, hg, hw⟩
    let v' := a⁻¹ • v
    have h : a • v' = v := smul_inv_smul₀ ha v
    obtain ⟨hf', hu', hg', hw'⟩ := coords v'
    simp only [h] at hf' hu' hg' hw'
    refine ⟨v', fun s ↦ ?_⟩
    cases s with
    | idle => exact (c.idle j).injective (hf.trans hf'.symm)
    | sweep y => exact (c.sweep j y).injective ((hu y).trans (hu' y).symm)
    | done => exact (c.done j).injective (hg.trans hg'.symm)
    | branch k =>
        by_cases hk : k.val < m
        · let l : Fin m := ⟨k.val, hk⟩
          exact (c.branch j l).injective (Subtype.ext ((hw l).trans (hw' l).symm))
        · rw [branch_zero_of_le c j k (by omega) (x _),
            c.kernelVec_apply_branch_of_le _ _ _ _ (by omega)]
  · rintro ⟨v, hv⟩
    refine ⟨a • v, ?_⟩
    obtain ⟨hf, hu, hg, hw⟩ := coords v
    exact ⟨by rw [hv, hf], fun y ↦ by rw [hv, hu], by rw [hv, hg], fun k ↦ by rw [hv, hw]⟩

private def blockNormSq (j : Fin n) (x : PiLp 2 F) : ℝ :=
  ‖x (clockPathWord q j .idle)‖ ^ 2 + ∑ y, ‖x (clockPathWord q j (.sweep y))‖ ^ 2 +
    ‖x (clockPathWord q j .done)‖ ^ 2 +
    ∑ k : Fin m, ‖x (clockPathWord q j (.branch (Fin.castLE hm k)))‖ ^ 2

omit [Fintype Q] [DecidableEq Q] [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)]
  [FiniteDimensional ℂ S] in
private theorem block_eq_zero_of_idle_eq_zero (hδ : 0 < δ) (j : Fin n) (x : PiLp 2 F)
    (hx : blockForm c j x = 0) (hf : x (clockPathWord q j .idle) = 0) (s : ClockStep n) :
    x (clockPathWord q j s) = 0 := by
  let f := c.idle j (x (clockPathWord q j .idle))
  let u y := c.sweep j y (x (clockPathWord q j (.sweep y)))
  let g := c.done j (x (clockPathWord q j .done))
  let w k := c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))
  have hnorm := (ClockGap.norms_of_clockForm_eq_zero (i.rTensor S) (d.rTensor S) hδ f u g w hx).2
  have hf' : ‖f‖ = 0 := by simp [f, hf]
  rw [hf', mul_zero] at hnorm
  cases s with
  | idle => exact hf
  | sweep y =>
      exact norm_eq_zero.mp (by simpa only [u, LinearIsometryEquiv.norm_map] using hnorm.1 y)
  | done => exact norm_eq_zero.mp (by simpa only [g, LinearIsometryEquiv.norm_map] using hnorm.2.1)
  | branch k =>
      by_cases hk : k.val < m
      · let l : Fin m := ⟨k.val, hk⟩
        exact norm_eq_zero.mp (((c.branch j l).norm_map _).symm.trans (hnorm.2.2 l))
      · exact branch_zero_of_le c j k (by omega) _

omit [∀ w, CompleteSpace (F w)] [∀ e, CompleteSpace (M e)] in
private theorem le_blockForm (hδ : 0 < δ) (hδ' : δ ≤ 1) (hn : 2 ≤ n) {σ : ℝ} (hσ : 0 < σ)
    (hi : ∀ f g, ∃ f' g', i f' = d g' ∧ σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - d g‖ ^ 2)
    (f₀ : E) (g₀ : G) (hg₀ : d g₀ = i f₀) (hmatch : ∀ f g, i f = d g → ∃ t : ℂ, f = t • f₀)
    (j : Fin n) (x : PiLp 2 F) (hx : ∀ v, ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ = 0)
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ L] [FiniteDimensional ℂ G] :
    δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2) * blockNormSq (q := q) (hm := hm) j x ≤
      blockForm c j x := by
  let f := c.idle j (x (clockPathWord q j .idle))
  let u y := c.sweep j y (x (clockPathWord q j (.sweep y)))
  let g := c.done j (x (clockPathWord q j .done))
  let w k := c.branch j k (x (clockPathWord q j (.branch (Fin.castLE hm k))))
  have h := ClockGapSpin.le_clockForm_of_orthogonal i d hδ hδ' (by omega : 1 ≤ n - 1)
    Y c.antitone hσ hi f u g w (fun f' u' g' w' he ↦ by
      obtain ⟨v, rfl, hu, rfl, hw⟩ :=
        (zero_coordinates c.antitone hδ hn f₀ g₀ hg₀ hmatch f' u' g' w').mp he
      simp only [hu, hw, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, RCLike.conj_ofReal]
      have hh := hx v
      rw [inner_kernel_coordinates] at hh
      exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos (by positivity) _).ne'))
  have hcast : ((↑(n - 1) : ℝ) + m + 1) = (n : ℝ) + m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hcast] at h
  have hw (k : Fin m) : ‖w k‖ = ‖x (clockPathWord q j (.branch (Fin.castLE hm k)))‖ :=
    (c.branch j k).norm_map _
  simpa only [f, u, g, ← hw, LinearIsometryEquiv.norm_map, blockNormSq, blockForm] using h

end Chart

/-- The orthonormal clock kernel and the one-mark selector gap. `module: selector-path.kernel` -/
theorem kernel_and_gap {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    {F : (Fin n → ClockLetter Q n) → Type*}
    [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
    [∀ w, FiniteDimensional ℂ (F w)]
    [∀ w, CompleteSpace (F w)]
    {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
    [∀ e, FiniteDimensional ℂ (M e)] [∀ e, CompleteSpace (M e)]
    (δ : ℝ) (α : ∀ e, F e.src →L[ℂ] M e) (β : ∀ e, F e.tgt →L[ℂ] M e)
    {F₀ M₀ G₀ : Q → Type*} [∀ q, NormedAddCommGroup (F₀ q)] [∀ q, InnerProductSpace ℂ (F₀ q)]
    [∀ q, FiniteDimensional ℂ (F₀ q)] [∀ q, NormedAddCommGroup (M₀ q)]
    [∀ q, InnerProductSpace ℂ (M₀ q)]
    [∀ q, FiniteDimensional ℂ (M₀ q)] [∀ q, NormedAddCommGroup (G₀ q)]
    [∀ q, InnerProductSpace ℂ (G₀ q)]
    [∀ q, FiniteDimensional ℂ (G₀ q)] {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (hn : 2 ≤ n) (hδ : 0 < δ) (hδ' : δ ≤ 1) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q)
    (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (σ : ℝ) (hσ : 0 < σ)
    (hi : ∀ q f g, ∃ f' g', i₀ q f' = j₀ q g' ∧
      σ ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i₀ q f - j₀ q g‖ ^ 2)
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
    (hz : ∀ f g, i₀ z f = j₀ z g → ∃ a : ℂ, f = a • f₀)
    (hq : ∀ q, q ≠ z → ∀ f g, i₀ q f = j₀ q g → f = 0) :
    let Λ := min 1 (δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((n : ℝ) + m) ^ 2))
    (∀ j j' v v', ⟪(c z).kernelVec f₀ g₀ j v, (c z).kernelVec f₀ g₀ j' v'⟫_ℂ =
        if j = j' then ⟪(v : S), (v' : S)⟫_ℂ else 0) ∧
    (∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (clockSelector δ α β x = 0 ↔
        ∃ v : Fin n → ↥(⨅ k, Y k), x = ∑ j, (c z).kernelVec f₀ g₀ j (v j))) ∧
    (∀ x : PiLp 2 F, (∀ w, x w ≠ 0 → markCount w = 1) →
      (∀ j v, ⟪(c z).kernelVec f₀ g₀ j v, x⟫_ℂ = 0) →
        Λ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, clockSelector δ α β x⟫_ℂ) := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
  let C := clockSelector δ α β
  let K := (c z).kernelVec f₀ g₀
  let γ := δ ^ 2 * σ ^ 2 / (8 * (1 + σ) ^ 2 * ((↑(r + 2) : ℝ) + m) ^ 2)
  have hk (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) (w) (h : ∀ s, w ≠ clockPathWord z j s) :
      K j v w = 0 := (c z).kernelVec_apply_of_forall_ne f₀ g₀ j v h
  have hk' (j t : Fin (r + 2)) (v : ↥(⨅ k, Y k)) (q : Q) (s : ClockStep (r + 2))
      (h : t ≠ j ∨ q ≠ z) : K j v (clockPathWord q t s) = 0 := hk j v _ fun u he ↦ by
    obtain ⟨ht, hq, _⟩ := path_inj he
    exact h.elim (fun h ↦ h ht) (fun h ↦ h hq)
  have hK (v : Fin (r + 2) → ↥(⨅ k, Y k)) (t : Fin (r + 2)) (q : Q)
      (s : ClockStep (r + 2)) :
      (∑ j, K j (v j)) (clockPathWord q t s) =
        if q = z then K t (v t) (clockPathWord q t s) else 0 := by
    rw [PiLp.sum_apply, Finset.sum_eq_single t
      (fun j _ hj ↦ hk' j t _ q s (Or.inl (Ne.symm hj))) (by simp)]
    split_ifs with h
    · rfl
    · exact hk' t t _ q s (Or.inr h)
  have hspan (q : Q) (hq' : q ≠ z) (f : F₀ q) (g : G₀ q) (h : i₀ q f = j₀ q g) :
      ∃ a : ℂ, f = a • (0 : F₀ q) := ⟨0, by simpa using hq q hq' f g h⟩
  have hzero (q : Q) (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) :
      (c q).kernelVec 0 0 j v = 0 := by
    have hbranch (k : Fin m) : (⟨(0 : F₀ q ⊗[ℂ] S), Submodule.zero_mem _⟩ :
        ((Y k).subtype.lTensor (F₀ q)).range) = 0 := rfl
    have hb (k : Fin m) : ((c q).branch j k).symm 0 = 0 := ((c q).branch j k).symm.map_zero
    simp only [ClockPathChart.kernelVec, TensorProduct.zero_tmul, map_zero, hbranch, hb,
      (PiLp.single_eq_zero_iff 2 _).2 rfl, smul_zero, Finset.sum_const_zero, add_zero]
  have hform (x : PiLp 2 F) (hx : ∀ w, x w ≠ 0 → markCount w = 1 ∧ IsClockWord w) :
      RCLike.re ⟪x, C x⟫_ℂ = ∑ j : Fin (r + 2), ∑ q, blockForm (c q) j x := by
    exact re_inner_clockSelector_of_legal c hn x hx
  have hblocks (x : PiLp 2 F) :
      (∑ j : Fin (r + 2), ∑ q, blockForm (c q) j x) = 0 ↔
        ∀ j q, blockForm (c q) j x = 0 := by
    rw [← Fintype.sum_prod_type (fun p : Fin (r + 2) × Q ↦ blockForm (c p.2) p.1 x),
      Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ blockForm_nonneg (c p.2) p.1 x)]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro j t v w
    simpa only [eq_comm] using (c z).inner_kernelVec f₀ g₀ hf₀ hg₀ t j w v
  · intro x hx
    obtain ⟨b, -, -, hb, hd, _, hsplit⟩ := split_one_mark (δ := δ) (α := α) (β := β) hn x hx
    constructor
    · intro h
      have hh := (selector_eq_zero_iff_form (δ := δ) (α := α) (β := β) x).mp h
      rw [hsplit, hform b hb] at hh
      have hnonneg : 0 ≤ ∑ j : Fin (r + 2), ∑ q, blockForm (c q) j b :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun q _ ↦ blockForm_nonneg (c q) j b
      have hd0 : x - b = 0 := by
        have h : ‖x - b‖ ^ 2 ≤ 0 := by linarith
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x - b)])
      have hxb : x = b := sub_eq_zero.mp hd0
      have hZ := (hblocks b).mp (by linarith [sq_nonneg ‖x - b‖])
      choose v hv using fun j ↦ (blockForm_zero_iff (c z) hδ hn f₀ g₀ hg₀ hz j b).mp (hZ j z)
      refine ⟨v, ?_⟩
      rw [hxb]
      ext w
      by_cases hw : ∃ t q s, w = clockPathWord q t s
      · obtain ⟨t, q, s, rfl⟩ := hw
        rw [hK]
        split_ifs with he
        · subst q
          exact hv t s
        · obtain ⟨v', hv'⟩ :=
            (blockForm_zero_iff (c q) hδ hn 0 0 (by simp) (hspan q he) t b).mp (hZ t q)
          exact block_eq_zero_of_idle_eq_zero (c q) hδ t b (hZ t q)
            (by simpa [hzero] using hv' .idle) s
      · have hb0 : b w = 0 := by
          by_contra h
          exact hw ((isClockWord_iff_path hn (hb w h).1).mp (hb w h).2)
        rw [hb0, PiLp.sum_apply,
          Finset.sum_eq_zero fun j _ ↦ hk j _ w (fun s he ↦ hw ⟨j, z, s, he⟩)]
    · rintro ⟨v, rfl⟩
      have hsum (w) (hw : (∑ j, K j (v j)) w ≠ 0) : markCount w = 1 ∧ IsClockWord w := by
        by_cases he : ∃ j s, w = clockPathWord z j s
        · obtain ⟨j, s, rfl⟩ := he
          exact ⟨markCount_clockPathWord z j s,
            (isClockWord_iff_path hn (markCount_clockPathWord z j s)).mpr ⟨j, z, s, rfl⟩⟩
        · exfalso
          apply hw
          rw [PiLp.sum_apply, Finset.sum_eq_zero fun j _ ↦ hk j _ w (fun s hs ↦ he ⟨j, s, hs⟩)]
      apply (selector_eq_zero_iff_form (δ := δ) (α := α) (β := β) _).mpr
      rw [hform _ hsum, hblocks]
      intro t q
      by_cases he : q = z
      · subst q
        exact (blockForm_zero_iff (c z) hδ hn f₀ g₀ hg₀ hz t _).mpr
          ⟨v t, fun s ↦ by rw [hK, ite_eq_left rfl]⟩
      · apply (blockForm_zero_iff (c q) hδ hn 0 0 (by simp) (hspan q he) t _).mpr
        exact ⟨0, fun s ↦ by rw [hK, ite_eq_right he, hzero]; rfl⟩
  · intro x hx hxK
    obtain ⟨b, hbx, -, hb, hd, hnorm, hsplit⟩ := split_one_mark (δ := δ) (α := α) (β := β) hn x hx
    have hKb (j : Fin (r + 2)) (v : ↥(⨅ k, Y k)) : ⟪K j v, b⟫_ℂ = 0 := by
      have ho : ⟪K j v, x - b⟫_ℂ = 0 := PiLp.inner_eq_zero_of_disjoint fun w ↦ by
        by_cases he : ∃ s, w = clockPathWord z j s
        · obtain ⟨s, rfl⟩ := he
          have hl := (isClockWord_iff_path hn (markCount_clockPathWord z j s)).mpr ⟨j, z, s, rfl⟩
          exact Or.inr (by change x _ - b _ = 0; rw [hbx _ hl, sub_self])
        · exact Or.inl (hk j v _ fun s hs ↦ he ⟨s, hs⟩)
      rwa [inner_sub_right, hxK j v, zero_sub, neg_eq_zero] at ho
    have hg (j : Fin (r + 2)) (q : Q) :
        γ * blockNormSq (hm := hm) (q := q) j b ≤ blockForm (c q) j b := by
      by_cases he : q = z
      · subst q
        exact le_blockForm (c z) hδ hδ' hn hσ (hi z) f₀ g₀ hg₀ hz j b (hKb j)
      · exact le_blockForm (c q) hδ hδ' hn hσ (hi q) 0 0 (by simp) (hspan q he) j b
          (by simp [hzero])
    change min 1 γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, C x⟫_ℂ
    rw [hnorm, hsplit, hform b hb, mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_right (min_le_right 1 γ) (sq_nonneg ‖b‖)).trans ?_
      rw [norm_sq_legal c hn b hb]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun q _ ↦ hg j q
    · exact (mul_le_mul_of_nonneg_right (min_le_left 1 γ) (sq_nonneg ‖x - b‖)).trans
        (by simpa using hd)

end

end CftAnyons.Selector
