/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockPathChart
public import CftAnyons.ForMathlib.FinRotate
public import CftAnyons.ForMathlib.PiLpBlocks
public import CftAnyons.ForMathlib.RpowNegHalf

/-! # Basic API of clock path words, clock kernel vectors and the coherent idle embedding

The one-mark words `clockPathWord q j s` carry their only mark at the site `j`, so the words of
different sites are different and the words of one site are pairwise distinct. Hence the clock
kernel vectors `ClockPathChart.kernelVec` of different sites are orthogonal, and each is a unit
vector times the spin. The coherent idle embedding `ClockPathChart.idleEmbedding` is an isometry
whose overlap with the kernel vectors is `Z^{-1/2}` times a phase.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace CftAnyons

variable {Q : Type*} {n : ℕ}

section Words

/-- The letter of a one-mark word at offset `d` from its mark. `db: clock-path-word` -/
theorem clockPathWord_add [NeZero n] (q : Q) (j d : Fin n) (s : ClockStep n) :
    clockPathWord q j s (j + d) = clockPathWord q 0 s d := by
  simp only [clockPathWord, add_sub_cancel_left, sub_zero]

/-- A one-mark word carries its mark exactly at its site. `db: clock-path-word` -/
theorem clockPathWord_isMark_iff (q : Q) (j : Fin n) (s : ClockStep n) (t : Fin n) :
    (clockPathWord q j s t).IsMark ↔ t = j := by
  have : NeZero n := ⟨by rintro rfl; exact j.elim0⟩
  have hr : ((t - j : Fin n) : ℕ) = 0 ↔ t = j := by
    rw [Fin.val_eq_zero_iff, sub_eq_zero]
  rw [← hr]
  cases s <;> simp only [clockPathWord] <;> split_ifs <;> simp_all [ClockLetter.IsMark]

/-- A one-mark word has mark count one. `db: clock-path-word` -/
theorem markCount_clockPathWord (q : Q) (j : Fin n) (s : ClockStep n) :
    markCount (clockPathWord q j s) = 1 :=
  markCount_eq_one_iff.mpr ⟨j, clockPathWord_isMark_iff q j s⟩

/-- A one-mark word determines its site and its kind. `db: clock-path-word` -/
theorem clockPathWord_inj {q : Q} {j j' : Fin n} {s s' : ClockStep n} :
    clockPathWord q j s = clockPathWord q j' s' ↔ j = j' ∧ s = s' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1 ▸ h.2 ▸ rfl⟩
  have hj : j = j' := by
    rw [← clockPathWord_isMark_iff q j' s', ← h, clockPathWord_isMark_iff]
  subst hj
  refine ⟨rfl, ?_⟩
  have : NeZero n := ⟨by rintro rfl; exact j.elim0⟩
  have h0 : ∀ d, clockPathWord q 0 s d = clockPathWord q 0 s' d := fun d ↦ by
    rw [← clockPathWord_add q j d s, h, clockPathWord_add]
  have hz := h0 0
  have hd : ∀ r (hr : r < n), clockPathWord q 0 s ⟨r, hr⟩ = clockPathWord q 0 s' ⟨r, hr⟩ :=
    fun r hr ↦ h0 _
  cases s <;> cases s' <;> try first | rfl | (simp [clockPathWord] at hz; done)
  · rename_i y y'
    congr 1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hd (y + 1) (by omega)
      simp [clockPathWord, hlt] at this
    · have := hd (y' + 1) (by omega)
      simp [clockPathWord, hlt] at this
  · rename_i k k'
    congr 1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := hd (k + 1) (by omega)
      simp [clockPathWord, hlt] at this
    · have := hd (k' + 1) (by omega)
      simp [clockPathWord, hlt] at this

/-- The idle word carries `B⁰_q` at its site and `R` elsewhere. `db: clock-path-word` -/
theorem clockPathWord_idle_apply (q : Q) (j t : Fin n) :
    clockPathWord q j .idle t = if t = j then .B0 q else .R := by
  have : NeZero n := j.neZero
  simp only [clockPathWord, Fin.val_eq_zero_iff, sub_eq_zero]

/-- Only the idle word carries a letter `B⁰`, at its site. `db: clock-path-word` -/
theorem clockPathWord_eq_B0_iff {q q' : Q} {j t : Fin n} {s : ClockStep n} :
    clockPathWord q j s t = .B0 q' ↔ s = .idle ∧ t = j ∧ q = q' := by
  have : NeZero n := j.neZero
  have hr : ((t - j : Fin n) : ℕ) = 0 ↔ t = j := by rw [Fin.val_eq_zero_iff, sub_eq_zero]
  rw [← hr]
  cases s <;> simp only [clockPathWord] <;> split_ifs <;> simp_all

/-- The hop of the idle mark from `j` moves the idle word to the next site.
`db: hop-edge-target` -/
theorem replacePair_clockPathWord_idle (hn : 2 ≤ n) (q : Q) (j : Fin n) :
    replacePair (clockPathWord q j .idle) j (.R, .B0 q) =
      clockPathWord q (finRotate n j) .idle := by
  have hne : j ≠ finRotate n j := (finRotate_ne_self hn j).symm
  funext t
  simp only [replacePair, Function.update_apply, clockPathWord_idle_apply]
  split_ifs <;> simp_all

end Words

namespace ClockPathChart

variable [DecidableEq Q]
  {F : (Fin n → ClockLetter Q n) → Type*} [∀ w, NormedAddCommGroup (F w)]
  [∀ w, InnerProductSpace ℂ (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)]
  [∀ e, InnerProductSpace ℂ (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e} {q : Q}
  {F₀ M₀ G₀ S : Type*} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀]
  [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : F₀ →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀) (g₀ : G₀)

section KernelVec

/-- The idle component of a kernel vector. `db: clock-kernel-vector` -/
theorem kernelVec_apply_idle (j : Fin n) (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j .idle) =
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        (c.idle j).symm (f₀ ⊗ₜ (v : S)) := by
  simp [kernelVec, clockPathWord_inj]

/-- A sweep component of a kernel vector. `db: clock-kernel-vector` -/
theorem kernelVec_apply_sweep (j : Fin n) (y : Fin (n - 1)) (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j (.sweep y)) =
      ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * δ) •
        (c.sweep j y).symm (i₀ f₀ ⊗ₜ (v : S)) := by
  simp only [kernelVec, PiLp.smul_apply, PiLp.add_apply, PiLp.sum_apply]
  rw [Finset.sum_eq_single y (fun b _ hb ↦ by simp [clockPathWord_inj, Ne.symm hb]) (by simp)]
  simp [clockPathWord_inj, mul_smul]

/-- The finished component of a kernel vector. `db: clock-kernel-vector` -/
theorem kernelVec_apply_done (j : Fin n) (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j .done) =
      ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * δ) •
        (c.done j).symm (g₀ ⊗ₜ (v : S)) := by
  simp [kernelVec, clockPathWord_inj, mul_smul]

/-- A branch component of a kernel vector. `db: clock-kernel-vector` -/
theorem kernelVec_apply_branch (j : Fin n) (k : Fin m) (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j (.branch (Fin.castLE hm k))) =
      ((((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * δ) •
        (c.branch j k).symm ⟨(Y k).subtype.lTensor F₀ (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
          LinearMap.mem_range_self _ _⟩ := by
  simp only [kernelVec, PiLp.smul_apply, PiLp.add_apply, PiLp.sum_apply]
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [clockPathWord_inj, Ne.symm hb]) (by simp)]
  simp [clockPathWord_inj, mul_smul]

/-- A branch word beyond the branch length carries no component. `db: clock-kernel-vector` -/
theorem kernelVec_apply_branch_of_le (j : Fin n) (k : Fin (n - 1)) (hk : m ≤ k)
    (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j (.branch k)) = 0 := by
  have hne : ∀ b : Fin m, Fin.castLE hm b ≠ k := fun b h ↦ by
    have := congrArg Fin.val h
    simp only [Fin.val_castLE] at this
    omega
  simp [kernelVec, clockPathWord_inj, hne]

/-- A word that is not a one-mark word at `j` carries no component of the kernel vector at `j`.
`db: clock-kernel-vector` -/
theorem kernelVec_apply_of_forall_ne (j : Fin n) (v : ↥(⨅ k, Y k))
    {w : Fin n → ClockLetter Q n} (hw : ∀ s, w ≠ clockPathWord q j s) :
    c.kernelVec f₀ g₀ j v w = 0 := by
  simp [kernelVec, PiLp.single_eq_of_ne, hw]

/-- The kernel vector at `j` vanishes on the one-mark words of other sites.
`db: clock-kernel-vector` -/
theorem kernelVec_apply_of_ne {j j' : Fin n} (h : j' ≠ j) (s : ClockStep n) (v : ↥(⨅ k, Y k)) :
    c.kernelVec f₀ g₀ j v (clockPathWord q j' s) = 0 :=
  c.kernelVec_apply_of_forall_ne f₀ g₀ j v fun _ hs ↦ h (clockPathWord_inj.mp hs).1

omit [DecidableEq Q] in
/-- The inverse of a chart onto a branch space preserves inner products. The instances on the
range are spelled out here, so that the structure field unifies with them. `db: clock-path-chart` -/
theorem inner_branch_symm_apply_apply {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {Y' : Submodule ℂ S} (e : G ≃ₗᵢ[ℂ] (Y'.subtype.lTensor F₀).range)
    (x y : (Y'.subtype.lTensor F₀).range) : ⟪e.symm x, e.symm y⟫_ℂ = ⟪x, y⟫_ℂ :=
  @LinearIsometryEquiv.inner_map_map ℂ _ _ _ _ _ _ _ e.symm x y

variable [Fintype Q]

/-- Pairing with a kernel vector in the first slot reads its components.
`db: clock-kernel-vector` -/
theorem inner_kernelVec_left (j : Fin n) (v : ↥(⨅ k, Y k)) (x : PiLp 2 F) :
    ⟪c.kernelVec f₀ g₀ j v, x⟫_ℂ =
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (⟪(c.idle j).symm (f₀ ⊗ₜ (v : S)), x (clockPathWord q j .idle)⟫_ℂ +
          ∑ y, (δ : ℂ) * ⟪(c.sweep j y).symm (i₀ f₀ ⊗ₜ (v : S)),
            x (clockPathWord q j (.sweep y))⟫_ℂ +
          (δ : ℂ) * ⟪(c.done j).symm (g₀ ⊗ₜ (v : S)), x (clockPathWord q j .done)⟫_ℂ +
          ∑ k, (δ : ℂ) * ⟪(c.branch j k).symm
              ⟨(Y k).subtype.lTensor F₀ (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
                LinearMap.mem_range_self _ _⟩,
            x (clockPathWord q j (.branch (Fin.castLE hm k)))⟫_ℂ) := by
  simp only [kernelVec, inner_smul_left, inner_add_left, sum_inner, PiLp.inner_single_left,
    Complex.conj_ofReal]

/-- Kernel vectors of different sites are orthogonal, and at one site the kernel vector is an
isometry of the spin. `db: clock-kernel-vector` -/
theorem inner_kernelVec (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ g₀ = i₀ f₀) (j j' : Fin n)
    (v v' : ↥(⨅ k, Y k)) :
    ⟪c.kernelVec f₀ g₀ j' v', c.kernelVec f₀ g₀ j v⟫_ℂ = if j = j' then ⟪(v' : S), v⟫_ℂ else 0 := by
  rw [inner_kernelVec_left]
  split_ifs with h
  · subst h
    have hf : ⟪f₀, f₀⟫_ℂ = 1 := by simp [hf₀]
    have hi : ⟪i₀ f₀, i₀ f₀⟫_ℂ = 1 := by rw [LinearIsometry.inner_map_map, hf]
    have hg : ⟪g₀, g₀⟫_ℂ = 1 := by rw [← LinearIsometry.inner_map_map j₀, hg₀, hi]
    have hb : ∀ k : Fin m, ⟪(c.branch j k).symm
        ⟨(Y k).subtype.lTensor F₀ (f₀ ⊗ₜ ⟨(v' : S), (iInf_le Y k) v'.2⟩),
          LinearMap.mem_range_self _ _⟩, (c.branch j k).symm
        ⟨(Y k).subtype.lTensor F₀ (f₀ ⊗ₜ ⟨(v : S), (iInf_le Y k) v.2⟩),
          LinearMap.mem_range_self _ _⟩⟫_ℂ = ⟪(v' : S), v⟫_ℂ := fun k ↦ by
      refine (inner_branch_symm_apply_apply (c.branch j k) _ _).trans ?_
      simp [hf₀]
    simp only [kernelVec_apply_idle, kernelVec_apply_sweep, kernelVec_apply_done,
      kernelVec_apply_branch, inner_smul_right, LinearIsometryEquiv.inner_map_map,
      TensorProduct.inner_tmul, hf, hi, hg, hb, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn : 1 ≤ n := j.pos
    have hZ := Real.rpow_neg_half_mul_self (x := 1 + ((n : ℝ) + m) * δ ^ 2) (by positivity)
    have hZ' : (1 + ((n : ℝ) + m) * δ ^ 2) ≠ 0 := by positivity
    have hZc : (1 + ((n : ℂ) + m) * (δ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hZ'
    have key : (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (1 + ((n : ℂ) + m) * (δ : ℂ) ^ 2) = 1 := by
      rw [← Complex.ofReal_mul, hZ]
      push_cast
      exact inv_mul_cancel₀ hZc
    rw [Nat.cast_sub hn, Nat.cast_one]
    linear_combination ⟪(v' : S), v⟫_ℂ * key
  · simp [kernelVec_apply_of_ne _ _ _ (Ne.symm h)]

/-- A kernel vector has the norm of its spin. `db: clock-kernel-vector` -/
theorem norm_kernelVec (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ g₀ = i₀ f₀) (j : Fin n) (v : ↥(⨅ k, Y k)) :
    ‖c.kernelVec f₀ g₀ j v‖ = ‖v‖ := by
  have h := c.inner_kernelVec f₀ g₀ hf₀ hg₀ j j v v
  simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖c.kernelVec f₀ g₀ j v‖ ^ 2 = ‖(v : S)‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

end KernelVec

section IdleEmbedding

variable [Fintype Q] [FiniteDimensional ℂ F₀] [FiniteDimensional ℂ S]

/-- The coherent idle embedding as a sum over the idle words. `db: coherent-idle-embedding` -/
theorem idleEmbedding_apply (p : ℂ) (v : ↥(⨅ k, Y k)) :
    c.idleEmbedding f₀ p v = ∑ j : Fin n, ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) •
      PiLp.single 2 (clockPathWord q j .idle) ((c.idle j).symm (f₀ ⊗ₜ (v : S))) := by
  simp only [idleEmbedding, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply]
  rfl

/-- The component of the coherent idle embedding at the idle word of a site.
`db: coherent-idle-embedding` -/
theorem idleEmbedding_apply_idle (p : ℂ) (v : ↥(⨅ k, Y k)) (j : Fin n) :
    c.idleEmbedding f₀ p v (clockPathWord q j .idle) =
      ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * p ^ (j : ℕ)) • (c.idle j).symm (f₀ ⊗ₜ (v : S)) := by
  rw [idleEmbedding_apply, PiLp.sum_apply, Finset.sum_eq_single j
    (fun b _ hb ↦ by simp [clockPathWord_inj, Ne.symm hb]) (by simp)]
  simp

/-- The coherent idle embedding vanishes away from the idle words.
`db: coherent-idle-embedding` -/
theorem idleEmbedding_apply_of_forall_ne (p : ℂ) (v : ↥(⨅ k, Y k))
    {w : Fin n → ClockLetter Q n} (hw : ∀ j, w ≠ clockPathWord q j .idle) :
    c.idleEmbedding f₀ p v w = 0 := by
  simp [idleEmbedding_apply, PiLp.single_eq_of_ne, hw]

/-- Pairing with the coherent idle embedding in the first slot reads the idle components.
`db: coherent-idle-embedding` -/
theorem inner_idleEmbedding_left (p : ℂ) (v : ↥(⨅ k, Y k)) (x : PiLp 2 F) :
    ⟪c.idleEmbedding f₀ p v, x⟫_ℂ = ∑ j : Fin n,
      ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (starRingEnd ℂ p) ^ (j : ℕ)) *
        ⟪(c.idle j).symm (f₀ ⊗ₜ (v : S)), x (clockPathWord q j .idle)⟫_ℂ := by
  simp only [idleEmbedding_apply, sum_inner, inner_smul_left, PiLp.inner_single_left, map_mul,
    Complex.conj_ofReal, map_pow]

/-- The coherent idle embedding is an isometry for a unit vector `f₀` and a phase `p`.
`db: coherent-idle-embedding` -/
theorem inner_idleEmbedding (hf₀ : ‖f₀‖ = 1) {p : ℂ} (hp : ‖p‖ = 1) (hn : n ≠ 0)
    (v v' : ↥(⨅ k, Y k)) :
    ⟪c.idleEmbedding f₀ p v', c.idleEmbedding f₀ p v⟫_ℂ = ⟪(v' : S), v⟫_ℂ := by
  have hf : ⟪f₀, f₀⟫_ℂ = 1 := by simp [hf₀]
  have hpp : starRingEnd ℂ p * p = 1 := by simp [Complex.conj_mul', hp]
  have hnn : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.rpow_neg_half_mul_self (Nat.cast_nonneg n)]
    push_cast
    rfl
  rw [inner_idleEmbedding_left]
  simp only [idleEmbedding_apply_idle, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    TensorProduct.inner_tmul, hf, one_mul]
  calc _ = ∑ _j : Fin n, (n : ℂ)⁻¹ * ⟪(v' : S), v⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (starRingEnd ℂ p) ^ (j : ℕ) * p ^ (j : ℕ) = 1 := by rw [← mul_pow, hpp, one_pow]
        linear_combination (⟪(v' : S), v⟫_ℂ * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * hj + ⟪(v' : S), v⟫_ℂ * hnn
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- The coherent idle embedding preserves norms. `db: coherent-idle-embedding` -/
theorem norm_idleEmbedding (hf₀ : ‖f₀‖ = 1) {p : ℂ} (hp : ‖p‖ = 1) (hn : n ≠ 0)
    (v : ↥(⨅ k, Y k)) : ‖c.idleEmbedding f₀ p v‖ = ‖v‖ := by
  have h := c.inner_idleEmbedding f₀ hf₀ hp hn v v
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖c.idleEmbedding f₀ p v‖ ^ 2 = ‖(v : S)‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h'

/-- The overlap of the coherent idle embedding with a kernel vector.
`db: coherent-idle-embedding` -/
theorem inner_idleEmbedding_kernelVec (hf₀ : ‖f₀‖ = 1) (p : ℂ) (j : Fin n)
    (v v' : ↥(⨅ k, Y k)) :
    ⟪c.idleEmbedding f₀ p v', c.kernelVec f₀ g₀ j v⟫_ℂ =
      ((((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (starRingEnd ℂ p) ^ (j : ℕ)) *
        (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ⟪(v' : S), v⟫_ℂ := by
  have hf : ⟪f₀, f₀⟫_ℂ = 1 := by simp [hf₀]
  rw [inner_idleEmbedding_left, Finset.sum_eq_single j
    (fun b _ hb ↦ by rw [kernelVec_apply_of_ne _ _ _ hb, inner_zero_right, mul_zero]) (by simp),
    kernelVec_apply_idle, inner_smul_right, LinearIsometryEquiv.inner_map_map,
    TensorProduct.inner_tmul, hf, one_mul]
  ring

end IdleEmbedding

end ClockPathChart

end CftAnyons
