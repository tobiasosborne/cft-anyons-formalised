/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Defs.PlaneWave

/-! # The hopping compressed to the one-mark kernel

On the clock kernel vectors `η_j ⊗ v` of a candidate `z`, the mark hopping `G` of L10 §2 acts as
`2 - Z⁻¹ (p_z T_θ + h.c.) ⊗ 1`, with `T_θ` the twisted shift and `Z = 1 + (n + m) δ²`
(`module: hopping-compression.compression`). Only the idle components hop: the only hop edge out
of a one-mark word of `z` at `j` is the hop of the idle mark from `j` to `j + 1`, and K4 says that
it acts on `f₀ ⊗ v` as the identity, and as `θ` across the seam.
-/

@[expose] public section

open scoped TensorProduct InnerProductSpace

namespace CftAnyons.Selector

noncomputable section

variable {Q : Type*} {n : ℕ}

/-- The entries of the twisted shift: column `j` is `s_j` times the site vector of `j + 1`. -/
private theorem twistedShift_apply [NeZero n] (θ : ℂ) (i j : Fin n) :
    twistedShift n θ i j =
      if i = finRotate n j then (if (j : ℕ) + 1 = n then θ else 1) else 0 := by
  have h1 : i - 1 = j ↔ i = j + 1 := sub_eq_iff_eq_add
  have h2 : j = -1 ↔ (j : ℕ) + 1 = n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [Fin.ext_iff, Fin.coe_neg_one]
    omega
  simp only [twistedShift, Matrix.mul_diagonal, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    finRotate_apply]
  simp [h1, h2]
  split_ifs <;> simp_all

/-- A vector that vanishes away from one index is the single vector at that index. -/
private theorem eq_single_of_forall_ne {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] {y : PiLp 2 G} {a : ι} (h : ∀ i, i ≠ a → y i = 0) :
    y = PiLp.single 2 a (y a) := by
  ext i
  by_cases hi : i = a
  · subst hi
    simp
  · simp [h i hi, hi]

/-- The hop edge of the idle mark of `q` from `j` to the next site. -/
private def idleHop (hn : 2 ≤ n) (q : Q) (j : Fin n) : HopEdge Q n :=
  ⟨(clockPathWord q j .idle, j, q), by
    refine ⟨(clockPathWord_idle_apply q j j).trans (ite_eq_left rfl), ?_⟩
    exact (clockPathWord_idle_apply q j (finRotate n j)).trans
      (ite_eq_right (finRotate_ne_self hn j))⟩

/-- A hop edge out of a one-mark word of `q` at `j` is the hop of the idle mark. -/
private theorem eq_idleHop (hn : 2 ≤ n) {q : Q} {j : Fin n} {s : ClockStep n} (e : HopEdge Q n)
    (he : e.src = clockPathWord q j s) : e = idleHop hn q j := by
  have h₀ : clockPathWord q j s e.1.2.1 = .B0 e.1.2.2 := he ▸ e.2.1
  obtain ⟨rfl, hj, hq⟩ := clockPathWord_eq_B0_iff.mp h₀
  obtain ⟨⟨w, i, r⟩, _⟩ := e
  simp only at he hj hq
  subst he hj hq
  rfl

/-- A block reads only its source component. -/
private theorem blockOp_eq_single {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℂ (G i)] (a b : ι)
    (T : G a →L[ℂ] G b) (x : PiLp 2 G) :
    blockOp a b T x = blockOp a b T (PiLp.single 2 a (x a)) := by
  simp [blockOp_apply]

variable [Fintype Q] [DecidableEq Q] {F : (Fin n → ClockLetter Q n) → Type*}
  [∀ w, NormedAddCommGroup (F w)] [∀ w, InnerProductSpace ℂ (F w)]
  {M : MoveEdge Q n → Type*} [∀ e, NormedAddCommGroup (M e)] [∀ e, InnerProductSpace ℂ (M e)]
  {δ : ℝ} {α : ∀ e, F e.src →L[ℂ] M e} {β : ∀ e, F e.tgt →L[ℂ] M e} {q : Q}
  {F₀ M₀ G₀ S : Type*} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  [NormedAddCommGroup M₀] [InnerProductSpace ℂ M₀] [NormedAddCommGroup G₀] [InnerProductSpace ℂ G₀]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {i₀ : F₀ →ₗᵢ[ℂ] M₀} {j₀ : G₀ →ₗᵢ[ℂ] M₀} {m : ℕ} {hm : m ≤ n - 1} {Y : Fin m → Submodule ℂ S}
  (c : ClockPathChart δ α β q F₀ M₀ G₀ S i₀ j₀ m hm Y) (f₀ : F₀) (g₀ : G₀)

omit [Fintype Q] in
/-- The mark-count diagonal of the hopping multiplies a kernel vector by two. -/
private theorem blockDiag_kernelVec (j : Fin n) (v : ↥(⨅ k, Y k)) :
    blockDiag (fun w ↦
      ((2 * (markCount w : ℝ) - ((markCount w : ℝ) - 1) / (n : ℝ) ^ 2 : ℝ) : ℂ) •
        (1 : F w →L[ℂ] F w)) (c.kernelVec f₀ g₀ j v) = (2 : ℂ) • c.kernelVec f₀ g₀ j v := by
  ext w
  by_cases hw : ∃ s, w = clockPathWord q j s
  · obtain ⟨s, rfl⟩ := hw
    simp only [blockDiag_apply, markCount_clockPathWord, PiLp.smul_apply,
      smul_apply, one_apply_eq_self]
    norm_num
  · simp only [not_exists] at hw
    simp [c.kernelVec_apply_of_forall_ne f₀ g₀ j v hw]

omit [Fintype Q] in
/-- Only the hop of the idle mark acts on a kernel vector. -/
private theorem blockOp_kernelVec_of_ne (hn : 2 ≤ n) {j : Fin n} {e : HopEdge Q n}
    (he : e ≠ idleHop hn q j)
    (h : F e.src →L[ℂ] F e.tgt) (v : ↥(⨅ k, Y k)) :
    blockOp e.src e.tgt h (c.kernelVec f₀ g₀ j v) = 0 := by
  have hw : ∀ s, e.src ≠ clockPathWord q j s := fun s hs ↦ he (eq_idleHop hn e hs)
  rw [blockOp_apply, c.kernelVec_apply_of_forall_ne f₀ g₀ j v hw, map_zero,
    PiLp.single_eq_zero_iff]

omit [Fintype Q] in
/-- Under K4, the hop of the idle mark sends a kernel vector to the idle word at the next site,
with the seam factor. -/
private theorem blockOp_idleHop_kernelVec (hn : 2 ≤ n)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (θ : ℂ)
    (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord q j .idle → ∀ v : ↥(⨅ k, Y k),
      (blockOp e.src e.tgt (h e)
        (PiLp.single 2 (clockPathWord q j .idle) ((c.idle j).symm (f₀ ⊗ₜ (v : S)))))
          (clockPathWord q (finRotate n j) .idle) =
        (c.idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
    (j : Fin n) (v : ↥(⨅ k, Y k)) :
    blockOp (idleHop hn q j).src (idleHop hn q j).tgt (h (idleHop hn q j))
        (c.kernelVec f₀ g₀ j v) =
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
        PiLp.single 2 (clockPathWord q (finRotate n j) .idle)
          ((c.idle (finRotate n j)).symm
            ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S)))) := by
  have htgt : (idleHop hn q j).tgt = clockPathWord q (finRotate n j) .idle :=
    replacePair_clockPathWord_idle hn q j
  rw [blockOp_eq_single]
  change blockOp (idleHop hn q j).src (idleHop hn q j).tgt (h (idleHop hn q j))
    (PiLp.single 2 (clockPathWord q j .idle)
      (c.kernelVec f₀ g₀ j v (clockPathWord q j .idle))) = _
  rw [ClockPathChart.kernelVec_apply_idle, PiLp.single_smul, map_smul]
  congr 1
  rw [eq_single_of_forall_ne (y := blockOp (idleHop hn q j).src (idleHop hn q j).tgt
    (h (idleHop hn q j)) (PiLp.single 2 (clockPathWord q j .idle) ((c.idle j).symm
      (f₀ ⊗ₜ (v : S))))) (a := clockPathWord q (finRotate n j) .idle) (fun i hi ↦ ?_),
    hhop _ j rfl v]
  rw [blockOp_apply]
  exact PiLp.single_eq_of_ne _ (htgt ▸ hi) _

/-- The hopping terms between kernel vectors form the twisted shift. -/
private theorem inner_kernelVec_hop [NeZero n] (hn : 2 ≤ n) (hf₀ : ‖f₀‖ = 1) (p : Q → ℂ)
    (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt)
    (θ : ℂ)
    (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord q j .idle → ∀ v : ↥(⨅ k, Y k),
      (blockOp e.src e.tgt (h e)
        (PiLp.single 2 (clockPathWord q j .idle) ((c.idle j).symm (f₀ ⊗ₜ (v : S)))))
          (clockPathWord q (finRotate n j) .idle) =
        (c.idle (finRotate n j)).symm ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S))))
    (j j' : Fin n) (v v' : ↥(⨅ k, Y k)) :
    ∑ e : HopEdge Q n, ⟪c.kernelVec f₀ g₀ j' v',
        (p e.1.2.2 • blockOp e.src e.tgt (h e)) (c.kernelVec f₀ g₀ j v)⟫_ℂ =
      (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (((1 + ((n : ℝ) + m) * δ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (p q * twistedShift n θ j' j) * ⟪(v' : S), v⟫_ℂ := by
  rw [Finset.sum_eq_single (idleHop hn q j) (fun e _ he ↦ by
      rw [smul_apply, blockOp_kernelVec_of_ne c f₀ g₀ hn he, smul_zero, inner_zero_right])
    (by simp)]
  rw [smul_apply, blockOp_idleHop_kernelVec c f₀ g₀ hn h θ hhop, inner_smul_right,
    inner_smul_right, PiLp.inner_single_right, twistedShift_apply]
  change p q * _ = _
  by_cases hj : j' = finRotate n j
  · subst hj
    have hf : ⟪f₀, f₀⟫_ℂ = 1 := by simp [hf₀]
    rw [ClockPathChart.kernelVec_apply_idle, inner_smul_left, LinearIsometryEquiv.inner_map_map,
      TensorProduct.smul_tmul', TensorProduct.inner_tmul, inner_smul_right, hf,
      Complex.conj_ofReal]
    simp only [↓reduceIte]
    ring
  · rw [c.kernelVec_apply_of_ne f₀ g₀ (Ne.symm hj), inner_zero_left]
    simp only [hj, ↓reduceIte, mul_zero, zero_mul]

end

/-- The mark hopping compressed to the clock kernel of `z`: on the kernel vectors it is
`2 - Z⁻¹ (p_z T_θ + h.c.)` times the spin pairing, with `T_θ` the twisted shift and
`Z = 1 + (n + m) δ²`. `module: hopping-compression.compression` -/
theorem inner_kernelVec_markHopping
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
    (hn : 2 ≤ n) (i₀ : ∀ q, F₀ q →ₗᵢ[ℂ] M₀ q) (j₀ : ∀ q, G₀ q →ₗᵢ[ℂ] M₀ q)
    (m : ℕ) (hm : m ≤ n - 1) (Y : Fin m → Submodule ℂ S)
    (c : ∀ q, ClockPathChart δ α β q (F₀ q) (M₀ q) (G₀ q) S (i₀ q) (j₀ q) m hm Y)
    (z : Q) (f₀ : F₀ z) (g₀ : G₀ z) (hf₀ : ‖f₀‖ = 1) (hg₀ : j₀ z g₀ = i₀ z f₀)
    (p : Q → ℂ) (h : ∀ e : HopEdge Q n, F e.src →L[ℂ] F e.tgt) (θ : ℂ) (hθ : ‖θ‖ = 1)
    (hhop : ∀ (e : HopEdge Q n) (j : Fin n), e.src = clockPathWord z j .idle → ∀ v : ↥(⨅ k, Y k),
      (blockOp e.src e.tgt (h e)
        (PiLp.single 2 (clockPathWord z j .idle) ((c z).idle j |>.symm (f₀ ⊗ₜ (v : S)))))
          (clockPathWord z (finRotate n j) .idle) =
        ((c z).idle (finRotate n j)).symm
          ((if (j : ℕ) + 1 = n then θ else 1) • (f₀ ⊗ₜ (v : S)))) :
    haveI : NeZero n := ⟨by omega⟩
    ∀ j j' v v', ⟪(c z).kernelVec f₀ g₀ j' v', markHopping p h ((c z).kernelVec f₀ g₀ j v)⟫_ℂ =
      ((if j = j' then 2 else 0 : ℂ) - (((1 + ((n : ℝ) + m) * δ ^ 2)⁻¹ : ℝ) : ℂ) *
        (p z * twistedShift n θ j' j + star (p z * twistedShift n θ j j'))) *
          ⟪(v' : S), (v : S)⟫_ℂ := by
  intro j j' v v'
  have : NeZero n := ⟨by omega⟩
  have hZ := Real.rpow_neg_half_mul_self (x := 1 + ((n : ℝ) + m) * δ ^ 2) (by positivity)
  simp only [markHopping, sub_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    inner_sub_right, inner_sum, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    Finset.sum_add_distrib]
  rw [blockDiag_kernelVec, inner_smul_right, ClockPathChart.inner_kernelVec _ _ _ hf₀ hg₀,
    inner_kernelVec_hop (c z) f₀ g₀ hn hf₀ p h θ hhop]
  simp_rw [← inner_conj_symm (_ : PiLp 2 F) ((c z).kernelVec f₀ g₀ j v)]
  rw [← map_sum, inner_kernelVec_hop (c z) f₀ g₀ hn hf₀ p h θ hhop, ← inner_conj_symm (v : S)]
  rw [← Complex.ofReal_mul, hZ]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.star_def]
  split_ifs <;> ring

end CftAnyons.Selector
