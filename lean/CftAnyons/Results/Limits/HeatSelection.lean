/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HeatLimit
public import CftAnyons.ForMathlib.Ell2Basis
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.Exponential
import CftAnyons.ForMathlib.HeatTraceEigenbasis
import CftAnyons.ForMathlib.HilbertBasisDiagonalConj
import CftAnyons.ForMathlib.HilbertBasisEmbedding
import CftAnyons.ForMathlib.MonotoneEigenbasis
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-!
# One bounded heat trace gives a convergent subsequence of heats

The energies of each Hamiltonian are listed in increasing order. The weight of index `k` is
`exp (-β e)` for the `k`-th energy `e`, and zero beyond the dimension. The trace bound gives the
weights the bound `Z / (k + 1)`, uniform in the Hamiltonian. A subsequence makes every weight
converge, and at `t > β` the powers `(Z / (k + 1)) ^ (t / β)` are summable and dominate.
-/

@[expose] public section

open Filter Set
open scoped ENNReal InnerProduct Topology

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- The extended trace norm of a diagonal operator is at most the sum of the absolute values of its
entries. -/
private theorem extendedTraceNorm_le_tsum {ι L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (b : HilbertBasis ι ℂ L) {A : L →L[ℂ] L} {a : ι → ℂ}
    (hA : ∀ i, A (b i) = a i • b i) : extendedTraceNorm A ≤ ∑' i, ‖a i‖ₑ :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun he ↦ iSup_le fun hf ↦
    b.sum_eNorm_inner_apply_le hA he hf

/-- The heat weights of one Hamiltonian, in decreasing order and padded with zeros. -/
private theorem exists_basis_weights {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (H : K →L[ℂ] K) (hH : 0 ≤ H) (hground : ∃ ξ, ξ ≠ 0 ∧ H ξ = 0)
    {β Z : ℝ} (hβ : 0 < β)
    (hZ : (LinearMap.trace ℂ K (NormedSpace.exp (-β • H) : K →L[ℂ] K)).re ≤ Z) :
    ∃ (N : ℕ) (b : OrthonormalBasis (Fin N) ℂ K) (w : ℕ → ℝ),
      (∀ k, w k ∈ Icc 0 1) ∧ w 0 = 1 ∧ (∀ k : ℕ, w k ≤ Z / (k + 1)) ∧ (∀ k, N ≤ k → w k = 0) ∧
      (∀ i : Fin N, 0 < w i) ∧
      ∀ (t : ℝ) (i : Fin N),
        NormedSpace.exp (-t • H) (b i) = ((w i ^ (t / β) : ℝ) : ℂ) • b i := by
  obtain ⟨b, e, hmono, he, hb⟩ := H.exists_monotone_eigenbasis hH
  obtain ⟨ξ, hξ, hHξ⟩ := hground
  have hN : 0 < Module.finrank ℂ K := Module.finrank_pos_iff_exists_ne_zero.2 ⟨ξ, hξ⟩
  have he0 : e ⟨0, hN⟩ = 0 := by
    by_contra h0
    have hpos (i) : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (((he _).lt_of_ne' h0).trans_le (hmono (Nat.zero_le _))).ne'
    refine hξ (b.toHilbertBasis.injective_of_apply_eq_smul hpos (A := H) (fun i ↦ ?_) ?_)
    · simpa using hb i
    · rw [hHξ, map_zero]
  let w (k : ℕ) : ℝ := if h : k < Module.finrank ℂ K then Real.exp (-(β * e ⟨k, h⟩)) else 0
  have hw (i : Fin (Module.finrank ℂ K)) : w i = Real.exp (-(β * e i)) := dite_eq_left i.2
  have hw' (k) (hk : Module.finrank ℂ K ≤ k) : w k = 0 := dite_eq_right hk.not_gt
  have hw0 (k) : 0 ≤ w k := by
    unfold w
    split_ifs <;> positivity
  have hanti : Antitone w := fun k l hkl ↦ by
    rcases lt_or_ge l (Module.finrank ℂ K) with hl | hl
    · rw [hw ⟨l, hl⟩, hw ⟨k, hkl.trans_lt hl⟩]
      gcongr
      exact hmono hkl
    · rw [hw' l hl]
      exact hw0 k
  have hw1 : w 0 = 1 := by rw [hw ⟨0, hN⟩, he0, mul_zero, neg_zero, Real.exp_zero]
  have hsum : ∑ i ∈ Finset.range (Module.finrank ℂ K), w i ≤ Z := by
    rw [H.trace_exp_neg_smul_eq_sum β b e hb, Complex.ofReal_re] at hZ
    rw [Finset.sum_range]
    simpa only [hw] using hZ
  refine ⟨_, b, w, fun k ↦ ⟨hw0 k, hw1 ▸ hanti k.zero_le⟩, hw1, fun k ↦ ?_, hw',
    fun i ↦ hw i ▸ Real.exp_pos _, fun t i ↦ ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_comm]
    calc ((k : ℝ) + 1) * w k = ∑ _i ∈ Finset.range (k + 1), w k := by simp
      _ ≤ ∑ i ∈ Finset.range (k + 1), w i :=
        Finset.sum_le_sum fun i hi ↦ hanti (Finset.mem_range_succ_iff.1 hi)
      _ ≤ ∑ i ∈ Finset.range (max (k + 1) (Module.finrank ℂ K)), w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun i _ _ ↦ hw0 i
      _ = ∑ i ∈ Finset.range (Module.finrank ℂ K), w i :=
        (Finset.sum_subset (by simp) fun i _ hi ↦ hw' i (by simpa using hi)).symm
      _ ≤ Z := hsum
  · rw [H.exp_neg_smul_apply_of_apply_eq_smul t _ _ (hb i), hw, ← Real.exp_mul]
    congr 3
    field_simp

/-- Weights in the unit interval have a subsequence along which every weight converges. -/
private theorem exists_subseq_weights {w : ℕ → ℕ → ℝ} (hw : ∀ n k, w n k ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ℕ → ℝ, ∀ k, Tendsto (fun n ↦ w (φ n) k) atTop (𝓝 (v k)) := by
  obtain ⟨v, -, φ, hφ, hv⟩ := (isCompact_univ_pi fun _ : ℕ ↦ isCompact_Icc (a := (0 : ℝ))
    (b := 1)).tendsto_subseq (x := w) fun n k _ ↦ hw n k
  exact ⟨φ, hφ, v, tendsto_pi_nhds.1 hv⟩

/-- The powers with exponent above one of the uniform bound of the weights are summable. -/
private theorem summable_weightBound {Z s : ℝ} (hZ : 0 ≤ Z) (hs : 1 < s) :
    Summable fun k : ℕ ↦ (Z / (k + 1)) ^ s := by
  have h := ((summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hs)).mul_left (Z ^ s)
  refine h.congr fun k ↦ ?_
  rw [Real.div_rpow hZ (by positivity), div_eq_mul_inv, Nat.cast_add_one]

/-- Under the uniform bound, convergence of every weight gives convergence of their powers in
`ℓ¹`. -/
private theorem tendsto_tsum_weights {Z s : ℝ} (hZ : 0 ≤ Z) (hs : 1 < s) {w : ℕ → ℕ → ℝ}
    {v : ℕ → ℝ} (hw : ∀ n k, 0 ≤ w n k) (hwZ : ∀ n k, w n k ≤ Z / (k + 1)) (hv : ∀ k, 0 ≤ v k)
    (hvZ : ∀ k, v k ≤ Z / (k + 1)) (h : ∀ k, Tendsto (fun n ↦ w n k) atTop (𝓝 (v k))) :
    Tendsto (fun n ↦ ∑' k, ‖((w n k ^ s : ℝ) : ℂ) - ((v k ^ s : ℝ) : ℂ)‖ₑ) atTop (𝓝 0) := by
  have hs0 : 0 ≤ s := by linarith
  have hd := summable_weightBound hZ hs
  have hbound (n k) : ‖w n k ^ s - v k ^ s‖ ≤ (Z / (k + 1)) ^ s :=
    abs_sub_le_of_nonneg_of_le (Real.rpow_nonneg (hw n k) s)
      (Real.rpow_le_rpow (hw n k) (hwZ n k) hs0) (Real.rpow_nonneg (hv k) s)
      (Real.rpow_le_rpow (hv k) (hvZ k) hs0)
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n k ↦ ‖w n k ^ s - v k ^ s‖) (g := fun _ ↦ 0) hd
    (fun k ↦ by
      simpa using (((h k).rpow_const (.inr hs0)).sub_const (v k ^ s)).norm)
    (.of_forall fun n k ↦ by simpa using hbound n k)
  have h2 := ENNReal.tendsto_ofReal hlim
  rw [tsum_zero, ENNReal.ofReal_zero] at h2
  refine h2.congr fun n ↦ ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
    (hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbound n))]
  refine tsum_congr fun k ↦ ?_
  rw [← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real]

/-- Finite-dimensional Hamiltonians with lowest energy zero and bounded heat traces at one inverse
temperature `β` have a subsequence whose heats converge in trace norm at every `t > β`, in one
comparison of the spaces. The limit Hamiltonian is diagonal with energies `E k ≥ 0` on the
square-summable functions on a set `S` of indices, one of them zero. The limit space may be
one-dimensional. `module: heat-selection.subsequence` -/
theorem exists_subseq_heatLimit {K : ℕ → Type*} [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (H : ∀ n, K n →L[ℂ] K n) (hH : ∀ n, 0 ≤ H n) (hground : ∀ n, ∃ ξ, ξ ≠ 0 ∧ H n ξ = 0)
    {β Z : ℝ} (hβ : 0 < β)
    (hZ : ∀ n, (LinearMap.trace ℂ (K n) (NormedSpace.exp (-β • H n) : K n →L[ℂ] K n)).re ≤ Z) :
    ∃ (φ : ℕ → ℕ) (S : Set ℕ) (E : S → ℝ)
      (j : ∀ n, K (φ n) →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (J : lp (fun _ : S ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      StrictMono φ ∧ (∀ k, 0 ≤ E k) ∧ (∃ k, E k = 0) ∧
      (∀ k, J (ell2Basis S k) = ell2Basis ℕ k) ∧
      ∀ t : ℝ, β < t → ∃ P : HeatLimit atTop (fun n ↦ K (φ n)) (lp (fun _ : ℕ ↦ ℂ) 2)
          (lp (fun _ : S ↦ ℂ) 2),
        (∀ n, P.heat n = NormedSpace.exp (-t • H (φ n))) ∧
        (∀ k, P.limitHeat (ell2Basis S k) = (Real.exp (-t * E k) : ℂ) • ell2Basis S k) ∧
        P.emb = j ∧ P.limitEmb = J := by
  choose N b w hw hw0 hwZ hwN hwpos hheat using
    fun n ↦ exists_basis_weights (H n) (hH n) (hground n) hβ (hZ n)
  obtain ⟨φ, hφ, v, hv⟩ := exists_subseq_weights hw
  have hvI (k) : v k ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto (hv k) (.of_forall fun n ↦ hw _ k)
  have hvZ (k : ℕ) : v k ≤ Z / (k + 1) := le_of_tendsto' (hv k) fun n ↦ hwZ _ k
  have hv0 : v 0 = 1 := tendsto_nhds_unique (hv 0) (by simp [hw0])
  have hZ0 : 0 ≤ Z := by simpa using (hw 0 0).1.trans (hwZ 0 0)
  let S : Set ℕ := {k | 0 < v k}
  choose j hj hj' using fun n ↦ (b (φ n)).toHilbertBasis.exists_isometry_of_embedding
    (ell2Basis ℕ) Fin.valEmbedding
  obtain ⟨J, hJ, hJ'⟩ := (ell2Basis S).exists_isometry_of_embedding (ell2Basis ℕ)
    (Function.Embedding.subtype _)
  refine ⟨φ, S, fun k ↦ -(Real.log (v k) / β), j, J, hφ, fun k ↦ ?_, ⟨⟨0, by simp [S, hv0]⟩, ?_⟩,
    hJ, fun t ht ↦ ?_⟩
  · exact neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hvI k).1 (hvI k).2) hβ.le)
  · simp [hv0]
  have hs : 1 < t / β := (one_lt_div hβ).2 ht
  have hs0 : 0 ≤ t / β := by linarith
  have hE (k : S) : Real.exp (-t * -(Real.log (v k) / β)) = v k ^ (t / β) := by
    rw [Real.rpow_def_of_pos k.2]
    congr 1
    ring
  have hvs (k) : v k ^ (t / β) ∈ Icc 0 1 :=
    ⟨Real.rpow_nonneg (hvI k).1 _, Real.rpow_le_one (hvI k).1 (hvI k).2 hs0⟩
  obtain ⟨X, hX⟩ := (ell2Basis S).exists_apply_eq_smul
    (a := fun k ↦ ((v k ^ (t / β) : ℝ) : ℂ)) zero_le_one fun k ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hvs k).1]
      exact (hvs k).2
  have hheat' (n) (i : Fin (N (φ n))) : NormedSpace.exp (-t • H (φ n))
      ((b (φ n)).toHilbertBasis i) =
        ((w (φ n) i ^ (t / β) : ℝ) : ℂ) • (b (φ n)).toHilbertBasis i := by
    simpa using hheat (φ n) t i
  have hstage (n) := (b (φ n)).toHilbertBasis.conj_isometry_apply_eq_smul (ell2Basis ℕ)
    (hj n) (hj' n) (c := fun k ↦ ((w (φ n) k ^ (t / β) : ℝ) : ℂ)) (hheat' n) fun k hk ↦ by
      rw [hwN _ k (not_lt.1 fun h ↦ hk ⟨⟨k, h⟩, rfl⟩), Real.zero_rpow (by linarith),
        Complex.ofReal_zero]
  have hlimit := (ell2Basis S).conj_isometry_apply_eq_smul (ell2Basis ℕ) hJ hJ'
    (c := fun k ↦ ((v k ^ (t / β) : ℝ) : ℂ)) hX fun k hk ↦ by
      have hk0 : v k = 0 := le_antisymm (not_lt.1 fun h ↦ hk ⟨⟨k, h⟩, rfl⟩) (hvI k).1
      rw [hk0, Real.zero_rpow (by linarith), Complex.ofReal_zero]
  refine ⟨{
    heat n := NormedSpace.exp (-t • H (φ n))
    heat_nonneg n := (b (φ n)).toHilbertBasis.nonneg_of_apply_eq_smul
      (fun i ↦ Real.rpow_nonneg (hw _ _).1 _) (hheat' n)
    heat_le_one n := (b (φ n)).toHilbertBasis.le_one_of_apply_eq_smul
      (fun i ↦ Real.rpow_le_one (hw _ _).1 (hw _ _).2 hs0) (hheat' n)
    heat_injective n := (b (φ n)).toHilbertBasis.injective_of_apply_eq_smul
      (fun i ↦ Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (hwpos _ i) _).ne') (hheat' n)
    limitHeat := X
    limitHeat_nonneg := (ell2Basis S).nonneg_of_apply_eq_smul (fun k ↦ (hvs k).1) hX
    limitHeat_le_one := (ell2Basis S).le_one_of_apply_eq_smul (fun k ↦ (hvs k).2) hX
    limitHeat_injective := (ell2Basis S).injective_of_apply_eq_smul
      (fun k ↦ Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos k.2 _).ne') hX
    emb := j
    limitEmb := J
    extendedTraceNorm_limitHeat_ne_top := ?_
    tendsto_extendedTraceNorm := ?_ }, fun n ↦ rfl, fun k ↦ ?_, rfl, rfl⟩
  · refine ne_top_of_le_ne_top ?_ (extendedTraceNorm_le_tsum _ hX)
    have hsum : Summable fun k : S ↦ v k ^ (t / β) :=
      ((summable_weightBound hZ0 hs).of_nonneg_of_le (fun k ↦ (hvs k).1)
        fun k ↦ Real.rpow_le_rpow (hvI k).1 (hvZ k) hs0).subtype (· ∈ S)
    simp_rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hvs _).1]
    exact hsum.tsum_ofReal_ne_top
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_tsum_weights hZ0 hs (fun n k ↦ (hw (φ n) k).1) (fun n ↦ hwZ (φ n))
        (fun k ↦ (hvI k).1) hvZ hv) (fun _ ↦ zero_le) fun n ↦
      extendedTraceNorm_le_tsum (ell2Basis ℕ) fun k ↦ ?_
    rw [sub_apply, hstage n k, hlimit k, sub_smul]
  · rw [hX, hE]

end CftAnyons
