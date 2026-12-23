/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.Defs.StaticChain
public import Mathlib.Analysis.InnerProductSpace.Positive
import CftAnyons.Results.Limits.BottomBand
import CftAnyons.Results.Limits.StaticChain.Bounds
import CftAnyons.Results.Limits.StaticChain.GroundEnergy
import CftAnyons.Results.Limits.StaticChain.Hamiltonian
import CftAnyons.Results.Limits.StaticChain.Insertion
import CftAnyons.Results.Limits.StaticChain.SecondOrder
import CftAnyons.Results.Limits.StaticChain.Sites

/-!
# A static chain between neighbouring spins

A nearest-neighbour energy on a ring of spins is the low band of a chain with empty registers
between the spins, whose terms do not depend on time. The lowest band is computed to second order.
The unperturbed operator is the hopping of the excitations together with the cost of the letters
that are not allowed, so that its null space is the range of the insertion.

## Main statements

* `CftAnyons.isBandApproximation_chain_of_le`: the band for `R ≥ 4` sites per spin with `R` at least
  `n` times the sum of the norms of the coupled matrices and of their squares.
* `CftAnyons.isBandApproximation_chain`: `module: static-chain.main`.
-/

public section

open ContinuousLinearMap Matrix
open scoped InnerProductSpace

namespace CftAnyons

section Abstract

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E]

private theorem adjoint_apply_apply [CompleteSpace H] [CompleteSpace E] {p : E →L[ℂ] E}
    {P : H →L[ℂ] H} {J : H →L[ℂ] E} (hp : IsSelfAdjoint p) (hP : IsSelfAdjoint P)
    (h : ∀ ψ, p (J ψ) = J (P ψ)) (y : E) : adjoint J (p y) = P (adjoint J y) := by
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [adjoint_inner_right, ← hp.adjoint_eq, adjoint_inner_right, h, ← adjoint_inner_right J,
    ← adjoint_inner_right P, hP.adjoint_eq]

variable [FiniteDimensional ℂ H] [CompleteSpace H] [FiniteDimensional ℂ E] [CompleteSpace E]

/-- The band of the scaled operator, from the second order of the perturbation. -/
private theorem exists_band {T V W C : E →L[ℂ] E} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
    (hW : IsSelfAdjoint W) (hC : IsSelfAdjoint C) (J : H →ₗᵢ[ℂ] E) {L : H →L[ℂ] H} {R : ℝ}
    (hR : 4 ≤ R) (hTJ : T ∘L J.toContinuousLinearMap = 0) (hCJ : C ∘L J.toContinuousLinearMap = 0)
    (hgap : ∀ y ∈ (LinearMap.range J.toLinearMap)ᗮ,
      R⁻¹ ^ 2 * ‖y‖ ^ 2 ≤ (⟪y, (T + (R : ℂ) ^ 4 • C) y⟫_ℂ).re)
    (hVn : ‖V‖ ≤ R ^ 2) (hWn : ‖W‖ ≤ R ^ 2)
    (h1 : adjoint J.toContinuousLinearMap ∘L V ∘L J.toContinuousLinearMap = 0) {G : H →L[ℂ] E}
    (hG : T ∘L G = V ∘L J.toContinuousLinearMap) (hCG : C ∘L G = 0)
    (hJG : adjoint J.toContinuousLinearMap ∘L G = 0)
    (h2 : adjoint J.toContinuousLinearMap ∘L (W ∘L J.toContinuousLinearMap - V ∘L G) = L) {e₀ : ℝ}
    (hL : 0 ≤ L - (e₀ : ℂ) • 1) (hL0 : ∃ ψ, ψ ≠ 0 ∧ (L - (e₀ : ℂ) • 1) ψ = 0) (he : |e₀| ≤ R)
    {τ : ℝ} (hτ : τ = (R ^ 16)⁻¹) {h : E →L[ℂ] E}
    (hh : h = (R : ℂ) ^ 32 • (T + (τ : ℂ) • V + (τ : ℂ) ^ 2 • W + (R : ℂ) ^ 4 • C)) :
    ∃ e : ℝ, 0 ≤ h - (e : ℂ) • 1 ∧ (∃ ψ, ψ ≠ 0 ∧ (h - (e : ℂ) • 1) ψ = 0) ∧
      IsBandApproximation (h - (e : ℂ) • 1) (L - (e₀ : ℂ) • 1) J.toContinuousLinearMap
        (32 / R ^ 12) (16384 / R ^ 6) (3 / 4 * R ^ 30) := by
  have hR0 : 0 < R := by linarith
  have hreal (x : ℝ) (k : ℕ) : IsSelfAdjoint ((x : ℂ) ^ k) :=
    IsSelfAdjoint.pow (Complex.conj_ofReal x) k
  have hD : IsSelfAdjoint (T + (R : ℂ) ^ 4 • C) := hT.add ((hreal R 4).smul hC)
  have hr : ((16 * R ^ 4)⁻¹ : ℝ) * ‖V‖ + (16 * R ^ 4)⁻¹ ^ 2 * ‖W‖ ≤ R⁻¹ ^ 2 / 8 := by
    have h3 : (16 * R ^ 4)⁻¹ * R ^ 2 + (16 * R ^ 4)⁻¹ ^ 2 * R ^ 2 ≤ R⁻¹ ^ 2 / 8 := by
      have h4 : R⁻¹ ^ 2 / 8 - ((16 * R ^ 4)⁻¹ * R ^ 2 + (16 * R ^ 4)⁻¹ ^ 2 * R ^ 2) =
          (16 * R ^ 4 - 1) / (256 * R ^ 6) := by field_simp; ring
      have h5 : 1 ≤ R ^ 4 := one_le_pow₀ (by linarith)
      have h6 : 0 ≤ (16 * R ^ 4 - 1) / (256 * R ^ 6) := div_nonneg (by linarith) (by positivity)
      linarith
    exact (add_le_add (mul_le_mul_of_nonneg_left hVn (by positivity))
      (mul_le_mul_of_nonneg_left hWn (by positivity))).trans h3
  obtain ⟨F, -, hF0, hF1, -, hF2, -, hF⟩ := exists_band_expansion (T + (R : ℂ) ^ 4 • C) V W hD hV hW
    J (by rw [add_comp, smul_comp, hTJ, hCJ, smul_zero, add_zero]) (g := R⁻¹ ^ 2)
    (r := (16 * R ^ 4)⁻¹) (by positivity) (by positivity) hgap hr
  have hF2' := hF2 (hF1.trans h1) G (by rw [add_comp, smul_comp, hG, hCG, smul_zero, add_zero]) hJG
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτr : τ ≤ (16 * R ^ 4)⁻¹ / 2 := by
    have h3 : (4 : ℝ) ^ 12 ≤ R ^ 12 := pow_le_pow_left₀ (by norm_num) hR 12
    rw [hτ, ← one_div, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hR0 4]
  have hb := (hF τ hτ0 hτr 2).smul (c := R ^ 32) (by positivity)
  have hRτ : ((R ^ 32 : ℝ) : ℂ) * (τ : ℂ) ^ 2 = 1 := by
    rw [hτ]; norm_cast; field_simp
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hF0, hF1.trans h1, hF2',
    h2, smul_zero, smul_zero, zero_add, zero_add, smul_smul, hRτ, one_smul] at hb
  have hh' : ((R ^ 32 : ℝ) : ℂ) • (T + (R : ℂ) ^ 4 • C + (τ : ℂ) • V + (τ : ℂ) ^ 2 • W) = h := by
    rw [hh, Complex.ofReal_pow]; congr 1; abel
  rw [hh'] at hb
  have hhs : IsSelfAdjoint h := by
    rw [← hh', Complex.ofReal_pow]
    exact (hreal R 32).smul ((hD.add (IsSelfAdjoint.smul (Complex.conj_ofReal τ) hV)).add
      ((hreal τ 2).smul hW))
  have e1 : 2 * τ / (16 * R ^ 4)⁻¹ = 32 / R ^ 12 := by rw [hτ]; field_simp; ring
  have e2 : R ^ 32 * (2 * R⁻¹ ^ 2 * (τ / (16 * R ^ 4)⁻¹) ^ (2 + 1)) = 8192 / R ^ 6 := by
    have e0 : τ / (16 * R ^ 4)⁻¹ = 16 / R ^ 12 := by rw [hτ]; field_simp
    rw [e0, div_pow, inv_pow]; field_simp; ring
  have e3 : R ^ 32 * (7 * R⁻¹ ^ 2 / 8) = 7 / 8 * R ^ 30 := by field_simp
  rw [e1, e2, e3] at hb
  have h6 : 8192 / R ^ 6 ≤ 2 := by
    have h3 : (4 : ℝ) ^ 6 ≤ R ^ 6 := pow_le_pow_left₀ (by norm_num) hR 6
    rw [div_le_iff₀ (by positivity)]; linarith
  have h7 : 0 ≤ 8192 / R ^ 6 := by positivity
  have h30 : 16 * R ≤ R ^ 30 := by
    have h3 : (4 : ℝ) ^ 29 ≤ R ^ 29 := pow_le_pow_left₀ (by norm_num) hR 29
    have h4 : R ^ 30 = R ^ 29 * R := by ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have h8 := (abs_le.1 he).2
  obtain ⟨e, he1, he2, he3⟩ := hb.exists_sub_lowest hhs hL hL0 (by linarith)
  exact ⟨e, he1, he2, he3.mono le_rfl (le_of_eq (by ring)) (by linarith)⟩

end Abstract

section Chain

variable {n : ℕ} [NeZero n] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]

omit [NeZero n] in
private theorem ne_add_one (hn : 2 ≤ n) (k : ZMod n) : k ≠ k + 1 := by
  have : Fact (1 < n) := ⟨hn⟩
  exact fun h ↦ one_ne_zero (α := ZMod n) (by simpa using h.symm)

omit [DecidableEq S] in
private theorem pairEnergy_eq (hn : 2 ≤ n) (P Q : S → Matrix X X ℂ) :
    pairEnergy n P Q = ∑ k, ∑ α, siteOp k (P α) * siteOp (k + 1) (Q α) := by
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [siteOp_mul_siteOp (ne_add_one hn k)]
  rfl

private theorem isSelfAdjoint_siteOp {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
    [DecidableEq Z] (i : I) {a : Matrix Z Z ℂ} (ha : a.IsHermitian) :
    IsSelfAdjoint (siteOp i a) := by
  rw [IsSelfAdjoint, ← map_star, star_eq_conjTranspose, ha.eq]

omit [DecidableEq S] in
private theorem abs_le_of_pairEnergy (hn : 2 ≤ n) {P Q : S → Matrix X X ℂ} {e₀ : ℝ}
    (hL0 : ∃ ψ, ψ ≠ 0 ∧ (pairEnergy n P Q - (e₀ : ℂ) • 1) ψ = 0) :
    |e₀| ≤ n * ∑ α, (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ ^ 2 +
      ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ ^ 2) := by
  obtain ⟨ψ, hψ, h⟩ := hL0
  have h1 : pairEnergy n P Q ψ = (e₀ : ℂ) • ψ := by simpa [sub_eq_zero] using h
  have h2 := (pairEnergy n P Q).le_opNorm ψ
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs] at h2
  refine (le_of_mul_le_mul_right h2 (norm_pos_iff.2 hψ)).trans ?_
  have h3 := norm_products_le (p := fun (k : ZMod n) α ↦ siteOp k (P α))
    (q := fun (k : ZMod n) α ↦ siteOp (k + 1) (Q α)) (fun k α ↦ norm_siteOp_le k (P α))
    fun k α ↦ norm_siteOp_le (k + 1) (Q α)
  rwa [ZMod.card, ← pairEnergy_eq hn] at h3

/-- **A static chain between neighbouring spins, with an explicit length.** The statement of
`CftAnyons.isBandApproximation_chain` holds for every `R ≥ 4` that is at least `n` times the sum of
the norms of the coupled matrices and of their squares. Auxiliary to `module: static-chain.main`. -/
theorem isBandApproximation_chain_of_le (hn : 2 ≤ n) (P Q : S → Matrix X X ℂ)
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {e₀ : ℝ}
    (hL : 0 ≤ pairEnergy n P Q - (e₀ : ℂ) • 1)
    (hL0 : ∃ ψ, ψ ≠ 0 ∧ (pairEnergy n P Q - (e₀ : ℂ) • 1) ψ = 0) {R : ℕ} [NeZero (n * R)]
    (hR : 4 ≤ R) (hκ : n * ∑ α, (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ + ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ +
      (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ ^ 2)) ≤ (R : ℝ)) :
    ∃ e : ℝ,
      let L := chainHamiltonian n R P Q - (e : ℂ) • 1
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L (pairEnergy n P Q - (e₀ : ℂ) • 1) (chainInsert n R X S)
          (32 / (R : ℝ) ^ 12) (16384 / (R : ℝ) ^ 6) (3 / 4 * (R : ℝ) ^ 30) := by
  obtain ⟨m, hm⟩ : ∃ m, R = m + 2 := ⟨R - 2, by omega⟩
  have hR0 : 0 < R := by omega
  have hR4 : (4 : ℝ) ≤ R := by exact_mod_cast hR
  have hmR : (R : ℝ) = m + 2 := by exact_mod_cast hm
  -- the two parts of the bound of `R`
  rw [Finset.sum_add_distrib, mul_add] at hκ
  have hκ1 : 0 ≤ n * ∑ α, (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ + ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖) := by
    positivity
  have hκ2 : 0 ≤ n * ∑ α, (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ ^ 2 +
    ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ ^ 2) := by positivity
  -- the operators on one letter
  obtain ⟨A, hA⟩ : ∃ A : ZMod n → ℕ → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S,
      ∀ k i α, A k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
        (single (.inr none) (.inr (some α)) 1) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ZMod n → ℕ → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S,
      ∀ k i α, A' k i α = siteOp ((k.val * R + (i + 1) : ℕ) : ZMod (n * R))
        (single (.inr (some α)) (.inr none) 1) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ZMod n → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S,
      ∀ k α, p k α = siteOp ((k.val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (P α) 0 0 0) :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ZMod n → S → ChainWords (n * R) X S →L[ℂ] ChainWords (n * R) X S,
      ∀ k α, q k α = siteOp (((k + 1).val * R + 0 : ℕ) : ZMod (n * R)) (fromBlocks (Q α) 0 0 0) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hAs (k i α) : star (A k i α) = A' k i α := by
    rw [hA, hA', ← map_star, star_eq_conjTranspose, conjTranspose_single, star_one]
  have hsp (j : ZMod (n * R)) {M : Matrix X X ℂ} (hM : M.IsHermitian) : IsSelfAdjoint (siteOp j
      (fromBlocks M 0 0 0 : Matrix (ChainLetter X S) (ChainLetter X S) ℂ)) :=
    isSelfAdjoint_siteOp j (hM.fromBlocks conjTranspose_zero isHermitian_zero)
  have hps (k α) : IsSelfAdjoint (p k α) := by rw [hp]; exact hsp _ (hPQ α).1
  have hqs (k α) : IsSelfAdjoint (q k α) := by rw [hq]; exact hsp _ (hPQ α).2
  have hne (k l : ZMod n) {i : ℕ} (hi : i ≤ m) : ((k.val * R + 0 : ℕ) : ZMod (n * R)) ≠
      ((l.val * R + (i + 1) : ℕ) : ZMod (n * R)) :=
    fun h ↦ (Nat.succ_ne_zero i) (groupSite_injective hR0 (by omega) h).2.symm
  have hx (k i α) : ‖A k i α + A' k i α‖ ≤ 1 := by
    rw [hA, hA']; exact norm_siteOp_exchange_le _ (by simp)
  have hpn (k α) : ‖p k α‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ := by
    rw [hp]; exact norm_siteOp_spin_le _ _
  have hqn (k α) : ‖q k α‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ := by
    rw [hq]; exact norm_siteOp_spin_le _ _
  -- the insertion
  obtain ⟨J, hJ⟩ := exists_chainInsert_eq (n := n) (X := X) (S := S) hR0
  have hpJ (k α ψ) : p k α (chainInsert n R X S ψ) = chainInsert n R X S (siteOp k (P α) ψ) := by
    rw [hp]; exact siteOp_spin_chainInsert hR0 k (P α) ψ
  have hqJ (k α ψ) : q k α (chainInsert n R X S ψ) =
      chainInsert n R X S (siteOp (k + 1) (Q α) ψ) := by
    rw [hq]; exact siteOp_spin_chainInsert hR0 (k + 1) (Q α) ψ
  have hAJ (k i α ψ) (hi : i ≤ m) : A k i α (chainInsert n R X S ψ) = 0 := by
    rw [hA]; exact siteOp_annihilate_chainInsert k (by omega) α ψ
  obtain ⟨h1, G, hG, hJG, h2, hCG⟩ := exists_secondOrder m A A' p q
    (fun k α ↦ siteOp k (P α)) (fun k α ↦ siteOp (k + 1) (Q α)) (chainInsert n R X S)
    (c := ((√(R / 2) : ℝ) : ℂ))
    (by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), hmR]; push_cast; rfl)
    (fun ψ ↦ ext_inner_left ℂ fun φ ↦ by
      rw [adjoint_inner_right, ← hJ]; exact J.inner_map_map φ ψ)
    hpJ hqJ
    (fun k α ↦ adjoint_apply_apply (hps k α)
      (isSelfAdjoint_siteOp k (hPQ α).1) (hpJ k α))
    hAJ
    (fun k i α y hi ↦ ext_inner_left ℂ fun ψ ↦ by
      rw [adjoint_inner_right, ← hAs, star_eq_adjoint, adjoint_inner_right, hAJ k i α ψ hi,
        inner_zero_left, inner_zero_right])
    (fun k i α l j β ψ hi hj ↦ by
      rw [hA, hA']
      exact siteOp_annihilate_create_chainInsert k l (by omega) (by omega) α β ψ)
    (fun k α y ↦ by
      rw [hp, hA', ← mul_apply_eq_comp, (commute_siteOp (hne k k (Nat.zero_le m)) _ _).eq]; rfl)
    (fun k α y ↦ by
      rw [hq, hA, ← mul_apply_eq_comp, ← (commute_siteOp (hne (k + 1) k le_rfl) _ _).eq]; rfl)
    (fun k α ψ ↦ by
      rw [← mul_apply_eq_comp, (commute_siteOp (ne_add_one hn k) _ _).eq]; rfl)
  rw [← pairEnergy_eq hn] at h2
  have hm2 : ((m : ℂ) + 1) / 2 = (((m + 1) / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hV := isSelfAdjoint_coupling (m := m) hAs hps hqs
    (fun k α ↦ by rw [hp, hA]; exact commute_siteOp (hne k k (Nat.zero_le m)) _ _)
    (fun k α ↦ by rw [hq, hA]; exact commute_siteOp (hne (k + 1) k le_rfl) _ _) √(R / 2)
  have hW := isSelfAdjoint_squares hps hqs ((m + 1) / 2 : ℝ)
  rw [← hm2] at hW
  have hVn := norm_coupling_le (m := m) hx hpn hqn
  have hWn := norm_squares_le hpn hqn
  rw [ZMod.card] at hVn hWn
  have h3 := chainHamiltonian_eq (P := P) (Q := Q) hm hA hA' hp hq rfl
  rw [← hJ] at h1 hG hJG h2 ⊢
  refine exists_band (isSelfAdjoint_hopping hAs) hV hW isSelfAdjoint_cost J hR4 ?_ ?_ ?_ ?_ ?_ h1 hG
    (hCG _ fun k i α ψ hi ↦ ?_) hJG h2 hL hL0
    ((abs_le_of_pairEnergy hn hL0).trans (by linarith)) rfl h3
  · ext1 ψ
    rw [ContinuousLinearMap.comp_apply, hJ]
    simp only [sum_apply, sub_apply, add_apply, smul_apply, mul_apply_eq_comp]
    rw [zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    rw [Finset.sum_eq_zero fun i hi ↦ ?_, Finset.sum_eq_zero fun i hi ↦ ?_, sub_zero]
    · have := Finset.mem_range.1 hi
      rw [hAJ _ _ _ _ (by omega), hAJ _ _ _ _ (by omega), map_zero, map_zero, add_zero]
    · have := Finset.mem_range.1 hi
      rw [hAJ _ _ _ _ (by omega), map_zero, smul_zero]
  · ext1 ψ
    rw [ContinuousLinearMap.comp_apply, hJ]
    exact cost_chainInsert hR0 ψ
  · intro y hy
    have h4 := norm_sq_le_excitations_add_cost hm (y := y) fun ψ ↦ by
      rw [← hJ]; exact hy _ ⟨ψ, rfl⟩
    have h5 := le_re_inner_hopping (m := m) hAs y
    have h6 := re_inner_cost_nonneg y
    simp only [← hA] at h4
    rw [add_apply, inner_add_right, Complex.add_re, smul_apply, inner_smul_right,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [← hmR] at h5
    have h7 : (R : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have h8 : (1 : ℝ) ≤ (R : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h9 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (R : ℝ)⁻¹ ^ 2)
    rw [mul_add] at h9
    exact h9.trans (add_le_add h5 (mul_le_mul_of_nonneg_right (h7.trans h8) h6))
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), sq]
    refine mul_le_mul (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) (hVn.trans (by linarith))
      (norm_nonneg _) (by linarith)
  · rw [norm_smul, hm2, Complex.norm_real, Real.norm_of_nonneg (by positivity), sq]
    exact mul_le_mul (by linarith) (hWn.trans (by linarith)) (norm_nonneg _) (by linarith)
  · rw [hA']; exact cost_create_chainInsert hR0 k (by omega) α ψ

/-- **A static chain between neighbouring spins.** Let `e₀` be the lowest eigenvalue of the cyclic
nearest-neighbour energy of the matrices `P α` and `Q α`. For all sufficiently large `R` the chain
Hamiltonian with `R` sites per spin, minus its lowest eigenvalue, has this energy minus `e₀` as a
low band, with the insertion of empty registers as the comparison map. The errors are at most
`32 / R ^ 12` and `16384 / R ^ 6`, and all other energies are at least `3 / 4 * R ^ 30`.
`module: static-chain.main` -/
theorem isBandApproximation_chain {n : ℕ} [NeZero n] {X S : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype S] [DecidableEq S] (hn : 2 ≤ n) (P Q : S → Matrix X X ℂ)
    (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {e₀ : ℝ}
    (hL : 0 ≤ pairEnergy n P Q - (e₀ : ℂ) • 1)
    (hL0 : ∃ ψ, ψ ≠ 0 ∧ (pairEnergy n P Q - (e₀ : ℂ) • 1) ψ = 0) :
    ∃ R₀ : ℕ, ∀ R, R₀ ≤ R → ∀ _ : NeZero (n * R), ∃ e : ℝ,
      let L := chainHamiltonian n R P Q - (e : ℂ) • 1
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L (pairEnergy n P Q - (e₀ : ℂ) • 1) (chainInsert n R X S)
          (32 / (R : ℝ) ^ 12) (16384 / (R : ℝ) ^ 6) (3 / 4 * (R : ℝ) ^ 30) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (n * ∑ α, (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ +
    ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ + (‖toEuclideanCLM (𝕜 := ℂ) (P α)‖ ^ 2 +
      ‖toEuclideanCLM (𝕜 := ℂ) (Q α)‖ ^ 2)))
  exact ⟨max 4 N, fun R hR _ ↦ isBandApproximation_chain_of_le hn P Q hPQ hL hL0
    ((le_max_left _ _).trans hR)
    (hN.trans (by exact_mod_cast (le_max_right _ _).trans hR))⟩

end Chain

end CftAnyons
