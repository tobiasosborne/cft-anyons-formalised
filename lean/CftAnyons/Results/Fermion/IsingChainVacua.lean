/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.PeriodicMajoranaRing
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.IsingChain
import CftAnyons.ForMathlib.AntiperiodicRoots
import CftAnyons.ForMathlib.SumRangeTwoMul
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.IsingChainMajoranas
import CftAnyons.Results.Fermion.IsingChainVacua.VacuumOverlap
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.PeriodicMajoranaRing

/-!
# The spin flip symmetry on the two vacua of the critical Ising spin chain

The product of all `Z j` is `1` on the vacuum of the ring with a seam and `-1` on the vacuum of the
ring without one. Let `σ` be the expected value and `G` the sum of all words with this value. All
bonds `X j * X (j + 1)` fix `G`, so the operator of an odd site acts on `G` as `i` times that of the
next site, also across the end of the chain. It follows that every annihilation operator acts on `G`
as a creation operator, the one of the partner of its mode. Hence `G` is not orthogonal to the
vacuum, and the vacuum has the value `σ` as well.
-/

public section

open Complex ContinuousLinearMap Finset
open scoped ComplexConjugate InnerProductSpace

namespace CftAnyons

/-- A sum over a ring of `2 N` sites, where the vector of each odd site is `i` times that of the
next one. -/
private theorem sum_ring_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {N : ℕ} {t : ℕ → ℂ}
    {v : ℕ → E} (hv : ∀ j < N, v (2 * j + 1) = I • v (2 * j + 2))
    (h0 : t (2 * N) • v (2 * N) = t 0 • v 0) :
    ∑ x ∈ range (2 * N), t x • v x =
      ∑ j ∈ range N, (I * t (2 * j + 1) + t (2 * j + 2)) • v (2 * j + 2) := by
  have h : ∑ x ∈ range (2 * N), t x • v x = ∑ x ∈ range (2 * N), t (x + 1) • v (x + 1) := by
    have := (sum_range_succ' (fun x ↦ t x • v x) (2 * N)).symm.trans
      (sum_range_succ (fun x ↦ t x • v x) (2 * N))
    rw [h0] at this
    exact (add_right_cancel this).symm
  rw [h, Finset.sum_range_two_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [hv j (mem_range.mp hj), smul_smul, mul_comm, ← add_smul]

/-! ### The sum of all words with one value of the spin flip symmetry -/

section words

variable (N : ℕ) [NeZero N] (σ : ℝ)

/-- The sum of all words with the value `σ` of the product of all `Z j`, up to a factor. -/
private noncomputable def parityVector : SpinWords N 2 :=
  WithLp.toLp 2 (fun _ ↦ 1) + (σ : ℂ) • spinString N N (WithLp.toLp 2 fun _ ↦ 1)

private theorem pauliX_ones (j : ZMod N) :
    pauliX N j (WithLp.toLp 2 fun _ ↦ 1) = WithLp.toLp 2 fun _ ↦ 1 := by
  ext w
  simp [pauliX_apply]

variable {σ}

private theorem spinString_parityVector (hσ : σ * σ = 1) :
    spinString N N (parityVector N σ) = (σ : ℂ) • parityVector N σ := by
  have h := DFunLike.congr_fun (spinString_mul_self (n := N) N) (WithLp.toLp 2 fun _ ↦ 1)
  rw [mul_apply_eq_comp, one_apply_eq_self] at h
  rw [parityVector, map_add, map_smul, h, smul_add, smul_smul, ← ofReal_mul, hσ, ofReal_one,
    one_smul, add_comm]

private theorem pauliX_pauliX_parityVector (i j : ZMod N) :
    pauliX N i (pauliX N j (parityVector N σ)) = parityVector N σ := by
  have h := DFunLike.congr_fun (spinString_self_mul_pauliX_mul_pauliX i j)
    (WithLp.toLp 2 fun _ ↦ 1)
  simp only [mul_apply_eq_comp, pauliX_ones] at h
  simp only [parityVector, map_add, map_smul, pauliX_ones, ← h]

private theorem parityVector_ne_zero : parityVector N σ ≠ 0 := by
  intro h
  have h1 := congrArg (pauliX N 0) h
  have h2 := DFunLike.congr_fun (spinString_self_mul_pauliX (n := N) 0) (WithLp.toLp 2 fun _ ↦ 1)
  rw [mul_apply_eq_comp, pauliX_ones, neg_apply, mul_apply_eq_comp] at h2
  rw [parityVector, map_add, map_smul, pauliX_ones, map_zero, ← neg_eq_iff_eq_neg.mpr h2, smul_neg]
    at h1
  rw [parityVector] at h
  have h3 : (2 : ℂ) • (WithLp.toLp 2 fun _ ↦ 1 : SpinWords N 2) = 0 := by
    linear_combination (norm := module) h + h1
  exact two_ne_zero (by simpa using congrArg (fun ξ : SpinWords N 2 ↦ ξ 0) h3)

end words

/-! ### The partner of a mode -/

/-- Let the values of the vectors `s x` at the mode `p` be `ρ * w ^ x`, and the conjugates of those
at the mode `q` be `ρ * (-w) ^ x`. Then the combinations that belong to the annihilation operator of
`p` are multiples of those that belong to the creation operator of `q`. -/
private theorem exists_partner {r : ℕ} {s : ℕ → MajoranaRingModes r} {p q : Fin 2 × Fin r}
    {ρ w : ℂ}
    (hw : w ≠ I) (hp : ∀ x, s x p = ρ * w ^ x) (hq : ∀ x, conj (s x q) = ρ * (-w) ^ x) :
    ∃ g, ∀ j : ℕ, I * s (2 * j + 1) p + s (2 * j + 2) p =
      I * ⟪s (2 * j + 1), g⟫_ℂ + ⟪s (2 * j + 2), g⟫_ℂ := by
  have hw' : w - I ≠ 0 := sub_ne_zero.mpr hw
  refine ⟨((w + I) / (w - I)) • EuclideanSpace.single q 1, fun j ↦ ?_⟩
  have h1 : (-w) ^ (2 * j + 1) = -w ^ (2 * j + 1) := Odd.neg_pow ⟨j, rfl⟩ w
  have h2 : (-w) ^ (2 * j + 2) = w ^ (2 * j + 2) := Even.neg_pow ⟨j + 1, by ring⟩ w
  simp only [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, hp, hq, h1, h2]
  field_simp
  ring

private theorem exp_ne_I {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    exp (-θ * I) ≠ I ∧ -exp (θ * I) ≠ I := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  constructor <;> intro h <;> have h' := congrArg im h
  · rw [← ofReal_neg, exp_ofReal_mul_I_im, Real.sin_neg, I_im] at h'
    linarith
  · rw [neg_im, exp_ofReal_mul_I_im, I_im] at h'
    linarith

/-- The modes of the ring with a seam. -/
private theorem exists_partner_majoranaSite {r : ℕ} (p : Fin 2 × Fin r) :
    ∃ g, ∀ j : ℕ, I * majoranaSite r (2 * j + 1) p + majoranaSite r (2 * j + 2) p =
      I * ⟪majoranaSite r (2 * j + 1), g⟫_ℂ + ⟪majoranaSite r (2 * j + 2), g⟫_ℂ := by
  have hs (p : Fin 2 × Fin r) (x : ℕ) :
      majoranaSite r x p = (√(2 / (4 * r)) : ℂ) * antiperiodicRoot r p ^ x := by
    rw [antiperiodicRoot_pow_eq, majoranaSite]
  have hw : antiperiodicRoot r p ≠ I := fun h ↦ by
    have := antiperiodicRoot_im_neg p
    rw [h, I_im] at this
    linarith
  obtain ⟨q, hq⟩ : ∃ q, conj (antiperiodicRoot r q) = -antiperiodicRoot r p := by
    obtain ⟨β, m⟩ := p
    fin_cases β
    · exact ⟨(1, m), by simp [antiperiodicRoot_one]⟩
    · exact ⟨(0, m), by simp [antiperiodicRoot_one]⟩
  exact exists_partner (q := q) hw (hs p) fun x ↦ by rw [hs, map_mul, map_pow, hq, conj_ofReal]

/-- The modes of the ring without a seam. The modes `(0, 0)` and `(1, r - 1)` have no partner: their
annihilation operators give `0`. -/
private theorem exists_partner_majoranaPeriodicSite {r : ℕ} (p : Fin 2 × Fin r) :
    ∃ g, ∀ j : ℕ, I * majoranaPeriodicSite r (2 * j + 1) p + majoranaPeriodicSite r (2 * j + 2) p =
      I * ⟪majoranaPeriodicSite r (2 * j + 1), g⟫_ℂ +
        ⟪majoranaPeriodicSite r (2 * j + 2), g⟫_ℂ := by
  obtain ⟨β, m, hm⟩ := p
  have hr : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  -- the angle of the momentum number `k`
  let θ (k : ℕ) : ℝ := 2 * Real.pi * k / (4 * r)
  have hθ (k : ℕ) (hk : k ≤ r) : 0 ≤ θ k ∧ θ k ≤ Real.pi := by
    have hk' : (k : ℝ) ≤ r := by exact_mod_cast hk
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h0 (k x : ℕ) (hk : k < r) (hk0 : k ≠ 0) : majoranaPeriodicSite r x (0, ⟨k, hk⟩) =
      (√(2 / (4 * r)) : ℂ) * exp (-θ k * I) ^ x := by
    simp only [majoranaPeriodicSite, ite_true, hk0, ite_false, θ, ← exp_nat_mul]
    push_cast
    ring_nf
  have h1 (k x : ℕ) (hk : k < r) : majoranaPeriodicSite r x (1, ⟨k, hk⟩) =
      (√(2 / (4 * r)) : ℂ) * (-exp (θ (k + 1) * I)) ^ x := by
    simp only [majoranaPeriodicSite, one_ne_zero, ite_false, θ, neg_pow (exp _), ← exp_nat_mul]
    push_cast
    ring_nf
  have hconj (k : ℕ) : conj (exp (θ k * I)) = exp (-θ k * I) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I]
    ring_nf
  have hconj' (k : ℕ) : conj (exp (-θ k * I)) = exp (θ k * I) := by rw [← hconj, conj_conj]
  fin_cases β
  · obtain rfl | hm0 := eq_or_ne m 0
    · refine ⟨0, fun j ↦ ?_⟩
      have e1 : (-1 : ℂ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
      have e2 : (-1 : ℂ) ^ (2 * j + 2) = 1 := Even.neg_one_pow ⟨j + 1, by ring⟩
      simp only [majoranaPeriodicSite, Fin.zero_eta, ite_true, e1, e2, inner_zero_right]
      linear_combination (√(1 / (4 * r)) : ℂ) * I_sq
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      refine exists_partner (q := (1, ⟨k, by omega⟩)) (exp_ne_I (hθ _ hm.le).1 (hθ _ hm.le).2).1
        (fun x ↦ h0 _ x hm hm0) fun x ↦ ?_
      rw [h1, map_mul, map_pow, map_neg, hconj, conj_ofReal]
  · obtain h | rfl : m + 1 < r ∨ r = m + 1 := by omega
    · refine exists_partner (q := (0, ⟨m + 1, h⟩)) (exp_ne_I (hθ _ h.le).1 (hθ _ h.le).2).2
        (fun x ↦ h1 m x hm) fun x ↦ ?_
      rw [h0 _ _ h (by omega), map_mul, map_pow, hconj', conj_ofReal, neg_neg]
    · refine ⟨0, fun j ↦ ?_⟩
      have e : exp (θ (m + 1) * I) = I := by
        have : θ (m + 1) = Real.pi / 2 := by simp only [θ]; field_simp; ring
        rw [this, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
      simp only [Fin.mk_one, h1, e, inner_zero_right]
      ring


/-! ### The two vacua -/

section vacuum

variable {r : ℕ} [NeZero (2 * r)]
  {c : MajoranaRingModes r →ₗ[ℝ] (SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2)}
  {s : ℕ → MajoranaRingModes r} {σ : ℝ}

/-- On the sum of all words with one value of the spin flip symmetry the operator of an odd site is
`i` times that of the next site, also across the end of the chain. -/
private theorem field_odd_parityVector (hσ : σ * σ = 1)
    (h : ∀ x < 4 * r, c (s x) = chainMajorana (2 * r) x) (hend : s (4 * r) = -σ • s 0) {j : ℕ}
    (hj : j < 2 * r) : c (s (2 * j + 1)) (parityVector (2 * r) σ) =
      I • c (s (2 * j + 2)) (parityVector (2 * r) σ) := by
  set G := parityVector (2 * r) σ
  obtain ⟨-, hX, hlast⟩ := chainMajorana_pairs (2 * r)
  have hbond : I • c (s (2 * j + 1)) (c (s (2 * j + 2)) G) = G := by
    obtain hj' | hj' : j + 1 < 2 * r ∨ j + 1 = 2 * r := by omega
    · have hX' := DFunLike.congr_fun (hX j hj') G
      simp only [smul_apply, mul_apply_eq_comp] at hX'
      rw [h _ (by omega), h _ (by omega), hX', pauliX_pauliX_parityVector]
    · have h0 : I • chainMajorana (2 * r) (2 * j + 1) (chainMajorana (2 * r) 0 G) =
          -((σ : ℂ) • G) := by
        have hl := DFunLike.congr_fun hlast G
        simp only [smul_apply, neg_apply, mul_apply_eq_comp] at hl
        rw [show 2 * j + 1 = 2 * (2 * r) - 1 by omega, hl, pauliX_pauliX_parityVector,
          spinString_parityVector _ hσ]
      rw [show 2 * j + 2 = 4 * r by omega, hend, map_smul, h _ (by omega), h 0 (by omega),
        smul_apply, ← Complex.coe_smul, map_smul, smul_comm, h0, ofReal_neg, neg_smul_neg,
        smul_smul, ← ofReal_mul, hσ, ofReal_one, one_smul]
  rw [h _ (by omega)] at hbond ⊢
  conv_lhs => rw [← hbond]
  rw [map_smul, ← mul_apply_eq_comp, chainMajorana_mul_self (by omega), one_apply_eq_self]

/-- The common form of the two outputs. The vectors `s x` of the sites are those of the ring with a
seam for `σ = 1` and those of the ring without one for `σ = -1`. -/
private theorem spinString_apply_vacuum {Ω : SpinWords (2 * r) 2} (hc : IsFockRep c Ω)
    (hσ : σ * σ = 1) (h : ∀ x < 4 * r, c (s x) = chainMajorana (2 * r) x)
    (hs : ∀ f, ∑ x ∈ range (4 * r), (⟪s x, f⟫_ℂ).re • s x = f) (hend : s (4 * r) = -σ • s 0)
    (hmode : ∀ p, ∃ g, ∀ j : ℕ, I * s (2 * j + 1) p + s (2 * j + 2) p =
      I * ⟪s (2 * j + 1), g⟫_ℂ + ⟪s (2 * j + 2), g⟫_ℂ) :
    spinString (2 * r) (2 * r) Ω = (σ : ℂ) • Ω := by
  obtain ⟨-, -, -, hPsa, -, hP⟩ := chainMajorana_relations (2 * r)
  set P := spinString (2 * r) (2 * r)
  -- The image of the vacuum is a multiple of the vacuum.
  obtain ⟨z, hz⟩ : ∃ z : ℂ, P Ω = z • Ω := by
    refine ⟨⟪Ω, P Ω⟫_ℂ, sub_eq_zero.mp (hc.eq_zero_of_fieldAnnihilation (fun f ↦ ?_) ?_)⟩
    · have hx (x : ℕ) (hx : x ∈ range (4 * r)) : ⟪f, s x⟫_ℂ • c (s x) (P Ω) =
          -P (⟪f, s x⟫_ℂ • c (s x) Ω) := by
        have hx' := mem_range.mp hx
        rw [h x hx', map_smul, ← smul_neg]
        exact congrArg _ (neg_eq_iff_eq_neg.mpr
          (DFunLike.congr_fun (hP x (by omega)) Ω)).symm
      rw [map_sub, map_smul, hc.fieldAnnihilation_vacuum, smul_zero, sub_zero,
        fieldAnnihilation_apply_eq_sum hs, sum_congr rfl hx, sum_neg_distrib, ← map_sum, smul_neg,
        ← map_smul, ← fieldAnnihilation_apply_eq_sum hs, hc.fieldAnnihilation_vacuum, map_zero,
        neg_zero]
    · rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hc.norm_vacuum]
      simp
  -- Every annihilation operator acts on the sum of all words with `P = σ` as a creation operator.
  set G := parityVector (2 * r) σ with hG
  have hG0 : ⟪Ω, G⟫_ℂ ≠ 0 := by
    refine fun h0 ↦ parityVector_ne_zero (2 * r)
      (hc.eq_zero_of_fieldAnnihilation_eq (fun f ↦ ?_) h0)
    choose g hg using hmode
    refine ⟨∑ p, conj (f p) • g p, ?_⟩
    have hv (j : ℕ) (hj : j < 2 * r) := field_odd_parityVector hσ h hend hj
    have hcend : c (s (4 * r)) G = (-σ : ℂ) • c (s 0) G := by
      rw [hend, map_smul, smul_apply, ← Complex.coe_smul, ofReal_neg]
    have hσ' : (σ : ℂ) * σ = 1 := by rw [← ofReal_mul, hσ, ofReal_one]
    rw [fieldAnnihilation_apply_eq_sum hs, fieldCreation_apply_eq_sum hs,
      show 4 * r = 2 * (2 * r) by ring, sum_ring_eq (N := 2 * r) hv, sum_ring_eq (N := 2 * r) hv]
    · refine congrArg _ (sum_congr rfl fun j _ ↦ congrArg (· • _) ?_)
      have hl (x : ℕ) : ⟪f, s x⟫_ℂ = ∑ p, conj (f p) * s x p := by
        simp [PiLp.inner_apply, mul_comm]
      simp only [hl, inner_sum, inner_smul_right, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun p _ ↦ ?_
      linear_combination conj (f p) * hg p j
    · rw [show 2 * (2 * r) = 4 * r by ring, hcend, hend, smul_smul, ← Complex.coe_smul,
        inner_smul_left, conj_ofReal, ofReal_neg]
      congr 1
      linear_combination ⟪s 0, ∑ p, conj (f p) • g p⟫_ℂ * hσ'
    · rw [show 2 * (2 * r) = 4 * r by ring, hcend, hend, smul_smul, ← Complex.coe_smul,
        inner_smul_right, ofReal_neg]
      congr 1
      linear_combination ⟪f, s 0⟫_ℂ * hσ'
  have hin : conj z * ⟪Ω, G⟫_ℂ = σ * ⟪Ω, G⟫_ℂ := by
    rw [← inner_smul_left, ← hz, ← inner_smul_right, hG, ← spinString_parityVector _ hσ]
    exact (isSelfAdjoint_iff_isSymmetric.mp hPsa) Ω _
  have hzσ : z = σ := by
    rw [← conj_conj z, mul_right_cancel₀ hG0 hin, conj_ofReal]
  rw [hz, hzσ]

/-- In a Fock representation of the modes of the critical Majorana ring with a seam whose fields of
the sites are the Jordan–Wigner operators of the chain, the product of all `Z j` fixes the vacuum.
`module: ising-chain-vacua.antiperiodic` -/
theorem spinString_vacuum {r : ℕ} [NeZero (2 * r)]
    {c : MajoranaRingModes r →ₗ[ℝ] (SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2)}
    {Ω : SpinWords (2 * r) 2} (hc : IsFockRep c Ω)
    (h : ∀ x < 4 * r, c (majoranaSite r x) = chainMajorana (2 * r) x) :
    spinString (2 * r) (2 * r) Ω = Ω := by
  have hr : 0 < r := by have := NeZero.ne (2 * r); omega
  have := spinString_apply_vacuum (σ := 1) hc (by norm_num) h
    (sum_re_inner_smul (fun x hx y hy ↦ re_inner_majoranaSite hx hy) (span_majoranaSite r))
    (by simpa using majoranaSite_add hr 0) exists_partner_majoranaSite
  simpa using this

/-- In a Fock representation of the modes of the critical Majorana ring without a seam whose fields
of the sites are the Jordan–Wigner operators of the chain, the product of all `Z j` maps the vacuum
to its negative. `module: ising-chain-vacua.periodic` -/
theorem spinString_periodicVacuum {r : ℕ} [NeZero (2 * r)]
    {c : MajoranaRingModes r →ₗ[ℝ] (SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2)}
    {Ω : SpinWords (2 * r) 2} (hc : IsFockRep c Ω)
    (h : ∀ x < 4 * r, c (majoranaPeriodicSite r x) = chainMajorana (2 * r) x) :
    spinString (2 * r) (2 * r) Ω = -Ω := by
  have := spinString_apply_vacuum (σ := -1) hc (by norm_num) h
    (sum_re_inner_smul (fun x hx y hy ↦ re_inner_majoranaPeriodicSite hx hy)
      (span_majoranaPeriodicSite r))
    (by simpa using majoranaPeriodicSite_add r 0) exists_partner_majoranaPeriodicSite
  simpa using this

end vacuum

end CftAnyons
