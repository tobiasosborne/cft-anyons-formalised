/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.IsingChainEmbedding
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.Defs.MajoranaRingModeWords
import CftAnyons.Defs.HeatLimitOfDiagonal
import CftAnyons.ForMathlib.HilbertBasisDiagonal
import CftAnyons.ForMathlib.HilbertBasisDiagonalConj
import CftAnyons.ForMathlib.HilbertBasisRange
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.ForMathlib.ProdL2Operators
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.IsingChainSectors
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Fermion.PeriodicRingEnergy
import CftAnyons.Results.Nets.CriticalIsingChain.ChainBasis
import CftAnyons.Results.Nets.CriticalIsingChain.Trace
import CftAnyons.Results.Nets.MajoranaHeat

/-!
# The heat of the critical Ising spin chain converges

Module `critical-ising-chain`. The critical Ising chain with `2 (k + 1)` spins and periodic boundary
condition has the generator `isingChainGenerator`, with its lowest energy at `0`. Its space embeds
into two copies of the even part of the Fock space of two Majorana branches, one for each value of
the spin flip. In the first copy the limit energies are the sums of `m + 1 / 2` over an even set of
modes, in the second they are `1 / 8` plus the sums of the integers `m + β`. The heats converge in
the trace norm, and the partition functions converge.

All operators are diagonal in the words of occupied modes. The energies of the chain are at least
`2 / π` times their limits, so dominated convergence applies to both copies at once.

## Main result

* `CftAnyons.exists_criticalIsingChain_limit`
-/

@[expose] public section

open ContinuousLinearMap Filter Topology

namespace CftAnyons

/-- The partition function of the two branches without a seam is finite on the even sets. -/
private theorem summable_exp_neg_periodicEnergy {t : ℝ} (ht : 0 < t) :
    Summable fun S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ↦
      Real.exp (-(t * (1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1)))) := by
  classical
  refine .of_nonneg_of_le (fun S ↦ (Real.exp_pos _).le) (fun S ↦ ?_)
    (((summable_exp_neg_twoBranchEnergy (half_pos ht)).comp_injective
      Subtype.val_injective).mul_left (Real.exp (t / 8)))
  have h : -(1 / 4 : ℝ) ≤ ∑ p ∈ S.1,
      (((ofLex p).2 : ℝ) + (ofLex p).1 - 1 / 2 * ((ofLex p).2 + 1 / 2)) := calc
    _ ≤ ∑ p ∈ S.1, if p = toLex (0, 0) then -(1 / 4 : ℝ) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    _ ≤ _ := Finset.sum_le_sum fun p _ ↦ by
      split_ifs with hp
      · subst hp
        norm_num
      · obtain ⟨⟨β, m⟩, rfl⟩ := toLex.surjective p
        simp only [ofLex_toLex]
        obtain rfl | hm := m.eq_zero_or_pos
        · obtain rfl : β = 1 := by
            have : β ≠ 0 := fun h ↦ hp (by rw [h])
            omega
          norm_num
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have : (0 : ℝ) ≤ (β : ℕ) := by positivity
          linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [Function.comp_apply, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

/-- **The heat of the critical Ising spin chain converges.** The number of spins is even,
`2 (k + 1)`. Both values of the spin flip symmetry are treated together, with one scalar subtracted
from the Hamiltonian. `module: critical-ising-chain.heat` -/
theorem exists_criticalIsingChain_limit (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ (b : HilbertBasis {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ℂ H) (X X' : H →L[ℂ] H)
      (Y : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
      (V : ∀ k : ℕ, SpinWords (2 * (k + 1)) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)),
      -- the energies of the two summands
      (∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
        fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω) ∧
      (∀ S, X (b S) = (Real.exp (-∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)) : ℂ) • b S) ∧
      (∀ S, X' (b S) =
        (Real.exp (-(1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))) : ℂ) • b S) ∧
      (∀ ξ, Y ξ = WithLp.toLp 2 (X ξ.fst, X' ξ.snd)) ∧
      0 ≤ Y ∧ Y ≤ 1 ∧ Function.Injective Y ∧
      -- the comparison isometries
      (∀ k, IsIsingChainEmbedding c Ω j (k + 1) (V k)) ∧
      -- the heats and the partition functions
      ∀ t : ℝ, 0 < t →
        (∃ P : HeatLimit atTop (fun k : ℕ ↦ SpinWords (2 * (k + 1)) 2)
            (WithLp 2 (H × H)) (WithLp 2 (H × H)),
          (∀ k, P.heat k = NormedSpace.exp ((-t : ℂ) • isingChainGenerator (2 * (k + 1)))) ∧
          P.limitHeat = Y ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id) ∧
        (Summable fun S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ↦
          Real.exp (-(t * ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)))) ∧
        (Summable fun S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} ↦
          Real.exp (-(t * (1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1))))) ∧
        Tendsto (fun k : ℕ ↦ LinearMap.trace ℂ _
            (NormedSpace.exp ((-t : ℂ) • isingChainGenerator (2 * (k + 1)))).toLinearMap) atTop
          (𝓝 ((∑' S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card},
              Real.exp (-(t * ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2))) +
            ∑' S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}, Real.exp
              (-(t * (1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1)))) : ℝ) : ℂ)) := by
  -- the even words of the two branches, twice
  obtain ⟨e, he⟩ := exists_twoBranchBasis
  obtain ⟨B, hBw, -, hBj⟩ := hc.exists_occupationBasis e
  obtain ⟨b, hb⟩ := B.exists_of_mem_range_or_orthogonal j (hBj j hj)
  have hbw (S) : j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
      fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω := by
    simp only [hb, hBw, he]
  obtain ⟨d, hd₀, hd₁⟩ := b.exists_prod b
  -- the energies of the limit
  let E₀ (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) : ℝ :=
    ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)
  let E₁ (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) : ℝ :=
    1 / 8 + ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + (ofLex p).1)
  have hE₀ (S) : 0 ≤ E₀ S := Finset.sum_nonneg fun p _ ↦ by positivity
  have hE₁ (S) : 0 ≤ E₁ S :=
    add_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ by positivity)
  have hs₀ (t : ℝ) (ht : 0 < t) : Summable fun S ↦ Real.exp (-(t * E₀ S)) :=
    (summable_exp_neg_twoBranchEnergy ht).comp_injective Subtype.val_injective
  have hs₁ (t : ℝ) (ht : 0 < t) : Summable fun S ↦ Real.exp (-(t * E₁ S)) :=
    summable_exp_neg_periodicEnergy ht
  have hE (i) : 0 ≤ Sum.elim E₀ E₁ i := by
    obtain S | S := i
    exacts [hE₀ S, hE₁ S]
  have hs (t : ℝ) (ht : 0 < t) : Summable fun i ↦ Real.exp (-(t * Sum.elim E₀ E₁ i)) :=
    ((hs₀ t ht).hasSum.sum (hs₁ t ht).hasSum).summable
  have hle {x : ℝ} (hx : 0 ≤ x) : ‖(Real.exp (-x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  -- the heats of the limit
  obtain ⟨X, hX⟩ := b.exists_apply_eq_smul zero_le_one fun S ↦ hle (hE₀ S)
  obtain ⟨X', hX'⟩ := b.exists_apply_eq_smul zero_le_one fun S ↦ hle (hE₁ S)
  obtain ⟨Y, hY⟩ := ContinuousLinearMap.exists_diag X X'
  have hYd (i) : Y (d i) = (Real.exp (-Sum.elim E₀ E₁ i) : ℂ) • d i := by
    obtain S | S := i
    · rw [hd₀, hY, hX, map_zero, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, Sum.elim_inl]
    · rw [hd₁, hY, hX', map_zero, ← WithLp.toLp_smul, Prod.smul_mk, smul_zero, Sum.elim_inr]
  have hY₀ : 0 ≤ Y := d.nonneg_of_apply_eq_smul (fun i ↦ (Real.exp_pos _).le) hYd
  -- the chains
  choose V hV using fun k : ℕ ↦ exists_isingChainEmbedding hc hj (k + 1)
  choose φ hφ using exists_modeEmbedding
  choose a ha₀ ha₁ hR₀ hR₁ using fun k : ℕ ↦ exists_chainBasis hc hbw (hV k) (hφ (k + 1))
  let g (k : ℕ) (S : {S : Finset (Fin 2 ×ₗ Fin (k + 1)) // Even S.card}) :
      {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} :=
    ⟨S.1.map (φ (k + 1)).toEmbedding, by simpa using S.2⟩
  have hg (k) : Function.Injective (g k) := fun S T h ↦
    Subtype.ext (Finset.map_injective _ (Subtype.ext_iff.mp h))
  have hgr (S) : ∀ᶠ k in atTop, S ∈ Set.range (g k) :=
    (tendsto_add_atTop_nat 1).eventually (eventually_mem_range_map hφ S)
  let f (k : ℕ) := Sum.map (g k) (g k)
  have hf (k) : Function.Injective (f k) := (hg k).sumMap (hg k)
  have hfr (i) : ∀ᶠ k in atTop, i ∈ Set.range (f k) := by
    obtain S | S := i
    · exact (hgr S).mono fun k ⟨T, hT⟩ ↦ ⟨.inl T, congrArg _ hT⟩
    · exact (hgr S).mono fun k ⟨T, hT⟩ ↦ ⟨.inr T, congrArg _ hT⟩
  let E₀' (k : ℕ) (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) : ℝ :=
    ∑ p ∈ S.1, ((k + 1 : ℕ) : ℝ) / Real.pi *
      (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * (k + 1 : ℕ))))
  let E₁' (k : ℕ) (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) : ℝ :=
    ((k + 1 : ℕ) : ℝ) / Real.pi * Real.tan (Real.pi / (8 * (k + 1 : ℕ))) +
      ∑ p ∈ S.1, ((k + 1 : ℕ) : ℝ) / Real.pi *
        (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + (ofLex p).1) / (4 * (k + 1 : ℕ))))
  have hVd (k i) : V k (a k i) = d (f k i) := by
    obtain S | S := i
    exacts [(ha₀ k S).trans (hd₀ _).symm, (ha₁ k S).trans (hd₁ _).symm]
  have hR (k i) : isingChainGenerator (2 * (k + 1)) (a k i) =
      ((Sum.elim (E₀' k) (E₁' k) (f k i) : ℝ) : ℂ) • a k i := by
    obtain S | S := i
    exacts [hR₀ k S, hR₁ k S]
  -- the bounds and the limits of the energies
  have hθ₁ : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
  have hE' (k i) : 2 / Real.pi * Sum.elim E₀ E₁ (f k i) ≤ Sum.elim (E₀' k) (E₁' k) (f k i) := by
    obtain S | S := i
    · change 2 / Real.pi * E₀ (g k S) ≤ E₀' k (g k S)
      simp only [E₀, E₀', Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
      simpa [hφ] using (majoranaRingEnergy_bounds (ofLex q).2.2).1
    · change 2 / Real.pi * E₁ (g k S) ≤ E₁' k (g k S)
      simp only [E₁, E₁', mul_add (2 / Real.pi) (1 / 8), Finset.mul_sum]
      refine add_le_add ?_ (Finset.sum_le_sum fun p hp ↦ ?_)
      · exact (mul_le_of_le_one_left (by norm_num) hθ₁).trans
          (periodicGroundEnergy_bounds.1 (k + 1) k.succ_pos)
      · obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
        have h := (periodicRingEnergy_bounds.1 (k + 1) ((ofLex q).2 + (ofLex q).1) (by omega)).1
        simpa [hφ] using h
  have hlim (i) : Tendsto (fun k ↦ Sum.elim (E₀' k) (E₁' k) i) atTop (𝓝 (Sum.elim E₀ E₁ i)) := by
    obtain S | S := i
    · exact tendsto_finsetSum _ fun p _ ↦
        (tendsto_majoranaRingEnergy _).comp (tendsto_add_atTop_nat 1)
    · refine (periodicGroundEnergy_bounds.2.comp (tendsto_add_atTop_nat 1)).add
        (tendsto_finsetSum _ fun p _ ↦ ?_)
      have h := (periodicRingEnergy_bounds.2 ((ofLex p).2 + (ofLex p).1)).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def] using h
  refine ⟨b, X, X', Y, V, hbw, hX, hX', fun ξ ↦ hY ξ.fst ξ.snd, hY₀,
    d.le_one_of_apply_eq_smul (fun i ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hE i))) hYd,
    d.injective_of_apply_eq_smul (fun i ↦ Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hYd,
    hV, fun t ht ↦ ⟨?_, hs₀ t ht, hs₁ t ht, ?_⟩⟩
  · exact (exists_heatLimit_of_diagonal d hE hs hY₀ hYd a hf hfr hVd hR (by positivity) hθ₁ hE' hlim
      ht).2
  · have h := tendsto_trace_of_diagonal hs a hf hfr hR (by positivity) hE' hlim ht
    rwa [Summable.tsum_sum (f := fun i ↦ Real.exp (-(t * Sum.elim E₀ E₁ i))) (hs₀ t ht)
      (hs₁ t ht)] at h

end CftAnyons
