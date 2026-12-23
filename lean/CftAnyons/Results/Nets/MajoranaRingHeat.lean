/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.HeatLimit
public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.StripUnitary
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import CftAnyons.ForMathlib.HilbertBasisDiagonalUnitary
import CftAnyons.ForMathlib.HilbertBasisRange
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MajoranaRingHeat.DiagonalLimit
import CftAnyons.Results.Nets.MajoranaRingHeat.Modes

/-!
# The heats of the critical Majorana rings converge

Module `majorana-ring-heat`. The even part of the Fock space of two Majorana branches carries a heat
`X` whose fixed vectors are the multiples of the vacuum and whose strip unitaries are the second
quantisations of the rotations with the energies `m + 1 / 2`. The critical ring with `4 r` sites has
the heat `exp (-t R_r)` with the rescaled generator `R_r`. The second quantisation of the inclusion
of its modes embeds its even part in the even part of the limit. Along these isometries the heats of
the rings converge to `X ^ t` in the trace norm, and their traces are bounded.

In the words of occupied modes, in lexicographic order, all these operators are diagonal. The energy
of a mode of the ring lies between `2 / π` times its limit and the limit, so dominated convergence
applies.

## Main result

* `CftAnyons.exists_majoranaRingHeat`
-/

@[expose] public section

open ContinuousLinearMap Filter Topology

namespace CftAnyons

universe u v

-- Keep the named hypotheses on the rings of the interface in the quantified statement.
set_option linter.unusedVariables false in
/-- The even part of the Fock space of two branches has a heat `X`: positive, at most one,
injective, with finite traces, and with the multiples of the vacuum as fixed vectors. Its strip
unitaries are the second quantisations of the rotations with the energies `m + 1 / 2`. For all
rings, realised on Fock spaces of their modes and embedded by the second quantisation of the
inclusion of the modes, the heats at time `t` have bounded traces and converge to `X ^ t` in the
trace norm. `module: majorana-ring-heat.heat` -/
theorem exists_majoranaRingHeat
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ X : H →L[ℂ] H, 0 ≤ X ∧ X ≤ 1 ∧ Function.Injective X ∧
      (∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤) ∧
      (∀ ξ, X ξ = ξ ↔ ∃ z : ℂ, j ξ = z • Ω) ∧
      (∀ s : ℝ, ∃ (u : unitary (TwoBranchL2 →L[ℂ] TwoBranchL2)) (V : unitary (F →L[ℂ] F)),
        (∀ p, (u : TwoBranchL2 →L[ℂ] TwoBranchL2) (twoBranchBasisVector p) =
          Complex.exp (s * (p.2 + 1 / 2) * Complex.I) • twoBranchBasisVector p) ∧
        (V : F →L[ℂ] F) Ω = Ω ∧ (∀ f, (V : F →L[ℂ] F) * c f = c ((u : _ →L[ℂ] _) f) * V) ∧
        ∀ ξ, j (stripUnitary X s ξ) = (V : F →L[ℂ] F) (j ξ)) ∧
      ∀ {F' : ℕ → Type u} {K : ℕ → Type v} [∀ r, NormedAddCommGroup (F' r)]
        [∀ r, InnerProductSpace ℂ (F' r)] [∀ r, CompleteSpace (F' r)]
        [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
        [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
        {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
        {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}
        (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
        (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
        (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
        (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x)) (t : ℝ), 0 < t →
        (∃ C : NNReal, ∀ r, extendedTraceNorm
          (NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ≤ C) ∧
        ∃ P : HeatLimit atTop K H H,
          (∀ r, P.heat r = NormedSpace.exp ((-t : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ∧
          P.limitHeat = X ^ t ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id := by
  -- the occupation basis of `F`, and its even part, a basis of `H`
  obtain ⟨e, he⟩ := exists_twoBranchBasis
  obtain ⟨B, hBw, -, hBj⟩ := hc.exists_occupationBasis e
  obtain ⟨b, hb⟩ := B.exists_of_mem_range_or_orthogonal j (hBj j hj)
  let o : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} := ⟨∅, by simp⟩
  have hbo : j (b o) = Ω := by simp [hb, hBw, o]
  let E (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) : ℝ :=
    ∑ p ∈ S.1, (((ofLex p).2 : ℝ) + 1 / 2)
  have hE (S) : 0 ≤ E S := Finset.sum_nonneg fun p _ ↦ by positivity
  have hEo (S) : E S = 0 ↔ S = o := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by positivity, Subtype.ext_iff,
      Finset.eq_empty_iff_forall_notMem]
    exact forall₂_congr fun p _ ↦ iff_false_intro (by positivity)
  have hs (t : ℝ) (ht : 0 < t) : Summable fun S ↦ Real.exp (-(t * E S)) :=
    (summable_exp_neg_twoBranchEnergy ht).comp_injective Subtype.val_injective
  -- the rotations of the one-particle space, of `F` and of `H`
  have hexp (s x : ℝ) : ‖Complex.exp (s * x * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  choose u hu using fun s : ℝ ↦ e.exists_unitary_apply_eq_smul
    fun p ↦ hexp s (((ofLex p).2 : ℝ) + 1 / 2)
  choose R hR using fun s : ℝ ↦ b.exists_unitary_apply_eq_smul fun S ↦ hexp s (E S)
  obtain ⟨Γ, hΓ, -⟩ := IsFockRep.exists_unitary.{0, _, 0} hc
  have hRj (s : ℝ) (ξ : H) : j ((R s : H →L[ℂ] H) ξ) = (Γ (u s) : F →L[ℂ] F) (j ξ) := by
    suffices h : j.toContinuousLinearMap ∘L (R s : H →L[ℂ] H) =
      (Γ (u s) : F →L[ℂ] F) ∘L j.toContinuousLinearMap from DFunLike.congr_fun h ξ
    refine b.ext_clm fun S ↦ ?_
    have h := map_fieldCreation_word_eq_smul (φ := id)
      (u := (u s : TwoBranchL2 →L[ℂ] TwoBranchL2).toLinearMap) (hΓ (u s)).1
      (fun f ↦ DFunLike.congr_fun ((hΓ (u s)).2 f)) (hu s) (S.1.sort (· ≤ ·))
    rw [List.map_id, ← hBw, ← hb] at h
    refine ((congrArg j (hR s S)).trans (map_smul j _ _)).trans (.trans ?_ h.symm)
    congr 1
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq, ← Finset.prod_eq_multiset_prod,
      ← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, Complex.ofReal_sum]
  obtain ⟨X, hX, hN, hRX⟩ := exists_heat_of_hilbertBasis b o E hE hEo hs R hR
  refine ⟨X, hN.nonneg, hN.le_one, hN.injective, hN.extendedTraceNorm_rpow_ne_top, fun ξ ↦
    ⟨fun hξ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩, fun s ↦ ⟨u s, Γ (u s), fun p ↦ ?_, (hΓ _).1, (hΓ _).2,
    fun ξ ↦ by rw [← hRX, hRj]⟩, ?_⟩
  · obtain ⟨z, rfl⟩ := hN.eq_smul_vacuum_of_apply_eq ξ hξ
    exact ⟨z, by rw [map_smul, hbo]⟩
  · have h : ξ = z • b o := j.injective (by rw [hz, map_smul, hbo])
    rw [h, map_smul, hN.apply_vacuum]
  · simpa [he] using hu s (toLex p)
  -- the rings
  intro F' K _ _ _ _ _ _ _ c' Ω' j' hc' hj' U hU hUc V hV t ht
  choose φ hφ using exists_modeEmbedding
  choose a haV haR using fun r ↦ exists_ringBasis he (fun S ↦ (hb S).trans (hBw S)) (hc' r) (hj' r)
    (hU r) (hUc r) (hV r) (hφ r)
  refine exists_heatLimit_of_diagonal b hE hs hN.nonneg hX a
    (f := fun r S ↦ ⟨S.1.map (φ r).toEmbedding, by simpa using S.2⟩) (fun r S T h ↦ ?_)
    (fun S ↦ ?_) haV (E' := fun r S ↦ ∑ p ∈ S.1,
      r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r)))) haR
    (θ := 2 / Real.pi) (by positivity) ?_ (fun r S ↦ ?_) (fun S ↦ ?_) ht
  · exact Subtype.ext (Finset.map_injective _ (Subtype.ext_iff.mp h))
  · -- a finite set of modes lies in every large ring
    have h : ∀ᶠ r : ℕ in atTop, ∀ p ∈ S.1, (ofLex p).2 < r :=
      (Filter.eventually_all_finset S.1).mpr fun p _ ↦ eventually_gt_atTop _
    filter_upwards [h] with r hr
    obtain ⟨T, -, hT⟩ := (Finset.subset_map_iff (f := (φ r).toEmbedding) (t := .univ)).mp
      fun p hp ↦ Finset.mem_map.mpr
        ⟨toLex ((ofLex p).1, ⟨(ofLex p).2, hr p hp⟩), Finset.mem_univ _, by simp [hφ]⟩
    exact ⟨⟨T, by simpa [hT] using S.2⟩, Subtype.ext hT.symm⟩
  · rw [div_le_one Real.pi_pos]
    exact Real.two_le_pi
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
    simpa [hφ] using (majoranaRingEnergy_bounds (ofLex q).2.2).1
  · exact tendsto_finsetSum _ fun p _ ↦ tendsto_majoranaRingEnergy _

end CftAnyons
