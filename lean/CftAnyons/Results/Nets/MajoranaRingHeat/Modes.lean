/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.MajoranaRingModeWords
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.ForMathlib.HilbertBasisRange
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.MajoranaRingEnergy

/-!
# The even words of the Majorana ring in the words of two branches

Part of the module `majorana-ring-heat`. An intertwiner of two Fock representations maps the word of
a set of modes to the word of its image, without a sign. The even words of the ring are eigenvectors
of its generator.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

/-- A common eigenvector of the number operators of the modes of the ring in the even part is an
eigenvector of the generator. -/
private theorem majoranaRingGenerator_apply_eq_smul {F' K : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {r : ℕ} {c' : MajoranaRingModes r →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} (j' : K →ₗᵢ[ℂ] F')
    (hc' : IsFockRep c' Ω') (S : Finset (Fin 2 ×ₗ Fin r)) {ξ : K}
    (hξ : ∀ p, fieldCreation c' (EuclideanSpace.single p 1)
      (fieldAnnihilation c' (EuclideanSpace.single p 1) (j' ξ)) =
        if toLex p ∈ S then j' ξ else 0) :
    majoranaRingGenerator r c' j' ξ = ((∑ p ∈ S,
      r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) : ℝ) : ℂ) •
        ξ := by
  obtain rfl | hr := r.eq_zero_or_pos
  · simp [majoranaRingGenerator]
  have hsum := sum_smul_number_apply S hξ
    fun p ↦ (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ)
  have hadj : adjoint j'.toContinuousLinearMap (j' ξ) = ξ :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self j') ξ
  rw [majoranaRingGenerator, majoranaRingHamiltonian_eq hr hc', add_sub_cancel_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, hsum, smul_smul, map_smul, hadj, Finset.mul_sum]
  push_cast
  rfl

/-- The even words of the ring are a Hilbert basis of the even part of its Fock space. They are
eigenvectors of the generator, and the isometry into the even part of the limit maps them to the
even words of the same modes. -/
theorem exists_ringBasis {F H F' K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    {e : Fin 2 ×ₗ ℕ → TwoBranchL2} (he : ∀ p, e p = twoBranchBasisVector (ofLex p))
    {b : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} → H}
    (hb : ∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω)
    {r : ℕ} {c' : MajoranaRingModes r →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} {j' : K →ₗᵢ[ℂ] F'}
    (hc' : IsFockRep c' Ω') (hj' : IsEvenPart c' Ω' j')
    {U : F' →ₗᵢ[ℂ] F} (hU : U Ω' = Ω)
    (hUc : ∀ f x, U (c' f x) = c (majoranaRingEmbedding r f) (U x))
    {V : K →ₗᵢ[ℂ] H} (hV : ∀ x, j (V x) = U (j' x))
    {φ : Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ} (hφ : ∀ p, φ p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ))) :
    ∃ a : HilbertBasis {S : Finset (Fin 2 ×ₗ Fin r) // Even S.card} ℂ K,
      (∀ S, V (a S) = b ⟨S.1.map φ.toEmbedding, by simpa using S.2⟩) ∧
      ∀ S, majoranaRingGenerator r c' j' (a S) = ((∑ p ∈ S.1.map φ.toEmbedding,
        r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) : ℝ) : ℂ) •
          a S := by
  obtain ⟨e', he'⟩ := exists_modesBasis r
  obtain ⟨B, hBw, hBn, hBj⟩ := hc'.exists_occupationBasis e'
  obtain ⟨a, ha⟩ := B.exists_of_mem_range_or_orthogonal j' (hBj j' hj')
  have hemb (p) : majoranaRingEmbedding r (e' p) = (1 : ℂ) • e (φ p) := by
    rw [he', he, hφ, one_smul, majoranaRingEmbedding_single, ofLex_toLex]
  refine ⟨a, fun S ↦ j.injective ?_, fun S ↦ ?_⟩
  · have h : U (((S.1.sort (· ≤ ·)).map fun i ↦ fieldCreation c' (e' i)).prod Ω') = _ :=
      map_fieldCreation_word_eq_smul (u := (majoranaRingEmbedding r).toLinearMap)
        (V := U.toContinuousLinearMap) hU hUc hemb (S.1.sort (· ≤ ·))
    rw [hV, ha, hBw, hb, h, List.map_const', List.prod_replicate, one_pow, one_smul]
    congr 3
    exact (φ.strictMono.strictMonoOn _).map_finsetSort (f := φ.toEmbedding)
  · rw [majoranaRingGenerator_apply_eq_smul j' hc' S.1 fun p ↦ ?_]
    · rw [Finset.sum_map]
      simp [hφ]
    · have h := hBn S.1 (toLex p)
      rwa [he', ofLex_toLex, ← ha] at h

end CftAnyons
