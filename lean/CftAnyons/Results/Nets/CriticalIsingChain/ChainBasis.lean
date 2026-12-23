/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.IsingChainEmbedding
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.Results.Fermion.IsingChainMajoranas
import CftAnyons.Results.Fermion.IsingChainSectors
import CftAnyons.Results.Fermion.MajoranaRing
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Fermion.PeriodicMajoranaRing
import CftAnyons.Results.Fermion.PeriodicRingEnergy
import CftAnyons.Results.Nets.CriticalIsingChain.Sector
import CftAnyons.Results.Nets.MajoranaRingHeat.Modes

/-!
# The eigenbasis of the critical Ising chain

Part of the module `critical-ising-chain`. The even words of the ring with the seam and the even
words of the ring without a seam are together a Hilbert basis of the space of the chain of `2 r`
spins. They are eigenvectors of the generator, and the comparison isometry maps them to the even
words of the two copies of the two branches.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

/-- An eigenvector of the spin flip that is an eigenvector of the Hamiltonian of the ring is an
eigenvector of the generator of the chain. The constants of the two conventions cancel. -/
private theorem isingChainGenerator_apply {r : ℕ} [NeZero (2 * r)]
    {γ : ℕ → SpinWords (2 * r) 2 →L[ℂ] SpinWords (2 * r) 2}
    (hγ : ∀ x < 4 * r, γ x = chainMajorana (2 * r) x) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hs : γ (4 * r) = -σ • γ 0) {ξ : SpinWords (2 * r) 2}
    (hξ : spinString (2 * r) (2 * r) ξ = σ • ξ) {e : ℝ} (hH : majoranaRingHamiltonian (4 * r) γ ξ =
      ((majoranaRingGroundEnergy (4 * r) + e : ℝ) : ℂ) • ξ) :
    isingChainGenerator (2 * r) ξ = ((r / Real.pi * e : ℝ) : ℂ) • ξ := by
  have h4 : 2 * (2 * r) = 4 * r := by ring
  have h := isingChainHamiltonian_apply_eq (2 * r) (by rwa [h4]) hσ (by rwa [h4]) hξ
  rw [h4, hH] at h
  rw [isingChainGenerator, smul_apply, add_apply, h, smul_apply, one_apply_eq_self, ← add_smul,
    ← add_smul, smul_smul]
  congr 1
  rw [majoranaRingGroundEnergy, show (2 * (2 * r : ℕ) : ℝ) = (4 * r : ℕ) by push_cast; ring]
  push_cast
  ring

variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}

private theorem eq_zero_of_eq_neg {x : H} (h : x = -x) : x = 0 :=
  (smul_eq_zero.mp (show (2 : ℂ) • x = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

omit [CompleteSpace F] in
/-- The pair clauses of the comparison isometry for all one-particle vectors. -/
private theorem pairs_of_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : ℕ}
    {c' : MajoranaRingModes r →ₗ[ℝ] (E →L[ℂ] E)} {W : E →ₗ[ℂ] H} {s : Set (MajoranaRingModes r)}
    (hs : Submodule.span ℝ s = ⊤) (h : ∀ f ∈ s, ∀ g ∈ s, ∀ ξ, j (W (c' f (c' g ξ))) =
      c (majoranaRingEmbedding r f) (c (majoranaRingEmbedding r g) (j (W ξ))))
    (f g : MajoranaRingModes r) (ξ : E) : j (W (c' f (c' g ξ))) =
      c (majoranaRingEmbedding r f) (c (majoranaRingEmbedding r g) (j (W ξ))) := by
  have hr (a : ℝ) (f : MajoranaRingModes r) :
      majoranaRingEmbedding r (a • f) = a • majoranaRingEmbedding r f :=
    map_smul ((majoranaRingEmbedding r).toLinearMap.restrictScalars ℝ) a f
  have hj (a : ℝ) (ξ : E) : j (W (a • ξ)) = a • j (W ξ) :=
    map_smul ((j.toLinearMap ∘ₗ W).restrictScalars ℝ) a ξ
  induction hs.ge (Submodule.mem_top (x := f)) using Submodule.span_induction with
  | mem f hf =>
    induction hs.ge (Submodule.mem_top (x := g)) using Submodule.span_induction with
    | mem g hg => exact h f hf g hg ξ
    | zero => simp
    | add g g' _ _ hg hg' => simp only [map_add, add_apply, hg, hg']
    | smul a g _ hg =>
      rw [hr, map_smul, map_smul, smul_apply, smul_apply, map_smul_of_tower, map_smul_of_tower, hj,
        hg]
  | zero => simp
  | add f f' _ _ hf hf' => simp only [map_add, add_apply, hf, hf']
  | smul a f _ hf => rw [hr, map_smul, map_smul, smul_apply, smul_apply, hj, hf]

/-- The space of the chain of `2 r` spins has a Hilbert basis of eigenvectors of the generator,
labelled by the value of the spin flip and an even set of modes of the ring. The comparison isometry
maps it to the words of the same modes in the two copies. -/
theorem exists_chainBasis (hc : IsFockRep c Ω)
    {b : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} → H}
    (hb : ∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
      fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω)
    {r : ℕ} [NeZero (2 * r)] {V : SpinWords (2 * r) 2 →ₗᵢ[ℂ] WithLp 2 (H × H)}
    (hV : IsIsingChainEmbedding c Ω j r V) {φ : Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ}
    (hφ : ∀ p, φ p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ))) :
    ∃ a : HilbertBasis ({S : Finset (Fin 2 ×ₗ Fin r) // Even S.card} ⊕
        {S : Finset (Fin 2 ×ₗ Fin r) // Even S.card}) ℂ (SpinWords (2 * r) 2),
      (∀ S, V (a (.inl S)) = WithLp.toLp 2 (b ⟨S.1.map φ.toEmbedding, by simpa using S.2⟩, 0)) ∧
      (∀ S, V (a (.inr S)) = WithLp.toLp 2 (0, b ⟨S.1.map φ.toEmbedding, by simpa using S.2⟩)) ∧
      (∀ S, isingChainGenerator (2 * r) (a (.inl S)) = ((∑ p ∈ S.1.map φ.toEmbedding,
        r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) : ℝ) : ℂ) •
          a (.inl S)) ∧
      ∀ S, isingChainGenerator (2 * r) (a (.inr S)) =
        ((r / Real.pi * Real.tan (Real.pi / (8 * r)) + ∑ p ∈ S.1.map φ.toEmbedding,
          r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + (ofLex p).1) / (4 * r))) :
            ℝ) : ℂ) • a (.inr S) := by
  have hr : 0 < r := by have := NeZero.ne (2 * r); omega
  have h4 : 2 * (2 * r) = 4 * r := by ring
  obtain ⟨hsa, hγ, hirr, hPs, -, hPγ⟩ := chainMajorana_relations (2 * r)
  rw [h4] at hsa hγ hirr hPγ
  set P := spinString (2 * r) (2 * r) with hP
  obtain ⟨c₀, Ω₀, hc₀, h₀⟩ := exists_isFockRep_majoranaSite hsa hγ hirr
  obtain ⟨c₁, Ω₁, hc₁, h₁⟩ := exists_isFockRep_majoranaPeriodicSite hsa hγ hirr
  have hPc₀ := anticomm_of_span (c := c₀) (Q := P) (span_majoranaSite r) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [h₀ x hx, hPγ x hx])
  have hPc₁ := anticomm_of_span (c := c₁) (Q := P) (span_majoranaPeriodicSite r) (by
    rintro _ ⟨x, hx, rfl⟩
    rw [h₁ x hx, hPγ x hx])
  -- the two components of the isometry
  let W₀ : SpinWords (2 * r) 2 →ₗ[ℂ] H := LinearMap.fst ℂ H H ∘ₗ
    (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap ∘ₗ V.toLinearMap
  let W₁ : SpinWords (2 * r) 2 →ₗ[ℂ] H := LinearMap.snd ℂ H H ∘ₗ
    (WithLp.linearEquiv 2 ℂ (H × H)).toLinearMap ∘ₗ V.toLinearMap
  have hVW (ξ) : V ξ = WithLp.toLp 2 (W₀ ξ, W₁ ξ) := rfl
  have hVP (ξ) : W₀ (P ξ) = W₀ ξ ∧ W₁ (P ξ) = -W₁ ξ := by
    have h := hV.symmetry ξ
    exact ⟨congrArg (·.fst) h, congrArg (·.snd) h⟩
  have hext (ξ η) (h₀ : W₀ ξ = W₀ η) (h₁ : W₁ ξ = W₁ η) : ξ = η :=
    V.injective (by rw [hVW, hVW, h₀, h₁])
  have hPW₀ (η) (h : P η = η) : W₁ η = 0 := eq_zero_of_eq_neg (by rw [← (hVP η).2, h])
  have hPW₁ (η) (h : P η = -η) : W₀ η = 0 :=
    eq_zero_of_eq_neg (by rw [← map_neg, ← h, (hVP η).1])
  have hnorm (ξ) : ‖ξ‖ ^ 2 = ‖j (W₀ ξ)‖ ^ 2 + ‖j (W₁ ξ)‖ ^ 2 := by
    rw [← V.norm_map, hVW, WithLp.prod_norm_sq_eq_of_L2, j.norm_map, j.norm_map]
    rfl
  obtain ⟨ζ₀, hζ₀, hζ₀'⟩ : ∃ ξ, j (W₀ ξ) = Ω ∧ W₁ ξ = 0 := hV.vacuum_fst
  obtain ⟨ζ₁, hζ₁', hζ₁⟩ : ∃ ξ, W₀ ξ = 0 ∧ j (W₁ ξ) = Ω := hV.vacuum_snd
  have hn {ξ : SpinWords (2 * r) 2} (h : ‖ξ‖ ^ 2 = 1) : ‖ξ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) two_ne_zero).mp h
  -- the bases of the two rings
  obtain ⟨B₀, hB₀, hN₀, hW₀⟩ := exists_sectorBasis (W := W₀) hc hb hc₀ hPc₀
    (pairs_of_span (span_majoranaSite r) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ξ
      rw [h₀ x hx, h₀ y hy]
      exact hV.pair_fst x hx y hy ξ))
    (fun η h h' ↦ hext η 0 (by rw [h', map_zero]) (by rw [hPW₀ η h, map_zero]))
    (hn (by rw [hnorm, hζ₀, hζ₀', hc.norm_vacuum, map_zero, norm_zero]; norm_num))
    (hext _ _ (hVP _).1 (by rw [(hVP _).2, hζ₀', neg_zero])) hζ₀ hφ
  obtain ⟨B₁, hB₁, hN₁, hW₁⟩ := exists_sectorBasis (W := W₁) (Q := -P) hc hb hc₁
    (fun f ↦ by rw [neg_mul, hPc₁, mul_neg])
    (pairs_of_span (span_majoranaPeriodicSite r) (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ξ
      rw [h₁ x hx, h₁ y hy]
      exact hV.pair_snd x hx y hy ξ))
    (fun η h h' ↦ hext η 0 (by rw [hPW₁ η (neg_eq_iff_eq_neg.mp h), map_zero])
      (by rw [h', map_zero]))
    (hn (by rw [hnorm, hζ₁, hζ₁', hc.norm_vacuum, map_zero, norm_zero]; norm_num))
    (hext _ _ (by rw [neg_apply, map_neg, (hVP _).1, hζ₁', neg_zero])
      (by rw [neg_apply, map_neg, (hVP _).2, neg_neg])) hζ₁ hφ
  have hB₁' (S : Finset (Fin 2 ×ₗ Fin r)) :
      (Even S.card → P (B₁ S) = -B₁ S) ∧ (¬ Even S.card → P (B₁ S) = B₁ S) :=
    ⟨fun h ↦ neg_eq_iff_eq_neg.mp ((hB₁ S).1 h), fun h ↦ neg_injective ((hB₁ S).2 h)⟩
  obtain ⟨a, ha₀, ha₁⟩ := HilbertBasis.exists_of_parity hPs B₀ B₁ hB₀ hB₁'
  refine ⟨a, fun S ↦ ?_, fun S ↦ ?_, fun S ↦ ?_, fun S ↦ ?_⟩
  · rw [ha₀, hVW, hW₀, hPW₀ _ ((hB₀ S).1 S.2)]
  · rw [ha₁, hVW, hW₁, hPW₁ _ ((hB₁' S).1 S.2)]
  · rw [ha₀, isingChainGenerator_apply (γ := fun x ↦ c₀ (majoranaSite r x)) h₀ (.inl rfl)
      (e := ∑ p ∈ S.1, 2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) ?_
      (by rw [← hP, (hB₀ S).1 S.2, one_smul]) ?_]
    · rw [Finset.sum_map, Finset.mul_sum]
      simp [hφ]
    · have h := majoranaSite_add hr 0
      rw [zero_add] at h
      simp only [h, map_neg]
      exact (neg_one_smul ℂ _).symm
    · rw [majoranaRingHamiltonian_eq hr hc₀, add_apply, sum_smul_number_apply S.1 (hN₀ S)
        fun p ↦ (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ), smul_apply,
        one_apply_eq_self, ← add_smul]
      push_cast
      rfl
  · rw [ha₁, isingChainGenerator_apply (γ := fun x ↦ c₁ (majoranaPeriodicSite r x)) h₁ (.inr rfl)
      (e := Real.tan (Real.pi / (8 * r)) +
        ∑ p ∈ S.1, 2 * Real.sin (2 * Real.pi * ((ofLex p).2 + (ofLex p).1) / (4 * r))) ?_
      (by rw [← hP, (hB₁' S).1 S.2, neg_one_smul]) ?_]
    · rw [Finset.sum_map, mul_add, Finset.mul_sum]
      simp [hφ]
    · have h := majoranaPeriodicSite_add r 0
      rw [zero_add] at h
      simp only [h, neg_neg, one_smul]
    · rw [majoranaRingHamiltonian_periodic_eq hc₁, add_apply, sum_smul_number_apply S.1 (hN₁ S)
        fun p ↦ (2 * Real.sin (2 * Real.pi * (p.2 + p.1) / (4 * r)) : ℂ), smul_apply,
        one_apply_eq_self, ← add_smul]
      push_cast
      ring_nf

end CftAnyons
