/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.ForMathlib.HilbertBasisSum
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Nets.MajoranaRingHeat.Modes

/-!
# The occupied modes in one eigenspace of the spin flip

Part of the module `critical-ising-chain`. The Jordan–Wigner operators of the chain are the fields
of a Fock representation of the modes of a ring, for the ring with the seam and for the ring without
a seam. The comparison isometry intertwines products of two fields only. This is enough to find the
vacuum in the preimage of the vacuum of the two branches, and to map the even words of the ring to
the even words of the two branches.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- A unit vector that all annihilation operators map to zero is a vacuum. -/
theorem IsFockRep.of_annihilate {h F ι : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [LinearOrder ι]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) (e : HilbertBasis ι ℂ h) {ζ : F}
    (hζ : ‖ζ‖ = 1) (ha : ∀ i, fieldAnnihilation c (e i) ζ = 0) : IsFockRep c ζ := by
  obtain ⟨B, hBw, hBn, -⟩ := IsFockRep.exists_occupationBasis.{0} hc e
  have hB₀ : B ∅ = Ω := by simp [hBw]
  have h (S : Finset ι) (hS : S ≠ ∅) : ⟪B S, ζ⟫_ℂ = 0 := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have h := hBn S i
    rw [ite_eq_left hi] at h
    rw [← h, hc.inner_fieldCreation_left, ha, inner_zero_right]
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, ζ = z • Ω := by
    refine ⟨⟪B ∅, ζ⟫_ℂ, sub_eq_zero.mp (B.eq_zero_of_inner_eq_zero fun S ↦ ?_)⟩
    rw [← hB₀, inner_sub_right, inner_smul_right]
    obtain rfl | hS := eq_or_ne S ∅
    · simp [inner_self_eq_norm_sq_to_K, B.orthonormal.1]
    · rw [h S hS, B.orthonormal.2 hS, mul_zero, sub_zero]
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hζ
  refine ⟨hc.isSelfAdjoint, hc.mul_self, fun f ↦ ?_, hζ, hc.cyclic.mono ?_⟩
  · rw [map_smul, map_smul, smul_comm, ← smul_add, hc.annihilate, smul_zero]
  · rintro _ ⟨T, hT, rfl⟩
    exact ⟨z⁻¹ • T, Subalgebra.smul_mem _ hT _, by simp [smul_smul, hz]⟩

/-- Two Hilbert bases of eigenvectors of a self-adjoint `P` with the eigenvalues `1` and `-1`, where
the eigenvalue of the second basis is minus that of the first. The vectors of the first with the
eigenvalue `1` and those of the second with the eigenvalue `-1` are together a Hilbert basis. -/
theorem _root_.HilbertBasis.exists_of_parity {κ E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (B₀ B₁ : HilbertBasis κ ℂ E) {p : κ → Prop}
    (h₀ : ∀ k, (p k → P (B₀ k) = B₀ k) ∧ (¬ p k → P (B₀ k) = -B₀ k))
    (h₁ : ∀ k, (p k → P (B₁ k) = -B₁ k) ∧ (¬ p k → P (B₁ k) = B₁ k)) :
    ∃ a : HilbertBasis ({k // p k} ⊕ {k // p k}) ℂ E,
      (∀ k, a (.inl k) = B₀ k) ∧ ∀ k, a (.inr k) = B₁ k := by
  have hPs (x y : E) : ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hP) x y
  have h₀₁ (k l : {k // p k}) : ⟪B₀ k, B₁ l⟫_ℂ = 0 := by
    have h := hPs (B₀ k) (B₁ l)
    rw [(h₀ k).1 k.2, (h₁ l).1 l.2, inner_neg_right] at h
    exact self_eq_neg.mp h
  let v : {k // p k} ⊕ {k // p k} → E := Sum.elim (fun k ↦ B₀ k) fun k ↦ B₁ k
  have hv : Orthonormal ℂ v := by
    refine ⟨?_, ?_⟩
    · rintro (k | k)
      exacts [B₀.orthonormal.1 k, B₁.orthonormal.1 k]
    · rintro (k | k) (l | l) hkl
      · exact B₀.orthonormal.2 fun h ↦ hkl (congrArg _ (Subtype.ext h))
      · exact h₀₁ k l
      · exact inner_eq_zero_symm.mp (h₀₁ l k)
      · exact B₁.orthonormal.2 fun h ↦ hkl (congrArg _ (Subtype.ext h))
  obtain ⟨a, ha⟩ := hv.exists_hilbertBasis fun x hx ↦ by
    have e₀ : x + P x = 0 := B₀.eq_zero_of_inner_eq_zero fun k ↦ by
      rw [inner_add_right, ← hPs]
      by_cases hk : p k
      · have h : ⟪B₀ k, x⟫_ℂ = 0 := hx (.inl ⟨k, hk⟩)
        rw [(h₀ k).1 hk, h, add_zero]
      · rw [(h₀ k).2 hk, inner_neg_left, add_neg_cancel]
    have e₁ : x - P x = 0 := B₁.eq_zero_of_inner_eq_zero fun k ↦ by
      rw [inner_sub_right, ← hPs]
      by_cases hk : p k
      · have h : ⟪B₁ k, x⟫_ℂ = 0 := hx (.inr ⟨k, hk⟩)
        rw [(h₁ k).1 hk, inner_neg_left, h, neg_zero, sub_zero]
      · rw [(h₁ k).2 hk, sub_self]
    rw [← sub_eq_zero.mp e₁, ← two_smul ℂ] at e₀
    exact (smul_eq_zero.mp e₀).resolve_left two_ne_zero
  exact ⟨a, fun k ↦ congrFun ha (.inl k), fun k ↦ congrFun ha (.inr k)⟩

section pairs

variable {h h₀ F H E : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
  [NormedAddCommGroup h₀] [InnerProductSpace ℂ h₀] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {c' : h₀ →ₗ[ℝ] (E →L[ℂ] E)} {W : E →ₗ[ℂ] H}
  {u : h₀ →ₗᵢ[ℂ] h} {ζ : E}

/-- A map that intertwines the products of two fields maps words of even length to words. -/
private theorem map_word_of_pairs
    (hW : ∀ f g ξ, j (W (c' f (c' g ξ))) = c (u f) (c (u g) (j (W ξ)))) (hζ : j (W ζ) = Ω) :
    ∀ l : List h₀, Even l.length →
      j (W ((l.map (fieldCreation c')).prod ζ)) = ((l.map u).map (fieldCreation c)).prod Ω
  | [], _ => by simpa using hζ
  | [_], hl => by simp at hl
  | f :: g :: l, hl => by
    have hfg (ξ) : j (W (fieldCreation c' f (fieldCreation c' g ξ))) =
        fieldCreation c (u f) (fieldCreation c (u g) (j (W ξ))) := by
      simp [fieldCreation, hW]
    have ih := map_word_of_pairs hW hζ l (by simpa [Nat.even_add_one] using hl)
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [hfg, ih]

/-- Under a map that intertwines the products of two fields and is injective on the eigenspace `1`
of the parity `Q`, a vector of this eigenspace over the vacuum is annihilated. -/
private theorem annihilate_of_pairs [CompleteSpace F] (hc : IsFockRep c Ω)
    (hsq : ∀ f, c' f * c' f = ((‖f‖ ^ 2 : ℝ) : ℂ) • 1) {Q : E →L[ℂ] E}
    (hQ : ∀ f x, Q (c' f x) = -c' f (Q x))
    (hW : ∀ f g ξ, j (W (c' f (c' g ξ))) = c (u f) (c (u g) (j (W ξ)))) (hζ : j (W ζ) = Ω)
    (hinj : ∀ η, Q η = η → W η = 0 → η = 0) (hQζ : Q ζ = ζ) (f : h₀) :
    fieldAnnihilation c' f ζ = 0 := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  have h₁ : c' f (fieldAnnihilation c' f ζ) = 0 := by
    refine hinj _ (by simp [fieldAnnihilation, hQ, hQζ]) (j.injective ?_)
    have h : j (W (c' f (fieldAnnihilation c' f ζ))) =
        c (u f) (fieldAnnihilation c (u f) Ω) := by simp [fieldAnnihilation, hW, hζ]
    rw [h, hc.fieldAnnihilation_vacuum, map_zero, map_zero]
  have h₂ := DFunLike.congr_fun (hsq f) (fieldAnnihilation c' f ζ)
  rw [mul_apply_eq_comp, h₁, map_zero, smul_apply, one_apply_eq_self] at h₂
  exact (smul_eq_zero.mp h₂.symm).resolve_left (by simpa using hf)

end pairs

section sector

variable {F H E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F} {r : ℕ}
  {c' : MajoranaRingModes r →ₗ[ℝ] (E →L[ℂ] E)} {W : E →ₗ[ℂ] H}

variable [CompleteSpace F] [CompleteSpace E]

/-- Let `W` intertwine the products of two fields of the ring with those of the two branches, and
let it be injective on the eigenspace `1` of an operator `Q` that anticommutes with the fields. Then
the words of occupied modes over a vector `ζ` of this eigenspace that `W` maps to the vacuum are a
Hilbert basis. `W` maps the even words to the even words of the two branches. -/
theorem exists_sectorBasis (hc : IsFockRep c Ω) {b : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} → H}
    (hb : ∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun p ↦
      fieldCreation c (twoBranchBasisVector (ofLex p))).prod Ω)
    {Ω' : E} (hc' : IsFockRep c' Ω') {Q : E →L[ℂ] E} (hQ : ∀ f, Q * c' f = -(c' f * Q))
    (hW : ∀ f g ξ, j (W (c' f (c' g ξ))) =
      c (majoranaRingEmbedding r f) (c (majoranaRingEmbedding r g) (j (W ξ))))
    (hinj : ∀ η, Q η = η → W η = 0 → η = 0) {ζ : E} (hζ : ‖ζ‖ = 1) (hQζ : Q ζ = ζ)
    (hWζ : j (W ζ) = Ω) {φ : Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ}
    (hφ : ∀ p, φ p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ))) :
    ∃ B : HilbertBasis (Finset (Fin 2 ×ₗ Fin r)) ℂ E,
      (∀ S, (Even S.card → Q (B S) = B S) ∧ (¬ Even S.card → Q (B S) = -B S)) ∧
      (∀ S p, fieldCreation c' (EuclideanSpace.single p 1)
        (fieldAnnihilation c' (EuclideanSpace.single p 1) (B S)) =
          if toLex p ∈ S then B S else 0) ∧
      ∀ S : {S : Finset (Fin 2 ×ₗ Fin r) // Even S.card},
        W (B S) = b ⟨S.1.map φ.toEmbedding, by simpa using S.2⟩ := by
  have hQ' (f x) : Q (c' f x) = -c' f (Q x) := DFunLike.congr_fun (hQ f) x
  have ha := annihilate_of_pairs hc hc'.mul_self hQ' hW hWζ hinj hQζ
  obtain ⟨e, he⟩ := exists_modesBasis r
  obtain ⟨B, hBw, hBn, -⟩ :=
    IsFockRep.exists_occupationBasis.{0} (hc'.of_annihilate e hζ fun p ↦ ha (e p)) e
  refine ⟨B, fun S ↦ ?_, fun S p ↦ ?_, fun S ↦ j.injective ?_⟩
  · have h := map_fieldCreation_word_eq_smul (c := c') (c₂ := c') (φ := id) (z := fun _ ↦ -1)
      (u := -LinearMap.id) (e := e) (e₂ := e) hQζ
      (fun f x ↦ (hQ' f x).trans (by simp)) (fun p ↦ by simp) (S.sort (· ≤ ·))
    rw [List.map_id, ← hBw, List.map_const', List.prod_replicate, Finset.length_sort] at h
    exact ⟨fun hS ↦ by rw [h, hS.neg_one_pow, one_smul],
      fun hS ↦ by rw [h, (Nat.not_even_iff_odd.mp hS).neg_one_pow, neg_one_smul]⟩
  · simpa [he] using hBn S (toLex p)
  · have h := map_word_of_pairs hW hWζ ((S.1.sort (· ≤ ·)).map e) (by simpa using S.2)
    have hs : (S.1.map φ.toEmbedding).sort (· ≤ ·) = (S.1.sort (· ≤ ·)).map φ :=
      ((φ.strictMono.strictMonoOn _).map_finsetSort (f := φ.toEmbedding)).symm
    rw [List.map_map] at h
    rw [hBw, hb]
    refine h.trans ?_
    simp only [hs, List.map_map]
    congr 3
    ext1 p
    simp [he, hφ, majoranaRingEmbedding_single]

end sector

end CftAnyons
