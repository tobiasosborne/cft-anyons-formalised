/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import CftAnyons.Defs.TypeIFactor

/-! # Slices of operators on a Hilbert tensor product

An operator on `E ⊗̂ F` that commutes with `s ⊗ 1` for all `s` in a set with trivial commutant acts
in the second factor only. The second part is about a unitary that takes two commuting sets of
operators to the two factors. -/

@[expose] public section

open Set ContinuousLinearMap

namespace CftAnyons

open scoped HilbertTensor

namespace HilbertTensor

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem inner_tmul_map_left (c : E →L[ℂ] E) (ξ : E) (η : F) (v : E ⊗̂ F) :
    inner ℂ (tmul ξ η) (map c 1 v) = inner ℂ (tmul (c.adjoint ξ) η) v := by
  rw [← adjoint_inner_left, adjoint_map, map_tmul, ← star_eq_adjoint (1 : F →L[ℂ] F), star_one,
    one_apply_eq_self]

/-- If only scalars commute with `S`, then an operator that commutes with `s ⊗ 1` for all `s ∈ S`
acts in the second factor. Auxiliary to `module: strong-additivity-from-finite-index.main`. -/
theorem exists_eq_map_one_left_of_scalar {S : Set (E →L[ℂ] E)}
    (hS : ∀ T : E →L[ℂ] E, (∀ s ∈ S, Commute s T) → ∃ z : ℂ, T = z • 1)
    {X : E ⊗̂ F →L[ℂ] E ⊗̂ F} (hX : ∀ s ∈ S, Commute (map s 1) X) :
    ∃ b : F →L[ℂ] F, X = map 1 b := by
  have key (η ζ : F) : ∃ z : ℂ, ∀ ξ ξ' : E,
      inner ℂ (tmul ξ η) (X (tmul ξ' ζ)) = z * inner ℂ ξ ξ' := by
    let R (ζ : F) : E →L[ℂ] E ⊗̂ F := tmul.flip ζ
    have hR (ξ ξ' : E) : inner ℂ ξ ((adjoint (R η) ∘L X ∘L R ζ) ξ') =
        inner ℂ (tmul ξ η) (X (tmul ξ' ζ)) := by
      rw [comp_apply, adjoint_inner_right]
      rfl
    obtain ⟨z, hz⟩ := hS (adjoint (R η) ∘L X ∘L R ζ) fun s hs ↦
      ContinuousLinearMap.ext fun ξ' ↦ _root_.ext_inner_left ℂ fun ξ ↦ by
        change inner ℂ ξ (s ((adjoint (R η) ∘L X ∘L R ζ) ξ')) =
          inner ℂ ξ ((adjoint (R η) ∘L X ∘L R ζ) (s ξ'))
        have h := DFunLike.congr_fun (hX s hs).eq (tmul ξ' ζ)
        change map s 1 (X (tmul ξ' ζ)) = X (map s 1 (tmul ξ' ζ)) at h
        rw [map_tmul, one_apply_eq_self] at h
        rw [← adjoint_inner_left, hR, hR, ← h, inner_tmul_map_left]
    refine ⟨z, fun ξ ξ' ↦ ?_⟩
    rw [← hR, hz, smul_apply, one_apply_eq_self, inner_smul_right]
  refine exists_eq_map_one_left fun c ↦ ext_tmul fun ξ' ζ ↦ ext_inner_left fun ξ η ↦ ?_
  obtain ⟨z, hz⟩ := key η ζ
  change inner ℂ _ (map c 1 (X (tmul ξ' ζ))) = inner ℂ _ (X (map c 1 (tmul ξ' ζ)))
  rw [inner_tmul_map_left, hz, map_tmul, one_apply_eq_self, hz, adjoint_inner_left]

omit [CompleteSpace E] [CompleteSpace F] in
private theorem comm_conj_map (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    comm.conjStarAlgEquiv (map a b) = map b a := by
  refine ContinuousLinearMap.ext fun ζ ↦ ?_
  have h := DFunLike.congr_fun (comm_natural a b) (comm.symm ζ)
  simpa using h

omit [CompleteSpace F] in
/-- An operator that commutes with `1 ⊗ d` for all `d` acts in the first factor. -/
theorem exists_eq_map_one_right {X : E ⊗̂ F →L[ℂ] E ⊗̂ F}
    (hX : ∀ d : F →L[ℂ] F, Commute (map 1 d) X) : ∃ a : E →L[ℂ] E, X = map a 1 := by
  obtain ⟨a, ha⟩ := exists_eq_map_one_left (T := (comm (E := E) (F := F)).conjStarAlgEquiv X)
    fun d ↦ by
      rw [← comm_conj_map]
      exact (hX d).map comm.conjStarAlgEquiv
  refine ⟨a, EquivLike.injective (comm (E := E) (F := F)).conjStarAlgEquiv ?_⟩
  rw [ha, comm_conj_map]

/-- If only scalars commute with `S`, then an operator that commutes with `1 ⊗ s` for all `s ∈ S`
acts in the first factor. Auxiliary to `module: strong-additivity-from-finite-index.main`. -/
theorem exists_eq_map_one_right_of_scalar {S : Set (F →L[ℂ] F)}
    (hS : ∀ T : F →L[ℂ] F, (∀ s ∈ S, Commute s T) → ∃ z : ℂ, T = z • 1)
    {X : E ⊗̂ F →L[ℂ] E ⊗̂ F} (hX : ∀ s ∈ S, Commute (map 1 s) X) :
    ∃ a : E →L[ℂ] E, X = map a 1 := by
  obtain ⟨a, ha⟩ := exists_eq_map_one_left_of_scalar hS
    (X := (comm (E := E) (F := F)).conjStarAlgEquiv X) fun s hs ↦ by
      rw [← comm_conj_map]
      exact (hX s hs).map comm.conjStarAlgEquiv
  refine ⟨a, EquivLike.injective (comm (E := E) (F := F)).conjStarAlgEquiv ?_⟩
  rw [ha, comm_conj_map]

omit [CompleteSpace E] [CompleteSpace F] in
/-- An operator that acts in the first factor only and in the second factor only is a scalar.
Auxiliary to `module: strong-additivity-from-finite-index.main`. -/
theorem exists_eq_smul_one_of_map_eq {a : E →L[ℂ] E} {b : F →L[ℂ] F}
    (h : map a (1 : F →L[ℂ] F) = map (1 : E →L[ℂ] E) b) :
    ∃ z : ℂ, map a (1 : F →L[ℂ] F) = z • 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, ext_tmul fun x y ↦ by simp [Subsingleton.elim x 0]⟩
  obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
  have hb : b = inner ℂ u (a u) • (1 : F →L[ℂ] F) := by
    refine ContinuousLinearMap.ext fun ζ ↦ _root_.ext_inner_left ℂ fun η ↦ ?_
    have := congr(inner ℂ (tmul u η) ($h (tmul u ζ)))
    rw [map_tmul, map_tmul, inner_tmul, inner_tmul, one_apply_eq_self, one_apply_eq_self,
      inner_self_eq_norm_sq_to_K, hu] at this
    simpa [inner_smul_right] using this.symm
  refine ⟨inner ℂ u (a u), ?_⟩
  rw [h, hb]
  exact ext_tmul fun x y ↦ by simp

end HilbertTensor

section Split

variable {H E F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- An operator whose image under a unitary conjugation commutes with that of a set commutes with
the bicommutant of the set. Auxiliary to `module: point-charge-trivial.main`. -/
theorem commute_conjStarAlgEquiv_of_mem_centralizer_centralizer (W : H ≃ₗᵢ[ℂ] E)
    {S : Set (H →L[ℂ] H)} {X : E →L[ℂ] E} (hX : ∀ s ∈ S, Commute X (W.conjStarAlgEquiv s))
    {y : H →L[ℂ] H} (hy : y ∈ S.centralizer.centralizer) : Commute X (W.conjStarAlgEquiv y) := by
  have h : W.conjStarAlgEquiv.symm X ∈ S.centralizer := fun s hs ↦ by
    have := (hX s hs).symm.map W.conjStarAlgEquiv.symm
    rwa [StarAlgEquiv.symm_apply_apply] at this
  have h' : Commute (W.conjStarAlgEquiv.symm X) y := hy _ h
  simpa only [StarAlgEquiv.apply_symm_apply] using h'.map W.conjStarAlgEquiv

variable {N₁ N₂ : VonNeumannAlgebra H} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-- A unitary that takes products of two algebras to tensor products takes the first algebra to the
first factor. Auxiliary to `module: point-charge-trivial.main`. -/
theorem conjStarAlgEquiv_eq_map_left
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b)
    {a : H →L[ℂ] H} (ha : a ∈ N₁) : W.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  simpa using hW a ha 1 (one_mem _)

/-- A unitary that takes products of two algebras to tensor products takes the second algebra to the
second factor. Auxiliary to `module: point-charge-trivial.main`. -/
theorem conjStarAlgEquiv_eq_map_right
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b)
    {b : H →L[ℂ] H} (hb : b ∈ N₂) : W.conjStarAlgEquiv b = HilbertTensor.map 1 b := by
  simpa using hW 1 (one_mem _) b hb

/-- The commutant of the first algebra, in the first factor, commutes with the algebra that both
generate. Auxiliary to `module: point-charge-trivial.main`. -/
theorem commute_map_left_of_mem
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b)
    {c : H →L[ℂ] H} (hc : ∀ a ∈ N₁, Commute a c) {y : H →L[ℂ] H}
    (hy : y ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H)).centralizer.centralizer) :
    Commute (HilbertTensor.map c 1) (W.conjStarAlgEquiv y) := by
  refine commute_conjStarAlgEquiv_of_mem_centralizer_centralizer W ?_ hy
  rintro s (hs | hs)
  · rw [conjStarAlgEquiv_eq_map_left hW hs, Commute, SemiconjBy, HilbertTensor.map_mul_map,
      HilbertTensor.map_mul_map, (hc s hs).eq]
  · rw [conjStarAlgEquiv_eq_map_right hW hs, Commute, SemiconjBy, HilbertTensor.map_mul_map,
      HilbertTensor.map_mul_map, mul_one, one_mul, mul_one, one_mul]

/-- The commutant of the second algebra, in the second factor, commutes with the algebra that both
generate. Auxiliary to `module: point-charge-trivial.main`. -/
theorem commute_map_right_of_mem
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b)
    {c : H →L[ℂ] H} (hc : ∀ b ∈ N₂, Commute b c) {y : H →L[ℂ] H}
    (hy : y ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H)).centralizer.centralizer) :
    Commute (HilbertTensor.map 1 c) (W.conjStarAlgEquiv y) := by
  refine commute_conjStarAlgEquiv_of_mem_centralizer_centralizer W ?_ hy
  rintro s (hs | hs)
  · rw [conjStarAlgEquiv_eq_map_left hW hs, Commute, SemiconjBy, HilbertTensor.map_mul_map,
      HilbertTensor.map_mul_map, mul_one, one_mul, mul_one, one_mul]
  · rw [conjStarAlgEquiv_eq_map_right hW hs, Commute, SemiconjBy, HilbertTensor.map_mul_map,
      HilbertTensor.map_mul_map, (hc s hs).eq]

end Split

end CftAnyons
