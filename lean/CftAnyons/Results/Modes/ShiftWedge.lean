/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Modes.PlaneWaves
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.GroupTheory.Perm.Fin

/-! # The twisted shift on exterior powers -/

@[expose] public section

open scoped BigOperators Matrix Real
open Complex exteriorPower Set.powersetCard

namespace CftAnyons.Modes

local notation "sites" => fun n : ℕ ↦
  OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin n) ℂ)
local notation "rotateSet(" J ")" => Set.powersetCard.map _ (Equiv.toEmbedding (finRotate _)) J

private theorem rotate_last {n : ℕ} [NeZero n] : finRotate n (-1) = 0 := by
  rw [finRotate_apply, neg_add_cancel]

private theorem le_last_site {n : ℕ} [NeZero n] (i : Fin n) : i ≤ -1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← Fin.neg_last k, neg_neg]
  exact Fin.le_last i

private theorem val_rotate_of_ne_last {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ -1) :
    (finRotate n i : ℕ) = i + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  apply coe_finRotate_of_ne_last
  rwa [← Fin.neg_last k, neg_neg] at hi

private theorem rotate_lt_rotate {n : ℕ} [NeZero n] {i j : Fin n}
    (hi : i ≠ -1) (hj : j ≠ -1) (hij : i < j) : finRotate n i < finRotate n j := by
  simpa only [Fin.lt_def, val_rotate_of_ne_last hi, val_rotate_of_ne_last hj,
    Nat.add_lt_add_iff_right]
    using hij

private theorem twistedShift_site {n : ℕ} [NeZero n] (γ : ℂ) (i : Fin n) :
    (twistedShift n γ).toEuclideanLin (sites n i) =
      (if i = -1 then γ else 1) • sites n (finRotate n i) := by
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  ext x
  obtain ⟨y, rfl⟩ := (finRotate n).surjective x
  change (twistedShift n γ *ᵥ WithLp.ofLp (EuclideanSpace.single i 1)) (finRotate n y) =
    (if i = -1 then γ else 1) *
      WithLp.ofLp (EuclideanSpace.single (finRotate n i) 1) (finRotate n y)
  rw [twistedShift_mulVec_rotate]
  simp only [PiLp.ofLp_single, Pi.single_apply, Equiv.apply_eq_iff_eq]
  by_cases h : y = i
  · subst y
    rfl
  · simp only [ite_eq_right h, mul_zero]

-- Any increasing enumeration of the rotated image gives its exterior-basis order.
private theorem rotated_enumeration {n p : ℕ} [NeZero n]
    (J : Set.powersetCard (Fin n) p) (σ : Equiv.Perm (Fin p))
    (h : StrictMono (finRotate n ∘ ofFinEmbEquiv.symm J ∘ σ)) :
    (ofFinEmbEquiv.symm (rotateSet(J)) : Fin p → Fin n) =
      finRotate n ∘ ofFinEmbEquiv.symm J ∘ σ := by
  let e := OrderEmbedding.ofStrictMono _ h
  have he : ofFinEmbEquiv e = rotateSet(J) := by
    apply SetLike.ext
    intro x
    rw [mem_ofFinEmbEquiv_iff_mem_range, mem_map_iff_mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨ofFinEmbEquiv.symm J (σ i),
        (mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨σ i, rfl⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J y).mpr hy
      obtain ⟨k, rfl⟩ := σ.surjective i
      exact ⟨k, rfl⟩
  rw [← he, Equiv.symm_apply_apply]
  rfl

private theorem rotated_enumeration_mono {n p : ℕ} [NeZero n] [NeZero p]
    (e : Fin p ↪o Fin n) (he : e (-1) = -1) :
    StrictMono (finRotate n ∘ e ∘ (finRotate p).symm) := by
  intro i j hij
  have hj : j ≠ 0 := ne_of_gt (bot_le.trans_lt hij)
  have hprev (k : Fin p) (hk : k ≠ 0) : e ((finRotate p).symm k) ≠ -1 := by
    rw [← he]
    intro h
    apply hk
    simpa [rotate_last] using congrArg (finRotate p) (e.injective h)
  -- The seam image is first. The predecessors of the positive indices keep their order.
  by_cases hi : i = 0
  · subst i
    have hz : (finRotate p).symm 0 = -1 := (finRotate p).symm_apply_eq.mpr rotate_last.symm
    have hj0 : finRotate n (e ((finRotate p).symm j)) ≠ 0 := by
      rw [← (rotate_last (n := n))]
      exact fun h ↦ hprev j hj ((finRotate n).injective h)
    simpa only [Function.comp_apply, hz, he, rotate_last] using
      (Fin.pos_iff_ne_zero.mpr hj0)
  · apply rotate_lt_rotate (hprev i hi) (hprev j hj)
    apply e.strictMono
    rw [Fin.lt_def, coe_finRotate_symm_of_ne_zero hi, coe_finRotate_symm_of_ne_zero hj]
    have hi' := Fin.pos_iff_ne_zero.mpr hi
    omega

-- The rotated occupation consists of the successors, with the last site wrapping to zero.
private theorem coe_rotateSet {n p : ℕ} [NeZero n]
    (J : Set.powersetCard (Fin n) p) :
    (rotateSet(J)).val = if (-1 : Fin n) ∈ J.val then
      insert 0 ((J.val.erase (-1)).image (· + 1)) else J.val.image (· + 1) := by
  have hmap (S : Finset (Fin n)) :
      S.map (finRotate n).toEmbedding = S.image (· + 1) := by
    rw [Finset.map_eq_image]
    exact Finset.image_congr fun x _ ↦ finRotate_apply x
  rw [val_map, hmap]
  by_cases h : (-1 : Fin n) ∈ J.val
  · have hz : (-1 : Fin n) + 1 = 0 := neg_add_cancel 1
    rw [ite_eq_left h]
    calc
      _ = (insert (-1) (J.val.erase (-1))).image (· + 1) :=
        congrArg (Finset.image (fun x : Fin n ↦ x + 1)) (Finset.insert_erase h).symm
      _ = _ := by
        rw [Finset.image_insert]
        exact congrArg (fun x ↦ insert x ((J.val.erase (-1)).image (· + 1))) hz
  · rw [ite_eq_right h]

private theorem extMap_twistedShift_rotateSet (n p : ℕ) [NeZero n] (γ : ℂ)
    (J : Set.powersetCard (Fin n) p) :
    exteriorPower.map p (twistedShift n γ).toEuclideanLin ((sites n).exteriorPower p J) =
      if (-1 : Fin n) ∈ J.val then
        ((-1 : ℂ) ^ (p - 1) * γ) • (sites n).exteriorPower p (rotateSet(J))
      else (sites n).exteriorPower p (rotateSet(J)) := by
  let e : Fin p ↪o Fin n := ofFinEmbEquiv.symm J
  let v : Fin p → EuclideanSpace ℂ (Fin n) := fun i ↦ sites n (finRotate n (e i))
  have he (i : Fin p) : e i ∈ J := (mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨i, rfl⟩
  rw [basis_apply, ιMulti_family, map_apply_ιMulti]
  change ιMulti ℂ p (fun i ↦ (twistedShift n γ).toEuclideanLin (sites n (e i))) = _
  simp only [twistedShift_site]
  change ιMulti ℂ p (fun i ↦ (if e i = -1 then γ else 1) • v i) = _
  rw [AlternatingMap.map_smul_univ]
  by_cases h : (-1 : Fin n) ∈ J.val
  · obtain ⟨i, hi⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J (-1)).mpr (mem_coe_iff.mp h)
    let _ : NeZero p := i.neZero
    have hlast : e (-1) = -1 :=
      le_antisymm (le_last_site _) (hi ▸ e.monotone (le_last_site i))
    have hprod : (∏ k : Fin p, if e k = -1 then γ else 1) = γ := by
      simp only [← hlast, e.injective.eq_iff]
      exact Fintype.prod_ite_eq' _ _
    have hen := rotated_enumeration J (finRotate p).symm (rotated_enumeration_mono e hlast)
    rw [ite_eq_left h, hprod, basis_apply, ιMulti_family, hen]
    change γ • ιMulti ℂ p v = ((-1 : ℂ) ^ (p - 1) * γ) •
      ιMulti ℂ p (v ∘ (finRotate p).symm)
    rw [AlternatingMap.map_perm]
    change _ = _ • (Equiv.Perm.sign ((finRotate p)⁻¹) • _)
    rw [Equiv.Perm.sign_inv, sign_finRotate, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    rw [smul_smul, mul_right_comm, ← mul_pow]
    simp
  · have hne (i : Fin p) : e i ≠ -1 := fun hi ↦ h (mem_coe_iff.mpr (hi ▸ he i))
    have hen := rotated_enumeration J 1 (by
      intro i k hik
      exact rotate_lt_rotate (hne i) (hne k) (e.strictMono hik))
    rw [ite_eq_right h, basis_apply, ιMulti_family, hen]
    simp only [hne, ite_false, Finset.prod_const_one, one_smul]
    rfl

/-- The shift moves every site of an occupation wedge up by one. If the last site `-1 : Fin n`
is empty, the occupation `J` becomes `J + 1`. If it is occupied, its particle wraps to site `0`
and comes to the front, so `J` becomes `{0} ∪ ((J \ {n - 1}) + 1)` with the factor
`(-1) ^ (p - 1) * γ`. The set `J'` is determined by its elements, and that it has `p` elements is
part of the claim. `module: shift-wedge.wedge_shift` -/
theorem extMap_twistedShift_wedge (n p : ℕ) [NeZero n] (γ : ℂ)
    (J : Set.powersetCard (Fin n) p) :
    ((-1 : Fin n) ∉ J → ∃ J' : Set.powersetCard (Fin n) p,
      (J' : Finset (Fin n)) = (J : Finset (Fin n)).image (· + 1) ∧
      exteriorPower.map p (twistedShift n γ).toEuclideanLin
          ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) =
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J') ∧
    ((-1 : Fin n) ∈ J → ∃ J' : Set.powersetCard (Fin n) p,
      (J' : Finset (Fin n)) = {0} ∪ ((J : Finset (Fin n)) \ {-1}).image (· + 1) ∧
      exteriorPower.map p (twistedShift n γ).toEuclideanLin
          ((EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J) =
        ((-1) ^ (p - 1) * γ) •
          (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.exteriorPower p J') := by
  refine ⟨fun h ↦ ⟨rotateSet(J), ?_, ?_⟩, fun h ↦ ⟨rotateSet(J), ?_, ?_⟩⟩
  · exact (coe_rotateSet J).trans (ite_eq_right h)
  · exact (extMap_twistedShift_rotateSet n p γ J).trans (ite_eq_right h)
  · rw [Finset.sdiff_singleton_eq_erase, ← Finset.insert_eq]
    exact (coe_rotateSet J).trans (ite_eq_left h)
  · exact (extMap_twistedShift_rotateSet n p γ J).trans (ite_eq_left h)

/-- The exterior power in top degree acts everywhere by the signed seam weight.
`module: shift-wedge.wedge_shift` -/
theorem extMap_twistedShift_top (n : ℕ) [NeZero n] (γ : ℂ)
    (ω : ⋀[ℂ]^n (EuclideanSpace ℂ (Fin n))) :
    exteriorPower.map n (twistedShift n γ).toEuclideanLin ω =
      ((-1 : ℂ) ^ (n - 1) * γ) • ω := by
  have hfull (J : Set.powersetCard (Fin n) n) : J.val = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp)
  have hmap : exteriorPower.map n (twistedShift n γ).toEuclideanLin =
      ((-1 : ℂ) ^ (n - 1) * γ) • LinearMap.id := by
    apply ((sites n).exteriorPower n).ext
    intro J
    have hmem : (-1 : Fin n) ∈ J.val := by rw [hfull]; exact Finset.mem_univ _
    have hrot : rotateSet(J) = J := Subtype.ext ((hfull _).trans (hfull J).symm)
    rw [extMap_twistedShift_rotateSet, ite_eq_left hmem, hrot]
    rfl
  rw [hmap]
  rfl

/-- A wedge of plane waves with a common twist has the product of their one-particle eigenvalues.
`module: shift-wedge.wedge_eigen` -/
theorem extMap_twistedShift_planeWave (n p : ℕ) [NeZero n] (j : ℝ) (q : Fin p → ℝ)
    (hq : ∀ i, ∃ k : ℤ, q i = j + k) :
    exteriorPower.map p (twistedShift n (Complex.exp (-2 * π * I * j))).toEuclideanLin
        (ιMulti ℂ p (fun i ↦ planeWaveVec n (q i))) =
      Complex.exp (-2 * π * I * (∑ i, q i) / n) • ιMulti ℂ p (fun i ↦ planeWaveVec n (q i)) := by
  have hseam (i : Fin p) : Complex.exp (-2 * π * I * q i) = Complex.exp (-2 * π * I * j) := by
    obtain ⟨k, hk⟩ := hq i
    rw [hk, show (-2 * π * I * (j + k : ℝ) : ℂ) =
      -2 * π * I * j + (↑(-k) : ℂ) * (2 * π * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [map_apply_ιMulti]
  have hv (i : Fin p) :
      (twistedShift n (Complex.exp (-2 * π * I * j))).toEuclideanLin (planeWaveVec n (q i)) =
        Complex.exp (-2 * π * I * q i / n) • planeWaveVec n (q i) := by
    rw [← hseam i, twistedShift_toEuclideanLin_planeWave]
  change ιMulti ℂ p (fun i ↦
    (twistedShift n (Complex.exp (-2 * π * I * j))).toEuclideanLin (planeWaveVec n (q i))) = _
  simp only [hv, AlternatingMap.map_smul_univ]
  congr 1
  rw [← exp_sum]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]

end CftAnyons.Modes
