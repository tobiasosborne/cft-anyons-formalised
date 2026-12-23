/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.LinkInteraction
import CftAnyons.Results.Limits.LinkInteraction.Free
import CftAnyons.Results.Limits.LinkInteraction.Weyl

/-!
# Links on a ring in rotated coordinates

On a ring the register of the edge from `j` to `j + 1` belongs to the site `j`, and its index word
is read from `j` on. In these coordinates the interaction of spins and links for a
translation-invariant energy is the same at every site.
-/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

noncomputable section

variable {n d : ℕ} [NeZero n]

/-! ### Rotated coordinates -/

/-- The register of the edge from `j` to `j + 1` is given to the site `j`, with its index word read
from `j` on. -/
private def ringEquiv (n d : ℕ) :
    (ZMod n → Fin d) × (ZMod n → LinkLabel (ZMod n) d) ≃ (ZMod n → LinkLetter n d) where
  toFun x j := (x.1 j, (fun i ↦ (x.2 j).1 (i + j), (x.2 j).2))
  invFun y := (fun j ↦ (y j).1, fun j ↦ (fun i ↦ (y j).2.1 (i - j), (y j).2.2))
  left_inv x := by simp
  right_inv y := by simp

/-- A monomial operator in other coordinates. -/
private theorem conj_monomialOp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) {f : ι → ι} {c : ι → ℂ} {f' : κ → κ} {c' : κ → ℂ}
    (hf : ∀ x, e (f x) = f' (e x)) (hc : ∀ x, c x = c' (e x)) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).conjStarAlgEquiv (monomialOp f c) =
      monomialOp f' c' := by
  refine clm_ext_single fun y ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← EuclideanSpace.piLpCongrLeft_single,
    LinearIsometryEquiv.symm_apply_apply, monomialOp_single, map_smul,
    EuclideanSpace.piLpCongrLeft_single, EuclideanSpace.piLpCongrLeft_single, monomialOp_single,
    hf, hc]

/-- A move on the links of the ring in rotated coordinates. -/
private theorem conj_linkMove (hn : 2 ≤ n) (v : ZMod n) (h : ZMod n → Fin d × Fin d) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ringEquiv n d)).conjStarAlgEquiv
      (linkMove (fun i : ZMod n ↦ i) (fun i ↦ i + 1) v h) =
        linkRingMove n d v fun i ↦ h (i + v) := by
  refine conj_monomialOp _ (fun x ↦ funext fun u ↦ ?_) fun x ↦ ?_
  · have h2 : v - 1 ≠ v := by
      have : Fact (1 < n) := ⟨hn⟩
      simp
    by_cases h1 : u = v - 1
    · subst h1
      simp only [ringEquiv, h2, Equiv.coe_fn_mk, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_false, sub_add_cancel, ite_true]
      refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) rfl)
      change (x.2 (v - 1)).1 (i + (v - 1)) - h (i + (v - 1)) =
        (x.2 (v - 1)).1 (i + (v - 1)) - h (i - 1 + v)
      rw [show i - 1 + v = i + (v - 1) by ring]
    · have h3 : u + 1 ≠ v := fun h ↦ h1 (eq_sub_of_add_eq h)
      by_cases h2 : u = v
      · subst h2
        simp [ringEquiv, h1, h3, Prod.ext_iff, funext_iff]
      · simp [ringEquiv, h1, h2, h3]
  · simp [ringEquiv]

/-! ### The Weyl coefficients of a translation-invariant operator -/

/-- The Weyl coefficients of a translation-invariant operator are the same for a rotated index
word. -/
private theorem weylCoeff_rotate {K sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hsh : IsBinShift (spinWordBasis n d) sh) (hKsh : sh ∘L K = K ∘L sh)
    (h : ZMod n → Fin d × Fin d) (v : ZMod n) :
    weylCoeff K (fun i ↦ h (i + v)) = weylCoeff K h := by
  have hS (w : ZMod n → Fin d) : sh (EuclideanSpace.single w 1) =
      EuclideanSpace.single (fun i ↦ w (i - 1)) 1 := by simpa using hsh w
  have h1 (h : ZMod n → Fin d × Fin d) : weylCoeff K (fun i ↦ h (i - 1)) = weylCoeff K h := by
    have h2 : sh * weylWord h = weylWord (fun i ↦ h (i - 1)) * sh := by
      refine clm_ext_single fun x ↦ ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, weylWord_single, map_smul, hS, hS, weylWord_single]
      congr 1
      exact (Equiv.prod_comp (Equiv.subRight (1 : ZMod n)) fun v ↦ weylPhase (h v) (x v)).symm
    have h3 : adjoint sh * sh = 1 := hsh.adjoint_comp
    have h4 : sh * adjoint sh = 1 := hsh.comp_adjoint
    have h5 : weylWord (fun i ↦ h (i - 1)) = sh * weylWord h * adjoint sh := by
      rw [h2, mul_assoc, h4, mul_one]
    have h6 : adjoint sh * K * sh = K := by
      rw [mul_assoc, show K * sh = sh * K from hKsh.symm, ← mul_assoc, h3, one_mul]
    rw [weylCoeff, weylCoeff, h5]
    congr 1
    have h7 : adjoint (sh * weylWord h * adjoint sh) ∘L K =
        sh * (adjoint (weylWord h) * (adjoint sh * K)) := by
      simp only [← star_eq_adjoint, star_mul, star_star, ← mul_def, mul_assoc]
    rw [h7, toLinearMap_mul, LinearMap.trace_mul_comm, ← toLinearMap_mul, mul_assoc, h6]
    rfl
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective v
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← h1 fun i ↦ h (i + (k + 1 : ℕ))]
    congr 1
    funext i
    congr 1
    push_cast
    ring

/-! ### The ring as a graph -/

/-- Every proper nonempty set of sites of a ring has an edge to its complement. -/
theorem cutSize_ring_pos {S : Finset (ZMod n)} (hS : S.Nonempty) (hS' : S ≠ Finset.univ) :
    0 < cutSize (fun i : ZMod n ↦ i) (fun i ↦ i + 1) S := by
  by_contra h
  have h1 (i : ZMod n) : i ∈ S ↔ i + 1 ∈ S := by
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 (not_lt.1 h))
    simpa using Finset.filter_eq_empty_iff.1 this (Finset.mem_univ i)
  obtain ⟨a, ha⟩ := hS
  have h2 (k : ℕ) : a + k ∈ S := by
    induction k with
    | zero => simpa using ha
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact (h1 _).1 ih
  refine hS' (Finset.eq_univ_iff_forall.2 fun b ↦ ?_)
  obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (b - a)
  have := h2 k
  rwa [hk, add_sub_cancel] at this

variable [NeZero d]

/-- In rotated coordinates the rescaled interaction of spins and links on the ring, for a
translation-invariant energy `K`, is the Hamiltonian of links on the ring, and the insertion of
empty links is the insertion of zero labels. -/
theorem exists_rotated_coordinates (hn : 2 ≤ n) {K sh : SpinWords n d →L[ℂ] SpinWords n d}
    (hsh : IsBinShift (spinWordBasis n d) sh) (hKsh : sh ∘L K = K ∘L sh) :
    ∃ Θ : LinkSpace (ZMod n) (ZMod n) d ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod n → LinkLetter n d),
      (∀ τ : ℝ, Θ.conjStarAlgEquiv (((τ⁻¹ ^ n : ℝ) : ℂ) • (linkCost (ZMod n) (ZMod n) d +
        (τ : ℂ) • linkInteraction (fun i : ZMod n ↦ i) (fun i ↦ i + 1) K)) = linkRing K τ) ∧
      (Θ : _ →L[ℂ] EuclideanSpace ℂ (ZMod n → LinkLetter n d)) ∘L
        linkInsert (ZMod n) (ZMod n) d = linkRingInsert n d := by
  refine ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ringEquiv n d), fun τ ↦ ?_, ?_⟩
  · rw [map_smul, map_add, map_smul, linkRing]
    refine congrArg _ (congrArg₂ _ ?_ (congrArg _ ?_))
    · refine conj_monomialOp _ (fun x ↦ rfl) fun x ↦ ?_
      congr 2
      refine Finset.filter_congr fun j _ ↦ not_congr ?_
      simp only [ringEquiv, Equiv.coe_fn_mk, Prod.ext_iff, funext_iff]
      refine and_congr_left fun _ ↦ ⟨fun h i ↦ h _, fun h i ↦ ?_⟩
      simpa using h (i - j)
    · rw [linkInteraction, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum]
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.arrowCongr (Equiv.subRight j) (Equiv.refl _)) _)
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have h1 : (Equiv.arrowCongr (Equiv.subRight j) (Equiv.refl (Fin d × Fin d))) h =
          fun i ↦ h (i + j) := by funext i; simp [Equiv.arrowCongr]
      have h2 := conj_linkMove (d := d) hn j h
      simp only [h1, weylCoeff_rotate hsh hKsh, ZMod.card]
      rw [map_add, map_smul, map_smul, ← star_eq_adjoint, map_star, h2, star_eq_adjoint]
  · refine clm_ext_single fun x ↦ ?_
    have h := (EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.constr_basis ℂ
      (fun x ↦ EuclideanSpace.single (fun j ↦ (x j, (0 : LinkLabel (ZMod n) d))) (1 : ℂ)) x
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    rw [ContinuousLinearMap.comp_apply, linkInsert_single]
    exact (EuclideanSpace.piLpCongrLeft_single _ _ _).trans h.symm

end

end CftAnyons
