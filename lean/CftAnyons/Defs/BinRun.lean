/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.ForMathlib.RunWord
import CftAnyons.ForMathlib.HilbertBasisEmbedding

/-! # Operators on the spin words of a run of bins

An operator on the spin words of a ring that is supported on a run of `r` bins is an operator on the
words of `r` letters, applied to the letters of the run. The run may pass the seam. -/

@[expose] public section

open scoped InnerProductSpace InnerProduct
open ContinuousLinearMap ZMod

namespace CftAnyons

variable {m r b : ℕ} [NeZero m] (h : r + b = m) (j : ZMod m)

/-- A position lies on the run exactly when it is one of its `r` positions. `db: cyclic-arc` -/
theorem runEquiv_mem_cyclicArc (x : Fin r ⊕ Fin b) :
    runEquiv h j x ∈ cyclicArc m r j ↔ ∃ y, x = .inl y := by
  rw [mem_cyclicArc]
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq⟩, (runEquiv h j).injective (e.symm.trans (runEquiv_inl h j ⟨q, hq⟩).symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.isLt, (runEquiv_inl h j y).symm⟩

/-- A run longer than the ring is the whole ring. `db: cyclic-arc` -/
theorem cyclicArc_min (k : ℕ) : cyclicArc m (min k m) j = cyclicArc m k j := by
  ext i
  rw [mem_cyclicArc, mem_cyclicArc]
  refine ⟨fun ⟨q, hq, e⟩ ↦ ⟨q, hq.trans_le (min_le_left _ _), e⟩, fun ⟨q, hq, e⟩ ↦ ⟨q % m, ?_, ?_⟩⟩
  · exact lt_min ((Nat.mod_le q m).trans_lt hq) (Nat.mod_lt q (NeZero.pos m))
  · rw [ZMod.natCast_mod, e]

/-- The matrix elements of an operator supported on a run, in words cut along the run. -/
private theorem inner_runWord {d : ℕ} {O : SpinWords m d →L[ℂ] SpinWords m d}
    (hO : IsBinSupportedOn (spinWordBasis m d) (cyclicArc m r j : Set (ZMod m)) O)
    (e₀ : Fin b → Fin d) (u u' : Fin r → Fin d) (e e' : Fin b → Fin d) :
    ⟪spinWordBasis m d (runWord h j u' e'), O (spinWordBasis m d (runWord h j u e))⟫_ℂ =
      if e' = e then ⟪spinWordBasis m d (runWord h j u' e₀),
        O (spinWordBasis m d (runWord h j u e₀))⟫_ℂ else 0 := by
  classical
  obtain ⟨f, hf⟩ := hO
  have hoff (u u' : Fin r → Fin d) (e e' : Fin b → Fin d) : (∀ i ∉ (cyclicArc m r j : Set (ZMod m)),
      runWord h j u' e' i = runWord h j u e i) ↔ e' = e := by
    refine ⟨fun hi ↦ funext fun y ↦ ?_, ?_⟩
    · rw [← runWord_inr h j u' e', ← runWord_inr h j u e]
      refine hi _ fun hy ↦ ?_
      obtain ⟨z, hz⟩ := (runEquiv_mem_cyclicArc h j _).1 (Finset.mem_coe.1 hy)
      cases hz
    · rintro rfl i hi
      obtain ⟨x | y, rfl⟩ := (runEquiv h j).surjective i
      · exact absurd (Finset.mem_coe.2 ((runEquiv_mem_cyclicArc h j _).2 ⟨x, rfl⟩)) hi
      · rw [runWord_inr, runWord_inr]
  have hon (u : Fin r → Fin d) (e e' : Fin b → Fin d) :
      (fun i : (cyclicArc m r j : Set (ZMod m)) ↦ runWord h j u e i) =
      fun i : (cyclicArc m r j : Set (ZMod m)) ↦ runWord h j u e' i := by
    funext ⟨i, hi⟩
    obtain ⟨x, rfl⟩ := (runEquiv h j).surjective i
    obtain ⟨y, rfl⟩ := (runEquiv_mem_cyclicArc h j _).1 (Finset.mem_coe.1 hi)
    exact (runWord_inl h j u e y).trans (runWord_inl h j u e' y).symm
  have h₀ := hf (runWord h j u' e₀) (runWord h j u e₀)
  rw [ite_eq_left ((hoff u u' e₀ e₀).2 rfl), hon u' e₀ e', hon u e₀ e] at h₀
  rw [h₀]
  exact (hf _ _).trans (by simp only [hoff])

/-- An operator supported on a run of `r` bins is an operator on the words of `r` letters of no
larger norm, applied to the letters of the run. The adjoint corresponds to the adjoint and a unitary
to a unitary. `db: bin-support` -/
theorem IsBinSupportedOn.exists_run_operator {d : ℕ} [NeZero d]
    {O : SpinWords m d →L[ℂ] SpinWords m d}
    (hO : IsBinSupportedOn (spinWordBasis m d) (cyclicArc m r j : Set (ZMod m)) O) :
    ∃ A : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d),
      ‖A‖ ≤ ‖O‖ ∧ (O ∈ unitary (SpinWords m d →L[ℂ] SpinWords m d) → A ∈ unitary _) ∧
      ∀ u e, O (spinWordBasis m d (runWord h j u e)) =
          ∑ u', A (EuclideanSpace.single u 1) u' • spinWordBasis m d (runWord h j u' e) ∧
        (O†) (spinWordBasis m d (runWord h j u e)) =
          ∑ u', (A†) (EuclideanSpace.single u 1) u' • spinWordBasis m d (runWord h j u' e) := by
  classical
  let e₀ : Fin b → Fin d := 0
  let a := (EuclideanSpace.basisFun (Fin r → Fin d) ℂ).toHilbertBasis
  have ha (u) : a u = EuclideanSpace.single u 1 := by simp [a]
  have hJ (e : Fin b → Fin d) : ∃ J : EuclideanSpace ℂ (Fin r → Fin d) →ₗᵢ[ℂ] SpinWords m d,
      ∀ u, J (a u) = spinWordBasis m d (runWord h j u e) := by
    obtain ⟨J, hJ, -⟩ := a.exists_isometry_of_embedding (spinWordBasis m d)
      ⟨fun u ↦ runWord h j u e, fun u u' hu ↦ ((runWord_inj h j).1 hu).1⟩
    exact ⟨J, hJ⟩
  choose J hJ using hJ
  let V (e) := (J e).toContinuousLinearMap
  have hVV (e) : (V e)† ∘L V e = 1 := (J e).adjoint_comp_self
  have expand (B : EuclideanSpace ℂ (Fin r → Fin d) →L[ℂ] EuclideanSpace ℂ (Fin r → Fin d)) (u e) :
      V e (B (a u)) =
        ∑ u', B (EuclideanSpace.single u 1) u' • spinWordBasis m d (runWord h j u' e) := by
    rw [ha]
    conv_lhs => rw [← a.hasSum_repr (B _) |>.tsum_eq, tsum_fintype, map_sum]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    rw [map_smul, a.repr_apply_apply, ha]
    refine congrArg₂ (· • ·) (by simp [EuclideanSpace.inner_single_left]) ?_
    rw [← ha]
    exact hJ e u'
  -- the operator on the run does not depend on the letters off the run
  have key {P : SpinWords m d →L[ℂ] SpinWords m d}
      (hP : IsBinSupportedOn (spinWordBasis m d) (cyclicArc m r j : Set (ZMod m)) P) (e) :
      P ∘L V e = V e ∘L ((V e₀)† ∘L P ∘L V e₀) := by
    refine wordBasis_ext (b := a) fun u ↦ ?_
    apply (spinWordBasis m d).repr.injective
    ext y
    obtain ⟨u', e', rfl⟩ := runWord_surjective h j y
    rw [(spinWordBasis m d).repr_apply_apply, (spinWordBasis m d).repr_apply_apply]
    have hA : ⟪a u', ((V e₀)† ∘L P ∘L V e₀) (a u)⟫_ℂ = ⟪spinWordBasis m d (runWord h j u' e₀),
        P (spinWordBasis m d (runWord h j u e₀))⟫_ℂ := by
      rw [← hJ, ← hJ]
      exact adjoint_inner_right (V e₀) _ _
    refine ((congrArg (fun x ↦ ⟪_, P x⟫_ℂ) (hJ e u)).trans
      (inner_runWord h j hP e₀ u u' e e')).trans ?_
    rw [← hA]
    by_cases he : e' = e
    · subst he
      rw [ite_eq_left rfl, ← hJ e' u']
      exact ((J e').inner_map_map _ _).symm
    · rw [ite_eq_right he]
      refine Eq.symm ((congrArg (⟪_, ·⟫_ℂ) (expand ((V e₀)† ∘L P ∘L V e₀) u e)).trans ?_)
      simp only [inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [(spinWordBasis m d).orthonormal.2 fun hw ↦ he ((runWord_inj h j).1 hw).2, mul_zero]
  let A := (V e₀)† ∘L O ∘L V e₀
  have hA : A† = (V e₀)† ∘L O† ∘L V e₀ := by
    simp only [A, adjoint_comp, adjoint_adjoint]
    rfl
  refine ⟨A, ?_, fun hu ↦ ?_, fun u e ↦ ⟨?_, ?_⟩⟩
  · have hn := (J e₀).norm_toContinuousLinearMap_le
    have hn' : ‖(V e₀)†‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
    calc _ ≤ ‖(V e₀)†‖ * (‖O‖ * ‖V e₀‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 1 * (‖O‖ * 1) := by gcongr
      _ = ‖O‖ := by ring
  · have h₁ := key hO e₀
    have h₂ := key hO.adjoint e₀
    rw [← hA] at h₂
    change O ∘L V e₀ = V e₀ ∘L A at h₁
    have cancel (B) (hB : V e₀ ∘L B = V e₀) : B = 1 := by
      calc B = ((V e₀)† ∘L V e₀) ∘L B := by rw [hVV]; rfl
        _ = (V e₀)† ∘L (V e₀ ∘L B) := rfl
        _ = 1 := by rw [hB, hVV]
    refine Unitary.mem_iff.2 ⟨cancel _ ?_, cancel _ ?_⟩
    · calc V e₀ ∘L (A† ∘L A) = (V e₀ ∘L A†) ∘L A := rfl
        _ = O† ∘L (V e₀ ∘L A) := by rw [← h₂]; rfl
        _ = (O† ∘L O) ∘L V e₀ := by rw [← h₁]; rfl
        _ = V e₀ := by rw [show O† ∘L O = 1 from Unitary.star_mul_self_of_mem hu]; rfl
    · calc V e₀ ∘L (A ∘L A†) = (V e₀ ∘L A) ∘L A† := rfl
        _ = O ∘L (V e₀ ∘L A†) := by rw [← h₁]; rfl
        _ = (O ∘L O†) ∘L V e₀ := by rw [← h₂]; rfl
        _ = V e₀ := by rw [show O ∘L O† = 1 from Unitary.mul_star_self_of_mem hu]; rfl
  · rw [← hJ, ← expand]
    exact DFunLike.congr_fun (key hO e) (a u)
  · rw [← hJ, ← expand, hA]
    exact DFunLike.congr_fun (key hO.adjoint e) (a u)

end CftAnyons
