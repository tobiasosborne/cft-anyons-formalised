/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ExponentialMap
public import CftAnyons.Defs.HilbertTensorPow
public import Mathlib.Data.ZMod.Basic
import CftAnyons.ForMathlib.FinRotatePow
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Matrix units of one bin in the exponential algebra of its projection

In the word basis from the exponential law, the matrix units of the bin `i` commute with every
operator that commutes with the exponential algebra of the projection of the bin.
-/

@[expose] public section

open Set InnerProductSpace
open scoped InnerProductSpace

namespace CftAnyons

open HilbertTensorPow (ptmul place)

variable {K E H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : K → H} {P : K →L[ℂ] K}
  {j : K → E}

/-- A closed condition that is linear, up to a ring homomorphism on the scalars, holds everywhere if
it holds on a set with dense span. -/
private theorem commute_of_dense {M 𝓑 : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedRing 𝓑] [NormedAlgebra ℂ 𝓑] {σ : ℂ →+* ℂ} (g : M →SL[σ] 𝓑) {a : 𝓑} {D : Set M}
    (hD : Dense (Submodule.span ℂ D : Set M)) (h : ∀ x ∈ D, Commute a (g x)) (x : M) :
    Commute a (g x) := by
  refine hD.induction (P := fun x ↦ Commute a (g x)) (fun y hy ↦ ?_)
    (isClosed_eq (by fun_prop) (by fun_prop)) x
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => simpa using hy.add_right hz
  | smul c y _ hy => simpa using hy.smul_right (σ c)

variable {n : ℕ} {V : HilbertTensorPow E n ≃ₗᵢ[ℂ] H} {v : Fin n → unitary (K →L[ℂ] K)}
  {Q : Fin n → K →L[ℂ] K}

/-- The rank-one operator of two exponential vectors in one slot is a generator of the exponential
algebra of the projection of the slot. -/
private theorem place_mem_expAlgebra (hP : IsStarProjection P)
    (hin : ∀ f g, P f = f → P g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hQ : ∀ i, Q i = (v i : K →L[ℂ] K) * P * star (v i : K →L[ℂ] K)) (hsum : ∑ i, Q i = 1)
    (hV : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      V (ptmul fun i ↦ j (f i)) = e (∑ i, (v i : K →L[ℂ] K) (f i)))
    (i : Fin n) {f g : K} (hf : P f = f) (hg : P g = g) :
    V.conjStarAlgEquiv (place i (rankOne ℂ (j f) (j g))) ∈ expAlgebra e (Q i) := by
  have hPP (h : K) : P (P h) = P h := congr($(hP.isIdempotentElem.eq) h)
  have hvv (h : K) : star (v i : K →L[ℂ] K) ((v i : K →L[ℂ] K) h) = h :=
    congr($(Unitary.star_mul_self (v i)).val h)
  have hfix {h : K} (hh : P h = h) : Q i ((v i : K →L[ℂ] K) h) = (v i : K →L[ℂ] K) h := by
    simp [hQ, hvv, hh]
  refine (StarSubalgebra.coe_centralizer_centralizer ℂ _).ge
    (subset_centralizer_centralizer (Or.inl ⟨(v i : K →L[ℂ] K) f, (v i : K →L[ℂ] K) g,
    hfix hf, hfix hg, fun h ↦ ?_⟩))
  -- The components of `h` in the slots.
  let k (l : Fin n) : K := P (star (v l : K →L[ℂ] K) h)
  have hk (l : Fin n) : (v l : K →L[ℂ] K) (k l) = Q l h := by simp [hQ, k]
  have hh : V (ptmul fun l ↦ j (k l)) = e h := by
    rw [hV k fun _ ↦ hPP _]
    simp_rw [hk]
    rw [← sum_apply, hsum, one_apply_eq_self]
  have hg' : ⟪j g, j (k i)⟫_ℂ = Complex.exp ⟪(v i : K →L[ℂ] K) g, h⟫_ℂ := by
    rw [hin _ _ hg (hPP _),
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    congr 1
    conv_rhs => rw [← hg]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint) _ _).symm
  have hsum' : ∑ l, (v l : K →L[ℂ] K) (Function.update k i f l) =
      (v i : K →L[ℂ] K) f + (h - Q i h) := by
    have h₁ : ∑ l ∈ Finset.univ.erase i, Q l h = h - Q i h := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← sum_apply, hsum,
        one_apply_eq_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self, ← h₁]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl), hk]
  have hu : V (ptmul (Function.update (fun l ↦ j (k l)) i (j f))) =
      e ((v i : K →L[ℂ] K) f + (h - Q i h)) := by
    rw [← hsum', ← hV]
    · congr 2
      funext l
      rcases eq_or_ne l i with rfl | hl
      · simp
      · simp [hl]
    · intro l
      rcases eq_or_ne l i with rfl | hl
      · simpa using hf
      · simpa [hl] using hPP _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← hh, V.symm_apply_apply,
    HilbertTensorPow.place_ptmul, rankOne_apply, hg', HilbertTensorPow.ptmul_update_smul, map_smul,
    hu]

/-- An operator that commutes with the exponential algebra of the projection of one slot commutes
with all rank-one operators in this slot. -/
private theorem commute_place (hP : IsStarProjection P)
    (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E))
    (hin : ∀ f g, P f = f → P g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hQ : ∀ i, Q i = (v i : K →L[ℂ] K) * P * star (v i : K →L[ℂ] K)) (hsum : ∑ i, Q i = 1)
    (hV : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      V (ptmul fun i ↦ j (f i)) = e (∑ i, (v i : K →L[ℂ] K) (f i)))
    (i : Fin n) {a : H →L[ℂ] H} (ha : ∀ T ∈ expAlgebra e (Q i), Commute a T) (x y : E) :
    Commute a (V.conjStarAlgEquiv (place i (rankOne ℂ x y))) := by
  let Ψ : (E →L[ℂ] E) →⋆ₐ[ℂ] (H →L[ℂ] H) := V.conjStarAlgEquiv.toStarAlgHom.comp (place i)
  let Φ : (E →L[ℂ] E) →L[ℂ] H →L[ℂ] H := Ψ.toAlgHom.toLinearMap.mkContinuous 1 fun T ↦ by
    simpa using NonUnitalStarAlgHom.norm_apply_le Ψ T
  have hΦ (T : E →L[ℂ] E) : Φ T = V.conjStarAlgEquiv (place i T) := rfl
  let g₁ (y : E) : E →L[ℂ] H →L[ℂ] H := Φ.comp ((rankOne ℂ).flip y)
  let g₂ (x : E) : E →L⋆[ℂ] H →L[ℂ] H := Φ.comp (rankOne ℂ x)
  have h₁ (x y : E) : g₁ y x = Φ (rankOne ℂ x y) := rfl
  have h₂ (x y : E) : g₂ x y = Φ (rankOne ℂ x y) := rfl
  rw [← hΦ, ← h₁]
  refine commute_of_dense (g₁ y) hj ?_ x
  rintro _ ⟨f, hf, rfl⟩
  rw [h₁, ← h₂]
  refine commute_of_dense (g₂ (j f)) hj ?_ y
  rintro _ ⟨g, hg, rfl⟩
  rw [h₂, hΦ]
  exact ha _ (place_mem_expAlgebra hP hin hQ hsum hV i hf hg)

/-- The matrix units of one bin in the word basis are given by operators that commute with every
operator that commutes with the exponential algebra of the projection of the bin.
`module: ultralocal-code.exists` -/
theorem exists_matrixUnit [NeZero n] {β : Type*} [DecidableEq β] (hP : IsStarProjection P)
    (hj : Dense (Submodule.span ℂ (j '' {f | P f = f}) : Set E))
    (hin : ∀ f g, P f = f → P g = g → ⟪j f, j g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ)
    (hQ : ∀ i, Q i = (v i : K →L[ℂ] K) * P * star (v i : K →L[ℂ] K)) (hsum : ∑ i, Q i = 1)
    (hV : ∀ f : Fin n → K, (∀ i, P (f i) = f i) →
      V (ptmul fun i ↦ j (f i)) = e (∑ i, (v i : K →L[ℂ] K) (f i)))
    {ε : HilbertBasis β ℂ E} {b : HilbertBasis (ZMod n → β) ℂ H}
    (hb : ∀ w, b w = V (ptmul fun i ↦ ε (w (ZMod.finEquiv n i)))) (i : Fin n)
    {a : H →L[ℂ] H} (ha : ∀ T ∈ expAlgebra e (Q i), Commute a T) (x y : β) :
    ∃ T : H →L[ℂ] H, (∀ w, T (b w) = if w (ZMod.finEquiv n i) = y then
      b (Function.update w (ZMod.finEquiv n i) x) else 0) ∧ Commute a T := by
  refine ⟨_, fun w ↦ ?_, commute_place hP hj hin hQ hsum hV i ha (ε x) (ε y)⟩
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, hb, V.symm_apply_apply,
    HilbertTensorPow.place_ptmul, rankOne_apply, HilbertTensorPow.ptmul_update_smul, map_smul,
    orthonormal_iff_ite.1 ε.orthonormal, hb]
  rcases eq_or_ne (w (ZMod.finEquiv n i)) y with h | h
  · rw [ite_eq_left h.symm, ite_eq_left h, one_smul]
    congr 2
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · simp [hl]
  · rw [ite_eq_right h.symm, ite_eq_right h, zero_smul]

end CftAnyons
