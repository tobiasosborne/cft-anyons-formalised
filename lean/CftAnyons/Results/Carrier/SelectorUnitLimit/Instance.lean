/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SelectorAssembly
public import CftAnyons.Results.Carrier.SelectorUnitLimit.Chart
public import CftAnyons.Results.Carrier.UnitClockCode

/-!
# The selector assembly for the unit-only code at one size

At a size `n ≥ 2`, with `δ = n⁻²`, `Z = 1 + (2n - 1) δ²` and any couplings `A₁, A₂ > 0`, the heat
bound of `module: selector-assembly` holds for the unit-only code of `module: unit-clock-code`
with the program `(Z / δ²) K` on the final branch words, and its comparison operator is
`D e^{-tK} D†` for the coherent idle embedding `D`.

This is a part of `module: selector-unit-limit`, steps ⟨1⟩1 and ⟨1⟩2.
-/

@[expose] public section

open ContinuousLinearMap NormedSpace Module
open scoped TensorProduct InnerProductSpace InnerProduct

namespace CftAnyons.UnitClock

/-- `module: selector-unit-limit`, steps ⟨1⟩1 and ⟨1⟩2: the heat bound of
`module: selector-assembly` for the unit-only code at one size `n ≥ 2`. -/
theorem traceNorm_heat_sub_le {n : ℕ} (hn : 2 ≤ n) (S : Type*) [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] (K : S →L[ℂ] S) (hK : IsSelfAdjoint K)
    (c₀ : ℝ) (hc₀ : -c₀ • (1 : S →L[ℂ] S) ≤ K) (A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (t : ℝ) (ht : 0 ≤ t) :
    let W := Fin n → ClockLetter Unit n
    let δ := ((n : ℝ) ^ 2)⁻¹
    let Z := 1 + (2 * n - 1 : ℝ) * δ ^ 2
    let C := clockSelector (F := fun _ : W ↦ S) (M := fun _ : MoveEdge Unit n ↦ S)
      δ (fun _ ↦ ContinuousLinearMap.id ℂ S) (fun _ ↦ ContinuousLinearMap.id ℂ S)
    let G := markHopping (F := fun _ : W ↦ S) (fun _ ↦ 1) (fun _ ↦ ContinuousLinearMap.id ℂ S)
    let κ := fun w : W ↦
      if ∃ (j : Fin n) (k : Fin (n - 1)), k.val + 2 = n ∧ w = clockPathWord () j (.branch k)
      then ((Z / δ ^ 2 : ℝ) : ℂ) • K else 0
    let B := blockDiag (F := fun _ : W ↦ S) κ
    let Ksel := A₁ • C + A₂ • (G - (2 * (1 - Z⁻¹)) • 1) + B
    let D := ∑ j : Fin n, (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) •
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : W ↦ S)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℂ (fun _ : W ↦ S) (clockPathWord () j .idle))
    let Λ := min 1 (δ ^ 2 * Real.sqrt 2 ^ 2 /
      (8 * (1 + Real.sqrt 2) ^ 2 * (2 * n - 1 : ℝ) ^ 2))
    let β₁ := 4 * A₂ + ‖B‖
    let Γ := A₁ * Λ
    let γ := 16 * A₂ / (Z * n ^ 2)
    let β₂ := ‖B‖ + 8 * β₁ ^ 2 / Γ
    let μ := A₂ * (((n : ℝ) ^ 2)⁻¹ - 2 * (1 - Z⁻¹)) - ‖B‖
    let ε := 8 * β₁ ^ 2 / Γ + 8 * β₂ ^ 2 / γ
    let η := 4 * β₁ / Γ + 4 * β₂ / γ + Real.sqrt (2 * (1 - Z ^ (-(1 / 2 : ℝ))))
    4 * β₁ < Γ → 4 * β₂ < γ →
    traceNorm (exp (-t • Ksel) - D ∘L exp (-t • K) ∘L D†) ≤
      ((finrank ℂ (PiLp 2 (fun _ : W ↦ S)) : ℝ) - finrank ℂ S) *
          Real.exp (-t * min (min (Γ - β₁) (γ - β₂)) μ) +
        (t * ε * Real.exp (t * (c₀ / 2 + ε)) + 2 * η * Real.exp (t * c₀ / 2)) *
          (LinearMap.trace ℂ S (exp (-(t / 2) • K) : S →L[ℂ] S)).re := by
  intro W δ Z C G κ B Ksel D Λ β₁ Γ γ β₂ μ ε η h4₁ h4₂
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have hn0 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ hn0
  obtain ⟨hh, hi, hz⟩ := scalar_input (n := n) S
  obtain ⟨c, hK4, hK5, -⟩ := exists_chart S hn δ hδ K (LinearIsometryEquiv.refl ℂ S)
  have hκsa (w : W) : IsSelfAdjoint (κ w) := by
    simp only [κ]
    split_ifs
    · exact (isSelfAdjoint_iff.mpr (Complex.conj_ofReal _)).smul hK
    · exact .zero _
  have hasm := Selector.traceNorm_heat_sub_le (Q := Unit) (F := fun _ : W ↦ S)
    (M := fun _ : MoveEdge Unit n ↦ S) δ (fun _ ↦ ContinuousLinearMap.id ℂ S)
    (fun _ ↦ ContinuousLinearMap.id ℂ S) (F₀ := fun _ ↦ ℂ) (M₀ := fun _ ↦ ℂ) (G₀ := fun _ ↦ ℂ)
    hn hδ hδ' (fun _ ↦ LinearIsometry.id) (fun _ ↦ LinearIsometry.id) (n - 1) le_rfl
    (fun _ ↦ ⊤) (fun _ ↦ c) (Real.sqrt 2) (by positivity) (fun _ ↦ hi) () 1 1 (by simp) rfl
    hz (fun q hq ↦ (hq rfl).elim) (fun _ ↦ 1) (fun _ ↦ by simp)
    (fun _ ↦ ContinuousLinearMap.id ℂ S) hh 1 (by simp) (fun e j he v ↦ hK4 e j he v)
    κ hκsa (fun _ ↦ K) hK5 A₁ A₂ hA₁ hA₂ c₀ t ht
  have hnm : ((n : ℝ) + ((n - 1 : ℕ) : ℝ)) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hnm] at hasm
  set J := (⨅ _ : Fin (n - 1), (⊤ : Submodule ℂ S)).subtypeL
  have hJJ : J ∘L J† = 1 := by
    ext1 x
    simp only [J, Submodule.adjoint_subtypeL, comp_apply, one_apply_eq_self]
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  have h1 (X : S →L[ℂ] S) : J ∘L J† ∘L X = X := by
    rw [← comp_assoc, hJJ]; exact one_mul X
  have h2 : K ∘L J ∘L J† = K := by rw [hJJ]; exact mul_one K
  have hK₀ : (n : ℂ)⁻¹ • ∑ _j : Fin n, J ∘L J† ∘L K ∘L J ∘L J† = K := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hκl : -c₀ • (J ∘L J†) ≤ (n : ℂ)⁻¹ • ∑ _j : Fin n, J ∘L J† ∘L K ∘L J ∘L J† := by
    rw [hK₀, hJJ]; exact hc₀
  have h := hasm h4₁ h4₂ hκl
  beta_reduce at h
  rw [hK₀] at h
  have hκ₁ (j : Fin n) (k : Fin (n - 1)) (hk : k.val + 2 = n) :
      κ (clockPathWord () j (.branch k)) =
        (((1 + (2 * n - 1 : ℝ) * δ ^ 2) / δ ^ 2 : ℝ) : ℂ) • K := by
    simp only [κ]
    split_ifs with hP
    · rfl
    · exact absurd ⟨j, k, hk, rfl⟩ hP
  have hκ₀ (w : W) (hw : ∀ (j : Fin n) (k : Fin (n - 1)), k.val + 2 = n →
      w ≠ clockPathWord () j (.branch k)) : κ w = 0 := by
    simp only [κ]
    split_ifs with hP
    · obtain ⟨j, k, hk, rfl⟩ := hP
      exact absurd rfl (hw j k hk)
    · rfl
  have hcmp : _ = _ := comparison_eq hn hδ K c hK4 κ hκ₁ hκ₀ hK5 t
  have hfin : finrank ℂ ↥(⨅ _ : Fin (n - 1), (⊤ : Submodule ℂ S)) = finrank ℂ S := by
    rw [iInf_top, finrank_top]
  rw [hcmp, hfin, sub_self, sub_zero] at h
  exact h

end CftAnyons.UnitClock
