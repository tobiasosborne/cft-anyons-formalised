/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalMobiusNet
public import CftAnyons.Defs.DiffeomorphismCovariantNet
public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.ForMathlib.TensorSlices
import CftAnyons.ForMathlib.UnitaryConjugation
import CftAnyons.Results.Nets.MobiusGenerators
import CftAnyons.Results.Nets.MobiusNetHaagDuality
import CftAnyons.Results.Nets.PointDilation
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.TwoArcGapIndex
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # A finite-dimensional space of charges at one point is trivial

An operator that commutes with the algebras of both sides of a point `p` of an arc may be seen as a
charge at `p`. If such charges form a finite-dimensional space, then the dilations at `p` act on it by
bounded maps, so the charge does not feel a translation of `p`, and it is not there.

In the coordinates of `module: point-dilation` let `S` be the space and `z t x` the absolute square of
`T t * x * star (T t) - x`. The finite index of two arcs gives an expectation `E` with
`c • z ≤ E z`, and the split property a state that the dilations preserve and that detects positive
operators. The dilations carry `z t x` to `z (t / 2 ^ k)` of a bounded sequence in `S`, which tends to
zero. So `z t x = 0`. -/

@[expose] public section

open Filter Set Topology

namespace CftAnyons

open scoped HilbertTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Positive operators and expectations -/

/-- A positive operator of norm at most `C` is small on a vector if its expectation is. -/
private theorem norm_apply_sq_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {X : K →L[ℂ] K} (hX : 0 ≤ X) {C : ℝ} (hC : ‖X‖ ≤ C) (v : K) :
    ‖X v‖ ^ 2 ≤ C * RCLike.re (inner ℂ v (X v)) := by
  obtain ⟨S, hS, hSX⟩ : ∃ S : K →L[ℂ] K, IsSelfAdjoint S ∧ S * S = X :=
    ⟨CFC.sqrt X, (CFC.sqrt_nonneg X).isSelfAdjoint, CFC.sqrt_mul_sqrt_self X hX⟩
  have h₁ : ‖S‖ ^ 2 = ‖X‖ := by
    rw [← hSX, sq, ← CStarRing.norm_star_mul_self, hS.star_eq]
  have h₂ : RCLike.re (inner ℂ v (X v)) = ‖S v‖ ^ 2 := by
    rw [← hSX, ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq, inner_self_eq_norm_sq]
  calc ‖X v‖ ^ 2 = ‖S (S v)‖ ^ 2 := by rw [← hSX, ContinuousLinearMap.mul_apply]
    _ ≤ (‖S‖ * ‖S v‖) ^ 2 := by gcongr; exact S.le_opNorm _
    _ = ‖X‖ * ‖S v‖ ^ 2 := by rw [mul_pow, h₁]
    _ ≤ C * RCLike.re (inner ℂ v (X v)) := by rw [h₂]; gcongr

/-- An expectation does not increase the norm of a positive operator. -/
private theorem norm_expectation_le {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M)
    (h₀ : 0 ≤ x) : ‖E x‖ ≤ ‖x‖ := by
  have hcoe : algebraMap ℝ (H →L[ℂ] H) ‖x‖ = (‖x‖ : ℂ) • 1 := by
    rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have h1 : (‖x‖ : ℂ) • (1 : H →L[ℂ] H) ∈ M := M.smul_mem (one_mem M) _
  have hn : (-1 : ℂ) • x ∈ M := M.smul_mem hx _
  have h := hE.nonneg ((‖x‖ : ℂ) • 1 + (-1 : ℂ) • x) (add_mem h1 hn) (by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_nonneg, ← hcoe]
    exact h₀.isSelfAdjoint.le_algebraMap_norm_self)
  rw [hE.map_add _ h1 _ hn, hE.map_smul _ _ (one_mem M), hE.map_smul _ _ hx,
    hE.of_mem 1 (one_mem N), neg_one_smul, ← sub_eq_add_neg, sub_nonneg] at h
  refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (hE.nonneg x hx h₀) h).trans ?_
  rw [norm_smul, Complex.norm_real, norm_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

section Split

variable {N₁ N₂ : VonNeumannAlgebra H} {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-- The product vector of a vector that is cyclic for both commutants detects positive operators in
the algebra that `N₁` and `N₂` generate. -/
private theorem tendsto_apply_of_split
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b) {Ω : H}
    (h₁ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₁, Commute a T}))
    (h₂ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₂, Commute a T}))
    {y : ℕ → H →L[ℂ] H}
    (hy : ∀ k, y k ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H)).centralizer.centralizer) (h₀ : ∀ k, 0 ≤ y k)
    {C : ℝ} (hC : ∀ k, ‖y k‖ ≤ C)
    (hφ : Tendsto (fun k ↦ inner ℂ (HilbertTensor.tmul Ω Ω)
      (W.conjStarAlgEquiv (y k) (HilbertTensor.tmul Ω Ω))) atTop (𝓝 0)) (ξ : H) :
    Tendsto (fun k ↦ y k ξ) atTop (𝓝 0) := by
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let X (k : ℕ) := W.conjStarAlgEquiv (y k)
  have hXn (k : ℕ) : ‖X k‖ ≤ C := by
    refine le_trans (le_of_eq ?_) (hC k)
    exact StarAlgEquiv.norm_map W.conjStarAlgEquiv (y k)
  have hX₀ (k : ℕ) : 0 ≤ X k := map_nonneg W.conjStarAlgEquiv (h₀ k)
  -- on the product vector itself
  have hΩ : Tendsto (fun k ↦ X k (HilbertTensor.tmul Ω Ω)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun k ↦ ‖X k (HilbertTensor.tmul Ω Ω)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ norm_apply_sq_le (hX₀ k) (hXn k) _) ?_
      simpa using ((RCLike.continuous_re.tendsto _).comp hφ).const_mul C
    simpa using h.sqrt
  -- on the products of the two dense sets of vectors
  let D : Set (H ⊗̂ H) := image2 (fun ξ η ↦ HilbertTensor.tmul ξ η)
    ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₁, Commute a T})
    ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₂, Commute a T})
  have hD : Dense (Submodule.span ℂ D : Set (H ⊗̂ H)) := by
    have hcont : Continuous fun p : H × H ↦ HilbertTensor.tmul p.1 p.2 :=
      (HilbertTensor.tmul (E := H) (F := H)).continuous₂
    refine HilbertTensor.dense_span_tmul.of_closure.mono ?_ |>.of_closure
    sorry
  have hall (ζ : H ⊗̂ H) : Tendsto (fun k ↦ X k ζ) atTop (𝓝 ((0 : H ⊗̂ H →L[ℂ] H ⊗̂ H) ζ)) := by
    refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span hD hC₀
      (.of_forall fun k ↦ by rw [sub_zero]; exact hXn k) ?_ ζ
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hcomm (k : ℕ) : X k (HilbertTensor.tmul (a Ω) (b Ω)) =
        HilbertTensor.map a 1 (HilbertTensor.map 1 b (X k (HilbertTensor.tmul Ω Ω))) := by
      have e₁ := commute_map_left_of_mem hW ha (hy k)
      have e₂ := commute_map_right_of_mem hW hb (hy k)
      have := congr($((e₁.mul_left e₂).eq) (HilbertTensor.tmul Ω Ω))
      simpa using this.symm
    simp only [hcomm]
    have := ((HilbertTensor.map a (1 : H →L[ℂ] H)).continuous.comp
      (HilbertTensor.map (1 : H →L[ℂ] H) b).continuous).tendsto 0 |>.comp hΩ
    simpa using this
  have h := (W.symm.continuous.tendsto 0).comp (by simpa using hall (W ξ))
  refine (by simpa using h : Tendsto _ _ _).congr fun k ↦ ?_
  simp [X]

/-- The state of an invariant product vector does not change under conjugation by a unitary `B` that
acts on `N₁` trivially and on `N₂` like a unitary `u`. -/
private theorem inner_conj_eq_of_split
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b) {Ω : H}
    {B u : unitary (H →L[ℂ] H)} (hB₁ : (B : H →L[ℂ] H) ∈ N₁.commutant)
    (hB₂ : ∀ v ∈ N₂, (B : H →L[ℂ] H) * v * star (B : H →L[ℂ] H) =
      (u : H →L[ℂ] H) * v * star (u : H →L[ℂ] H))
    (hu : ∀ v ∈ N₂, (u : H →L[ℂ] H) * v * star (u : H →L[ℂ] H) ∈ N₂)
    (huΩ : star (u : H →L[ℂ] H) Ω = Ω) {y : H →L[ℂ] H}
    (hy : y ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H)).centralizer.centralizer) :
    inner ℂ (HilbertTensor.tmul Ω Ω)
        (W.conjStarAlgEquiv ((B : H →L[ℂ] H) * y * star (B : H →L[ℂ] H))
          (HilbertTensor.tmul Ω Ω)) =
      inner ℂ (HilbertTensor.tmul Ω Ω) (W.conjStarAlgEquiv y (HilbertTensor.tmul Ω Ω)) := by
  let w := W.conjStarAlgEquiv (B : H →L[ℂ] H)
  let v : H ⊗̂ H →L[ℂ] H ⊗̂ H := HilbertTensor.map 1 (u : H →L[ℂ] H)
  have hv : star v = HilbertTensor.map 1 (star (u : H →L[ℂ] H)) := by
    rw [HilbertTensor.star_map, star_one]
  have hvv : star v * v = 1 := by
    rw [hv, HilbertTensor.map_mul_map, one_mul, Unitary.coe_star_mul_self, HilbertTensor.map_one]
  have hvv' : v * star v = 1 := by
    rw [hv, HilbertTensor.map_mul_map, one_mul, Unitary.coe_mul_star_self, HilbertTensor.map_one]
  have hww : star w * w = 1 := by
    rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  have hww' : w * star w = 1 := by
    rw [← map_star, ← map_mul, Unitary.coe_mul_star_self, map_one]
  -- the two conjugations agree on the generators, so on `y`
  have hgen (s : H →L[ℂ] H) (hs : s ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H))) :
      w * W.conjStarAlgEquiv s * star w = v * W.conjStarAlgEquiv s * star v := by
    rw [← map_star, ← map_mul, ← map_mul]
    rcases hs with hs | hs
    · have h : (B : H →L[ℂ] H) * s * star (B : H →L[ℂ] H) = s := by
        rw [← VonNeumannAlgebra.mem_commutant_iff.mp hB₁ s hs, mul_assoc,
          Unitary.coe_mul_star_self, mul_one]
      rw [h, conjStarAlgEquiv_eq_map_left hW hs, hv, HilbertTensor.map_mul_map,
        HilbertTensor.map_mul_map, one_mul, mul_one, mul_one, Unitary.coe_mul_star_self]
    · rw [hB₂ s hs, conjStarAlgEquiv_eq_map_right hW (hu s hs),
        conjStarAlgEquiv_eq_map_right hW hs, hv, HilbertTensor.map_mul_map,
        HilbertTensor.map_mul_map, one_mul, one_mul]
  have hcomm (Y : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
      Commute (star v * w) Y ↔ w * Y * star w = v * Y * star v := by
    constructor
    · intro h
      calc w * Y * star w = v * (star v * w * Y) * star w := by
            simp only [← mul_assoc, hvv', one_mul]
        _ = v * Y * star v * (w * star w) := by rw [h.eq]; simp only [mul_assoc]
        _ = _ := by rw [hww', mul_one]
    · intro h
      calc star v * w * Y = star v * (w * Y * star w) * w := by
            simp only [mul_assoc, hww, mul_one]
        _ = star v * v * Y * (star v * w) := by rw [h]; simp only [mul_assoc]
        _ = _ := by rw [hvv, one_mul]
  have key := (hcomm _).mp (commute_conjStarAlgEquiv_of_mem_centralizer_centralizer W
    (fun s hs ↦ (hcomm _).mpr (hgen s hs)) hy)
  have hΩ : star v (HilbertTensor.tmul Ω Ω) = HilbertTensor.tmul Ω Ω := by
    rw [hv, HilbertTensor.map_tmul, huΩ, one_apply_eq_self]
  rw [map_mul, map_mul, map_star, key, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, hΩ, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hΩ]

end Split

/-- Let `J₁` and `J₂` be the two parts of the complement of the arc `I` without the point `p`. A
finite-dimensional space of operators that commute with the algebras of `J₁` and `J₂`, and that is
preserved by the unitaries which commute with the algebra of `I` and preserve those of `J₁` and
`J₂`, lies in the algebra of `I`. `module: point-charge-trivial.main` -/
theorem LocalMobiusNet.mem_algebras_of_finiteDimensional {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant)
    (hs : A.toCircleNet.HasSpatialSplit) (hi : A.toCircleNet.HasFiniteIndexPair)
    {I J₁ J₂ : ProperArc} {p : OnePoint ℝ} (hp : p ∈ I.compl)
    (hJ : (I.compl : Set (OnePoint ℝ)) \ {p} = (J₁ : Set (OnePoint ℝ)) ∪ J₂)
    (T : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ T]
    (hT : ∀ x ∈ T, x ∈ (A.algebras J₁).commutant ∧ x ∈ (A.algebras J₂).commutant)
    (hinv : ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ (A.algebras I).commutant →
      (∀ K ∈ ({J₁, J₂} : Set ProperArc),
        (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K) →
      ∀ x ∈ T, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) ∈ T)
    {x : H →L[ℂ] H} (hx : x ∈ T) : x ∈ A.algebras I := by
  sorry

end CftAnyons
