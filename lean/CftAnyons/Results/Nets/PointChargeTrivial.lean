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
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.ForMathlib.TensorProductDensity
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
charge at `p`. If such charges form a finite-dimensional space, then the dilations at `p` act on it
by bounded maps, so the charge does not feel a translation of `p`, and it is not there.

In the coordinates of `module: point-dilation` let `S` be the space and `z t x` the absolute square
of `T t * x * star (T t) - x`. The finite index of two arcs gives an expectation `E` with
`c • z ≤ E z`, and the split property a state that the dilations preserve and that detects positive
operators. The dilations carry `z t x` to `z (t / 2 ^ k)` of a bounded sequence in `S`, which tends
to zero. So `z t x = 0`. -/

@[expose] public section

open Filter Set Topology

namespace CftAnyons

open scoped HilbertTensor OnePoint

local notation "SL" => Matrix.SpecialLinearGroup (Fin 2) ℝ
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ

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
    rw [← hSX, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq, inner_self_eq_norm_sq]
  calc ‖X v‖ ^ 2 = ‖S (S v)‖ ^ 2 := by rw [← hSX, mul_apply_eq_comp]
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
  refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg h (hE.nonneg x hx h₀)).trans ?_
  rw [norm_smul, Complex.norm_real, norm_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le

omit [CompleteSpace H] in
/-- The products of the vectors of two dense sets span a dense space. -/
private theorem dense_span_image2_tmul {s t : Set H} (hs : Dense s) (ht : Dense t) :
    Dense (Submodule.span ℂ (image2 (fun ξ η ↦ HilbertTensor.tmul ξ η) s t) : Set (H ⊗̂ H)) := by
  let P := (Submodule.span ℂ (image2 (fun ξ η ↦ HilbertTensor.tmul ξ η) s t :
    Set (H ⊗̂ H))).topologicalClosure
  have hP (ξ η : H) : HilbertTensor.tmul ξ η ∈ P :=
    ContinuousLinearMap.bilinear_mem_of_dense_span (𝕜 := ℂ) (HilbertTensor.tmul (E := H) (F := H))
      (hs.mono Submodule.subset_span) (ht.mono Submodule.subset_span) (P := P)
      (Submodule.isClosed_topologicalClosure _)
      (fun x hx y hy ↦ Submodule.le_topologicalClosure _
        (Submodule.subset_span (mem_image2_of_mem hx hy))) ξ η
  have hle : Submodule.span ℂ {z : H ⊗̂ H | ∃ x y, HilbertTensor.tmul x y = z} ≤ P :=
    Submodule.span_le.mpr (by rintro _ ⟨ξ, η, rfl⟩; exact hP ξ η)
  exact fun ζ ↦ closure_minimal hle (Submodule.isClosed_topologicalClosure _)
    (HilbertTensor.dense_span_tmul ζ)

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
      have := ((RCLike.continuous_re.tendsto (0 : ℂ)).comp hφ).const_mul C
      rwa [map_zero, mul_zero] at this
    simpa using h.sqrt
  -- on the products of the two dense sets of vectors
  let D : Set (H ⊗̂ H) := image2 (fun ξ η ↦ HilbertTensor.tmul ξ η)
    ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₁, Commute a T})
    ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₂, Commute a T})
  have hD : Dense (Submodule.span ℂ D : Set (H ⊗̂ H)) := dense_span_image2_tmul h₁ h₂
  have hall (ζ : H ⊗̂ H) : Tendsto (fun k ↦ X k ζ) atTop (𝓝 ((0 : H ⊗̂ H →L[ℂ] H ⊗̂ H) ζ)) := by
    refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span hD hC₀
      (.of_forall fun k ↦ by rw [sub_zero]; exact hXn k) ?_ ζ
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    have hcomm (k : ℕ) : X k (HilbertTensor.tmul (a Ω) (b Ω)) =
        HilbertTensor.map a 1 (HilbertTensor.map 1 b (X k (HilbertTensor.tmul Ω Ω))) := by
      have e₁ := commute_map_left_of_mem hW ha (hy k)
      have e₂ := commute_map_right_of_mem hW hb (hy k)
      have := congr($((e₁.mul_left e₂).eq) (HilbertTensor.tmul Ω Ω))
      simpa only [mul_apply_eq_comp, HilbertTensor.map_tmul, one_apply_eq_self] using this.symm
    simp only [hcomm]
    have := ((HilbertTensor.map a (1 : H →L[ℂ] H)).continuous.comp
      (HilbertTensor.map (1 : H →L[ℂ] H) b).continuous).tendsto 0 |>.comp hΩ
    simpa [Function.comp_def] using this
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
    rw [hv, HilbertTensor.map_mul_map, one_mul, Unitary.mul_star_self_of_mem u.2,
      HilbertTensor.map_one]
  have hww : star w * w = 1 := by
    rw [← map_star, ← map_mul, Unitary.coe_star_mul_self, map_one]
  have hww' : w * star w = 1 := by
    rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem B.2, map_one]
  -- the two conjugations agree on the generators, so on `y`
  have hgen (s : H →L[ℂ] H) (hs : s ∈ (N₁ ∪ N₂ : Set (H →L[ℂ] H))) :
      w * W.conjStarAlgEquiv s * star w = v * W.conjStarAlgEquiv s * star v := by
    rw [← map_star, ← map_mul, ← map_mul]
    rcases hs with hs | hs
    · have h : (B : H →L[ℂ] H) * s * star (B : H →L[ℂ] H) = s := by
        rw [← VonNeumannAlgebra.mem_commutant_iff.mp hB₁ s hs, mul_assoc,
          Unitary.mul_star_self_of_mem B.2, mul_one]
      rw [h, conjStarAlgEquiv_eq_map_left hW hs, hv, HilbertTensor.map_mul_map,
        HilbertTensor.map_mul_map, one_mul, mul_one, mul_one, Unitary.mul_star_self_of_mem u.2]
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
  rw [map_mul, map_mul, map_star, key, mul_apply_eq_comp,
    mul_apply_eq_comp, hΩ, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, hΩ]

end Split

/-! ### Conjugation by unitaries -/

omit [CompleteSpace H] in
/-- Conjugation by a power. -/
private theorem conj_pow_succ (u v x : H →L[ℂ] H) (k : ℕ) :
    u ^ (k + 1) * x * v ^ (k + 1) = u * (u ^ k * x * v ^ k) * v := by
  rw [pow_succ', pow_succ]
  simp only [mul_assoc]

private theorem norm_conj (u : unitary (H →L[ℂ] H)) (x : H →L[ℂ] H) :
    ‖(u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)‖ = ‖x‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.2), CStarRing.norm_mem_unitary_mul _ u.2]

/-- Conjugation carries the commutant to the commutant of the image. -/
private theorem conj_mem_commutant {N N' : VonNeumannAlgebra H} {u : unitary (H →L[ℂ] H)}
    (h : (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
      (N : Set (H →L[ℂ] H)) = N') {x : H →L[ℂ] H} (hx : x ∈ N.commutant) :
    (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) ∈ N'.commutant := by
  have h₁ (w : H →L[ℂ] H) : star (u : H →L[ℂ] H) * ((u : H →L[ℂ] H) * w) = w := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun v hv ↦ ?_
  rw [← SetLike.mem_coe, ← h] at hv
  obtain ⟨v, hv, rfl⟩ := hv
  have := congr((u : H →L[ℂ] H) * $(VonNeumannAlgebra.mem_commutant_iff.mp hx v hv) *
    star (u : H →L[ℂ] H))
  simpa only [mul_assoc, h₁] using this

private theorem commutant_anti {N N' : VonNeumannAlgebra H} (h : N ≤ N') {x : H →L[ℂ] H}
    (hx : x ∈ N'.commutant) : x ∈ N.commutant :=
  VonNeumannAlgebra.mem_commutant_iff.mpr fun v hv ↦
    VonNeumannAlgebra.mem_commutant_iff.mp hx v (h hv)

/-- If a conjugation preserves a set, then it preserves the bicommutant. -/
private theorem conj_mem_centralizer_centralizer {S : Set (H →L[ℂ] H)}
    {B : unitary (H →L[ℂ] H)}
    (h : ∀ s ∈ S, star (B : H →L[ℂ] H) * s * (B : H →L[ℂ] H) ∈ S) {y : H →L[ℂ] H}
    (hy : y ∈ S.centralizer.centralizer) :
    star (B : H →L[ℂ] H) * y * (B : H →L[ℂ] H) ∈ S.centralizer.centralizer := by
  have h₁ (w : H →L[ℂ] H) : star (B : H →L[ℂ] H) * ((B : H →L[ℂ] H) * w) = w := by
    rw [← mul_assoc, Unitary.star_mul_self_of_mem B.2, one_mul]
  have h₂ (w : H →L[ℂ] H) : (B : H →L[ℂ] H) * (star (B : H →L[ℂ] H) * w) = w := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem B.2, one_mul]
  intro c hc
  have hc' : (B : H →L[ℂ] H) * c * star (B : H →L[ℂ] H) ∈ S.centralizer := fun s hs ↦ by
    have := congr((B : H →L[ℂ] H) * $(hc _ (h s hs)) * star (B : H →L[ℂ] H))
    simpa only [mul_assoc, h₁, h₂, Unitary.mul_star_self_of_mem B.2, mul_one] using this
  have := congr(star (B : H →L[ℂ] H) * $(hy _ hc') * (B : H →L[ℂ] H))
  simpa only [mul_assoc, h₁, h₂, Unitary.star_mul_self_of_mem B.2, mul_one] using this

/-! ### The invariant state detects positive operators -/

/-- Let `N` be generated by `N₁` and `N₂`, with an expectation `E` of `M` onto `N` of finite index
and a unitary `B` that preserves `N` and a product state of `N`. If the conjugates of a positive `z`
by the powers of `B` stay in `M` and tend to zero, then `z = 0`. -/
private theorem eq_zero_of_tendsto_conj {N₁ N₂ N M : VonNeumannAlgebra H}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW : ∀ a ∈ N₁, ∀ b ∈ N₂, W.conjStarAlgEquiv (a * b) = HilbertTensor.map a b)
    (hN : (N : Set (H →L[ℂ] H)) = (N₁ ∪ N₂ : Set (H →L[ℂ] H)).centralizer.centralizer)
    (hfin : HasFiniteIndex N M) {Ω : H}
    (h₁ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₁, Commute a T}))
    (h₂ : Dense ((fun T : H →L[ℂ] H ↦ T Ω) '' {T | ∀ a ∈ N₂, Commute a T}))
    {B u : unitary (H →L[ℂ] H)} (hB₁ : (B : H →L[ℂ] H) ∈ N₁.commutant)
    (hB₂ : ∀ v ∈ N₂, (B : H →L[ℂ] H) * v * star (B : H →L[ℂ] H) =
      (u : H →L[ℂ] H) * v * star (u : H →L[ℂ] H))
    (hu : (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
      (N₂ : Set (H →L[ℂ] H)) = N₂)
    (huΩ : star (u : H →L[ℂ] H) Ω = Ω) {z : H →L[ℂ] H} (hz₀ : 0 ≤ z)
    (hzM : ∀ k : ℕ, (B : H →L[ℂ] H) ^ k * z * star (B : H →L[ℂ] H) ^ k ∈ M)
    (hz : ∀ ξ, Tendsto (fun k : ℕ ↦ ((B : H →L[ℂ] H) ^ k * z * star (B : H →L[ℂ] H) ^ k) ξ)
      atTop (𝓝 0)) : z = 0 := by
  obtain ⟨E, hE, c, hc, hle⟩ := hfin
  have hBB := Unitary.star_mul_self_of_mem B.2
  have hBB' := Unitary.mul_star_self_of_mem B.2
  let b (k : ℕ) := (B : H →L[ℂ] H) ^ k * z * star (B : H →L[ℂ] H) ^ k
  let y (k : ℕ) := star (B : H →L[ℂ] H) ^ k * E (b k) * (B : H →L[ℂ] H) ^ k
  let φ (y : H →L[ℂ] H) := inner ℂ (HilbertTensor.tmul Ω Ω)
    (W.conjStarAlgEquiv y (HilbertTensor.tmul Ω Ω))
  have hbn (k : ℕ) : ‖b k‖ = ‖z‖ := by
    have := norm_conj (B ^ k) z
    rwa [SubmonoidClass.coe_pow, star_pow] at this
  have hb₀ (k : ℕ) : 0 ≤ b k := by
    have := star_right_conjugate_nonneg hz₀ ((B : H →L[ℂ] H) ^ k)
    rwa [star_pow] at this
  have hyn (k : ℕ) (e : H →L[ℂ] H) :
      ‖star (B : H →L[ℂ] H) ^ k * e * (B : H →L[ℂ] H) ^ k‖ = ‖e‖ := by
    have := norm_conj (star B ^ k) e
    rwa [SubmonoidClass.coe_pow, Unitary.coe_star, star_pow, star_star] at this
  -- conjugation by the inverse powers preserves `N` and the state
  have hNB (e : H →L[ℂ] H) (he : e ∈ N) :
      star (B : H →L[ℂ] H) * e * (B : H →L[ℂ] H) ∈ N := by
    rw [← SetLike.mem_coe, hN] at he ⊢
    refine conj_mem_centralizer_centralizer (S := (N₁ ∪ N₂ : Set (H →L[ℂ] H))) ?_ he
    rintro s (hs | hs)
    · rw [mul_assoc, VonNeumannAlgebra.mem_commutant_iff.mp hB₁ s hs, ← mul_assoc, hBB, one_mul]
      exact Or.inl hs
    · rw [← hu] at hs
      obtain ⟨v, hv, rfl⟩ := hs
      refine Or.inr ?_
      beta_reduce
      rw [← hB₂ v hv]
      have : star (B : H →L[ℂ] H) * ((B : H →L[ℂ] H) * v * star (B : H →L[ℂ] H)) *
          (B : H →L[ℂ] H) = (star (B : H →L[ℂ] H) * B) * v * (star (B : H →L[ℂ] H) * B) := by
        simp only [mul_assoc]
      rwa [this, hBB, one_mul, mul_one]
  have hφ₁ (e : H →L[ℂ] H) (he : e ∈ N) :
      φ (star (B : H →L[ℂ] H) * e * (B : H →L[ℂ] H)) = φ e := by
    have h := inner_conj_eq_of_split hW hB₁ hB₂
      (fun v hv ↦ by rw [← SetLike.mem_coe, ← hu]; exact mem_image_of_mem _ hv) huΩ
      (hN ▸ hNB e he : star (B : H →L[ℂ] H) * e * (B : H →L[ℂ] H) ∈ _)
    have e₁ : (B : H →L[ℂ] H) * (star (B : H →L[ℂ] H) * e * (B : H →L[ℂ] H)) *
        star (B : H →L[ℂ] H) = (B * star (B : H →L[ℂ] H)) * e * (B * star (B : H →L[ℂ] H)) := by
      simp only [mul_assoc]
    rw [e₁, hBB', one_mul, mul_one] at h
    exact h.symm
  have hpow (k : ℕ) (e : H →L[ℂ] H) (he : e ∈ N) :
      star (B : H →L[ℂ] H) ^ k * e * (B : H →L[ℂ] H) ^ k ∈ N ∧
        φ (star (B : H →L[ℂ] H) ^ k * e * (B : H →L[ℂ] H) ^ k) = φ e := by
    induction k with
    | zero => simpa using he
    | succ k ih =>
      rw [conj_pow_succ]
      exact ⟨hNB _ ih.1, (hφ₁ _ ih.1).trans ih.2⟩
  have hEb (ξ : H) : Tendsto (fun k ↦ E (b k) ξ) atTop (𝓝 0) := by
    have h := hE.normal.tendsto_apply (r := ‖z‖) (.of_forall fun k ↦ ⟨hzM k, (hbn k).le⟩)
      ⟨zero_mem M, by simp⟩ (l := atTop) (b := 0) (by simpa using hz) ξ
    rwa [hE.of_mem 0 (zero_mem N), zero_apply] at h
  have hφ : Tendsto (fun k ↦ φ (y k)) atTop (𝓝 0) := by
    have h : Tendsto (fun k ↦ φ (E (b k))) atTop (𝓝 0) := by
      have h' := ((innerSL ℂ (HilbertTensor.tmul Ω Ω)).continuous.comp W.continuous).tendsto 0
        |>.comp (hEb (W.symm (HilbertTensor.tmul Ω Ω)))
      simpa [φ, Function.comp_def] using h'
    exact h.congr fun k ↦ ((hpow k _ (hE.mem _ (hzM k))).2).symm
  have hy₀ (k : ℕ) : 0 ≤ y k := by
    have := star_right_conjugate_nonneg (hE.nonneg _ (hzM k) (hb₀ k)) (star (B : H →L[ℂ] H) ^ k)
    rwa [star_pow, star_star] at this
  have hlim (ξ : H) : Tendsto (fun k ↦ y k ξ) atTop (𝓝 0) :=
    tendsto_apply_of_split hW h₁ h₂ (fun k ↦ hN ▸ (hpow k _ (hE.mem _ (hzM k))).1) hy₀
      (C := ‖z‖) (fun k ↦ (hyn k _).le.trans ((norm_expectation_le hE (hzM k) (hb₀ k)).trans
        (hbn k).le)) hφ ξ
  have hcz (k : ℕ) : c • z ≤ y k := by
    have h := star_right_conjugate_le_conjugate (hle _ (hzM k) (hb₀ k))
      (star (B : H →L[ℂ] H) ^ k)
    have e₁ : star (B : H →L[ℂ] H) ^ k * (B : H →L[ℂ] H) ^ k = 1 := by
      rw [← star_pow, ← SubmonoidClass.coe_pow]
      exact Unitary.star_mul_self_of_mem (B ^ k).2
    have e₂ : star (B : H →L[ℂ] H) ^ k * (c • b k) * (B : H →L[ℂ] H) ^ k = c • z := by
      rw [mul_smul_comm, smul_mul_assoc]
      have : star (B : H →L[ℂ] H) ^ k * b k * (B : H →L[ℂ] H) ^ k =
          (star (B : H →L[ℂ] H) ^ k * (B : H →L[ℂ] H) ^ k) * z *
            (star (B : H →L[ℂ] H) ^ k * (B : H →L[ℂ] H) ^ k) := by
        simp only [b, mul_assoc]
      rw [this, e₁, one_mul, mul_one]
    rwa [star_pow, star_star, e₂] at h
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hre : RCLike.re (inner ℂ ξ (z ξ)) ≤ 0 := by
    have h : Tendsto (fun k ↦ RCLike.re (inner ℂ ξ (y k ξ))) atTop (𝓝 0) := by
      have := ((RCLike.continuous_re (K := ℂ)).comp (innerSL ℂ ξ).continuous).tendsto 0
        |>.comp (hlim ξ)
      simpa [Function.comp_def] using this
    have h' : c * RCLike.re (inner ℂ ξ (z ξ)) ≤ 0 := by
      refine ge_of_tendsto' h fun k ↦ ?_
      have := (ContinuousLinearMap.le_def.mp (hcz k)).re_inner_nonneg_right ξ
      rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at this
      refine le_trans (le_of_eq ?_) this
      rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
        RCLike.re_ofReal_mul]
    exact nonpos_of_mul_nonpos_right h' hc
  have h := (norm_apply_sq_le hz₀ le_rfl ξ).trans
    (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) hre)
  simpa using h

/-! ### Bounded sequences in a finite-dimensional space -/

/-- Linear maps that tend to zero at each point of a finite-dimensional space tend to zero along
each bounded sequence in it. -/
private theorem tendsto_of_finiteDimensional {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup F] [NormedSpace ℂ F] (S : Submodule ℂ X)
    [FiniteDimensional ℂ S] {L : ℕ → X →ₗ[ℂ] F}
    (hL : ∀ y ∈ S, Tendsto (fun k ↦ L k y) atTop (𝓝 0)) {y : ℕ → X} (hy : ∀ k, y k ∈ S) {C : ℝ}
    (hC : ∀ k, ‖y k‖ ≤ C) : Tendsto (fun k ↦ L k (y k)) atTop (𝓝 0) := by
  let b := Module.finBasis ℂ S
  let e : S →L[ℂ] (Fin (Module.finrank ℂ S) → ℂ) := b.equivFunL
  have hsum (k : ℕ) : L k (y k) = ∑ i, e ⟨y k, hy k⟩ i • L k (b i) := by
    have h : y k = ∑ i, e ⟨y k, hy k⟩ i • (b i : X) := by
      have := congr(($(b.sum_equivFun ⟨y k, hy k⟩) : X))
      rw [Submodule.coe_sum] at this
      exact this.symm
    conv_lhs => rw [h]
    simp only [map_sum, map_smul]
  simp only [hsum]
  rw [show (0 : F) = ∑ _i : Fin (Module.finrank ℂ S), (0 : F) by simp]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  refine squeeze_zero_norm (a := fun k ↦ ‖e‖ * C * ‖L k (b i)‖) (fun k ↦ ?_) ?_
  · rw [norm_smul]
    gcongr
    exact (norm_le_pi_norm _ i).trans ((e.le_opNorm _).trans (by gcongr; exact hC k))
  · simpa using ((hL _ (b i).2).norm).const_mul (‖e‖ * C)

/-! ### The normal form -/

/-- `T` is a space of charges at the point between `J₁` and `J₂` in the arc complementary to `I`:
its operators commute with the algebras of `J₁` and `J₂`, and the unitaries that commute with the
algebra of `I` and preserve the two others preserve `T`. -/
private def IsChargeSpace (A : LocalMobiusNet H) (I J₁ J₂ : ProperArc)
    (T : Submodule ℂ (H →L[ℂ] H)) : Prop :=
  (∀ x ∈ T, x ∈ (A.algebras J₁).commutant ∧ x ∈ (A.algebras J₂).commutant) ∧
    ∀ u : unitary (H →L[ℂ] H), (u : H →L[ℂ] H) ∈ (A.algebras I).commutant →
      (∀ K ∈ ({J₁, J₂} : Set ProperArc),
        (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K) →
      ∀ x ∈ T, (u : H →L[ℂ] H) * x * star (u : H →L[ℂ] H) ∈ T

private theorem IsChargeSpace.symm {A : LocalMobiusNet H} {I J₁ J₂ : ProperArc}
    {T : Submodule ℂ (H →L[ℂ] H)} (hT : IsChargeSpace A I J₁ J₂ T) : IsChargeSpace A I J₂ J₁ T :=
  ⟨fun x hx ↦ (hT.1 x hx).symm, fun u hu huK ↦ hT.2 u hu (pair_comm J₁ J₂ ▸ huK)⟩

private theorem image_U (A : LocalMobiusNet H) (g : PSL) (I : ProperArc) :
    (fun x : H →L[ℂ] H ↦ (A.U g : H →L[ℂ] H) * x * star (A.U g : H →L[ℂ] H)) ''
      (A.algebras I : Set (H →L[ℂ] H)) = A.algebras (g • I) := by
  rw [← A.covariance g I, map_inv]
  rfl

/-- The vectors that the commutant of an arc algebra makes from the vacuum are dense. -/
private theorem dense_commutant_vacuum (A : LocalMobiusNet H) (I : ProperArc) :
    Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' {T | ∀ a ∈ A.algebras I, Commute a T}) := by
  refine (A.hasCyclicSeparatingVacuum I.compl).1.mono (image_mono fun T hT a ha ↦ ?_)
  exact A.locality I.disjoint_compl a ha T hT

private theorem ofIoo_subset_ofIoo {a b a' b' : ℝ} (h : a < b) (h' : a' < b') (ha : a' ≤ a)
    (hb : b ≤ b') : ProperArc.ofIoo a b h ≤ ProperArc.ofIoo a' b' h' := by
  rw [← SetLike.coe_subset_coe, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
  exact image_mono (Ioo_subset_Ioo ha hb)

/-- The closures of `(a, d)` and the positive half-line are disjoint, and `(d, 0)` and `(-∞, a)`
are the gaps. -/
private theorem gaps {a d : ℝ} (had : a < d) (hd : d < 0) :
    Disjoint (closure (ProperArc.ofIoo a d had : Set (OnePoint ℝ)))
      (closure (ProperArc.positiveHalfLine : Set (OnePoint ℝ))) ∧
    ((ProperArc.ofIoo d 0 hd : Set (OnePoint ℝ)) ∪
      (mobiusTranslate a • ProperArc.positiveHalfLine).compl) =
      (closure (ProperArc.ofIoo a d had : Set (OnePoint ℝ)) ∪
        closure (ProperArc.positiveHalfLine : Set (OnePoint ℝ)))ᶜ := by
  have h₁ : closure (ProperArc.ofIoo a d had : Set (OnePoint ℝ)) =
      ((↑) : ℝ → OnePoint ℝ) '' Icc a d := by
    rw [ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo]
    exact had
  have h₂ : closure (ProperArc.positiveHalfLine : Set (OnePoint ℝ)) =
      (((↑) : ℝ → OnePoint ℝ) '' Iio 0)ᶜ := by
    have h := coe_compl_mobiusTranslate_smul_positiveHalfLine 0
    rw [mobiusTranslate_zero, one_smul, ProperArc.coe_compl, interior_compl] at h
    rw [← h, compl_compl]
  rw [h₁, h₂, coe_compl_mobiusTranslate_smul_positiveHalfLine, ProperArc.coe_ofIoo]
  constructor
  · rw [disjoint_compl_right_iff_subset]
    exact image_mono fun x hx ↦ hx.2.trans_lt hd
  · ext p
    induction p using OnePoint.rec with
    | infty => simp
    | coe x =>
      simp only [mem_union, OnePoint.coe_injective.mem_set_image, mem_compl_iff, mem_Ioo, mem_Iio,
        mem_Icc, not_or, not_not, not_and, not_le]
      constructor
      · rintro (h | h)
        · exact ⟨fun _ ↦ h.1, h.2⟩
        · exact ⟨fun h' ↦ absurd h h'.not_gt, by linarith⟩
      · rintro ⟨h, h'⟩
        rcases lt_or_ge x a with hx | hx
        · exact Or.inr hx
        · exact Or.inl ⟨h hx, h'⟩

/-- A stretching unitary carries the commutant of the algebra of `(d, t)` to that of `(d, 2 ^ k t)`.
-/
private theorem conj_pow_mem_commutant {A : LocalMobiusNet H} {d : ℝ} (hd : d < 0)
    {B : unitary (H →L[ℂ] H)}
    (hB : ∀ (t : ℝ) (ht : 0 < t),
      (fun x : H →L[ℂ] H ↦ star (B : H →L[ℂ] H) * x * (B : H →L[ℂ] H)) ''
        (A.algebras (.ofIoo d t (hd.trans ht)) : Set (H →L[ℂ] H)) =
          A.algebras (.ofIoo d (2 * t) (by linarith))) (k : ℕ) {t c : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hct : c ≤ 2 ^ k * t) {x : H →L[ℂ] H}
    (hx : x ∈ (A.algebras (.ofIoo d t (hd.trans ht))).commutant) :
    star (B : H →L[ℂ] H) ^ k * x * (B : H →L[ℂ] H) ^ k ∈
      (A.algebras (.ofIoo d c (hd.trans hc))).commutant := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero, one_mul] at hct
    simpa using commutant_anti (A.algebras.monotone (ofIoo_subset_ofIoo _ _ le_rfl hct)) hx
  | succ k ih =>
    have h := conj_mem_commutant (u := star B) (by simpa using hB (c / 2) (by positivity))
      (ih (by positivity) (by rw [pow_succ'] at hct; linarith))
    rw [conj_pow_succ]
    refine commutant_anti (A.algebras.monotone (ofIoo_subset_ofIoo _ _ le_rfl ?_))
      (by simpa using h)
    linarith

/-- In the normal form a charge at `0` commutes with all algebras of the arcs `(d, c)`. -/
private theorem IsChargeSpace.mem_commutant {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) {a d : ℝ} (had : a < d) (hd : d < 0)
    {S : Submodule ℂ (H →L[ℂ] H)} [FiniteDimensional ℂ S]
    (hS : IsChargeSpace A (.ofIoo a d had) (.ofIoo d 0 hd)
      (ProperArc.ofIoo a 0 (had.trans hd)).compl S)
    {x : H →L[ℂ] H} (hx : x ∈ S) {c : ℝ} (hc : 0 < c) :
    x ∈ (A.algebras (.ofIoo d c (hd.trans hc))).commutant := by
  obtain ⟨B, T, r, hr, hB₁, hB₂, hB₃, hB₄, hT, hscale, hcont⟩ := hA.exists_point_dilation had hd
  obtain ⟨hdisj, hgap⟩ := gaps had hd
  obtain ⟨W, hW⟩ := hs _ _ hdisj
  have hBS (k : ℕ) {y : H →L[ℂ] H} (hy : y ∈ S) :
      (B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k ∈ S := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [conj_pow_succ]
      refine hS.2 B hB₁ (fun K hK ↦ hB₃ K ?_) _ ih
      rcases hK with rfl | rfl <;> simp
  let w (t : ℝ) (y : H →L[ℂ] H) := (T t : H →L[ℂ] H) * y * star (T t : H →L[ℂ] H) - y
  have hwn (t : ℝ) (y : H →L[ℂ] H) : ‖w t y‖ ≤ 2 * ‖y‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_conj, two_mul]
  -- the translated charges still commute with the algebras of the gaps
  have hle : (mobiusTranslate a • ProperArc.positiveHalfLine).compl ≤
      (ProperArc.ofIoo a 0 (had.trans hd)).compl := by
    rw [← SetLike.coe_subset_coe, coe_compl_mobiusTranslate_smul_positiveHalfLine]
    exact (subset_union_left.trans (coe_compl_ofIoo_diff_infty a 0 _).ge).trans sdiff_subset
  have hle' {t : ℝ} (ht : 0 < t) : (mobiusTranslate a • ProperArc.positiveHalfLine).compl ≤
      (ProperArc.ofIoo a t ((had.trans hd).trans ht)).compl := by
    rw [← SetLike.coe_subset_coe, coe_compl_mobiusTranslate_smul_positiveHalfLine]
    exact (subset_union_left.trans (coe_compl_ofIoo_diff_infty a t _).ge).trans sdiff_subset
  have hwM {t : ℝ} (ht : 0 < t) (htr : t < r) {y : H →L[ℂ] H} (hy : y ∈ S) :
      star (w t y) * w t y ∈ (A.toCircleNet.twoArcAlgebra (.ofIoo d 0 hd)
        (mobiusTranslate a • ProperArc.positiveHalfLine).compl).commutant := by
    have h₁ : w t y ∈ (A.algebras (.ofIoo d 0 hd)).commutant :=
      sub_mem (commutant_anti (A.algebras.monotone (ofIoo_subset_ofIoo _ _ le_rfl ht.le))
        (conj_mem_commutant (hT t ht htr).1 (hS.1 y hy).1)) (hS.1 y hy).1
    have h₂ : w t y ∈
        (A.algebras (mobiusTranslate a • ProperArc.positiveHalfLine).compl).commutant :=
      sub_mem (commutant_anti (A.algebras.monotone (hle' ht))
        (conj_mem_commutant (hT t ht htr).2 (hS.1 y hy).2))
        (commutant_anti (A.algebras.monotone hle) (hS.1 y hy).2)
    exact CircleNet.mem_commutant_twoArcAlgebra.mpr
      ⟨fun v hv ↦ VonNeumannAlgebra.mem_commutant_iff.mp (mul_mem (star_mem h₁) h₁) v hv,
        fun v hv ↦ VonNeumannAlgebra.mem_commutant_iff.mp (mul_mem (star_mem h₂) h₂) v hv⟩
  have hBB (k : ℕ) (y : H →L[ℂ] H) :
      star (B : H →L[ℂ] H) ^ k * ((B : H →L[ℂ] H) ^ k * y) = y := by
    rw [← mul_assoc, ← star_pow, ← SubmonoidClass.coe_pow, Unitary.star_mul_self_of_mem (B ^ k).2,
      one_mul]
  -- scaling
  have hsc {t : ℝ} (ht : 0 < t) (htr : t < r) (k : ℕ) {y : H →L[ℂ] H} (hy : y ∈ S) :
      (B : H →L[ℂ] H) ^ k * (star (w t y) * w t y) * star (B : H →L[ℂ] H) ^ k =
        star (w (t / 2 ^ k) ((B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k)) *
          w (t / 2 ^ k) ((B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k) := by
    have h : w (t / 2 ^ k) ((B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k) =
        (B : H →L[ℂ] H) ^ k * w t y * star (B : H →L[ℂ] H) ^ k := by
      simp only [w]
      rw [← hscale t ht htr k y (hS.1 y hy).1 (hS.1 y hy).2, ← sub_mul, ← mul_sub]
    rw [h]
    simp only [star_mul, star_pow, star_star, mul_assoc, hBB]
  -- the charges do not feel the translations
  have hfix {t : ℝ} (ht : 0 < t) (htr : t < r) {y : H →L[ℂ] H} (hy : y ∈ S) :
      (T t : H →L[ℂ] H) * y * star (T t : H →L[ℂ] H) = y := by
    have hpos (k : ℕ) : 0 < t / 2 ^ k := by positivity
    have hlt (k : ℕ) : t / 2 ^ k < r :=
      (div_le_self ht.le (one_le_pow₀ one_le_two)).trans_lt htr
    have hzero : star (w t y) * w t y = 0 := by
      refine eq_zero_of_tendsto_conj (B := B) (u := A.U (mobiusDilate (-Real.log 2)))
        (Ω := A.vacuum) hW (A.toCircleNet.coe_twoArcAlgebra _ _)
        (hA.hasFiniteIndex_gaps hi hdisj hgap) (dense_commutant_vacuum A _)
        (dense_commutant_vacuum A _) hB₁ hB₂ ?_ ?_ (star_mul_self_nonneg _) (fun k ↦ ?_) fun ξ ↦ ?_
      · exact (image_U A _ _).trans (congrArg
          (fun K ↦ (A.algebras K : Set (H →L[ℂ] H))) (mobiusDilate_smul_positiveHalfLine _))
      · have h := A.vacuum_invariant (mobiusDilate (-Real.log 2))⁻¹
        rw [map_inv] at h
        exact h
      · rw [hsc ht htr k hy]
        exact hwM (hpos k) (hlt k) (hBS k hy)
      · simp only [hsc ht htr _ hy]
        let L (k : ℕ) : (H →L[ℂ] H) →ₗ[ℂ] H :=
          { toFun := fun y ↦ w (t / 2 ^ k) y ξ
            map_add' := fun y y' ↦ by
              simp only [w, mul_add, add_mul, sub_apply, add_apply]; abel
            map_smul' := fun c y ↦ by
              simp only [w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_apply,
                RingHom.id_apply] }
        have hlim : Tendsto (fun k : ℕ ↦ t / 2 ^ k) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
            (tendsto_pow_atTop_atTop_of_one_lt one_lt_two), .of_forall hpos⟩
        have hL (y : H →L[ℂ] H) (_ : y ∈ S) : Tendsto (fun k ↦ L k y) atTop (𝓝 0) := by
          have h := ((hcont y ξ).comp hlim).sub_const (y ξ)
          rwa [sub_self] at h
        have hn (k : ℕ) : ‖(B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k‖ ≤ ‖y‖ := by
          have := norm_conj (B ^ k) y
          rw [SubmonoidClass.coe_pow, star_pow] at this
          exact this.le
        have h := tendsto_of_finiteDimensional S hL (fun k ↦ hBS k hy) hn
        refine squeeze_zero_norm (fun k ↦ ?_)
          (by simpa using h.norm.const_mul (2 * ‖y‖) : Tendsto (fun k ↦ 2 * ‖y‖ *
            ‖L k ((B : H →L[ℂ] H) ^ k * y * star (B : H →L[ℂ] H) ^ k)‖) atTop (𝓝 0))
        rw [mul_apply_eq_comp]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_star]
        exact mul_le_mul_of_nonneg_right ((hwn _ _).trans (by linarith [hn k])) (norm_nonneg _)
    exact sub_eq_zero.mp (star_mul_self_eq_zero.mp hzero)
  -- stretching
  have hr₂ : 0 < r / 2 := by positivity
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c / (r / 2)) one_lt_two
  have hx' := hBS k hx
  have h := conj_mem_commutant (hT (r / 2) hr₂ (by linarith)).1 (hS.1 _ hx').1
  rw [hfix hr₂ (by linarith) hx'] at h
  have h' := conj_pow_mem_commutant hd hB₄ k hr₂ hc ((div_lt_iff₀ hr₂).mp hk).le h
  rwa [mul_assoc, mul_assoc, mul_assoc, hBB, ← star_pow, ← SubmonoidClass.coe_pow,
    Unitary.star_mul_self_of_mem (B ^ k).2, mul_one] at h'

/-! ### Coordinates -/

/-- A Möbius map carries charge spaces to charge spaces. -/
private theorem IsChargeSpace.map {A : LocalMobiusNet H} {I J₁ J₂ : ProperArc}
    {T : Submodule ℂ (H →L[ℂ] H)} (hT : IsChargeSpace A I J₁ J₂ T) (g : PSL) :
    IsChargeSpace A (g • I) (g • J₁) (g • J₂)
      (T.map (LinearMap.mulLeftRight ℂ ((A.U g : H →L[ℂ] H), star (A.U g : H →L[ℂ] H)))) := by
  have hUU := Unitary.star_mul_self_of_mem (A.U g).2
  have h₁ (w : H →L[ℂ] H) : star (A.U g : H →L[ℂ] H) * ((A.U g : H →L[ℂ] H) * w) = w := by
    rw [← mul_assoc, hUU, one_mul]
  have h₂ (w : H →L[ℂ] H) : (A.U g : H →L[ℂ] H) * (star (A.U g : H →L[ℂ] H) * w) = w := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (A.U g).2, one_mul]
  -- the image under the inverse
  have hinv (K : ProperArc) : (fun x : H →L[ℂ] H ↦ (star (A.U g) : unitary (H →L[ℂ] H)) * x *
      star ((star (A.U g) : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) ''
        (A.algebras (g • K) : Set (H →L[ℂ] H)) = A.algebras K := by
    rw [← image_U, image_image]
    simp only [Unitary.coe_star, star_star, mul_assoc, h₁, hUU, mul_one, image_id']
  refine ⟨?_, fun u hu huK ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨conj_mem_commutant (image_U A g J₁) (hT.1 x hx).1,
      conj_mem_commutant (image_U A g J₂) (hT.1 x hx).2⟩
  · rintro _ ⟨x, hx, rfl⟩
    let v : unitary (H →L[ℂ] H) := star (A.U g) * u * A.U g
    have hv : (v : H →L[ℂ] H) = star (A.U g : H →L[ℂ] H) * u * (A.U g : H →L[ℂ] H) := rfl
    have hvI : (v : H →L[ℂ] H) ∈ (A.algebras I).commutant := by
      rw [hv]
      simpa only [Unitary.coe_star, star_star] using conj_mem_commutant (hinv I) hu
    have hvK (K : ProperArc) (hK : (fun x : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * x *
        star (u : H →L[ℂ] H)) '' (A.algebras (g • K) : Set (H →L[ℂ] H)) = A.algebras (g • K)) :
        (fun x : H →L[ℂ] H ↦ (v : H →L[ℂ] H) * x * star (v : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K := by
      conv_rhs => rw [← hinv K, ← hK, ← image_U, image_image, image_image]
      refine image_congr fun x _ ↦ ?_
      simp only [hv, star_mul, star_star, Unitary.coe_star, mul_assoc]
    refine ⟨_, hT.2 v hvI ?_ x hx, ?_⟩
    · rintro K (rfl | rfl)
      · exact hvK _ (huK _ (by simp))
      · exact hvK _ (huK _ (by simp))
    · simp only [LinearMap.mulLeftRight_apply, hv, star_mul, star_star, mul_assoc, h₂,
        Unitary.mul_star_self_of_mem (A.U g).2, mul_one]

/-- An operator whose conjugate commutes with the algebra of the moved arc commutes with the algebra
of the arc. -/
private theorem mem_commutant_of_conj (A : LocalMobiusNet H) (g : PSL) (K : ProperArc)
    {x : H →L[ℂ] H} (h : (A.U g : H →L[ℂ] H) * x * star (A.U g : H →L[ℂ] H) ∈
      (A.algebras (g • K)).commutant) : x ∈ (A.algebras K).commutant := by
  have h' := conj_mem_commutant (image_U A g⁻¹ (g • K)) h
  rw [inv_smul_smul, map_inv] at h'
  have e : ((A.U g)⁻¹ : unitary (H →L[ℂ] H)) = star (A.U g) := rfl
  rw [e, Unitary.coe_star, star_star, ← mul_assoc, ← mul_assoc,
    Unitary.star_mul_self_of_mem (A.U g).2, one_mul, mul_assoc,
    Unitary.star_mul_self_of_mem (A.U g).2, mul_one] at h'
  exact h'

/-- For `p < q` the Möbius map `u ↦ (u - p) / (q - u)`. -/
private theorem exists_mobius_div {p q : ℝ} (hpq : p < q) :
    ∃ g : PSL, ∀ u : ℝ, u < q → g • (u : OnePoint ℝ) = (((u - p) / (q - u) : ℝ) : OnePoint ℝ) := by
  have hs : 0 < √(q - p) := Real.sqrt_pos.mpr (sub_pos.mpr hpq)
  have hs' : √(q - p) * √(q - p) = q - p := Real.mul_self_sqrt (sub_pos.mpr hpq).le
  obtain ⟨m, hm⟩ : ∃ m : SL, (m : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(√(q - p))⁻¹, -p * (√(q - p))⁻¹; -(√(q - p))⁻¹, q * (√(q - p))⁻¹] :=
    ⟨⟨_, by
      rw [Matrix.det_fin_two_of, show (√(q - p))⁻¹ * (q * (√(q - p))⁻¹) -
        -p * (√(q - p))⁻¹ * -(√(q - p))⁻¹ = (q - p) * (√(q - p) * √(q - p))⁻¹ by
          rw [mul_inv]; ring, hs', mul_inv_cancel₀ (sub_pos.mpr hpq).ne']⟩, rfl⟩
  refine ⟨m, fun u hu ↦ ?_⟩
  have h₁ : m 1 0 * u + m 1 1 = (q - u) * (√(q - p))⁻¹ := by simp [hm]; ring
  have h₂ : m 0 0 * u + m 0 1 = (u - p) * (√(q - p))⁻¹ := by simp [hm]; ring
  have h0 : (q - u) * (√(q - p))⁻¹ ≠ 0 := mul_ne_zero (sub_pos.mpr hu).ne' (inv_ne_zero hs.ne')
  rw [mobius_mk_smul_coe, h₁, h₂, ite_eq_right h0, mul_div_mul_right _ _ (inv_ne_zero hs.ne')]

private theorem div_lt_div_iff_of_lt {p q u v : ℝ} (hpq : p < q) (hu : u < q) (hv : v < q) :
    (u - p) / (q - u) < (v - p) / (q - v) ↔ u < v := by
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hv)]
  constructor <;> intro h <;> nlinarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr hpq)]

private theorem exists_eq_div {p q v : ℝ} (hpq : p < q) (hv : -1 < v) :
    ∃ u < q, (u - p) / (q - u) = v := by
  have h : 0 < v + 1 := by linarith
  refine ⟨(q * v + p) / (v + 1), ?_, ?_⟩
  · rw [div_lt_iff₀ h]
    linarith
  · have h₁ : (q * v + p) / (v + 1) - p = v * (q - p) / (v + 1) := by field_simp; ring
    have h₂ : q - (q * v + p) / (v + 1) = (q - p) / (v + 1) := by field_simp; ring
    rw [h₁, h₂, div_div_div_cancel_right₀ h.ne', mul_div_assoc, div_self (sub_pos.mpr hpq).ne',
      mul_one]

/-- The images of intervals under `u ↦ (u - p) / (q - u)`. -/
private theorem image_Ioo_div {p q α β : ℝ} (hpq : p < q) (hαβ : α < β) (hβ : β < q) :
    (fun u ↦ (u - p) / (q - u)) '' Ioo α β = Ioo ((α - p) / (q - α)) ((β - p) / (q - β)) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(div_lt_div_iff_of_lt hpq (hαβ.trans hβ) (hu.2.trans hβ)).mpr hu.1,
      (div_lt_div_iff_of_lt hpq (hu.2.trans hβ) hβ).mpr hu.2⟩
  · intro hv
    have h : -1 < (α - p) / (q - α) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    obtain ⟨u, hu, rfl⟩ := exists_eq_div hpq (h.trans hv.1)
    exact ⟨u, ⟨(div_lt_div_iff_of_lt hpq (hαβ.trans hβ) hu).mp hv.1,
      (div_lt_div_iff_of_lt hpq hu hβ).mp hv.2⟩, rfl⟩

private theorem image_Iio_div {p q β : ℝ} (hpq : p < q) (hβ : β < q) :
    (fun u ↦ (u - p) / (q - u)) '' Iio β = Ioo (-1) ((β - p) / (q - β)) := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u < q := lt_trans hu hβ
    refine ⟨?_, (div_lt_div_iff_of_lt hpq hu' hβ).mpr hu⟩
    beta_reduce
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · intro hv
    obtain ⟨u, hu, rfl⟩ := exists_eq_div hpq hv.1
    exact ⟨u, (div_lt_div_iff_of_lt hpq hu hβ).mp hv.2, rfl⟩

/-- A charge at the point `p` of the positive half-line commutes with the algebra of `(0, w)`. -/
private theorem IsChargeSpace.mem_commutant_ofIoo {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) (hs : A.toCircleNet.HasSpatialSplit)
    (hi : A.toCircleNet.HasFiniteIndexPair) {p : ℝ} (hp : 0 < p)
    {T : Submodule ℂ (H →L[ℂ] H)} [FiniteDimensional ℂ T]
    (hT : IsChargeSpace A ProperArc.positiveHalfLine.compl (.ofIoo 0 p hp)
      (mobiusTranslate p • ProperArc.positiveHalfLine) T)
    {x : H →L[ℂ] H} (hx : x ∈ T) {w : ℝ} (hw : 0 < w) :
    x ∈ (A.algebras (.ofIoo 0 w hw)).commutant := by
  wlog hpw : p < w generalizing w
  · exact commutant_anti (A.algebras.monotone
      (ofIoo_subset_ofIoo hw (by linarith) le_rfl (by linarith [not_lt.mp hpw])))
      (this (w := p + 1) (by linarith) (by linarith))
  have hpq : p < w + 1 := by linarith
  have hwq : w < w + 1 := by linarith
  obtain ⟨g, hg⟩ := exists_mobius_div hpq
  set f : ℝ → ℝ := fun u ↦ (u - p) / (w + 1 - u) with hf
  have himage {s : Set ℝ} (hsq : ∀ u ∈ s, u < w + 1) :
      (g • ·) '' (((↑) : ℝ → OnePoint ℝ) '' s) = ((↑) : ℝ → OnePoint ℝ) '' (f '' s) := by
    rw [image_image, image_image]
    exact image_congr fun u hu ↦ hg u (hsq u hu)
  have hfp : f p = 0 := by simp [hf]
  have hd : f 0 < 0 := by
    have : f 0 < f p := (div_lt_div_iff_of_lt hpq (by linarith) hpq).mpr hp
    rwa [hfp] at this
  have had : (-1 : ℝ) < f 0 := by
    rw [hf]
    beta_reduce
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hfw : 0 < f w := by
    have : f p < f w := (div_lt_div_iff_of_lt hpq hpq hwq).mpr hpw
    rwa [hfp] at this
  have e₁ : g • ProperArc.positiveHalfLine.compl = .ofIoo (-1) (f 0) had := by
    apply ProperArc.ext
    have h := coe_compl_mobiusTranslate_smul_positiveHalfLine 0
    rw [mobiusTranslate_zero, one_smul] at h
    rw [coe_mobius_smul_arc, h, himage fun u (hu : u < 0) ↦ by linarith,
      image_Iio_div hpq (by linarith), ProperArc.coe_ofIoo]
  have e₂ : g • ProperArc.ofIoo 0 p hp = .ofIoo (f 0) 0 hd := by
    apply ProperArc.ext
    rw [coe_mobius_smul_arc, ProperArc.coe_ofIoo, himage fun u (hu : u ∈ Ioo 0 p) ↦ hu.2.trans hpq,
      image_Ioo_div hpq hp hpq, ProperArc.coe_ofIoo]
    change _ '' Ioo (f 0) (f p) = _
    rw [hfp]
  have e₃ : g • mobiusTranslate p • ProperArc.positiveHalfLine =
      (ProperArc.ofIoo (-1) 0 (had.trans hd)).compl := by
    rw [← ProperArc.compl_compl (mobiusTranslate p • ProperArc.positiveHalfLine), mobius_smul_compl]
    congr 1
    apply ProperArc.ext
    rw [coe_mobius_smul_arc, coe_compl_mobiusTranslate_smul_positiveHalfLine,
      himage fun u (hu : u < p) ↦ hu.trans hpq, image_Iio_div hpq hpq, ProperArc.coe_ofIoo]
    change _ '' Ioo (-1) (f p) = _
    rw [hfp]
  have e₄ : g • ProperArc.ofIoo 0 w hw = .ofIoo (f 0) (f w) (hd.trans hfw) := by
    apply ProperArc.ext
    rw [coe_mobius_smul_arc, ProperArc.coe_ofIoo, himage fun u (hu : u ∈ Ioo 0 w) ↦ hu.2.trans hwq,
      image_Ioo_div hpq hw hwq, ProperArc.coe_ofIoo]
  have h := hT.map g
  rw [e₁, e₂, e₃] at h
  have h' := h.mem_commutant hA hs hi had hd (Submodule.mem_map_of_mem hx) hfw
  rw [← e₄, LinearMap.mulLeftRight_apply] at h'
  exact mem_commutant_of_conj A g _ h'

/-- Inner continuity: what commutes with the algebras of all `(0, w)` commutes with the algebra of
the positive half-line. -/
private theorem mem_commutant_positiveHalfLine (A : LocalMobiusNet H) {x : H →L[ℂ] H}
    (hx : ∀ (w : ℝ) (hw : 0 < w), x ∈ (A.algebras (.ofIoo 0 w hw)).commutant) :
    x ∈ (A.algebras .positiveHalfLine).commutant := by
  -- the maps `u ↦ u / (1 + c u)`
  let m (c : ℝ) : SL := Matrix.SpecialLinearGroup.mk !![(1 : ℝ), 0; c, 1]
    (by simp [Matrix.det_fin_two])
  let g (c : ℝ) : PSL := m c
  have hg : Continuous g := by
    refine continuous_quotient_mk'.comp (Continuous.subtype_mk ?_ _)
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply] <;> fun_prop
  have hg₀ : g 0 = 1 := by
    change ((m 0 : SL) : PSL) = ((1 : SL) : PSL)
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m]
  have hle {c : ℝ} (hc : 0 < c) :
      g c • ProperArc.positiveHalfLine ≤ .ofIoo 0 c⁻¹ (inv_pos.mpr hc) := by
    rw [← SetLike.coe_subset_coe, coe_mobius_smul_arc, ProperArc.coe_positiveHalfLine,
      ProperArc.coe_ofIoo, image_image]
    rintro _ ⟨u, hu : 0 < u, rfl⟩
    have h0 : 0 < c * u + 1 := by positivity
    refine ⟨u / (c * u + 1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ h0, mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, mul_one]
      linarith [inv_pos.mpr hc]
    · change _ = ((m c : SL) : PSL) • (u : OnePoint ℝ)
      rw [mobius_mk_smul_coe]
      simp [m, h0.ne']
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun b hb ↦ ContinuousLinearMap.ext fun ξ ↦ ?_
  let U (c : ℝ) : H →L[ℂ] H := A.U (g c)
  have hU (ξ : H) : Tendsto (fun c ↦ U c ξ) (𝓝 0) (𝓝 ξ) := by
    have h := ((A.stronglyContinuous ξ).comp hg).tendsto 0
    simpa [Function.comp_def, hg₀] using h
  have hlim (ξ : H) : Tendsto (fun c ↦ (U c * b * star (U c)) ξ) (𝓝 0) (𝓝 (b ξ)) := by
    have hn (c : ℝ) (ζ : H) : ‖U c ζ‖ = ‖ζ‖ := Unitary.norm_map (A.U (g c)) ζ
    have hcancel (c : ℝ) (ζ : H) : star (U c) (U c ζ) = ζ :=
      congr($(Unitary.star_mul_self_of_mem (A.U (g c)).2) ζ)
    have hn' (c : ℝ) (ζ : H) : ‖star (U c) ζ - ζ‖ = ‖U c ζ - ζ‖ := by
      rw [← hn c (star (U c) ζ - ζ), map_sub, norm_sub_rev]
      congr 2
      exact congr($(Unitary.mul_star_self_of_mem (A.U (g c)).2) ζ)
    have hstar : Tendsto (fun c ↦ star (U c) ξ - ξ) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn']
      simpa using ((hU ξ).sub_const ξ).norm
    have h₁ : Tendsto (fun c ↦ U c (b (star (U c) ξ - ξ))) (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [hn]
      have h := ((b.continuous.tendsto 0).comp hstar).norm
      rwa [map_zero, norm_zero] at h
    have h₂ := h₁.add (hU (b ξ))
    rw [zero_add] at h₂
    refine h₂.congr fun c ↦ ?_
    rw [map_sub, map_sub, sub_add_cancel]
    rfl
  have hcomm {c : ℝ} (hc : 0 < c) : U c * b * star (U c) * x = x * (U c * b * star (U c)) := by
    refine VonNeumannAlgebra.mem_commutant_iff.mp (hx c⁻¹ (inv_pos.mpr hc)) _
      (A.algebras.monotone (hle hc) ?_)
    rw [← SetLike.mem_coe, ← image_U]
    exact mem_image_of_mem _ hb
  have l₁ : Tendsto (fun c ↦ (U c * b * star (U c)) (x ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (b (x ξ))) :=
    (hlim (x ξ)).mono_left nhdsWithin_le_nhds
  have l₂ : Tendsto (fun c ↦ (U c * b * star (U c)) (x ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (x (b ξ))) := by
    refine (((x.continuous.tendsto _).comp (hlim ξ)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    exact congr($((hcomm hc).symm) ξ)
  exact tendsto_nhds_unique l₁ l₂

/-- Two arcs that make up the positive half-line without the point `p` are `(0, p)` and `(p, ∞)`. -/
private theorem eq_or_eq_of_union {p : ℝ} (hp : 0 < p) {J₁ J₂ : ProperArc}
    (h : (ProperArc.positiveHalfLine : Set (OnePoint ℝ)) \ {(p : OnePoint ℝ)} =
      (J₁ : Set (OnePoint ℝ)) ∪ J₂) :
    J₁ = .ofIoo 0 p hp ∧ J₂ = mobiusTranslate p • ProperArc.positiveHalfLine ∨
      J₂ = .ofIoo 0 p hp ∧ J₁ = mobiusTranslate p • ProperArc.positiveHalfLine := by
  let X : ProperArc := .ofIoo 0 p hp
  let Y : ProperArc := mobiusTranslate p • ProperArc.positiveHalfLine
  have hX : (X : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Ioo 0 p := ProperArc.coe_ofIoo _ _ _
  have hY : (Y : Set (OnePoint ℝ)) = ((↑) : ℝ → OnePoint ℝ) '' Ioi p :=
    coe_mobiusTranslate_smul_positiveHalfLine p
  have hXY : (J₁ ∪ J₂ : Set (OnePoint ℝ)) = (X : Set (OnePoint ℝ)) ∪ Y := by
    rw [← h, hX, hY, ProperArc.coe_positiveHalfLine, ← image_union, ← image_singleton,
      ← image_sdiff OnePoint.coe_injective]
    congr 1
    ext u
    simp only [Set.mem_sdiff, mem_Ioi, mem_singleton_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact (lt_or_gt_of_ne h₂).imp (fun h ↦ ⟨h₁, h⟩) id
    · rintro (h | h)
      · exact ⟨h.1, h.2.ne⟩
      · exact ⟨hp.trans h, h.ne'⟩
  have hdisj : Disjoint (X : Set (OnePoint ℝ)) Y := by
    rw [hX, hY]
    exact disjoint_image_of_injective OnePoint.coe_injective
      (disjoint_left.mpr fun u hu hu' ↦ lt_asymm hu.2 hu')
  have hsub (J : ProperArc) (hJ : (J : Set (OnePoint ℝ)) ⊆ X ∪ Y) :
      (J : Set (OnePoint ℝ)) ⊆ X ∨ (J : Set (OnePoint ℝ)) ⊆ Y :=
    J.isConnected.isPreconnected.subset_or_subset X.isOpen Y.isOpen hdisj hJ
  have hnot {Z Z' : ProperArc} (hZ : Disjoint (Z : Set (OnePoint ℝ)) Z')
      (hu : (J₁ ∪ J₂ : Set (OnePoint ℝ)) = (Z : Set (OnePoint ℝ)) ∪ Z')
      (h₁ : (J₁ : Set (OnePoint ℝ)) ⊆ Z) (h₂ : (J₂ : Set (OnePoint ℝ)) ⊆ Z) : False := by
    obtain ⟨q, hq⟩ := Z'.isConnected.nonempty
    exact disjoint_left.mp hZ (union_subset h₁ h₂ (hu.ge (Or.inr hq))) hq
  have heq {K K' Z Z' : ProperArc} (hZ : Disjoint (Z : Set (OnePoint ℝ)) Z')
      (hu : (K ∪ K' : Set (OnePoint ℝ)) = (Z : Set (OnePoint ℝ)) ∪ Z')
      (h₁ : (K : Set (OnePoint ℝ)) ⊆ Z) (h₂ : (K' : Set (OnePoint ℝ)) ⊆ Z') : K = Z :=
    ProperArc.ext (h₁.antisymm fun q hq ↦ (hu.ge (Or.inl hq)).resolve_right
      fun h ↦ disjoint_left.mp hZ hq (h₂ h))
  have hXY' := hXY.trans (union_comm _ _)
  rcases hsub J₁ (subset_union_left.trans hXY.le) with h₁ | h₁ <;>
    rcases hsub J₂ (subset_union_right.trans hXY.le) with h₂ | h₂
  · exact (hnot hdisj hXY h₁ h₂).elim
  · exact Or.inl ⟨heq hdisj hXY h₁ h₂,
      heq hdisj.symm ((union_comm _ _).trans hXY') h₂ h₁⟩
  · exact Or.inr ⟨heq hdisj ((union_comm _ _).trans hXY) h₂ h₁,
      heq hdisj.symm hXY' h₁ h₂⟩
  · exact (hnot hdisj.symm hXY' h₁ h₂).elim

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
  obtain ⟨g₀, hg₀⟩ := exists_mobius_smul_positiveHalfLine I.compl
  have hg : g₀⁻¹ • I.compl = ProperArc.positiveHalfLine := by rw [← hg₀, inv_smul_smul]
  have hgI : g₀⁻¹ • I = ProperArc.positiveHalfLine.compl := by
    rw [← hg, mobius_smul_compl, ProperArc.compl_compl]
  have hcoe : (g₀⁻¹ • ·) '' (I.compl : Set (OnePoint ℝ)) = ProperArc.positiveHalfLine := by
    rw [← coe_mobius_smul_arc, hg]
  obtain ⟨q, hq : 0 < q, hqp⟩ : g₀⁻¹ • p ∈ ((↑) : ℝ → OnePoint ℝ) '' Ioi 0 := by
    rw [← ProperArc.coe_positiveHalfLine, ← hcoe]
    exact mem_image_of_mem _ hp
  have hu : (ProperArc.positiveHalfLine : Set (OnePoint ℝ)) \ {(q : OnePoint ℝ)} =
      ((g₀⁻¹ • J₁ : ProperArc) : Set (OnePoint ℝ)) ∪ (g₀⁻¹ • J₂ : ProperArc) := by
    rw [coe_mobius_smul_arc, coe_mobius_smul_arc, ← image_union, ← hJ,
      image_sdiff (MulAction.injective g₀⁻¹), hcoe, image_singleton, hqp]
  have hC : IsChargeSpace A I J₁ J₂ T := ⟨hT, hinv⟩
  have hC' := hC.map g₀⁻¹
  rw [hgI] at hC'
  have hx' := Submodule.mem_map_of_mem (f := LinearMap.mulLeftRight ℂ
    ((A.U g₀⁻¹ : H →L[ℂ] H), star (A.U g₀⁻¹ : H →L[ℂ] H))) hx
  have hmain : (A.U g₀⁻¹ : H →L[ℂ] H) * x * star (A.U g₀⁻¹ : H →L[ℂ] H) ∈
      (A.algebras (g₀⁻¹ • I.compl)).commutant := by
    rw [hg]
    refine mem_commutant_positiveHalfLine A fun w hw ↦ ?_
    rcases eq_or_eq_of_union hq hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂] at hC'
      exact hC'.mem_commutant_ofIoo hA hs hi hq hx' hw
    · rw [h₁, h₂] at hC'
      exact hC'.symm.mem_commutant_ofIoo hA hs hi hq hx' hw
  have h := mem_commutant_of_conj A g₀⁻¹ _ hmain
  have hH := A.isHaagDual I.compl
  rw [ProperArc.compl_compl] at hH
  exact hH ▸ h

end CftAnyons
