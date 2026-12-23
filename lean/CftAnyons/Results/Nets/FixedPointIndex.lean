/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Results.Nets.ChargedIsometries
import CftAnyons.Results.Nets.DualExpectation
import CftAnyons.Results.Nets.FixedPointCommutant
import CftAnyons.Results.Nets.FixedPointIndex.Average
import CftAnyons.Results.Nets.FixedPointIndex.Expectations
import CftAnyons.Results.Nets.FixedPointIndex.Gaps
import CftAnyons.Results.Nets.FixedPointIndex.Restriction
import CftAnyons.Results.Nets.ReehSchlieder

/-!
# Finite two-interval index of the net of fixed points

Let `B` be the net of fixed points of a finite symmetry group `G` in a net `A`, and let `I₁`, `I₂`
be arcs with disjoint closures and gaps `I₃`, `I₄`. If the algebra `N` of the two arcs has finite
index in the dual algebra `D` for `A`, then the same holds for `B`. On the space of the fixed
vectors there is the chain

`B(I₁) ∨ B(I₂) ⊆ N^G ⊆ D^G ⊆ (B(I₃) ∨ B(I₄))'`,

where `N^G` and `D^G` are restricted to that space.

* The first inclusion has the average over isometries that come from the spatial splitting.
* The expectation of the second inclusion is the restriction of the one of `A`.
* The third inclusion consists of commutants. Isometries `ψ₃`, `ψ₄` of the gaps with orthogonal
  translates give the element `m = ∑ u, (u ψ₄ u†)† (u ψ₃ u†)†`, to which `dual-expectation` applies.

The constants of the Pimsner-Popa inequalities multiply. No value of the index is computed.

## Main results

* `CftAnyons.IsFixedPointNet.hasFiniteIndex`: finite two-interval index passes to the fixed points.
-/

@[expose] public section

open ContinuousLinearMap Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
  {B : LocalMobiusNet K}

/-- The algebra of two arcs of the net of fixed points lies in the restriction `Q` of the fixed
points of every algebra `P` that contains the two arc algebras. -/
private theorem IsFixedPointNet.twoArcAlgebra_le (h : IsFixedPointNet A G j B) {L₁ L₂ : ProperArc}
    {P : VonNeumannAlgebra H} {Q : VonNeumannAlgebra K}
    (hQ : ∀ T, T ∈ Q ↔ ∃ a ∈ P, (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ))
    (h₁ : A.algebras L₁ ≤ P) (h₂ : A.algebras L₂ ≤ P) : B.toCircleNet.twoArcAlgebra L₁ L₂ ≤ Q := by
  intro T hT
  rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hT
  rw [← SetLike.mem_coe, ← Q.centralizer_centralizer]
  refine centralizer_subset (centralizer_subset ?_) hT
  rintro S (hS | hS)
  · obtain ⟨a, ha, haG, hSa⟩ := (h.mem_algebras L₁ S).1 hS
    exact (hQ S).2 ⟨a, h₁ ha, haG, hSa⟩
  · obtain ⟨a, ha, haG, hSa⟩ := (h.mem_algebras L₂ S).1 hS
    exact (hQ S).2 ⟨a, h₂ ha, haG, hSa⟩

/-- Conjugation by a symmetry preserves the algebra of two arcs. -/
private theorem LocalMobiusNet.IsSymmetryGroup.conj_mem_twoArcAlgebra (hG : A.IsSymmetryGroup G)
    (L₁ L₂ : ProperArc) : ∀ u ∈ G, ∀ a ∈ A.toCircleNet.twoArcAlgebra L₁ L₂,
      (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ A.toCircleNet.twoArcAlgebra L₁ L₂ := by
  intro u hu a ha
  rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at ha ⊢
  refine conj_mem_centralizer (conj_mem_centralizer ?_) u hu a ha
  rintro v hv b (hb | hb)
  exacts [.inl (hG.conj_mem v hv L₁ b hb), .inr (hG.conj_mem v hv L₂ b hb)]

/-- The first inclusion: the algebra of two arcs of the net of fixed points in the restriction `N'`
of the fixed points of the algebra of the two arcs. The expectation is the average over the
isometries `S (Z v)† j`. -/
private theorem IsFixedPointNet.hasFiniteIndex_fixed [Finite G] (hG : A.IsSymmetryGroup G)
    (h : IsFixedPointNet A G j B) {I₁ I₂ : ProperArc}
    (hd : Disjoint (I₁ : Set (OnePoint ℝ)) I₂) {Z : G → H →L[ℂ] H}
    (hZ : ∀ v, star (Z v) * Z v = 1) (hZ' : ∀ v, Z v * star (Z v) = 1) (hZ₁ : Z 1 = 1)
    (h₁ : ∀ v, ∀ a ∈ A.algebras I₁, Z v * a * star (Z v) = a)
    (h₂ : ∀ v, ∀ a ∈ A.algebras I₂,
      Z v * a * star (Z v) = (v.1 : H →L[ℂ] H) * a * star (v.1 : H →L[ℂ] H))
    {N' : VonNeumannAlgebra K} (hN' : ∀ T, T ∈ N' ↔ ∃ a ∈ A.toCircleNet.twoArcAlgebra I₁ I₂,
      (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ)) {S : H →ₗᵢ[ℂ] K}
    (hS : ∀ b ∈ A.toCircleNet.twoArcAlgebra I₁ I₂, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ))) :
    HasFiniteIndex (B.toCircleNet.twoArcAlgebra I₁ I₂) N' := by
  let := Fintype.ofFinite G
  set J := j.toContinuousLinearMap
  set V := S.toContinuousLinearMap
  have hVV : adjoint V ∘L V = 1 := V.norm_map_iff_adjoint_comp_self.mp S.norm_map
  have hJJ : adjoint J ∘L J = 1 := J.norm_map_iff_adjoint_comp_self.mp j.norm_map
  have hTV {T : K →L[ℂ] K} {a : H →L[ℂ] H} (ha : a ∈ A.toCircleNet.twoArcAlgebra I₁ I₂)
      (haG : ∀ u ∈ G, Commute a (u : H →L[ℂ] H)) (hT : ∀ ξ, j (T ξ) = a (j ξ)) :
      T ∘L V = V ∘L a :=
    ContinuousLinearMap.ext fun ξ ↦ j.injective ((hT (S ξ)).trans (hS a ha haG ξ).symm)
  have hstar (v : G) : star (V ∘L star (Z v) ∘L J) = adjoint J ∘L Z v ∘L adjoint V := by
    simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
  -- the terms of the average for the restriction `T` of `a`
  have hterm {T : K →L[ℂ] K} {a : H →L[ℂ] H} (hT : T ∘L V = V ∘L a) (v : G) :
      star (V ∘L star (Z v) ∘L J) * T * (V ∘L star (Z v) ∘L J) =
        adjoint J ∘L (Z v * a * star (Z v)) ∘L J := by
    rw [hstar]
    calc (adjoint J ∘L Z v ∘L adjoint V) * T * (V ∘L star (Z v) ∘L J)
        = adjoint J ∘L Z v ∘L adjoint V ∘L (T ∘L V) ∘L star (Z v) ∘L J := rfl
      _ = adjoint J ∘L Z v ∘L (adjoint V ∘L V) ∘L a ∘L star (Z v) ∘L J := by rw [hT]; rfl
      _ = _ := by rw [hVV]; rfl
  refine hasFiniteIndex_of_isometries (V := fun v : G ↦ V ∘L star (Z v) ∘L J)
    (h.twoArcAlgebra_le hN' (A.toCircleNet.left_le_twoArcAlgebra I₁ I₂)
      (A.toCircleNet.right_le_twoArcAlgebra I₁ I₂)) (fun v ↦ ?_) (fun v b hb ↦ ?_) 1
    (fun T hT ↦ ?_) fun T hT ↦ ?_
  · have := hterm (T := 1) (a := 1) rfl v
    rw [mul_one, mul_one, hZ'] at this
    rw [this]
    exact hJJ
  · -- the isometries commute with the generators
    rw [← SetLike.mem_coe, CircleNet.coe_twoArcAlgebra] at hb
    refine hb _ (mem_centralizer_iff.2 fun T hT ↦ ?_)
    obtain ⟨a, ha, haG, hTa, hZa⟩ : ∃ a ∈ A.toCircleNet.twoArcAlgebra I₁ I₂,
        (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ (∀ ξ, j (T ξ) = a (j ξ)) ∧
          Z v * a * star (Z v) = a := by
      rcases hT with hT | hT
      · obtain ⟨a, ha, haG, hTa⟩ := (h.mem_algebras I₁ T).1 hT
        exact ⟨a, A.toCircleNet.left_le_twoArcAlgebra I₁ I₂ ha, haG, hTa, h₁ v a ha⟩
      · obtain ⟨a, ha, haG, hTa⟩ := (h.mem_algebras I₂ T).1 hT
        refine ⟨a, A.toCircleNet.right_le_twoArcAlgebra I₁ I₂ ha, haG, hTa, ?_⟩
        rw [h₂ v a ha, ← (haG v.1 v.2).eq, mul_assoc,
          show (v.1 : H →L[ℂ] H) * star (v.1 : H →L[ℂ] H) = 1 from Unitary.coe_mul_star_self v.1,
          mul_one]
    have hZa' : star (Z v) * a = a * star (Z v) := by
      calc star (Z v) * a = star (Z v) * (Z v * a * star (Z v)) := by rw [hZa]
        _ = (star (Z v) * Z v) * a * star (Z v) := by simp only [mul_assoc]
        _ = _ := by rw [hZ, one_mul]
    have hJT : a ∘L J = J ∘L T := ContinuousLinearMap.ext fun ξ ↦ (hTa ξ).symm
    calc T * (V ∘L star (Z v) ∘L J) = (T ∘L V) ∘L star (Z v) ∘L J := rfl
      _ = V ∘L (a * star (Z v)) ∘L J := by rw [hTV ha haG hTa]; rfl
      _ = V ∘L star (Z v) ∘L (a ∘L J) := by rw [← hZa']; rfl
      _ = (V ∘L star (Z v) ∘L J) * T := by rw [hJT]; rfl
  · obtain ⟨a, ha, haG, hTa⟩ := (hN' T).1 hT
    rw [hterm (hTV ha haG hTa), hZ₁, star_one, one_mul, mul_one]
    exact (eq_compress_of_intertwines hTa).symm
  · obtain ⟨a, ha, haG, hTa⟩ := (hN' T).1 hT
    simp only [hterm (hTV ha haG hTa)]
    exact h.average_mem hG hd hZ h₁ h₂ ha haG

/-- The third inclusion: the commutant of the restriction `M'` of the fixed points of the algebra
of two arcs in the commutant of the algebra of the two arcs of the net of fixed points. -/
private theorem IsFixedPointNet.hasFiniteIndex_commutant_fixed [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) {I₃ I₄ : ProperArc}
    (hd : Disjoint (I₃ : Set (OnePoint ℝ)) I₄) {Z : G → H →L[ℂ] H}
    (hZ : ∀ v, star (Z v) * Z v = 1) (hZ₁ : Z 1 = 1)
    (h₃ : ∀ v, ∀ a ∈ A.algebras I₃, Z v * a * star (Z v) = a)
    (h₄ : ∀ v, ∀ a ∈ A.algebras I₄,
      Z v * a * star (Z v) = (v.1 : H →L[ℂ] H) * a * star (v.1 : H →L[ℂ] H))
    {ψ₃ ψ₄ : H →L[ℂ] H} (hψ₃ : ψ₃ ∈ A.algebras I₃) (hψ₄ : ψ₄ ∈ A.algebras I₄)
    (h₃₁ : star ψ₃ * ψ₃ = 1) (h₄₁ : star ψ₄ * ψ₄ = 1)
    (h₃₀ : ∀ u ∈ G, u ≠ 1 → star ψ₃ * ((u : H →L[ℂ] H) * ψ₃ * star (u : H →L[ℂ] H)) = 0)
    (h₄₀ : ∀ u ∈ G, u ≠ 1 → star ψ₄ * ((u : H →L[ℂ] H) * ψ₄ * star (u : H →L[ℂ] H)) = 0)
    {M' : VonNeumannAlgebra K} (hM' : ∀ T, T ∈ M' ↔ ∃ a ∈ A.toCircleNet.twoArcAlgebra I₃ I₄,
      (∀ u ∈ G, Commute a (u : H →L[ℂ] H)) ∧ ∀ ξ, j (T ξ) = a (j ξ)) :
    HasFiniteIndex M'.commutant (B.toCircleNet.twoArcAlgebra I₃ I₄).commutant := by
  classical
  let := Fintype.ofFinite G
  set M := A.toCircleNet.twoArcAlgebra I₃ I₄
  set J := j.toContinuousLinearMap
  have hv₁ (v : G) : star (v.1 : H →L[ℂ] H) * v.1 = 1 := Unitary.coe_star_mul_self v.1
  have hv₂ (v : G) : (v.1 : H →L[ℂ] H) * star (v.1 : H →L[ℂ] H) = 1 :=
    Unitary.coe_mul_star_self v.1
  let c (u : G) (a : H →L[ℂ] H) : H →L[ℂ] H := (u.1 : H →L[ℂ] H) * a * star (u.1 : H →L[ℂ] H)
  have hcv (v u : G) (a : H →L[ℂ] H) : c v (c u a) = c (v * u) a := by
    change (v.1 : H →L[ℂ] H) * (u.1 * a * star (u.1 : H →L[ℂ] H)) * star (v.1 : H →L[ℂ] H) =
      (v.1 : H →L[ℂ] H) * u.1 * a * star ((v.1 : H →L[ℂ] H) * u.1)
    rw [star_mul]; simp only [mul_assoc]
  have hcm (u : G) (a b : H →L[ℂ] H) : c u (a * b) = c u a * c u b := by
    calc c u (a * b) = u.1 * a * 1 * b * star (u.1 : H →L[ℂ] H) := by
          simp only [c, mul_one, mul_assoc]
      _ = _ := by rw [← hv₁ u]; simp only [c, mul_assoc]
  -- the translates have orthogonal ranges
  have horth {ψ : H →L[ℂ] H} (hψ₁ : star ψ * ψ = 1)
      (hψ₀ : ∀ u ∈ G, u ≠ 1 → star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0)
      (u v : G) : star (c u ψ) * c v ψ = if v = u then 1 else 0 := by
    have hs : star (c u ψ) = c u (star ψ) := by simp only [c, star_mul, star_star, mul_assoc]
    have hw : c v ψ = c u (c (u⁻¹ * v) ψ) := by rw [hcv, mul_inv_cancel_left]
    rw [hs, hw, ← hcm]
    split_ifs with hvu
    · have : c (u⁻¹ * v) ψ = ψ := by simp [c, hvu]
      rw [this, hψ₁]
      simp only [c, mul_one, hv₂]
    · rw [show star ψ * c (u⁻¹ * v) ψ = 0 from hψ₀ _ (u⁻¹ * v).2 fun he ↦
        hvu (inv_mul_eq_one.1 (Subtype.ext he)).symm]
      simp [c]
  -- the adjoint `n` of the element `m`
  let n : H →L[ℂ] H := ∑ u, c u (ψ₃ * ψ₄)
  have hnM : n ∈ M := sum_mem fun u _ ↦ hG.conj_mem_twoArcAlgebra I₃ I₄ u.1 u.2 _
    (mul_mem (A.toCircleNet.left_le_twoArcAlgebra I₃ I₄ hψ₃)
      (A.toCircleNet.right_le_twoArcAlgebra I₃ I₄ hψ₄))
  have hnG : ∀ u ∈ G, Commute n (u : H →L[ℂ] H) := commute_sum_conj (ψ₃ * ψ₄)
  have hnG' := commute_star_of_forall_commute hnG
  have hZm (v : G) (a b : H →L[ℂ] H) :
      Z v * (a * b) * star (Z v) = (Z v * a * star (Z v)) * (Z v * b * star (Z v)) := by
    calc Z v * (a * b) * star (Z v) = Z v * a * 1 * b * star (Z v) := by
          simp only [mul_one, mul_assoc]
      _ = _ := by rw [← hZ v]; simp only [mul_assoc]
  have hkey (v : G) : star n * (Z v * n * star (Z v)) =
      if v = 1 then (Fintype.card G : ℝ) • 1 else 0 := by
    have hZn : Z v * n * star (Z v) = ∑ u, c u ψ₃ * c (v * u) ψ₄ := by
      simp only [n, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hcm, hZm, h₃ v _ (hG.conj_mem u.1 u.2 I₃ _ hψ₃), h₄ v _ (hG.conj_mem u.1 u.2 I₄ _ hψ₄)]
      exact congrArg (c u ψ₃ * ·) (hcv v u ψ₄)
    have hterm (w : G) : star (c w (ψ₃ * ψ₄)) * ∑ u, c u ψ₃ * c (v * u) ψ₄ =
        if v = 1 then 1 else 0 := by
      calc star (c w (ψ₃ * ψ₄)) * ∑ u, c u ψ₃ * c (v * u) ψ₄
          = ∑ u, star (c w ψ₄) * (star (c w ψ₃) * c u ψ₃) * c (v * u) ψ₄ := by
            rw [hcm, star_mul, Finset.mul_sum]; simp only [mul_assoc]
        _ = star (c w ψ₄) * c (v * w) ψ₄ := by
            simp only [horth h₃₁ h₃₀, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
              Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        _ = _ := by
            rw [horth h₄₁ h₄₀]
            simp only [show (v * w = w) = (v = 1) from propext mul_eq_right]
    rw [hZn, show star n = ∑ w, star (c w (ψ₃ * ψ₄)) from star_sum _ _, Finset.sum_mul]
    simp only [hterm, Finset.sum_const, Finset.card_univ]
    split_ifs
    · rw [Nat.cast_smul_eq_nsmul]
    · rw [smul_zero]
  have hcard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hreal (T : K →L[ℂ] K) : ((Fintype.card G : ℝ)⁻¹ : ℂ) • T = (Fintype.card G : ℝ)⁻¹ • T := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; simp
  -- the coefficients
  let Y (x : H →L[ℂ] H) : K →L[ℂ] K := ((Fintype.card G : ℝ)⁻¹ : ℂ) •
    ∑ v, adjoint J ∘L (Z v * (n * x) * star (Z v)) ∘L J
  have hYmem {x : H →L[ℂ] H} (hx : x ∈ M) (hxG : ∀ u ∈ G, Commute x (u : H →L[ℂ] H)) :
      Y x ∈ B.toCircleNet.twoArcAlgebra I₃ I₄ :=
    h.average_mem hG hd hZ h₃ h₄ (mul_mem hnM hx) fun u hu ↦ (hnG u hu).mul_left (hxG u hu)
  let m : K →L[ℂ] K := adjoint J ∘L star n ∘L J
  have hm (ξ : K) : j (m ξ) = star n (j ξ) := intertwines_compress h.range hnG' ξ
  have hmY (x : H →L[ℂ] H) : m * Y x = adjoint J ∘L x ∘L J := by
    have hterm (v : G) : m * (adjoint J ∘L (Z v * (n * x) * star (Z v)) ∘L J) =
        if v = 1 then (Fintype.card G : ℝ) • (adjoint J ∘L x ∘L J) else 0 := by
      calc m * (adjoint J ∘L (Z v * (n * x) * star (Z v)) ∘L J)
          = (m ∘L adjoint J) ∘L (Z v * (n * x) * star (Z v)) ∘L J := rfl
        _ = adjoint J ∘L (star n * (Z v * n * star (Z v)) * (Z v * x * star (Z v))) ∘L J := by
          rw [← adjoint_comp_eq h.range hnG' hm, hZm]; simp only [mul_assoc]; rfl
        _ = _ := by
          rw [hkey]
          split_ifs with hv
          · rw [hv, hZ₁, star_one, one_mul, mul_one, smul_mul_assoc, one_mul]
            ext ξ; simp
          · rw [zero_mul, zero_comp, comp_zero]
    simp only [Y, mul_smul_comm, Finset.mul_sum, hterm, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    rw [hreal, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hYstar (x : H →L[ℂ] H) : star (Y (x * star n)) = Y (star x * star n) := by
    simp only [Y, star_smul, star_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
      simp only [← star_eq_adjoint, star_mul, star_star, mul_assoc]
  refine hasFiniteIndex_commutant (m := m) (r := Fintype.card G)
    (h.twoArcAlgebra_le hM' (A.toCircleNet.left_le_twoArcAlgebra I₃ I₄)
      (A.toCircleNet.right_le_twoArcAlgebra I₃ I₄))
    ((hM' m).2 ⟨star n, star_mem hnM, hnG', hm⟩) (by exact_mod_cast Fintype.card_pos) ?_
    (fun X hX ↦ ?_) ⟨Y 1, hYmem (one_mem M) fun u _ ↦ Commute.one_left _, ?_⟩
  · have h₁ := hkey 1
    rw [ite_eq_left rfl, hZ₁, star_one, one_mul, mul_one] at h₁
    ext ξ
    apply j.injective
    change j (m (star m ξ)) = j ((Fintype.card G : ℝ) • ξ)
    rw [hm, intertwines_star h.range hnG' hm, star_star, ← mul_apply_eq_comp, h₁]
    simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  · obtain ⟨x, hx, hxG, hXx⟩ := (hM' X).1 hX
    have hres {X : K →L[ℂ] K} {x : H →L[ℂ] H} (hXx : ∀ ξ, j (X ξ) = x (j ξ)) :
        X * m = m * Y (x * star n) := by
      rw [hmY]
      exact eq_compress_of_intertwines fun ξ ↦ (hXx (m ξ)).trans (congrArg x (hm ξ))
    refine ⟨Y (x * star n), hYmem (mul_mem hx (star_mem hnM)) fun u hu ↦
      (hxG u hu).mul_left (hnG' u hu), hres hXx, ?_⟩
    rw [hYstar]
    exact hres (intertwines_star h.range hxG hXx)
  · rw [hmY]
    exact J.norm_map_iff_adjoint_comp_self.mp j.norm_map

/-- Let `B` be the net of fixed points of a finite symmetry group `G` in the net `A`, which is Haag
dual, strongly additive and split, and suppose that `B` is strongly additive. If the algebra of two
arcs with disjoint closures has finite index in their dual algebra for `A`, then the same holds
for `B`. The arcs may contain the point at infinity. `module: fixed-point-index.main` -/
theorem IsFixedPointNet.hasFiniteIndex {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    {B : LocalMobiusNet K}
    [TopologicalSpace.SeparableSpace H] [Finite G]
    (hG : A.IsSymmetryGroup G) (h : IsFixedPointNet A G j B) (hhaag : A.toCircleNet.IsHaagDual)
    (hadd : A.toCircleNet.IsStronglyAdditive) (hs : A.toCircleNet.HasSplitProperty)
    (hB : B.toCircleNet.IsStronglyAdditive) {I₁ I₂ : ProperArc}
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (hi : HasFiniteIndex (A.toCircleNet.twoArcAlgebra I₁ I₂) (A.toCircleNet.twoArcDual I₁ I₂)) :
    HasFiniteIndex (B.toCircleNet.twoArcAlgebra I₁ I₂) (B.toCircleNet.twoArcDual I₁ I₂) := by
  let := Fintype.ofFinite G
  obtain ⟨I₃, I₄, h₃₄, h₃, h₄, hgap⟩ := ProperArc.exists_gaps hd
  have hD := LocalMobiusNet.twoArcDual_eq_commutant hadd h₃ h₄ hgap
  have hDB := LocalMobiusNet.twoArcDual_eq_commutant hB h₃ h₄ hgap
  set M := A.toCircleNet.twoArcAlgebra I₃ I₄ with hM
  set N := A.toCircleNet.twoArcAlgebra I₁ I₂ with hN
  set D := A.toCircleNet.twoArcDual I₁ I₂
  have hND : N ≤ D := A.toCircleNet.twoArcAlgebra_le_twoArcDual I₁ I₂
  -- the vacuum is cyclic for every algebra that contains an arc algebra
  have hcyc {P : VonNeumannAlgebra H} {I : ProperArc} (hI : A.algebras I ≤ P) :
      Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (P : Set (H →L[ℂ] H))) :=
    (A.hasCyclicSeparatingVacuum I).1.mono (image_mono hI)
  have h₃M : A.algebras I₃ ≤ M := A.toCircleNet.left_le_twoArcAlgebra I₃ I₄
  have h₁N : A.algebras I₁ ≤ N := A.toCircleNet.left_le_twoArcAlgebra I₁ I₂
  have hcomm {P Q : VonNeumannAlgebra H} (hPQ : P ≤ Q.commutant) : Q ≤ P.commutant :=
    fun x hx ↦ VonNeumannAlgebra.mem_commutant_iff.2 fun y hy ↦
      (VonNeumannAlgebra.mem_commutant_iff.1 (hPQ hy) x hx).symm
  have hMD : M ≤ D.commutant := by rw [hD, M.commutant_commutant]
  have hGM := hG.conj_mem_twoArcAlgebra I₃ I₄
  have hGD : ∀ u ∈ G, ∀ a ∈ D, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ∈ D := by
    rw [hD]
    intro u hu a ha
    rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant] at ha ⊢
    exact conj_mem_centralizer hGM u hu a ha
  -- the restrictions of the fixed points of the three algebras
  obtain ⟨N', hN'⟩ := exists_vonNeumannAlgebra_restrict (P := N)
    (hcyc (h₃M.trans (hMD.trans (hcomm (hND.trans D.commutant_commutant.ge)))))
    (hG.conj_mem_twoArcAlgebra I₁ I₂) hG.vacuum h.range
  obtain ⟨D', hD'⟩ := exists_vonNeumannAlgebra_restrict (P := D) (hcyc (h₃M.trans hMD)) hGD
    hG.vacuum h.range
  have hcM : Dense ((fun T : H →L[ℂ] H ↦ T A.vacuum) '' (M.commutant : Set (H →L[ℂ] H))) :=
    hcyc (h₁N.trans (hND.trans hD.le))
  obtain ⟨M', hM'⟩ := exists_vonNeumannAlgebra_restrict (P := M) hcM hGM hG.vacuum h.range
  have hDM : M'.commutant = D' := by
    refine VonNeumannAlgebra.ext fun T ↦ ?_
    rw [hD', hD, ← commute_fixedPoints_iff (hcyc h₃M) G hGM hG.vacuum j h.range T,
      VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨fun hT S a ha haG hS ↦ hT S ((hM' S).2 ⟨a, ha, haG, hS⟩), fun hT S hS ↦ by
      obtain ⟨a, ha, haG, hSa⟩ := (hM' S).1 hS
      exact hT S a ha haG hSa⟩
  -- the isometry that absorbs the fixed points of `D`
  obtain ⟨S, hS⟩ := hG.exists_isometry_to_fixed hs h.range I₃
  have hS' : ∀ b ∈ D, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) → ∀ ξ, j (S (b ξ)) = b (j (S ξ)) :=
    fun b hb ↦ hS b (hcomm (h₃M.trans hMD) hb)
  obtain ⟨Z, hZ, hZ', hZ₁, hZa, hZb⟩ := hG.exists_second_arc_unitaries hhaag hadd hs hd
  obtain ⟨Y, hY, -, hY₁, hYa, hYb⟩ := hG.exists_second_arc_unitaries hhaag hadd hs h₃₄
  obtain ⟨ψ₃, hψ₃, h₃₁, h₃₀⟩ := hG.exists_charged_isometry hs I₃
  obtain ⟨ψ₄, hψ₄, h₄₁, h₄₀⟩ := hG.exists_charged_isometry hs I₄
  refine ((h.hasFiniteIndex_fixed hG (hd.mono subset_closure subset_closure) hZ hZ' hZ₁ hZa hZb hN'
    fun b hb ↦ hS' b (hND hb)).trans
      (hi.restrict h.range (hG.conj_mem_twoArcAlgebra I₁ I₂) hN' hD' hS')).trans ?_
  rw [hDB, ← hDM]
  exact h.hasFiniteIndex_commutant_fixed hG (h₃₄.mono subset_closure subset_closure) hY hY₁ hYa hYb
    hψ₃ hψ₄ h₃₁ h₄₁ h₃₀ h₄₀ hM'

end CftAnyons
