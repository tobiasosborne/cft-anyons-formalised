/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.RamondVector
import CftAnyons.ForMathlib.AddCircleIntervalAe
import CftAnyons.ForMathlib.LpIndicatorCLM
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Nets.RamondOneParticle

/-!
# The products of two periodic fields in arcs are irreducible on the even part

Let `c₂` be a Fock representation of `ℓ²(ℕ)` with the even part `K`. An operator `T` on `K` that
commutes with the products of two fields of real periodic functions that are localised in one arc is
a scalar.

The circle is the union of three arcs that pairwise meet. A real periodic function is a sum of three
functions, each localised in one of the arcs, and a unit vector `e` localised in two of the arcs
gives `c₂ y * c₂ y' = (c₂ y * c₂ e) * (c₂ e * c₂ y')`. So `T` commutes with all products of two
fields of real periodic functions. Its extension `S` to the whole space commutes with these fields.
The field of `d = i δ₀` belongs to no function. The operator `S * c₂ d - c₂ d * S` anticommutes with
all fields, so it is a multiple of the parity. It is odd, so it vanishes, and `S` is a scalar.
-/

@[expose] public section

open MeasureTheory Set

namespace CftAnyons

/-! ### The operators on the Fock space -/

section operators

variable {h F K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

/-- An operator on `K`, carried to the range of an isometry and continued by zero. -/
private theorem exists_extension (j : K →ₗᵢ[ℂ] F) (T : K →L[ℂ] K) : ∃ Q : F →L[ℂ] F,
    (∀ ξ, Q (j ξ) = j (T ξ)) ∧ ∀ w ∈ (LinearMap.range j.toLinearMap)ᗮ, Q w = 0 := by
  let J := j.toContinuousLinearMap
  refine ⟨J ∘L T ∘L J.adjoint, fun ξ ↦ ?_, fun w hw ↦ ?_⟩
  · have h : J.adjoint (j ξ) = ξ := ext_inner_left ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact j.inner_map_map x ξ
    change j (T (J.adjoint (j ξ))) = _
    rw [h]
  · have h : J.adjoint w = 0 := ext_inner_left ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact hw (j x) ⟨x, rfl⟩
    change j (T (J.adjoint w)) = 0
    rw [h, map_zero, map_zero]

variable {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : K →ₗᵢ[ℂ] F}
  (hj : IsEvenPart c Ω j)
include hc

private theorem field_field {e : h} (he : ‖e‖ = 1) (v : F) : c e (c e v) = v := by
  simpa [he] using DFunLike.congr_fun (hc.mul_self e) v

include hj in
/-- Two fields preserve the even part. -/
private theorem exists_eq_field_field (u u' : h) (ξ : K) : ∃ η, j η = c u (c u' (j ξ)) := by
  obtain ⟨P, -, -, hPΩ, hPc⟩ := hc.exists_parity
  have hP (f v) : P (c f v) = -c f (P v) := DFunLike.congr_fun (hPc f) v
  have hr (x : F) := (hc.mem_range_iff hj hPΩ hPc x).1
  refine (hr _).mpr ?_
  rw [hP, hP, (hr _).mp ⟨ξ, rfl⟩, map_neg, neg_neg]

/-- An operator that commutes with the fields of `Y` and with the parity is a scalar, if `Y` and a
vector `d` that is real orthogonal to `Y` span the one-particle space. -/
private theorem eq_smul_one_of_orthogonal {Y : Set h} {d : h} (hd : ‖d‖ = 1)
    (hYd : ∀ y ∈ Y, (inner ℂ y d).re = 0) (hspan : ∀ u, ∃ y ∈ Y, ∃ q : ℝ, u = y + q • d)
    {P S : F →L[ℂ] F} (hP : P * P = 1) (hPc : ∀ f, P * c f = -(c f * P)) (hSP : S * P = P * S)
    (hS : ∀ y ∈ Y, S * c y = c y * S) : ∃ z : ℂ, S = z • 1 := by
  have hdd : c d * c d = 1 := by simpa [hd] using hc.mul_self d
  -- Everything that is known for `Y` and for `d` is known for all vectors.
  have hall {R : F →L[ℂ] F} {ε : ℝ} (h₁ : ∀ y ∈ Y, R * c y = ε • (c y * R))
      (h₂ : R * c d = ε • (c d * R)) (u : h) : R * c u = ε • (c u * R) := by
    obtain ⟨y, hy, q, rfl⟩ := hspan u
    rw [map_add, map_smul, mul_add, add_mul, h₁ y hy, mul_smul_comm, h₂, smul_mul_assoc, smul_add,
      smul_comm q ε]
  obtain ⟨D, hD⟩ : ∃ D, D = S * c d - c d * S := ⟨_, rfl⟩
  have hDc (u : h) : D * c u = -(c u * D) := by
    rw [← neg_one_smul ℝ (c u * D)]
    refine hall (fun y hy ↦ ?_) ?_ u
    · have h₁ : c y * c d + c d * c y = 0 := by
        rw [hc.anticomm, hYd y hy, mul_zero, Complex.ofReal_zero, zero_smul]
      have h₂ := hS y hy
      rw [neg_one_smul, hD]
      calc (S * c d - c d * S) * c y
          = S * (c y * c d + c d * c y) - (S * c y - c y * S) * c d - c d * (S * c y - c y * S)
            - (c y * c d + c d * c y) * S - c y * (S * c d - c d * S) := by noncomm_ring
        _ = -(c y * (S * c d - c d * S)) := by rw [h₁, h₂]; simp
    · rw [neg_one_smul, hD]
      calc (S * c d - c d * S) * c d
          = S * (c d * c d) - (c d * c d) * S - c d * (S * c d - c d * S) := by noncomm_ring
        _ = -(c d * (S * c d - c d * S)) := by rw [hdd]; simp
  have hD₀ : D = 0 := by
    obtain ⟨z, hz⟩ := hc.eq_smul_one (T := P * D) fun u ↦ by
      rw [commute_iff_eq, mul_assoc, hDc, mul_neg, ← mul_assoc, hPc, neg_mul, neg_neg, mul_assoc]
    have h₁ : D = z • P := by rw [← one_mul D, ← hP, mul_assoc, hz, mul_smul_comm, mul_one]
    have h₂ : P * D * P = D := by rw [hz, smul_mul_assoc, one_mul, ← h₁]
    have h₃ : P * D = -(D * P) := by
      rw [hD, mul_sub, sub_mul, ← mul_assoc, ← hSP, mul_assoc S, hPc, ← mul_assoc P, hPc, mul_neg,
        neg_mul, mul_assoc (c d) P S, ← hSP]
      noncomm_ring
    have h₄ : D = -D := by
      conv_lhs => rw [← h₂, h₃, neg_mul, mul_assoc, hP, mul_one]
    have h₅ : (2 : ℂ) • D = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h₄
    exact (smul_eq_zero.mp h₅).resolve_left two_ne_zero
  refine hc.eq_smul_one fun u ↦ ?_
  have := hall (R := S) (ε := 1) (fun y hy ↦ by rw [one_smul, hS y hy])
    (by rw [one_smul]; exact sub_eq_zero.mp (hD ▸ hD₀)) u
  rwa [one_smul] at this

include hj in
/-- An operator on the even part that commutes with the products of two fields of `Y` is a scalar,
if `Y` contains a unit vector, and `Y` and a vector that is real orthogonal to `Y` span the
one-particle space. -/
private theorem eq_smul_one_of_field_field {T : K →L[ℂ] K} {Q : F →L[ℂ] F}
    (hQ : ∀ ξ, Q (j ξ) = j (T ξ)) (hQ₀ : ∀ w ∈ (LinearMap.range j.toLinearMap)ᗮ, Q w = 0)
    {Y : Set h} (hY : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ ξ, Q (c y (c y' (j ξ))) = c y (c y' (Q (j ξ))))
    {e : h} (he : ‖e‖ = 1) (heY : e ∈ Y) {d : h} (hd : ‖d‖ = 1)
    (hYd : ∀ y ∈ Y, (inner ℂ y d).re = 0) (hspan : ∀ u, ∃ y ∈ Y, ∃ q : ℝ, u = y + q • d) :
    ∃ z : ℂ, T = z • 1 := by
  obtain ⟨P, -, hPP, hPΩ, hPc⟩ := hc.exists_parity
  have hP (f v) : P (c f v) = -c f (P v) := DFunLike.congr_fun (hPc f) v
  have hr (x : F) := hc.mem_range_iff hj hPΩ hPc x
  have hodd {w : F} (hw : P w = -w) : Q w = 0 := hQ₀ w ((hr w).2.mpr hw)
  have hflip (f) {w : F} (hw : P w = -w) : ∃ ξ, j ξ = c f w :=
    (hr _).1.mpr (by rw [hP, hw, map_neg, neg_neg])
  have hflip' (f ξ) : P (c f (j ξ)) = -c f (j ξ) := by rw [hP, (hr _).1.mp ⟨ξ, rfl⟩]
  have hsplit (v : F) : ∃ ξ w, P w = -w ∧ v = j ξ + w := by
    have hPv : P (P v) = v := DFunLike.congr_fun hPP v
    obtain ⟨ξ, hξ⟩ := (hr ((1 / 2 : ℂ) • (v + P v))).1.mpr (by
      rw [map_smul, map_add, hPv, add_comm])
    refine ⟨ξ, (1 / 2 : ℂ) • (v - P v), ?_, ?_⟩
    · rw [map_smul, map_sub, hPv, ← smul_neg, neg_sub]
    · rw [hξ]
      module
  -- The extension of `T` to the whole space.
  let S := Q + c e * Q * c e
  have hS₁ (ξ) : S (j ξ) = Q (j ξ) := by
    change Q (j ξ) + c e (Q (c e (j ξ))) = _
    rw [hodd (hflip' e ξ), map_zero, add_zero]
  have hS₂ {w} (hw : P w = -w) : S w = c e (Q (c e w)) := by
    change Q w + c e (Q (c e w)) = _
    rw [hodd hw, zero_add]
  have hSP : S * P = P * S := by
    ext v
    obtain ⟨ξ, w, hw, rfl⟩ := hsplit v
    obtain ⟨ζ, hζ⟩ := hflip e hw
    change S (P (j ξ + w)) = P (S (j ξ + w))
    rw [map_add, map_add, map_add, map_add, (hr _).1.mp ⟨ξ, rfl⟩, hw, map_neg, hS₁, hS₂ hw, ← hζ,
      hQ, hQ, hflip' e, (hr _).1.mp ⟨_, rfl⟩]
  have hSY (y) (hy : y ∈ Y) : S * c y = c y * S := by
    ext v
    obtain ⟨ξ, w, hw, rfl⟩ := hsplit v
    obtain ⟨ζ, hζ⟩ := hflip e hw
    obtain ⟨ζ', hζ'⟩ := hflip y hw
    have hw' : w = c e (j ζ) := by rw [hζ, field_field hc he]
    change S (c y (j ξ + w)) = c y (S (j ξ + w))
    rw [map_add, map_add, map_add, map_add, hS₂ (hflip' y ξ), hY e heY y hy, field_field hc he,
      hS₁, ← hζ', hS₁, hζ', hS₂ hw, ← hζ]
    nth_rewrite 1 [hw']
    rw [hY y hy e heY]
  obtain ⟨z, hz⟩ := eq_smul_one_of_orthogonal hc hd hYd hspan hPP hPc hSP hSY
  refine ⟨z, ContinuousLinearMap.ext fun ξ ↦ j.injective ?_⟩
  rw [← hQ, ← hS₁, hz]
  simp

end operators

/-! ### Real periodic functions that are localised in an arc -/

/-- `y` is the vector of a real periodic function that vanishes off the arc `I`. -/
private def IsLocalIn (I : ProperArc) (y : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
  ∃ k : TurnL2, IsRamondVector k y ∧
    ∀ᵐ t, circleTurnPoint_periodic.lift t ∉ (I : Set (OnePoint ℝ)) → k t = 0

private theorem norm_eq_of_isRamondVector {k : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) : ‖y‖ = ‖k‖ := by
  have := (exists_isRamondVector.2.2.2 k k y y h h).2
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this

private theorem isRamondVector_sub {k k' : TurnL2} {y y' : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) (h' : IsRamondVector k' y') : IsRamondVector (k - k') (y - y') := by
  simpa [← sub_eq_add_neg] using (exists_isRamondVector.2.2.2 k k' y y' h h').1 1 (-1)

/-- The vector of a real periodic function that vanishes off an arc is the cut of a vector that is
localised in the arc. -/
private theorem IsLocalIn.exists_isRamondCut {I : ProperArc} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsLocalIn I y) (a : ℝ) :
    ∃ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), IsRamondCut a x y := by
  obtain ⟨k, hk, hkI⟩ := h
  obtain ⟨B, hB, hrange⟩ := exists_isRamondCut_iff a
  obtain ⟨x, hx⟩ := (hrange y).mpr (exists_isRamondVector.2.2.1 k y hk)
  have hcut := (hB x y).mpr hx
  refine ⟨x, ?_, hcut⟩
  obtain ⟨f, k₁, hf, hk₁, hae⟩ := hcut
  obtain rfl : k₁ = k := by
    have := norm_eq_of_isRamondVector (isRamondVector_sub hk₁ hk)
    rwa [sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  refine ⟨f, ?_, hf⟩
  rw [AddCircle.ae_iff_ae_mem_Ioo a] at hkI ⊢
  filter_upwards [hae, hkI] with t h₁ h₂ ht hI
  have := h₁ ht
  rw [h₂ ht hI] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (Complex.exp_ne_zero _)

/-- A real periodic function is the sum of a function that is localised in an arc `I` and one that
vanishes on `I` and where the given function does. -/
private theorem exists_isLocalIn_add (I : ProperArc) {k : TurnL2} {y : lp (fun _ : ℕ ↦ ℂ) 2}
    (h : IsRamondVector k y) : ∃ (y₁ y₂ : lp (fun _ : ℕ ↦ ℂ) 2) (k₂ : TurnL2), IsLocalIn I y₁ ∧
      IsRamondVector k₂ y₂ ∧ y = y₁ + y₂ ∧
      ∀ᵐ t, (circleTurnPoint_periodic.lift t ∈ (I : Set (OnePoint ℝ)) → k₂ t = 0) ∧
        (k t = 0 → k₂ t = 0) := by
  classical
  have hcut := Lp.coeFn_indicatorCLM ℂ I.measurableSet_turns k
  set k₁ := Lp.indicatorCLM ℂ I.measurableSet_turns k
  obtain ⟨y₁, hy₁⟩ := exists_isRamondVector.1 k₁ <| by
    filter_upwards [hcut, h.1] with t h₁ h₂
    rw [h₁, indicator_apply]
    split_ifs
    · exact h₂
    · exact map_zero _
  refine ⟨y₁, y - y₁, k - k₁, ⟨k₁, hy₁, ?_⟩, isRamondVector_sub h hy₁, (add_sub_cancel _ _).symm,
    ?_⟩
  · filter_upwards [hcut] with t h₁ ht
    rw [h₁]
    exact indicator_of_notMem
      (s := {t | circleTurnPoint_periodic.lift t ∈ (I : Set (OnePoint ℝ))}) ht _
  · filter_upwards [hcut, Lp.coeFn_sub k k₁] with t h₁ h₂
    rw [h₂, Pi.sub_apply, h₁]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rw [indicator_of_mem (by exact ht), sub_self]
    · rw [indicator_apply, ht, ite_self, sub_self]

/-- Two arcs that meet have a common localised unit vector. -/
private theorem exists_isLocalIn_norm_eq_one {I J : ProperArc}
    (h : ((I : Set (OnePoint ℝ)) ∩ J).Nonempty) :
    ∃ e, ‖e‖ = 1 ∧ IsLocalIn I e ∧ IsLocalIn J e := by
  classical
  let A : Set (AddCircle (1 : ℝ)) :=
    circleTurnPoint_periodic.lift ⁻¹' ((I : Set (OnePoint ℝ)) ∩ J)
  have hA : IsOpen A := (I.isOpen.inter J.isOpen).preimage continuous_circleTurnPoint_lift
  have hne : A.Nonempty := by
    obtain ⟨p, hp⟩ := h
    obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
    exact ⟨t, hp⟩
  have hμ : volume A ≠ ⊤ := measure_ne_top _ _
  set k₀ : TurnL2 := indicatorConstLp 2 hA.measurableSet hμ (1 : ℂ) with hk₀
  have hcoe : ∀ᵐ t, k₀ t = A.indicator (fun _ ↦ (1 : ℂ)) t := indicatorConstLp_coeFn
  have hpos : 0 < ‖k₀‖ := by
    rw [hk₀, norm_indicatorConstLp (by simp) (by simp), norm_one, one_mul]
    exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (hA.measure_pos _ hne).ne' hμ) _
  obtain ⟨y₀, hy₀⟩ := exists_isRamondVector.1 k₀ <| by
    filter_upwards [hcoe] with t ht
    rw [ht, indicator_apply]
    split_ifs <;> simp
  have he := (exists_isRamondVector.2.2.2 k₀ k₀ y₀ y₀ hy₀ hy₀).1 ‖k₀‖⁻¹ 0
  rw [zero_smul, add_zero, Complex.ofReal_zero, zero_smul, add_zero] at he
  have hloc {L : ProperArc} (hL : A ⊆ circleTurnPoint_periodic.lift ⁻¹' (L : Set (OnePoint ℝ))) :
      IsLocalIn L (‖k₀‖⁻¹ • y₀) := by
    refine ⟨_, he, ?_⟩
    filter_upwards [hcoe, Lp.coeFn_smul ((‖k₀‖⁻¹ : ℝ) : ℂ) k₀] with t h₁ h₂ ht
    rw [h₂, Pi.smul_apply, h₁, indicator_of_notMem fun h ↦ ht (hL h), smul_zero]
  refine ⟨‖k₀‖⁻¹ • y₀, ?_, hloc fun t ht ↦ ht.1, hloc fun t ht ↦ ht.2⟩
  rw [norm_smul, norm_eq_of_isRamondVector hy₀, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']

/-- Three arcs that cover the circle, any two of which meet. -/
private theorem exists_three_arcs : ∃ I : Fin 3 → ProperArc,
    (∀ r s, ((I r : Set (OnePoint ℝ)) ∩ I s).Nonempty) ∧
      ∀ p, p ∈ (I 0 : Set (OnePoint ℝ)) ∨ p ∈ (I 1 : Set (OnePoint ℝ)) ∨
        p ∈ (I 2 : Set (OnePoint ℝ)) := by
  let I (r : Fin 3) : ProperArc :=
    .ofTurnIoo ((r : ℕ) / 3) ((r : ℕ) / 3 + 2 / 3) (by linarith) (by linarith)
  have hmem (r : Fin 3) (t : ℝ) (h₁ : ((r : ℕ) : ℝ) / 3 < t) (h₂ : t < ((r : ℕ) : ℝ) / 3 + 2 / 3) :
      circleTurnPoint t ∈ (I r : Set (OnePoint ℝ)) := ⟨t, ⟨h₁, h₂⟩, rfl⟩
  have h01 : circleTurnPoint (1 / 2) ∈ (I 0 : Set (OnePoint ℝ)) ∩ I 1 :=
    ⟨hmem 0 _ (by norm_num) (by norm_num), hmem 1 _ (by norm_num) (by norm_num)⟩
  have h12 : circleTurnPoint (5 / 6) ∈ (I 1 : Set (OnePoint ℝ)) ∩ I 2 :=
    ⟨hmem 1 _ (by norm_num) (by norm_num), hmem 2 _ (by norm_num) (by norm_num)⟩
  have h02 : circleTurnPoint (1 / 6) ∈ (I 0 : Set (OnePoint ℝ)) ∩ I 2 :=
    ⟨hmem 0 _ (by norm_num) (by norm_num),
      circleTurnPoint_periodic (1 / 6) ▸ hmem 2 _ (by norm_num) (by norm_num)⟩
  refine ⟨I, fun r s ↦ ?_, fun p ↦ ?_⟩
  · fin_cases r <;> fin_cases s
    exacts [⟨_, h01.1, h01.1⟩, ⟨_, h01⟩, ⟨_, h02⟩, ⟨_, h01.2, h01.1⟩, ⟨_, h01.2, h01.2⟩, ⟨_, h12⟩,
      ⟨_, h02.2, h02.1⟩, ⟨_, h12.2, h12.1⟩, ⟨_, h12.2, h12.2⟩]
  · obtain ⟨t, rfl⟩ := circleTurnPoint_surjective p
    rw [← Int.fract_add_floor t, circleTurnPoint_add_int]
    have h₀ := Int.fract_nonneg t
    have h₁ := Int.fract_lt_one t
    obtain h | h := h₀.eq_or_lt
    · rw [← h, ← circleTurnPoint_periodic 0]
      exact .inr (.inr (hmem 2 _ (by norm_num) (by norm_num)))
    · obtain h' | h' := lt_or_ge (Int.fract t) (2 / 3)
      · exact .inl (hmem 0 _ (by simpa using h) (by simpa using h'))
      · exact .inr (.inl (hmem 1 _ (by norm_num; linarith) (by norm_num; linarith)))

/-! ### Irreducibility -/

/-- An operator `T` on the even part of a Fock representation of `ℓ²(ℕ)` that commutes with the
products of the fields of two cuts of vectors that are localised in one arc, for every arc and every
cut outside the arc, is a scalar. `module: ramond-irreducible.scalar` -/
theorem IsFockRep.eq_smul_one_of_ramond {F₂ K : Type*} [NormedAddCommGroup F₂]
    [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂)
    {T : K →L[ℂ] K}
    (hT : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ η,
          j₂ η = c₂ y (c₂ y' (j₂ ξ)) → j₂ (T η) = c₂ y (c₂ y' (j₂ (T ξ)))) :
    ∃ z : ℂ, T = z • 1 := by
  obtain ⟨Q, hQ, hQ₀⟩ := exists_extension j₂ T
  have hsq {e} (he : ‖e‖ = 1) (v : F₂) : c₂ e (c₂ e v) = v := field_field hc₂ he v
  have heven (y y' ξ) : ∃ η, j₂ η = c₂ y (c₂ y' (j₂ ξ)) := exists_eq_field_field hc₂ hj₂ y y' ξ
  let C (y y' : lp (fun _ : ℕ ↦ ℂ) 2) : Prop :=
    ∀ ξ, Q (c₂ y (c₂ y' (j₂ ξ))) = c₂ y (c₂ y' (Q (j₂ ξ)))
  have hsame {I : ProperArc} {y y'} (hy : IsLocalIn I y) (hy' : IsLocalIn I y') : C y y' := by
    intro ξ
    obtain ⟨p, hp⟩ := I.2.2.2.mono interior_subset
    obtain ⟨a, rfl⟩ := circleTurnPoint_surjective p
    obtain ⟨x, hx, hxy⟩ := hy.exists_isRamondCut a
    obtain ⟨x', hx', hxy'⟩ := hy'.exists_isRamondCut a
    obtain ⟨η, hη⟩ := heven y y' ξ
    rw [← hη, hQ, hQ, hT I a hp x hx x' hx' y y' hxy hxy' ξ η hη]
  have hmeet {I J : ProperArc} (hIJ : ((I : Set (OnePoint ℝ)) ∩ J).Nonempty) {y y'}
      (hy : IsLocalIn I y) (hy' : IsLocalIn J y') : C y y' := by
    intro ξ
    obtain ⟨e, he, heI, heJ⟩ := exists_isLocalIn_norm_eq_one hIJ
    obtain ⟨η, hη⟩ := heven e y' ξ
    have h₁ := hsame hy heI η
    rwa [hη, hsq he, hsame heJ hy' ξ, hsq he] at h₁
  obtain ⟨I, hI, hcover⟩ := exists_three_arcs
  have hadd_left {y₁ y₂ y'} (h₁ : C y₁ y') (h₂ : C y₂ y') : C (y₁ + y₂) y' := fun ξ ↦ by
    simp only [map_add, add_apply, h₁ ξ, h₂ ξ]
  have hadd_right {y y₁ y₂} (h₁ : C y y₁) (h₂ : C y y₂) : C y (y₁ + y₂) := fun ξ ↦ by
    simp only [map_add, add_apply, h₁ ξ, h₂ ξ]
  -- Every vector with real coordinate at zero is a sum of three localised vectors.
  have hsum (y : lp (fun _ : ℕ ↦ ℂ) 2) (hy : (y 0).im = 0) : ∃ y₀ y₁ y₂, IsLocalIn (I 0) y₀ ∧
      IsLocalIn (I 1) y₁ ∧ IsLocalIn (I 2) y₂ ∧ y = y₀ + (y₁ + y₂) := by
    obtain ⟨k, hk⟩ := exists_isRamondVector.2.1 y hy
    obtain ⟨y₀, z, k', h₀, hk', rfl, hz⟩ := exists_isLocalIn_add (I 0) hk
    obtain ⟨y₁, y₂, k'', h₁, hk'', rfl, hz'⟩ := exists_isLocalIn_add (I 1) hk'
    refine ⟨y₀, y₁, y₂, h₀, h₁, ⟨k'', hk'', ?_⟩, rfl⟩
    filter_upwards [hz, hz'] with t h₂ h₃ ht
    obtain h | h | h := hcover (circleTurnPoint_periodic.lift t)
    exacts [h₃.2 (h₂.1 h), h₃.1 h, absurd h ht]
  have hC : ∀ y ∈ {y : lp (fun _ : ℕ ↦ ℂ) 2 | (y 0).im = 0},
      ∀ y' ∈ {y : lp (fun _ : ℕ ↦ ℂ) 2 | (y 0).im = 0}, C y y' := by
    intro y hy y' hy'
    obtain ⟨y₀, y₁, y₂, h₀, h₁, h₂, rfl⟩ := hsum y hy
    obtain ⟨y₀', y₁', y₂', h₀', h₁', h₂', rfl⟩ := hsum y' hy'
    have hr {r z} (hz : IsLocalIn (I r) z) : C z (y₀' + (y₁' + y₂')) :=
      hadd_right (hmeet (hI _ _) hz h₀')
        (hadd_right (hmeet (hI _ _) hz h₁') (hmeet (hI _ _) hz h₂'))
    exact hadd_left (hr h₀) (hadd_left (hr h₁) (hr h₂))
  -- The second zero mode.
  let δ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 1
  have hδ : ‖δ‖ = 1 := by
    rw [lp.norm_single two_pos, norm_one]
  have hδ₀ : δ 0 = 1 := lp.single_apply_self ..
  refine eq_smul_one_of_field_field hc₂ hj₂ hQ hQ₀ hC (e := δ) hδ
    (by simp [hδ₀]) (d := Complex.I • δ) (by simp [norm_smul, hδ]) (fun y hy ↦ ?_) fun u ↦ ?_
  · rw [mem_ofPred_eq] at hy
    simp [δ, inner_smul_right, lp.inner_single_right, hy]
  · refine ⟨u - (u 0).im • Complex.I • δ, ?_, (u 0).im, (sub_add_cancel _ _).symm⟩
    change (u 0 - (u 0).im • (Complex.I • δ 0)).im = 0
    simp [hδ₀]

end CftAnyons
