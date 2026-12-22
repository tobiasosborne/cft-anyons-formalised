/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.ForMathlib.StrongSeparability
import CftAnyons.ForMathlib.VonNeumannAlgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-element bases for expectations of finite index

A normal conditional expectation `E` of `M` onto `N` that satisfies the Pimsner-Popa inequality has
a one-element basis `m` if the Hilbert space is separable and `N` contains infinitely many
isometries with orthogonal ranges. A basis `m` gives the canonical endomorphism `a ↦ E(m* a m)`, it
is unique up to a unitary of `N`, and if the relative commutant is trivial then `E` is the only
normal conditional expectation.

For the existence we choose one element `a` of `M` such that `E(a* a)` is injective and every
`x` in `M` is a strong limit of elements `a b`, `b ∈ N`, up to linear combinations. Then `m` is the
isometric part in the polar decomposition `a = m h`, `h = E(a* a)^{1/2}`, for the `N`-valued inner
product `E(x* y)`.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped InnerProductSpace Topology

namespace CftAnyons.IsNormalExpectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-! ### Rules for an expectation -/

private theorem map_mul_right (hE : IsNormalExpectation N M E) {x b : H →L[ℂ] H} (hx : x ∈ M)
    (hb : b ∈ N) : E (x * b) = E x * b := by
  simpa using hE.bimodule 1 (one_mem N) x hx b hb

private theorem map_mul_left (hE : IsNormalExpectation N M E) {x b : H →L[ℂ] H} (hx : x ∈ M)
    (hb : b ∈ N) : E (b * x) = b * E x := by
  simpa using hE.bimodule b hb x hx 1 (one_mem N)

private theorem map_sub (hE : IsNormalExpectation N M E) {x y : H →L[ℂ] H} (hx : x ∈ M)
    (hy : y ∈ M) : E (x - y) = E x - E y := by
  have h := hE.map_add (x - y) (sub_mem hx hy) y hy
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private theorem map_one (hE : IsNormalExpectation N M E) : E 1 = 1 := hE.of_mem 1 (one_mem N)

/-- The Schwarz inequality for a conditional expectation. -/
private theorem star_mul_self_le (hE : IsNormalExpectation N M E) {x : H →L[ℂ] H} (hx : x ∈ M) :
    star (E x) * E x ≤ E (star x * x) := by
  have hd := hE.mem x hx
  have hdM := hE.le hd
  have h := hE.nonneg _ (mul_mem (star_mem (sub_mem hx hdM)) (sub_mem hx hdM))
    (star_mul_self_nonneg (x - E x))
  rw [star_sub, sub_mul, mul_sub, mul_sub,
    hE.map_sub (sub_mem (mul_mem (star_mem hx) hx) (mul_mem (star_mem hx) hdM))
      (sub_mem (mul_mem (star_mem hdM) hx) (mul_mem (star_mem hdM) hdM)),
    hE.map_sub (mul_mem (star_mem hx) hx) (mul_mem (star_mem hx) hdM),
    hE.map_sub (mul_mem (star_mem hdM) hx) (mul_mem (star_mem hdM) hdM),
    hE.map_mul_right (star_mem hx) hd, hE.map_mul_left hx (star_mem hd), hE.map_star x hx,
    hE.of_mem _ (mul_mem (star_mem hd) hd), sub_self, sub_zero] at h
  exact sub_nonneg.1 h

/-! ### Consequences of a basis -/

section Basis

variable {m : H →L[ℂ] H}

/-- An expectation with a one-element basis is faithful. -/
private theorem eq_zero_of_basis (hE : IsNormalExpectation N M E) (hm : IsExpectationBasis M E m)
    {x : H →L[ℂ] H} (hx : x ∈ M) (h : E (star x * x) = 0) : x = 0 := by
  have hmx := mul_mem (star_mem hm.mem) hx
  have h₁ : star (E (star m * x)) * E (star m * x) = 0 := by
    rw [← hE.map_star _ hmx, ← hE.map_mul_right (star_mem hmx) (hE.mem _ hmx), star_mul, star_star,
      mul_assoc, hm.expand x hx, h]
  rw [← hm.expand x hx, star_mul_self_eq_zero.1 h₁, mul_zero]

private theorem mul_map_star (hm : IsExpectationBasis M E m) : m * E (star m) = 1 := by
  simpa using hm.expand 1 (one_mem M)

/-- A one-element basis `m` for the expectation `E` of `M` onto `N` gives the canonical
endomorphism `a ↦ E(m* a m)`, a normal unital star homomorphism of `M` into `N`.
`module: expectation-basis.hom` -/
theorem canonical_hom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {m : H →L[ℂ] H}
    (hm : IsExpectationBasis M E m) :
    (∀ a ∈ M, E (star m * a * m) ∈ N) ∧ E (star m * 1 * m) = 1 ∧
    (∀ a ∈ M, ∀ b ∈ M, E (star m * (a + b) * m) = E (star m * a * m) + E (star m * b * m)) ∧
    (∀ z : ℂ, ∀ a ∈ M, E (star m * (z • a) * m) = z • E (star m * a * m)) ∧
    (∀ a ∈ M, ∀ b ∈ M, E (star m * (a * b) * m) = E (star m * a * m) * E (star m * b * m)) ∧
    (∀ a ∈ M, E (star m * star a * m) = star (E (star m * a * m))) ∧
    IsNormalOn (M : Set (H →L[ℂ] H)) fun a ↦ E (star m * a * m) := by
  have hmem {a : H →L[ℂ] H} (ha : a ∈ M) : star m * a * m ∈ M :=
    mul_mem (mul_mem (star_mem hm.mem) ha) hm.mem
  refine ⟨fun a ha ↦ hE.mem _ (hmem ha), by simpa using hm.unit, fun a ha b hb ↦ ?_,
    fun z a ha ↦ ?_, fun a ha b hb ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · rw [mul_add, add_mul, hE.map_add _ (hmem ha) _ (hmem hb)]
  · rw [mul_smul_comm, smul_mul_assoc, hE.map_smul z _ (hmem ha)]
  · rw [← hE.map_mul_right (hmem ha) (hE.mem _ (hmem hb)), mul_assoc (star m) b,
      mul_assoc (star m * a), hm.expand _ (mul_mem hb hm.mem)]
    simp only [mul_assoc]
  · rw [← hE.map_star _ (hmem ha)]
    simp only [star_mul, star_star, mul_assoc]
  · refine hE.normal.comp ((IsNormalOn.id _).mul (star m) m) fun r ↦
      ⟨‖star m‖ * r * ‖m‖, fun a ha hr ↦ ⟨hmem ha, ?_⟩⟩
    refine (norm_mul_le _ _).trans ?_
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr)

/-- For a one-element basis `m` the element `w = E(m*)` is an isometry in `N` that intertwines the
identity of `N` with the canonical endomorphism. `module: expectation-basis.isometry` -/
theorem canonical_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {m : H →L[ℂ] H}
    (hm : IsExpectationBasis M E m) :
    E (star m) ∈ N ∧ star (E (star m)) * E (star m) = 1 ∧
      ∀ b ∈ N, E (star m * b * m) * E (star m) = E (star m) * b := by
  have hs := star_mem hm.mem
  have hw := hE.mem _ hs
  refine ⟨hw, ?_, fun b hb ↦ ?_⟩
  · rw [← hE.map_star _ hs, star_star, ← hE.map_mul_right hm.mem hw, mul_map_star hm, hE.map_one]
  · have hsb := mul_mem hs (hE.le hb)
    rw [← hE.map_mul_right (mul_mem hsb hm.mem) hw, mul_assoc (star m * b), mul_map_star hm,
      mul_one, hE.map_mul_right hs hb]

private theorem star_coefficient_mul_self (hE : IsNormalExpectation N M E) {m₂ : H →L[ℂ] H}
    (hm : IsExpectationBasis M E m) (hm₂ : IsExpectationBasis M E m₂) :
    star (E (star m * m₂)) * E (star m * m₂) = 1 := by
  have h := mul_mem (star_mem hm.mem) hm₂.mem
  rw [← hE.map_star _ h, ← hE.map_mul_right (star_mem h) (hE.mem _ h), star_mul, star_star,
    mul_assoc, hm.expand m₂ hm₂.mem, hm₂.unit]

/-- Two one-element bases for the same expectation differ by a unitary of `N`.
`module: expectation-basis.change` -/
theorem exists_unitary_of_bases {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {m m₂ : H →L[ℂ] H}
    (hm : IsExpectationBasis M E m) (hm₂ : IsExpectationBasis M E m₂) :
    ∃ v ∈ N, v ∈ unitary (H →L[ℂ] H) ∧ m₂ = m * v := by
  have h := mul_mem (star_mem hm.mem) hm₂.mem
  refine ⟨E (star m * m₂), hE.mem _ h, Unitary.mem_iff.2
    ⟨hE.star_coefficient_mul_self hm hm₂, ?_⟩, (hm.expand m₂ hm₂.mem).symm⟩
  have h' := hE.star_coefficient_mul_self hm₂ hm
  rwa [← hE.map_star _ (mul_mem (star_mem hm₂.mem) hm.mem), star_mul, star_star,
    show E (star m₂ * m) = star (E (star m * m₂)) by
      rw [← hE.map_star _ h, star_mul, star_star]] at h'

/-- If the relative commutant of `N` in `M` is trivial, then an expectation with a one-element basis
is the only normal conditional expectation of `M` onto `N`. `module: expectation-basis.unique` -/
theorem eqOn_of_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H}
    {E F : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {m : H →L[ℂ] H}
    (hm : IsExpectationBasis M E m)
    (hirr : ∀ x ∈ M, (∀ b ∈ N, Commute x b) → ∃ z : ℂ, x = z • 1)
    (hF : IsNormalExpectation N M F) : EqOn F E M := by
  have hs := star_mem hm.mem
  have hFm := hF.mem m hm.mem
  -- `F` is `E` with the density `k = F(m) m*`
  obtain ⟨k, hk, key⟩ : ∃ k ∈ M, ∀ y ∈ M, F y = E (k * y) := by
    refine ⟨F m * star m, mul_mem (hE.le hFm) hs, fun y hy ↦ ?_⟩
    have hsy := mul_mem hs hy
    rw [mul_assoc, hE.map_mul_left hsy hFm, ← hF.map_mul_right hm.mem (hE.mem _ hsy),
      hm.expand y hy]
  obtain ⟨z, rfl⟩ := hirr k hk fun b hbN ↦ by
    have hb := hE.le hbN
    have hbk := mul_mem hb hk
    have hkb := mul_mem hk hb
    have hd := star_mem (sub_mem hbk hkb)
    have h₀ := hE.eq_zero_of_basis hm hd <| by
      rw [star_star, sub_mul, hE.map_sub (mul_mem hbk hd) (mul_mem hkb hd), mul_assoc b,
        hE.map_mul_left (mul_mem hk hd) hbN, ← key _ hd, mul_assoc k, ← key _ (mul_mem hb hd),
        hF.map_mul_left hd hbN, sub_self]
    exact (sub_eq_zero.1 (star_eq_zero.1 h₀)).symm
  have hz : z • (1 : H →L[ℂ] H) = 1 := by
    have h := key 1 (one_mem M)
    rwa [mul_one, hF.map_one, hE.map_smul z 1 (one_mem M), hE.map_one, eq_comm] at h
  intro x hx
  rw [key x hx, hz, one_mul]

end Basis

/-! ### Existence of a basis -/

/-- An element `a` of `M` with injective `E(a* a)` has a polar decomposition `a = m h` for the
`N`-valued inner product, and `m` reproduces `a`. -/
private theorem exists_polar (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {a : H →L[ℂ] H} (ha : a ∈ M)
    (hinj : ∀ ξ, E (star a * a) ξ = 0 → ξ = 0) :
    ∃ m ∈ M, E (star m * m) = 1 ∧ m * E (star m * a) = a := by
  have haa := mul_mem (star_mem ha) ha
  have hT := hE.nonneg _ haa (star_mul_self_nonneg a)
  obtain ⟨h, hhN, hh, hhT⟩ : ∃ h ∈ N, star h = h ∧ h * h = E (star a * a) := by
    have : IsClosed (N.toStarSubalgebra : Set (H →L[ℂ] H)) := N.isClosed
    refine ⟨CFC.sqrt (E (star a * a)), ?_, (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self _ hT⟩
    rw [CFC.sqrt_eq_real_sqrt _ hT, cfcₙ_eq_cfc]
    exact cfc_mem (𝕜' := ℂ) (s := N.toStarSubalgebra) _ (hE.mem _ haa)
  have hhM := hE.le hhN
  have hdense : DenseRange h := by
    have h₀ : h.rangeᗮ = ⊥ := by
      rw [orthogonal_range, ← star_eq_adjoint, hh, LinearMap.ker_eq_bot']
      intro ξ hξ
      refine hinj ξ ?_
      rw [← hhT, mul_apply_eq_comp, show h ξ = 0 from hξ, _root_.map_zero]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2
      (Submodule.topologicalClosure_eq_top_iff.2 h₀)
  have cancel {x y : H →L[ℂ] H} (hxy : x * h = y * h) : x = y :=
    DFunLike.coe_injective (hdense.equalizer x.continuous y.continuous
      (funext fun ξ ↦ congr($hxy ξ)))
  have hbound (ξ : H) : ‖a ξ‖ ≤ (√c)⁻¹ * ‖h ξ‖ := by
    have h₁ := (le_def.1 (hb _ haa (star_mul_self_nonneg a))).re_inner_nonneg_left ξ
    have h₂ : c * ‖a ξ‖ ^ 2 ≤ ‖h ξ‖ ^ 2 := by
      have h₃ : ⟪(h * h) ξ, ξ⟫_ℂ = ⟪h ξ, h ξ⟫_ℂ := by
        rw [mul_apply_eq_comp, ← adjoint_inner_right, ← star_eq_adjoint, hh]
      have h₄ : ⟪(star a * a) ξ, ξ⟫_ℂ = ⟪a ξ, a ξ⟫_ℂ := by
        rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_left]
      rw [← hhT, sub_apply, inner_sub_left, h₃, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) c,
        inner_smul_left, h₄, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h₁
      simpa [← Complex.ofReal_pow] using h₁
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.2 hc), mul_comm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rwa [mul_pow, Real.sq_sqrt hc.le]
  let m : H →L[ℂ] H := (a : H →ₗ[ℂ] H).extendOfNorm (h : H →ₗ[ℂ] H)
  have hmh : m * h = a := ContinuousLinearMap.ext fun ξ ↦
    LinearMap.extendOfNorm_eq (f := (a : H →ₗ[ℂ] H)) (e := (h : H →ₗ[ℂ] H)) hdense
      ⟨(√c)⁻¹, hbound⟩ ξ
  have hmM : m ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro u hu
    rw [VonNeumannAlgebra.mem_commutant_iff] at hu
    exact cancel <| by rw [mul_assoc, hmh, mul_assoc, ← hu h hhM, ← mul_assoc, hmh, hu a ha]
  have hmm := mul_mem (star_mem hmM) hmM
  have hone : E (star m * m) = 1 := by
    have h₁ : h * E (star m * m) = h := cancel <| by
      rw [hhT, ← hE.bimodule h hhN _ hmm h hhN, ← hmh, star_mul, hh]
      simp only [mul_assoc]
    refine cancel ?_
    have h₂ := congr(star $h₁)
    rwa [star_mul, hh, ← hE.map_star _ hmm, star_mul, star_star, ← one_mul h, ← mul_assoc,
      mul_one] at h₂
  refine ⟨m, hmM, hone, ?_⟩
  rw [← hmh, ← mul_assoc (star m), hE.map_mul_right hmm hhN, hone, one_mul]

/-- The projection of `N` onto the common kernel of the adjoints of a family in `N`. -/
private theorem exists_projection {ι : Type*} {s : ι → H →L[ℂ] H} (hs : ∀ n, s n ∈ N) :
    ∃ e ∈ N, star e = e ∧ e * e = e ∧ (∀ n, star (s n) * e = 0) ∧
      ∀ ξ, (∀ n, star (s n) ξ = 0) → e ξ = ξ := by
  let K : Submodule ℂ H := ⨅ n, (star (s n)).ker
  have hKc : IsClosed (K : Set H) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ (star (s n)).isClosed_ker
  have : CompleteSpace K := hKc.completeSpace_coe
  have hK {ξ : H} : ξ ∈ K ↔ ∀ n, star (s n) ξ = 0 := by simp [K]
  have he : IsStarProjection K.starProjection := isStarProjection_starProjection
  refine ⟨K.starProjection, ?_, he.isSelfAdjoint.star_eq, he.isIdempotentElem.eq, fun n ↦ ?_,
    fun ξ hξ ↦ Submodule.starProjection_eq_self_iff.2 (hK.2 hξ)⟩
  · refine (VonNeumannAlgebra.IsStarProjection.mem_iff he N).2 fun y hy ↦ ?_
    rw [Submodule.range_starProjection]
    intro ξ hξ
    refine hK.2 fun n ↦ ?_
    have h := congr($((VonNeumannAlgebra.mem_commutant_iff.1 hy) _ (star_mem (hs n))) ξ)
    simpa [hK.1 hξ n] using h
  · ext ξ
    exact hK.1 (Submodule.starProjection_apply_mem K ξ) n

/-- An operator that annihilates the ranges of a family and the common kernel of the adjoints
vanishes. -/
private theorem eq_zero_of_mul_eq_zero {ι : Type*} {s : ι → H →L[ℂ] H} {e x : H →L[ℂ] H}
    (he : star e = e) (hse : ∀ ξ, (∀ n, star (s n) ξ = 0) → e ξ = ξ) (hxs : ∀ n, x * s n = 0)
    (hxe : x * e = 0) : x = 0 := by
  refine star_eq_zero.1 (ContinuousLinearMap.ext fun ξ ↦ ?_)
  have h₁ : e * star x = 0 := by simpa [he] using congr(star $hxe)
  have h₂ (n : ι) : star (s n) * star x = 0 := by simpa using congr(star $(hxs n))
  rw [← hse (star x ξ) fun n ↦ congr($(h₂ n) ξ)]
  exact congr($h₁ ξ)

private theorem norm_le_one {s : H →L[ℂ] H} (hs : star s * s = 1) : ‖s‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq, ← CStarRing.norm_star_mul_self, hs, one_pow]
  exact norm_id_le

private theorem norm_add_smul_le {u s : H →L[ℂ] H} (hu : ‖u‖ ≤ 1) (hs : star s * s = 1) (n : ℕ) :
    ‖u + (1 / 2 : ℂ) ^ n • s‖ ≤ 2 := by
  have h : ‖(1 / 2 : ℂ) ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by norm_num)
  calc _ ≤ ‖u‖ + ‖(1 / 2 : ℂ) ^ n‖ * ‖s‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
    _ ≤ 1 + 1 * 1 := by gcongr; exact norm_le_one hs
    _ = 2 := by norm_num

/-- A bounded sequence `u` in `M` can be coded in one element `a` of `M`: from `a` and the
isometries `s n` one recovers each `u n` up to a small multiple of `s n`. -/
private theorem exists_generator {s u : ℕ → H →L[ℂ] H} (hs : ∀ n, s n ∈ M)
    (hss : ∀ m n, star (s m) * s n = if m = n then 1 else 0) (huM : ∀ n, u n ∈ M)
    (hu : ∀ n, ‖u n‖ ≤ 1) {e : H →L[ℂ] H} (heM : e ∈ M) (hee : e * e = e)
    (hes : ∀ n, star (s n) * e = 0) (he : star e = e) :
    ∃ a ∈ M, a * e = e ∧
      ∀ n, a * s n = (1 / 2 : ℂ) ^ n • (u n + (1 / 2 : ℂ) ^ n • s n) := by
  let f (n : ℕ) : H →L[ℂ] H := (1 / 2 : ℂ) ^ n • ((u n + (1 / 2 : ℂ) ^ n • s n) * star (s n))
  have hsmul (z : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : z • x ∈ M := M.toStarSubalgebra.smul_mem hx z
  have hfM (n : ℕ) : f n ∈ M :=
    hsmul _ (mul_mem (add_mem (huM n) (hsmul _ (hs n))) (star_mem (hs n)))
  have hf : Summable f := by
    refine .of_norm_bounded (summable_geometric_two.mul_right 2) fun n ↦ ?_
    have hsn : star (s n) * s n = 1 := by simp [hss]
    rw [norm_smul, show ‖(1 / 2 : ℂ) ^ n‖ = (1 / 2) ^ n by simp]
    gcongr
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact (mul_le_mul (norm_add_smul_le (hu n) hsn n) (norm_le_one hsn) (norm_nonneg _)
      zero_le_two).trans_eq (mul_one 2)
  refine ⟨∑' n, f n + e, add_mem ?_ heM, ?_, fun n ↦ ?_⟩
  · exact M.isClosed.mem_of_tendsto hf.hasSum (.of_forall fun t ↦ sum_mem fun n _ ↦ hfM n)
  · have h (n : ℕ) : f n * e = 0 := by rw [smul_mul_assoc, mul_assoc, hes, mul_zero, smul_zero]
    rw [add_mul, ← hf.tsum_mul_right, hee, tsum_congr h, tsum_zero, zero_add]
  · have h (k : ℕ) : f k * s n = if k = n then
        (1 / 2 : ℂ) ^ n • (u n + (1 / 2 : ℂ) ^ n • s n) else 0 := by
      rw [smul_mul_assoc, mul_assoc, hss]
      split_ifs with hk
      · rw [mul_one, hk]
      · rw [mul_zero, smul_zero]
    have hen : e * s n = 0 := by simpa [he] using congr(star $(hes n))
    rw [add_mul, ← hf.tsum_mul_right, hen, add_zero, tsum_congr h, tsum_ite_eq]

/-- An expectation of finite index on a separable space has a one-element basis if the subalgebra
contains infinitely many isometries with orthogonal ranges. `module: expectation-basis.exists` -/
theorem exists_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {s : ℕ → H →L[ℂ] H} (hs : ∀ n, s n ∈ N)
    (hss : ∀ m n, star (s m) * s n = if m = n then 1 else 0) :
    ∃ m, IsExpectationBasis M E m := by
  have hsM n := hE.le (hs n)
  have hsmul (z : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : z • x ∈ M := M.toStarSubalgebra.smul_mem hx z
  have hE₀ : E 0 = 0 := hE.of_mem 0 (zero_mem N)
  -- a strongly dense sequence `u` in the unit ball of the kernel of `E`, with repetitions
  let S : Set (H →L[ℂ] H) := {x | x ∈ M ∧ E x = 0 ∧ ‖x‖ ≤ 1}
  obtain ⟨u, huS, hudense⟩ := exists_seq_forall_tendsto_apply (S := S) (r := 1)
    ⟨0, zero_mem M, hE₀, by simp⟩ fun x hx ↦ hx.2.2
  obtain ⟨e, heN, he, hee, hes, hse⟩ := exists_projection hs
  obtain ⟨a, haM, hae, has⟩ := exists_generator (u := fun n ↦ u n.unpair.1) hsM hss
    (fun n ↦ (huS _).1) (fun n ↦ (huS _).2.2) (hE.le heN) hee hes he
  let z (n : ℕ) : H →L[ℂ] H := u n.unpair.1 + (1 / 2 : ℂ) ^ n • s n
  have hzM (n : ℕ) : z n ∈ M := add_mem (huS _).1 (hsmul _ (hsM n))
  have haz (n : ℕ) : a * ((2 : ℂ) ^ n • s n) = z n := by
    rw [mul_smul_comm, has, smul_smul, ← mul_pow]
    norm_num [z]
  -- the value `E a` is injective, since it is diagonal for the ranges of the `s n` and `e`
  have hinj (ξ : H) (hξ : E (star a * a) ξ = 0) : ξ = 0 := by
    have h₁ : E a ξ = 0 := by
      have h := (le_def.1 (hE.star_mul_self_le haM)).re_inner_nonneg_left ξ
      rw [sub_apply, hξ, zero_sub, inner_neg_left, mul_apply_eq_comp, star_eq_adjoint,
        adjoint_inner_left, inner_self_eq_norm_sq_to_K] at h
      have h' : ‖E a ξ‖ ^ 2 ≤ 0 := by simpa [← Complex.ofReal_pow] using h
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h' (sq_nonneg _)))
    have h₂ : E a * e = e := by rw [← hE.map_mul_right haM heN, hae, hE.of_mem e heN]
    have h₃ (n : ℕ) : E a * s n = ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • s n := by
      rw [← hE.map_mul_right haM (hs n), has, hE.map_smul _ _ (hzM n),
        hE.map_add _ (huS _).1 _ (hsmul _ (hsM n)), (huS _).2.1, zero_add,
        hE.map_smul _ _ (hsM n), hE.of_mem _ (hs n), smul_smul]
    have h₄ (n : ℕ) : star (s n) * E a = ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • star (s n) := by
      refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero he hse (fun k ↦ ?_) ?_)
      · rw [sub_mul, mul_assoc, h₃, mul_smul_comm, smul_mul_assoc, hss]
        split_ifs with h
        · rw [h, sub_self]
        · rw [smul_zero, smul_zero, sub_self]
      · rw [sub_mul, mul_assoc, h₂, smul_mul_assoc, hes, smul_zero, sub_self]
    have h₅ : e * E a = e := by
      have hes' (n : ℕ) : e * s n = 0 := by simpa [he] using congr(star $(hes n))
      refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero he hse (fun k ↦ ?_) ?_)
      · rw [sub_mul, mul_assoc, h₃, mul_smul_comm, hes', smul_zero, sub_self]
      · rw [sub_mul, mul_assoc, h₂, sub_self]
    have h₆ : e ξ = ξ := hse ξ fun n ↦ by
      have h : ((1 / 2 : ℂ) ^ n * (1 / 2 : ℂ) ^ n) • star (s n) ξ = 0 := by
        rw [← smul_apply, ← h₄, mul_apply_eq_comp, h₁, _root_.map_zero]
      exact (smul_eq_zero.1 h).resolve_left (by simp)
    rw [← h₆, ← h₅, mul_apply_eq_comp, h₁, _root_.map_zero]
  obtain ⟨m, hmM, hmone, hma⟩ := hE.exists_polar hc hb haM hinj
  refine ⟨m, hmM, hmone, ?_⟩
  -- the set of `x` in `M` that `m` reproduces is a right `N`-module, closed in the strong topology
  have hms := star_mem hmM
  have hmul {x b : H →L[ℂ] H} (hx : x ∈ M) (h : m * E (star m * x) = x) (hbN : b ∈ N) :
      m * E (star m * (x * b)) = x * b := by
    rw [← mul_assoc, hE.map_mul_right (mul_mem hms hx) hbN, ← mul_assoc, h]
  have hlin {x y : H →L[ℂ] H} (t : ℂ) (hx : x ∈ M) (hy : y ∈ M) :
      m * E (star m * (x + t • y)) = m * E (star m * x) + t • (m * E (star m * y)) := by
    rw [mul_add, mul_smul_comm, hE.map_add _ (mul_mem hms hx) _ (hsmul t (mul_mem hms hy)),
      hE.map_smul t _ (mul_mem hms hy), mul_add, mul_smul_comm]
  have hclosed {v : ℕ → H →L[ℂ] H} {x : H →L[ℂ] H} (hv : ∀ n, v n ∈ M) (hv₂ : ∀ n, ‖v n‖ ≤ 2)
      (hx : x ∈ M) (hx₂ : ‖x‖ ≤ 2) (h : ∀ n, m * E (star m * v n) = v n)
      (hlim : ∀ ξ, Tendsto (fun n ↦ v n ξ) atTop (𝓝 (x ξ))) : m * E (star m * x) = x := by
    ext ξ
    have hle {y : H →L[ℂ] H} (hy : ‖y‖ ≤ 2) : ‖star m * y‖ ≤ ‖star m‖ * 2 :=
      (norm_mul_le _ _).trans (by gcongr)
    have h₁ := hE.normal.tendsto_apply (l := atTop) (a := fun n ↦ star m * v n)
      (.of_forall fun n ↦ ⟨mul_mem hms (hv n), hle (hv₂ n)⟩) ⟨mul_mem hms hx, hle hx₂⟩
      (fun η ↦ ((star m).continuous.tendsto _).comp (hlim η)) ξ
    refine tendsto_nhds_unique (((m.continuous.tendsto _).comp h₁).congr fun n ↦ ?_) (hlim ξ)
    exact congr($(h n) ξ)
  have hz (n : ℕ) : m * E (star m * z n) = z n := by
    rw [← haz]
    exact hmul haM hma (N.toStarSubalgebra.smul_mem (hs n) _)
  have hsn (n : ℕ) : star (s n) * s n = 1 := by simp [hss]
  have hu (i : ℕ) : m * E (star m * u i) = u i := by
    refine hclosed (v := fun n ↦ z (Nat.pair i n)) (fun n ↦ hzM _)
      (fun n ↦ norm_add_smul_le (huS _).2.2 (hsn _) _) (huS i).1
      ((huS i).2.2.trans one_le_two) (fun n ↦ hz _) fun ξ ↦ ?_
    have h₀ : Tendsto (fun n ↦ ((1 / 2 : ℂ) ^ Nat.pair i n • s (Nat.pair i n)) ξ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ (1 / 2 : ℝ) ^ n * ‖ξ‖) (fun n ↦ ?_) ?_
      · rw [smul_apply, norm_smul, norm_pow]
        refine mul_le_mul ?_ (((s _).le_of_opNorm_le (norm_le_one (hsn _)) ξ).trans_eq
          (one_mul _)) (norm_nonneg _) (by positivity)
        rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.right_le_pair i n)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
          (by norm_num)).mul_const ‖ξ‖
    simpa [z] using h₀.const_add (u i ξ)
  have hsP (n : ℕ) : m * E (star m * s n) = s n := by
    have h := hz n
    rw [hlin _ (huS _).1 (hsM n), hu] at h
    exact smul_right_injective _ (pow_ne_zero n (by norm_num : (1 / 2 : ℂ) ≠ 0))
      (add_left_cancel h)
  have h1 : m * E (star m * 1) = 1 := by
    rw [mul_one]
    refine sub_eq_zero.1 (eq_zero_of_mul_eq_zero he hse (fun n ↦ ?_) ?_)
    · rw [sub_mul, mul_assoc, ← hE.map_mul_right hms (hs n), hsP, one_mul, sub_self]
    · have h := hmul haM hma heN
      rw [hae] at h
      rw [sub_mul, mul_assoc, ← hE.map_mul_right hms heN, h, one_mul, sub_self]
  have hN {b : H →L[ℂ] H} (hbN : b ∈ N) : m * E (star m * b) = b := by
    simpa using hmul (one_mem M) h1 hbN
  have hker {x : H →L[ℂ] H} (hx : x ∈ S) : m * E (star m * x) = x := by
    obtain ⟨φ, hφ⟩ := hudense x hx
    exact hclosed (fun n ↦ (huS (φ n)).1) (fun n ↦ (huS _).2.2.trans one_le_two) hx.1
      (hx.2.2.trans one_le_two) (fun n ↦ hu _) hφ
  intro x hx
  have hEx := hE.mem x hx
  have hy : x - E x ∈ M := sub_mem hx (hE.le hEx)
  have hr : (0 : ℝ) < ‖x - E x‖ + 1 := by positivity
  let t : ℂ := (‖x - E x‖ + 1 : ℝ)
  have ht : t ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hyS : t⁻¹ • (x - E x) ∈ S := by
    refine ⟨hsmul _ hy, ?_, ?_⟩
    · rw [hE.map_smul _ _ hy, hE.map_sub hx (hE.le hEx), hE.of_mem _ hEx, sub_self, smul_zero]
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_le_one₀ hr]
      linarith
  have hsum : x = E x + t • t⁻¹ • (x - E x) := by rw [smul_inv_smul₀ ht, add_sub_cancel]
  rw [hsum, hlin t (hE.le hEx) hyS.1, hker hyS, hN hEx]

end CftAnyons.IsNormalExpectation
