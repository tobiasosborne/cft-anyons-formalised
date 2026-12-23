/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FiniteIndex
import CftAnyons.ForMathlib.FiniteDimensionalStarSubalgebra
import CftAnyons.ForMathlib.NonnegScalarOperator
import CftAnyons.ForMathlib.VonNeumannAlgebraCut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! # The intertwiners of a canonical endomorphism form a finite-dimensional space

For two intertwiners `t`, `t'` the operator `t * star t'` is scalar, which is an inner product on
the space. For orthonormal `t` the elements `star t * t` are orthogonal projections, the elements
`h t = E (star t * t)` satisfy `c ≤ ‖h t‖` and have a sum of at most one, and `m * h t * star m` is
a scalar of norm at least `‖h t‖`. So there are at most `‖m‖ ^ 2 / c` of them.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsNormalExpectation

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

private theorem map_mul_right (hE : IsNormalExpectation N M E) {x b : H →L[ℂ] H} (hx : x ∈ M)
    (hb : b ∈ N) : E (x * b) = E x * b := by
  simpa using hE.bimodule 1 (one_mem N) x hx b hb

private theorem map_mul_left (hE : IsNormalExpectation N M E) {x b : H →L[ℂ] H} (hx : x ∈ M)
    (hb : b ∈ N) : E (b * x) = b * E x := by
  simpa using hE.bimodule b hb x hx 1 (one_mem N)

private theorem mono (hE : IsNormalExpectation N M E) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M)
    (h : x ≤ y) : E x ≤ E y := by
  have h₁ := hE.nonneg _ (sub_mem hy hx) (sub_nonneg.2 h)
  have h₂ := hE.map_add _ (sub_mem hy hx) _ hx
  rw [sub_add_cancel] at h₂
  rw [h₂]
  exact le_add_of_nonneg_left h₁

private theorem map_finset_sum (hE : IsNormalExpectation N M E) {ι : Type*} (s : Finset ι)
    {x : ι → H →L[ℂ] H} (hx : ∀ i ∈ s, x i ∈ M) : E (∑ i ∈ s, x i) = ∑ i ∈ s, E (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hE.of_mem 0 (zero_mem N)
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ M := fun j hj ↦ hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hE.map_add _ (hx i (Finset.mem_insert_self i s)) _ (sum_mem hs), ih hs]

end IsNormalExpectation

/-- The intertwiners: the elements `t` of `M` with `n * t = t * E (star m * n * m)` on `N`. -/
private def IsIntertwiner (N M : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (m t : H →L[ℂ] H) : Prop :=
  t ∈ M ∧ ∀ n ∈ N, n * t = t * E (star m * n * m)

section Intertwiner

variable {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H}

private theorem IsIntertwiner.star_mul_eq (hE : IsNormalExpectation N M E) (hm : m ∈ M)
    {t : H →L[ℂ] H} (ht : IsIntertwiner N M E m t) {n : H →L[ℂ] H} (hn : n ∈ N) :
    star t * n = E (star m * n * m) * star t := by
  have h := congr(star $(ht.2 _ (star_mem hn)))
  rwa [star_mul, star_star, star_mul, ← hE.map_star _
    (mul_mem (mul_mem (star_mem hm) (hE.le (star_mem hn))) hm), star_mul, star_mul, star_star,
    star_star, ← mul_assoc] at h

/-- The product `t * star t'` of intertwiners is scalar. -/
private theorem IsIntertwiner.exists_mul_star_eq (hE : IsNormalExpectation N M E) (hm : m ∈ M)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) {t t' : H →L[ℂ] H}
    (ht : IsIntertwiner N M E m t) (ht' : IsIntertwiner N M E m t') :
    ∃ a : ℂ, t * star t' = a • 1 := by
  refine hN _ (mul_mem ht.1 (star_mem ht'.1)) (VonNeumannAlgebra.mem_commutant_iff.2 fun n hn ↦ ?_)
  rw [← mul_assoc, ht.2 n hn, mul_assoc t, mul_assoc t, ht'.star_mul_eq hE hm hn]

private theorem IsIntertwiner.mul_star_self (hE : IsNormalExpectation N M E) (hm : m ∈ M)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) {t : H →L[ℂ] H}
    (ht : IsIntertwiner N M E m t) : t * star t = (‖t‖ * ‖t‖) • 1 := by
  obtain ⟨a, ha⟩ := ht.exists_mul_star_eq hE hm hN ht
  rw [← CStarRing.norm_self_mul_star]
  exact ContinuousLinearMap.eq_norm_smul_one_of_nonneg (mul_star_self_nonneg t) ha

/-- For a normalised intertwiner `t` the operator `m * E (star t * t) * star m` is a scalar of size
at least `c`. -/
private theorem exists_smul_one_eq [Nontrivial H] (hE : IsNormalExpectation N M E) {c : ℝ}
    (hc : 0 < c) (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) (hm : IsExpectationBasis M E m)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) {t : H →L[ℂ] H}
    (ht : IsIntertwiner N M E m t) (ht₁ : t * star t = 1) :
    ∃ d : ℝ, c ≤ d ∧ m * E (star t * t) * star m = d • 1 := by
  have heM : star t * t ∈ M := mul_mem (star_mem ht.1) ht.1
  have hh₀ : 0 ≤ E (star t * t) := hE.nonneg _ heM (star_mul_self_nonneg t)
  have hhN := hE.mem _ heM
  set h := E (star t * t) with hh
  have hrN : CFC.sqrt h ∈ N := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ hh₀]
    exact N.cfc_real_mem _ hhN
  have hrs : star (CFC.sqrt h) = CFC.sqrt h := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg h)).star_eq
  have hrr : CFC.sqrt h * CFC.sqrt h = h := CFC.sqrt_mul_sqrt_self h hh₀
  have hrM := hE.le hrN
  have hcomm n (hn : n ∈ N) : Commute (E (star m * n * m)) (CFC.sqrt h) := by
    have hθM : star m * n * m ∈ M := mul_mem (mul_mem (star_mem hm.mem) (hE.le hn)) hm.mem
    have hθ := hE.mem _ hθM
    have hch : Commute (E (star m * n * m)) h := by
      rw [commute_iff_eq, hh, ← hE.map_mul_left heM hθ, ← hE.map_mul_right heM hθ,
        ← mul_assoc, ← ht.star_mul_eq hE hm.mem hn, mul_assoc (star t), ht.2 n hn,
        ← mul_assoc (star t)]
    rw [CFC.sqrt]
    exact (Commute.cfcₙ_nnreal hch.symm _).symm
  have hmr : IsIntertwiner N M E m (m * CFC.sqrt h) := by
    refine ⟨mul_mem hm.mem hrM, fun n hn ↦ ?_⟩
    have hnm : m * E (star m * n * m) = n * m := by
      rw [mul_assoc]
      exact hm.expand _ (mul_mem (hE.le hn) hm.mem)
    rw [← mul_assoc, ← hnm, mul_assoc m, (hcomm n hn).eq, ← mul_assoc m]
  refine ⟨‖m * CFC.sqrt h‖ * ‖m * CFC.sqrt h‖, ?_, ?_⟩
  · -- `h = E (star (m r) * (m r)) ≤ ‖m r‖ ^ 2` for the square root `r` of `h`
    have h₁ : E (star (m * CFC.sqrt h) * (m * CFC.sqrt h)) = h := by
      rw [star_mul, hrs, mul_assoc, ← mul_assoc (star m),
        hE.map_mul_left (mul_mem (mul_mem (star_mem hm.mem) hm.mem) hrM) hrN,
        hE.map_mul_right (mul_mem (star_mem hm.mem) hm.mem) hrN, hm.unit, one_mul, hrr]
    have h₂ : h ≤ (‖m * CFC.sqrt h‖ * ‖m * CFC.sqrt h‖) • 1 := by
      have hN₁ : (‖m * CFC.sqrt h‖ * ‖m * CFC.sqrt h‖) • (1 : H →L[ℂ] H) ∈ N := by
        rw [← Complex.coe_smul]
        exact N.toStarSubalgebra.smul_mem (one_mem N) _
      have h := hE.mono (mul_mem (star_mem hmr.1) hmr.1) (hE.le hN₁) (by
        have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (a := m * CFC.sqrt h)
        rwa [Algebra.algebraMap_eq_smul_one, pow_two] at h)
      rwa [h₁, hE.of_mem _ hN₁] at h
    have h₃ := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      ((hb _ heM (star_mul_self_nonneg t)).trans h₂) (smul_nonneg hc.le (star_mul_self_nonneg t))
    have hn₁ : ‖star t * t‖ = 1 := by
      rw [CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star, ht₁, norm_one]
    rwa [norm_smul, norm_smul, hn₁, norm_one, mul_one, mul_one, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (mul_self_nonneg _)] at h₃
  · rw [← hmr.mul_star_self hE hm.mem hN, star_mul, hrs, mul_assoc m (CFC.sqrt h),
      ← mul_assoc (CFC.sqrt h), hrr, mul_assoc]

/-- Orthonormal families of intertwiners have at most `‖m‖ ^ 2 / c` members. -/
private theorem card_mul_le [Nontrivial H] (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) (hm : IsExpectationBasis M E m)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) {s : Finset (H →L[ℂ] H)}
    (hs : ∀ t ∈ s, IsIntertwiner N M E m t) (hs₁ : ∀ t ∈ s, t * star t = 1)
    (hs₀ : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → t * star u = 0) : s.card * c ≤ ‖m‖ * ‖m‖ := by
  have heM t (ht : t ∈ s) : star t * t ∈ M := mul_mem (star_mem (hs t ht).1) (hs t ht).1
  have hh₀ t (ht : t ∈ s) : 0 ≤ E (star t * t) := hE.nonneg _ (heM t ht) (star_mul_self_nonneg t)
  -- the projections `star t * t` are orthogonal
  have hproj : IsStarProjection (∑ t ∈ s, star t * t) := by
    refine ⟨?_, isSelfAdjoint_sum s fun t _ ↦ .star_mul_self t⟩
    rw [IsIdempotentElem, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t ht fun u hu hut ↦ ?_]
    · rw [mul_assoc, ← mul_assoc t, hs₁ t ht, one_mul]
    · rw [mul_assoc, ← mul_assoc t, hs₀ t ht u hu hut.symm, zero_mul, mul_zero]
  have hsum : ∑ t ∈ s, E (star t * t) ≤ 1 := by
    rw [← hE.map_finset_sum s heM, ← hE.of_mem 1 (one_mem N)]
    exact hE.mono (sum_mem heM) (one_mem M) hproj.le_one
  have key t (ht : t ∈ s) := exists_smul_one_eq hE hc hb hm hN (hs t ht) (hs₁ t ht)
  choose! d hcd hd using key
  have hle : (∑ t ∈ s, d t) • (1 : H →L[ℂ] H) ≤ m * star m := by
    rw [Finset.sum_smul, ← Finset.sum_congr rfl hd, ← Finset.sum_mul, ← Finset.mul_sum]
    simpa using star_right_conjugate_le_conjugate hsum m
  have hd₀ : 0 ≤ ∑ t ∈ s, d t := Finset.sum_nonneg fun t ht ↦ hc.le.trans (hcd t ht)
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (smul_nonneg hd₀ zero_le_one)
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hd₀, CStarRing.norm_self_mul_star] at hn
  calc s.card * c = ∑ _t ∈ s, c := by simp
    _ ≤ ∑ t ∈ s, d t := Finset.sum_le_sum hcd
    _ ≤ ‖m‖ * ‖m‖ := hn

end Intertwiner

/-- Let `m` be a one-element basis for an expectation `E` of `M` onto `N` with the Pimsner-Popa
inequality, and let only scalars of `M` commute with `N`. Then every linear space of elements `t` of
`M` with `n * t = t * E (star m * n * m)` for all `n` in `N` is finite-dimensional.
`module: intertwiner-space-finite.main` -/
theorem IsExpectationBasis.finiteDimensional_of_intertwine {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {m : H →L[ℂ] H} (hm : IsExpectationBasis M E m)
    (hN : ∀ z ∈ M, z ∈ N.commutant → ∃ a : ℂ, z = a • 1) (T : Submodule ℂ (H →L[ℂ] H))
    (hT : ∀ t ∈ T, t ∈ M ∧ ∀ n ∈ N, n * t = t * E (star m * n * m)) :
    FiniteDimensional ℂ T := by
  classical
  rcases subsingleton_or_nontrivial H with hH | hH
  · have : Subsingleton (H →L[ℂ] H) := ⟨fun _ _ ↦ by ext x; exact Subsingleton.elim _ _⟩
    infer_instance
  have hT' t (ht : t ∈ T) : IsIntertwiner N M E m t := hT t ht
  -- a largest orthonormal family in `T`
  obtain ⟨s, ⟨hsT, hs₁, hs₀⟩, hmax⟩ := Finset.exists_forall_card_le
    (P := fun s : Finset (H →L[ℂ] H) ↦ (∀ t ∈ s, t ∈ T) ∧ (∀ t ∈ s, t * star t = 1) ∧
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → t * star u = 0) ⟨∅, by simp⟩ (n := ⌊‖m‖ * ‖m‖ / c⌋₊)
    fun s hs ↦ Nat.le_floor ((le_div_iff₀ hc).2
      (card_mul_le hE hc hb hm hN (fun t ht ↦ hT' t (hs.1 t ht)) hs.2.1 hs.2.2))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (s : Set (H →L[ℂ] H)))
    fun t ht ↦ ?_
  have hex u (hu : u ∈ s) : ∃ a : ℂ, t * star u = a • 1 :=
    (hT' t ht).exists_mul_star_eq hE hm.mem hN (hT' u (hsT u hu))
  choose! a ha using hex
  have hpT : ∑ u ∈ s, a u • u ∈ T := sum_mem fun u hu ↦ T.smul_mem _ (hsT u hu)
  suffices h : t - ∑ u ∈ s, a u • u = 0 by
    rw [sub_eq_zero.1 h]
    exact sum_mem fun u hu ↦ Submodule.smul_mem _ _ (Submodule.subset_span hu)
  by_contra hr
  set r := t - ∑ u ∈ s, a u • u with hr_def
  have hrT : r ∈ T := sub_mem ht hpT
  have hrs u (hu : u ∈ s) : r * star u = 0 := by
    rw [hr_def, sub_mul, ha u hu, Finset.sum_mul, Finset.sum_eq_single_of_mem u hu fun v hv hvu ↦ by
      rw [smul_mul_assoc, hs₀ v hv u hu hvu, smul_zero], smul_mul_assoc, hs₁ u hu, sub_self]
  -- the normalised remainder extends the family
  set q : H →L[ℂ] H := ((‖r‖⁻¹ : ℝ) : ℂ) • r with hq
  have hqs u (hu : u ∈ s) : q * star u = 0 := by rw [hq, smul_mul_assoc, hrs u hu, smul_zero]
  have hq₁ : q * star q = 1 := by
    have hr₀ : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
    rw [hq, Complex.coe_smul, star_smul, star_trivial, smul_mul_smul_comm,
      (hT' r hrT).mul_star_self hE hm.mem hN, smul_smul]
    rw [show ‖r‖⁻¹ * ‖r‖⁻¹ * (‖r‖ * ‖r‖) = 1 by field_simp, one_smul]
  have hsq u (hu : u ∈ s) : u * star q = 0 := by simpa using congr(star $(hqs u hu))
  have hqn : q ∉ s := fun h ↦ one_ne_zero (hq₁.symm.trans (hqs q h))
  have := hmax (insert q s) ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hqn] at this
    omega
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨T.smul_mem _ hrT, hsT⟩
  · exact (Finset.forall_mem_insert _ _ _).2 ⟨hq₁, hs₁⟩
  · intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with rfl | hu₁ <;> rcases Finset.mem_insert.1 hv with rfl | hv₁
    · exact absurd rfl huv
    · exact hqs v hv₁
    · exact hsq u hu₁
    · exact hs₀ u hu₁ v hv₁ huv

end CftAnyons
