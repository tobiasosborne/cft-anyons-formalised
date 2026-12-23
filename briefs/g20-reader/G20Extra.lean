import G20Index
import CftAnyons.Defs.FiniteIndex
import CftAnyons.Defs.FockRepresentation
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

open ContinuousLinearMap
namespace CftAnyons

/-- module 2, steps 1, 2 and 4 of 3.2 in the abstract: `v i` orthogonal unitaries of `M`, `b ∈ N` whose
conjugate `x = v* b v` is not in `N`, and `E (v j* b v) = 0` for `j ≠ i₀`. -/
theorem extra_place {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E)
    {c : ℝ} (hc : 0 < c) (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {ι : Type*} [Fintype ι]
    {v : ι → H →L[ℂ] H} (hv : ∀ i, v i ∈ M) (hvu : ∀ i, v i ∈ unitary (H →L[ℂ] H))
    (hE₀ : ∀ i j, i ≠ j → E (star (v i) * v j) = 0) (i₀ : ι) {b : H →L[ℂ] H} (hbN : b ∈ N)
    (hbv : ∀ j, j ≠ i₀ → E (star (v j) * (b * v i₀)) = 0) (hbM : star (v i₀) * (b * v i₀) ∉ N)
    {s : Option ι → H →L[ℂ] H} (hs : ∀ i, s i ∈ N) (hss : ∀ i, star (s i) * s i = 1)
    (hss' : ∀ i j, i ≠ j → star (s i) * s j = 0) : (Fintype.card ι + 1) * c ≤ 1 := by
  classical
  set x := star (v i₀) * (b * v i₀) with hx
  have hxM : x ∈ M := mul_mem (star_mem (hv i₀)) (mul_mem (hE.le hbN) (hv i₀))
  have hEx : E x ∈ N := hE.mem x hxM
  have hEE : E (E x) = E x := hE.of_mem _ hEx
  have hsub {a d : H →L[ℂ] H} (ha : a ∈ M) (hd : d ∈ M) : E (a - d) = E a - E d := by
    have h := hE.map_add a ha _ (M.toStarSubalgebra.smul_mem hd (-1))
    rw [hE.map_smul _ _ hd] at h
    simpa [sub_eq_add_neg] using h
  set y := v i₀ * (x - E x) with hy
  have hdM : x - E x ∈ M := sub_mem hxM (hE.le hEx)
  have hyM : y ∈ M := mul_mem (hv i₀) hdM
  have hy₀ : y ≠ 0 := fun h ↦ hbM <| by
    have h' : star (v i₀) * y = 0 := by rw [h, mul_zero]
    rw [hy, ← mul_assoc, Unitary.star_mul_self_of_mem (hvu i₀), one_mul, sub_eq_zero] at h'
    rw [h']; exact hEx
  have hvy (j : ι) : E (star (v j) * y) = 0 := by
    by_cases hj : j = i₀
    · subst hj
      rw [hy, ← mul_assoc, Unitary.star_mul_self_of_mem (hvu j), one_mul, hsub hxM (hE.le hEx), hEE,
        sub_self]
    · have h1 : star (v j) * y = star (v j) * (b * v i₀) - star (v j) * v i₀ * E x := by
        rw [hy, mul_sub, mul_sub, hx, ← mul_assoc (v i₀), Unitary.mul_star_self_of_mem (hvu i₀), one_mul,
          mul_assoc (star (v j))]
      have hm : star (v j) * v i₀ ∈ M := mul_mem (star_mem (hv j)) (hv i₀)
      have h2 := hE.bimodule 1 (one_mem _) _ hm _ hEx
      rw [one_mul, one_mul, hE₀ j i₀ hj, zero_mul] at h2
      rw [h1, hsub (mul_mem (star_mem (hv j)) (mul_mem (hE.le hbN) (hv i₀))) (mul_mem hm (hE.le hEx)),
        hbv j hj, h2, sub_zero]
  have hyy : star y * y ∈ M := mul_mem (star_mem hyM) hyM
  have hpos : 0 ≤ E (star y * y) := hE.nonneg _ hyy (star_mul_self_nonneg y)
  -- `c ‖y‖² ≤ ‖E(y* y)‖`
  have hlow : c * ‖y‖ ^ 2 ≤ ‖E (star y * y)‖ := by
    have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (hb _ hyy (star_mul_self_nonneg y)) (smul_nonneg hc.le (star_mul_self_nonneg y))
    rwa [norm_smul, Real.norm_of_nonneg hc.le, CStarRing.norm_star_mul_self, ← sq] at h
  have hr : 0 < ‖E (star y * y)‖ := lt_of_lt_of_le (by have := norm_pos_iff.2 hy₀; positivity) hlow
  -- `‖E(y* y)‖ ≤ ‖y‖²`
  have hup : ‖E (star y * y)‖ ≤ ‖y‖ ^ 2 := by
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) hpos).2 ?_
    have h1 : star y * y ≤ algebraMap ℝ (H →L[ℂ] H) (‖y‖ ^ 2) :=
      (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (star_mul_self_nonneg y)).1 (by
        rw [CStarRing.norm_star_mul_self, sq])
    have ha : algebraMap ℝ (H →L[ℂ] H) (‖y‖ ^ 2) = ((‖y‖ ^ 2 : ℝ) : ℂ) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    have hN : algebraMap ℝ (H →L[ℂ] H) (‖y‖ ^ 2) ∈ N := by
      rw [ha]; exact N.toStarSubalgebra.smul_mem (one_mem N) _
    have h2 := hE.nonneg _ (sub_mem (hE.le hN) hyy) (sub_nonneg.2 h1)
    rw [hsub (hE.le hN) hyy, hE.of_mem _ hN] at h2
    exact sub_nonneg.1 h2
  set r := ‖E (star y * y)‖ with hrdef
  set t : ℝ := (√r)⁻¹ with ht
  have htr : t * t * r = 1 := by
    rw [ht, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']
  let w : Option ι → H →L[ℂ] H := fun o ↦ o.elim ((t : ℂ) • y) v
  have hwM : ∀ o, w o ∈ M := by
    rintro (_ | i)
    · exact M.toStarSubalgebra.smul_mem hyM _
    · exact hv i
  have key := hE.smul_sum_mul_star_le_one hb (u := w) (s := s) hwM ?_ ?_ hs hss hss'
  · -- norms
    have h1 : ∑ o, w o * star (w o) = (t * t : ℝ) • (y * star y) + (Fintype.card ι : ℝ) • 1 := by
      rw [Fintype.sum_option]
      congr 1
      · simp [w, smul_smul, Complex.coe_smul]
      · simp [w, Unitary.mul_star_self_of_mem (hvu _), Nat.cast_smul_eq_nsmul]
    rw [h1] at key
    have h2 : c • ((t * t : ℝ) • (y * star y)) ≤ algebraMap ℝ (H →L[ℂ] H) (1 - c * Fintype.card ι) := by
      rw [smul_add, smul_smul c (Fintype.card ι : ℝ)] at key
      rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
      exact le_sub_iff_add_le.2 key
    have h3 : 0 ≤ c • ((t * t : ℝ) • (y * star y)) :=
      smul_nonneg hc.le (smul_nonneg (mul_self_nonneg t) (mul_star_self_nonneg y))
    have : Nontrivial H := by
      by_contra hH
      rw [not_nontrivial_iff_subsingleton] at hH
      exact hy₀ (ContinuousLinearMap.ext fun ξ ↦ Subsingleton.elim _ _)
    have h4 : (0 : ℝ) ≤ 1 - c * Fintype.card ι := by
      have := h3.trans h2
      rwa [← map_zero (algebraMap ℝ (H →L[ℂ] H)), algebraMap_le_algebraMap] at this
    have h5 := (CStarAlgebra.norm_le_iff_le_algebraMap _ h4 h3).2 h2
    rw [norm_smul, norm_smul, CStarRing.norm_self_mul_star, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (mul_self_nonneg t), ← sq] at h5
    have h6 : 1 ≤ t * t * ‖y‖ ^ 2 := by
      rw [← htr]; gcongr
    nlinarith [mul_le_mul_of_nonneg_left h6 hc.le]
  · have hstar {a : H →L[ℂ] H} (ha : a ∈ M) (h : E a = 0) : E (star a) = 0 := by
      rw [hE.map_star a ha, h, star_zero]
    rintro (_ | i) (_ | j) hij
    · exact (hij rfl).elim
    · have h := hstar (mul_mem (star_mem (hv j)) hyM) (hvy j)
      rw [star_mul, star_star] at h
      change E (star ((t : ℂ) • y) * v j) = 0
      rw [star_smul, smul_mul_assoc, hE.map_smul _ _ (mul_mem (star_mem hyM) (hv j)), h, smul_zero]
    · change E (star (v i) * ((t : ℂ) • y)) = 0
      rw [mul_smul_comm, hE.map_smul _ _ (mul_mem (star_mem (hv i)) hyM), hvy, smul_zero]
    · exact hE₀ i j fun h ↦ hij (h ▸ rfl)
  · rintro (_ | i)
    · change E (star ((t : ℂ) • y) * ((t : ℂ) • y)) ≤ 1
      have h1 : star ((t : ℂ) • y) * ((t : ℂ) • y) = ((t * t : ℝ) : ℂ) • (star y * y) := by
        rw [star_smul, smul_mul_smul_comm]; simp
      rw [h1, hE.map_smul _ _ hyy, Complex.coe_smul]
      have h2 : E (star y * y) ≤ algebraMap ℝ (H →L[ℂ] H) r :=
        (CStarAlgebra.norm_le_iff_le_algebraMap _ hr.le hpos).1 le_rfl
      have h3 := smul_le_smul_of_nonneg_left h2 (mul_self_nonneg t)
      rwa [Algebra.algebraMap_eq_smul_one, smul_smul, htr, one_smul] at h3
    · change E (star (v i) * v i) ≤ 1
      rw [Unitary.star_mul_self_of_mem (hvu i), hE.of_mem 1 (one_mem N)]

end CftAnyons
#print axioms CftAnyons.extra_place
