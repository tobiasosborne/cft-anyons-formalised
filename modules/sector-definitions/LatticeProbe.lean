import Mathlib

/-!
Scratch check for `lattice.md`, question 2 (G).
If two isometries `i j : F → M` satisfy `i† j = P` with `P` an orthogonal projection, then the
hypothesis `hi` of `selector-assembly.heat` (SelectorAssembly.lean) holds with `σ = 1`, and
`i f = j g` exactly if `f = g = P f`. What is NOT checked here: that the weighted probe on the ring
gives such a `P`, namely the projection onto `Hom_Z(z,q)`.
-/

open scoped InnerProductSpace

variable {F M : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  (i j : F →ₗᵢ[ℂ] M) (P : F →ₗ[ℂ] F)

include i j in
theorem probe_norm_sq (hP : ∀ x, P (P x) = P x) (hsa : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hij : ∀ f g, ⟪i f, j g⟫_ℂ = ⟪f, P g⟫_ℂ) (f g : F) :
    ‖i f - j g‖ ^ 2 = ‖f - P f‖ ^ 2 + ‖g - P g‖ ^ 2 + ‖P f - P g‖ ^ 2 := by
  have h1 (x) : ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
    have : ⟪x, P x⟫_ℂ = ⟪P x, P x⟫_ℂ := by rw [hsa, hP]
    rw [@norm_sub_sq ℂ, this, inner_self_eq_norm_sq]; ring
  have h2 : ⟪f, P g⟫_ℂ = ⟪P f, P g⟫_ℂ := by rw [hsa, hP]
  rw [@norm_sub_sq ℂ, hij, h1, h1, @norm_sub_sq ℂ _ _ _ _ (P f), h2, i.norm_map, j.norm_map]
  ring

theorem probe_kernel (hP : ∀ x, P (P x) = P x) (hsa : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hij : ∀ f g, ⟪i f, j g⟫_ℂ = ⟪f, P g⟫_ℂ) (f g : F) :
    i f = j g ↔ f = g ∧ P f = f := by
  have h := probe_norm_sq i j P hP hsa hij f g
  constructor
  · intro e
    rw [e, sub_self, norm_zero] at h
    have ha := sq_nonneg (‖f - P f‖)
    have hb := sq_nonneg (‖g - P g‖)
    have hc := sq_nonneg (‖P f - P g‖)
    have a : ‖f - P f‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have b : ‖g - P g‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have c : ‖P f - P g‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [norm_eq_zero, sub_eq_zero] at a b c
    exact ⟨a.trans (c.trans b.symm), a.symm⟩
  · rintro ⟨rfl, hf⟩
    simp only [hf, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

/-- The hypothesis `hi` with `σ = 1`. -/
theorem probe_hi (hP : ∀ x, P (P x) = P x) (hsa : ∀ x y, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hij : ∀ f g, ⟪i f, j g⟫_ℂ = ⟪f, P g⟫_ℂ) (f g : F) :
    ∃ f' g', i f' = j g' ∧ (1 : ℝ) ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤ ‖i f - j g‖ ^ 2 := by
  set m := (2 : ℂ)⁻¹ • (P f + P g) with hm
  have hPm : P m = m := by simp [hm, hP]
  refine ⟨m, m, (probe_kernel i j P hP hsa hij m m).2 ⟨rfl, hPm⟩, ?_⟩
  have orth (x y) : ⟪x - P x, P y⟫_ℂ = 0 := by
    rw [inner_sub_left, hsa, hP, sub_self]
  have key (x) (y) (hy : P y = y) : ‖x - y‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x - y‖ ^ 2 := by
    have e : x - y = (x - P x) + P (x - y) := by rw [map_sub, hy]; abel
    have e2 : P (x - y) = P x - y := by rw [map_sub, hy]
    rw [e, @norm_add_sq ℂ, orth, e2]; simp
  have d1 : P f - m = (2 : ℂ)⁻¹ • (P f - P g) := by rw [hm]; module
  have d2 : P g - m = -((2 : ℂ)⁻¹ • (P f - P g)) := by rw [hm]; module
  rw [key f m hPm, key g m hPm, d1, d2, norm_neg, norm_smul, probe_norm_sq i j P hP hsa hij]
  norm_num
  nlinarith [sq_nonneg (‖P f - P g‖)]

#print axioms probe_hi
#print axioms probe_kernel
