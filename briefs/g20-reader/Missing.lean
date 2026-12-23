import CftAnyons.Defs.FockRepresentation
import Mathlib.Tactic.LinearCombination

open ContinuousLinearMap
namespace CftAnyons

theorem anti {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {f g : h} (hfg : (inner ℂ f g).re = 0) :
    c f * c g = -(c g * c f) := by
  have h1 := hc.mul_self (f + g)
  rw [map_add, add_mul, mul_add, mul_add, hc.mul_self f, hc.mul_self g] at h1
  have h2 : ‖f + g‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) f g
    rw [this]; simp [hfg]
  rw [h2, Complex.ofReal_add, add_smul] at h1
  have h3 : c f * c g + c g * c f = 0 := by
    have : ((‖f‖ ^ 2 : ℝ) : ℂ) • (1 : F →L[ℂ] F) + c f * c g + (c g * c f + ((‖g‖ ^ 2 : ℝ) : ℂ) • 1) -
      (((‖f‖ ^ 2 : ℝ) : ℂ) • 1 + ((‖g‖ ^ 2 : ℝ) : ℂ) • 1) = 0 := by rw [h1, sub_self]
    rw [← this]; abel
  exact eq_neg_of_add_eq_zero_left h3

/-- 3.4: `x = c(d)c(y)` COMMUTES with every field of the other arc (it does not anticommute), and
`x x' = - x' x`, both with square of modulus one. Whole Fock space, signs only. -/
theorem signs {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {d y y' z : h} (hd : ‖d‖ = 1)
    (hy : ‖y‖ = 1) (hy' : ‖y'‖ = 1) (h₁ : (inner ℂ d y).re = 0) (h₂ : (inner ℂ d y').re = 0)
    (h₃ : (inner ℂ y y').re = 0) (h₄ : (inner ℂ d z).re = 0) (h₅ : (inner ℂ y z).re = 0) :
    Commute (c d * c y) (c z) ∧ (c d * c y) * (c d * c y') = -((c d * c y') * (c d * c y)) ∧
      (c d * c y) * (c d * c y') = -(c y * c y') ∧ (c d * c y) * (c d * c y') ≠ 0 := by
  have sq {f : h} (hf : ‖f‖ = 1) : c f * c f = 1 := by simpa [hf] using hc.mul_self f
  have e1 := anti hc h₁
  have e2 := anti hc h₂
  have e3 := anti hc h₃
  have e4 := anti hc h₄
  have e5 := anti hc h₅
  have k (a b : h) (hab : c d * c a = -(c a * c d)) : (c d * c a) * (c d * c b) = -(c a * c b) := by
    rw [hab, neg_mul, mul_assoc, ← mul_assoc (c d), sq hd, one_mul]
  refine ⟨?_, ?_, k y y' e1, ?_⟩
  · change c d * c y * c z = c z * (c d * c y)
    rw [mul_assoc, e5, mul_neg, ← mul_assoc, e4, neg_mul, neg_neg, mul_assoc]
  · rw [k y y' e1, k y' y e2, neg_neg, e3, neg_neg]
  · rw [k y y' e1]
    intro h0
    have h1 : c y * (c y * c y') * c y' = 0 := by rw [neg_eq_zero.1 h0, mul_zero, zero_mul]
    rw [← mul_assoc, sq hy, one_mul, sq hy'] at h1
    have : Ω = 0 := by simpa using DFunLike.congr_fun h1 Ω
    simpa [this] using hc.norm_vacuum
end CftAnyons
#print axioms CftAnyons.signs
