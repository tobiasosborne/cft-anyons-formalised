/- Goal G19, sectors of the line. The algebra of the conjugate equations, `conj_core`, proved without
`sorry`. It is meant for the Lean proof of the module sector-conjugate.
Not part of the library: nothing imports this file. It was checked on 2026-12-23 with
`cd lean && CFTAF_ORCH=1 scripts/lake.sh env lean ../briefs/g19-conj-core.lean`.
Plan, state and next steps: audits/2026-12-23-sector-category-plan.md. -/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]

/-- `x` intertwines `ρ` and `σ` -/
def Itw (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) (ρ σ : 𝒜 → 𝒜) (x : 𝒜) : Prop := ∀ a, x * ρ a = σ a * x

/-- The algebra behind the conjugates. `D` plays the algebra of the arc of `ρ`. -/
theorem conj_core (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) (ρ σ τ : 𝒜 →⋆ₐ[ℂ] 𝒜)
    (hρσ : ∀ a, ρ (σ a) = σ (ρ a)) (hρτ : ∀ a, ρ (τ a) = τ (ρ a))
    (hirr : ∀ x, Itw 𝒜 ρ ρ x → ∃ c : ℂ, x = c • 1)
    (T R : 𝒜) (hR₁ : star R * R = 1)
    (hT : Itw 𝒜 id (ρ ∘ σ) T) (hR : Itw 𝒜 id (σ ∘ τ) R)
    (D : Set 𝒜) (hDs : ∀ x ∈ D, star x ∈ D)
    (hDR : ∀ x ∈ D, x * R = R * x) (hρR : ρ R = R)
    (hDσ : ∀ x, Itw 𝒜 σ σ x → ρ x = x ∧ ∀ d ∈ D, d * x = x * d)
    (hdense : ∀ S : 𝒜, (∀ d ∈ D, S * (d * T) = 0) → S = 0) :
    ∃ R' : 𝒜, Itw 𝒜 id (σ ∘ ρ) R' ∧ star T * ρ R' = 1 ∧ star R' * σ T = 1 ∧
      ∀ x, Itw 𝒜 σ σ x → ∃ c : ℂ, x = c • 1 := by
  have hTs (a : 𝒜) : star T * ρ (σ a) = a * star T := by
    have := congrArg star (hT (star a)); simpa [map_star] using this.symm
  set s := star T * R with hs
  have hs0 : s ≠ 0 := by
    intro h0
    have : star R = 0 := hdense _ fun d hd ↦ by
      have h1 := congrArg star (hDR _ (hDs d hd))
      have h2 : star R * T = 0 := by simpa [hs] using congrArg star h0
      simp only [star_mul, star_star] at h1
      rw [← mul_assoc, h1, mul_assoc, h2, mul_zero]
    have h1 : (1 : 𝒜) = 0 := by rw [← hR₁, this, zero_mul]
    exact one_ne_zero (congrArg Subtype.val h1)
  have hsint (a : 𝒜) : s * ρ a = τ a * s := by
    have h1 : R * ρ a = ρ (σ (τ a)) * R := by
      have := hR (ρ a); simp only [id, Function.comp] at this
      rw [this, ← hρτ, hρσ]
    rw [hs, mul_assoc, h1, ← mul_assoc, hTs, mul_assoc]
  have hsints (a : 𝒜) : star s * τ a = ρ a * star s := by
    have := congrArg star (hsint (star a)); simpa [map_star] using this.symm
  obtain ⟨c, hc⟩ := hirr (star s * s) fun a ↦ by
    rw [mul_assoc, hsint, ← mul_assoc, hsints, mul_assoc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    have h1 : star (s : H →L[ℂ] H) * s = 0 := congrArg Subtype.val hc
    exact hs0 (Subtype.ext (by simpa using h1))
  set R' : 𝒜 := c⁻¹ • (σ (star s) * R) with hR'
  have hRint (a : 𝒜) : R' * a = σ (ρ a) * R' := by
    have := hR a; simp only [id, Function.comp] at this
    rw [hR', smul_mul_assoc, mul_smul_comm, mul_assoc, this, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, hsints]
  have h1 : star T * ρ R' = 1 := by
    rw [hR', map_smul, map_mul, hρR, mul_smul_comm, ← mul_assoc, hTs, mul_assoc, ← hs, hc,
      smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hRints (a : 𝒜) : star R' * σ (ρ a) = a * star R' := by
    have := congrArg star (hRint (star a)); simpa [map_star] using this.symm
  have hTi (a : 𝒜) : T * a = ρ (σ a) * T := hT a
  have h2 : star R' * σ T = 1 := by
    set X := star R' * σ T with hX
    have hXi : Itw 𝒜 σ σ X := fun a ↦ by
      rw [hX, mul_assoc, ← map_mul, hTi, map_mul, ← mul_assoc, hRints, mul_assoc]
    obtain ⟨hρX, hDX⟩ := hDσ X hXi
    have hXT : X * T = T := by
      rw [← hρX, hX, map_mul, mul_assoc, ← hTi, ← mul_assoc, map_star]
      have := congrArg star h1
      rw [star_mul, star_star, star_one] at this
      rw [this, one_mul]
    refine sub_eq_zero.mp (hdense _ fun d hd ↦ ?_)
    rw [sub_mul, one_mul, ← mul_assoc, ← hDX d hd, mul_assoc, hXT, sub_self]
  refine ⟨R', hRint, h1, h2, fun x hx ↦ ?_⟩
  obtain ⟨hρx, -⟩ := hDσ x hx
  have h2' : σ (star T) * R' = 1 := by simpa [map_star] using congrArg star h2
  obtain ⟨z, hz⟩ := hirr (star T * ρ (x * R')) fun a ↦ by
    have h : x * R' * a = σ (ρ a) * (x * R') := by
      rw [mul_assoc, hRint, ← mul_assoc, hx, mul_assoc]
    rw [mul_assoc, ← map_mul, h, map_mul, ← mul_assoc, hTs, mul_assoc]
  refine ⟨z, ?_⟩
  have hS : x * R' = z • R' := by
    calc x * R' = σ (star T) * R' * (x * R') := by rw [h2', one_mul]
      _ = σ (star T * ρ (x * R')) * R' := by rw [mul_assoc, hRint, ← mul_assoc, ← map_mul]
      _ = z • R' := by rw [hz, map_smul, map_one, smul_mul_assoc, one_mul]
  calc x = x * (σ (star T) * R') := by rw [h2', mul_one]
    _ = σ (star T) * (x * R') := by rw [← mul_assoc, hx, mul_assoc]
    _ = z • 1 := by rw [hS, mul_smul_comm, h2']
#print axioms conj_core
