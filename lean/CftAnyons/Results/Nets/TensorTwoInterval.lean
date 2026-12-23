/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CompletelyRationalNet
public import CftAnyons.Defs.TensorNet
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.Results.Nets.HeatSeparability
import CftAnyons.Results.Nets.SplitArcAlgebras
import CftAnyons.Results.Nets.TensorExpectation
import CftAnyons.Results.Nets.TensorNetRules

/-! # The two-interval index of a tensor product of nets

The inclusion of the algebra of two arcs in its dual algebra is, for the tensor product of two nets,
the tensor product of the two inclusions. So its index is finite if the two indices are.
-/

@[expose] public section

open scoped CftAnyons

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A unit vector is a Hilbert basis if all bounded operators are scalars. -/
private theorem exists_hilbertBasis_of_scalar {ω : H} (hω : ‖ω‖ = 1)
    (h : ∀ T : H →L[ℂ] H, ∃ z : ℂ, T = z • 1) : Nonempty (HilbertBasis Unit ℂ H) := by
  refine ⟨.mk (v := fun _ ↦ ω) ⟨fun _ ↦ hω, fun i j hij ↦ (hij rfl).elim⟩ fun ξ _ ↦ ?_⟩
  obtain ⟨z, hz⟩ := h ((innerSL ℂ ω).smulRight ξ)
  have hξ : ξ = z • ω := by simpa [hω] using DFunLike.congr_fun hz ω
  rw [hξ]
  exact Submodule.le_topologicalClosure _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩))

/-- If all bounded operators are scalars, then there is only one von Neumann algebra. -/
private theorem eq_of_scalar (h : ∀ T : H →L[ℂ] H, ∃ z : ℂ, T = z • 1)
    (N M : VonNeumannAlgebra H) : N = M := by
  have key (P : VonNeumannAlgebra H) (T : H →L[ℂ] H) : T ∈ P := by
    obtain ⟨z, rfl⟩ := h T
    exact P.toStarSubalgebra.smul_mem (one_mem P) z
  exact SetLike.ext fun T ↦ ⟨fun _ ↦ key M T, fun _ ↦ key N T⟩

/-- Two isometries with orthogonal ranges exist only on a space that is zero or of infinite
dimension. -/
private theorem not_finiteDimensional_of_isometries {ω : H} (hω : ω ≠ 0) {s t : H →L[ℂ] H}
    (hs : star s * s = 1) (ht : star t * t = 1) (hst : star s * t = 0) :
    ¬FiniteDimensional ℂ H := fun _ ↦ by
  have hs' (ξ : H) : star s (s ξ) = ξ := DFunLike.congr_fun hs ξ
  have ht' (ξ : H) : star t (t ξ) = ξ := DFunLike.congr_fun ht ξ
  obtain ⟨η, hη⟩ := (LinearMap.injective_iff_surjective (f := (s : H →ₗ[ℂ] H))).mp
    (Function.LeftInverse.injective hs') (t ω)
  replace hη : s η = t ω := hη
  have h₀ : η = 0 := by
    rw [← hs' η, hη]
    exact DFunLike.congr_fun hst ω
  refine hω ?_
  rw [← ht' ω, ← hη, h₀, map_zero, map_zero]

/-- Either every bounded operator is a scalar, or the space has a Hilbert basis indexed by `ℕ` and
every arc algebra contains countably many isometries with orthogonal ranges that sum to `1`. -/
private theorem IsCompletelyRationalVacuumNet.scalar_or_isometries {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hA : IsCompletelyRationalVacuumNet A R X) :
    (∀ T : H →L[ℂ] H, ∃ z : ℂ, T = z • 1) ∨
      Nonempty (HilbertBasis ℕ ℂ H) ∧ ∀ J : ProperArc, ∃ s : ℕ → H →L[ℂ] H,
        (∀ n, s n ∈ A.algebras J) ∧ (∀ m n, star (s m) * s n = if m = n then 1 else 0) ∧
          ∀ ξ, HasSum (fun n ↦ s n (star (s n) ξ)) ξ := by
  by_cases h : ∃ I : ProperArc, ∀ a ∈ A.algebras I, ∃ z : ℂ, a = z • 1
  · obtain ⟨I, hI⟩ := h
    refine .inl fun T ↦ hA.additive.forall_scalar_of_scalar A hA.rotation I hI I.compl T ?_
    rw [hA.haag I, VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    obtain ⟨z, rfl⟩ := hI a ha
    simp
  · push Not at h
    have := hA.dynamics.separableSpace
    have hiso := hA.split.exists_isometries A h
    refine .inr ⟨?_, hiso⟩
    obtain ⟨s, -, hs, -⟩ := hiso (.ofTurnIoo 0 (1 / 2) (by norm_num) (by norm_num))
    exact exists_hilbertBasis_nat ℂ H <| not_finiteDimensional_of_isometries
      (norm_ne_zero_iff.mp (A.vacuum_norm.trans_ne one_ne_zero))
      (by simpa using hs 0 0) (by simpa using hs 1 1) (by simpa using hs 0 1)

/-- The tensor product of two completely rational nets has finite two-interval index.
`module: tensor-two-interval.main` -/
theorem IsCompletelyRationalVacuumNet.hasFiniteTwoIntervalIndex_tensor {A : CircleNet H}
    {B : CircleNet K} {R : ℝ → unitary (H →L[ℂ] H)} {S : ℝ → unitary (K →L[ℂ] K)} {X : H →L[ℂ] H}
    {Y : K →L[ℂ] K} (hA : IsCompletelyRationalVacuumNet A R X)
    (hB : IsCompletelyRationalVacuumNet B S Y) : (A.tensor B).HasFiniteTwoIntervalIndex := by
  intro I₁ I₂ h₁ h₂ hdisj
  rw [A.twoArcAlgebra_tensor, A.twoArcDual_tensor]
  obtain ⟨E, hE, c, hc, hcE⟩ := hA.index I₁ I₂ h₁ h₂ hdisj
  obtain ⟨F, hF, d, hd, hdF⟩ := hB.index I₁ I₂ h₁ h₂ hdisj
  rcases hB.scalar_or_isometries with hK | ⟨⟨e⟩, hK⟩
  · -- the second space is a line, and `1` is the single isometry
    obtain ⟨e⟩ := exists_hilbertBasis_of_scalar B.vacuum_norm hK
    rw [← eq_of_scalar hK (B.twoArcAlgebra I₁ I₂) (B.twoArcDual I₁ I₂)]
    obtain ⟨G, hG, -, hGc⟩ := hE.exists_tensor_right e (fun _ ↦ 1) (fun _ ↦ one_mem _)
      (fun i j h ↦ (h rfl).elim) (fun _ ↦ by simp) (fun ξ ↦ by simp)
      (B.twoArcAlgebra I₁ I₂)
    exact ⟨G, hG, c, hc, hGc c hcE⟩
  rcases hA.scalar_or_isometries with hH | ⟨⟨f⟩, hH⟩
  · obtain ⟨f⟩ := exists_hilbertBasis_of_scalar A.vacuum_norm hH
    rw [← eq_of_scalar hH (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂)]
    obtain ⟨G, hG, -, hGc⟩ := hF.exists_tensor_left f (fun _ ↦ 1) (fun _ ↦ one_mem _)
      (fun i j h ↦ (h rfl).elim) (fun _ ↦ by simp) (fun ξ ↦ by simp)
      (A.twoArcAlgebra I₁ I₂)
    exact ⟨G, hG, d, hd, hGc d hdF⟩
  obtain ⟨s, hsA, hs, hssum⟩ := hH I₁
  obtain ⟨t, htB, ht, htsum⟩ := hK I₁
  obtain ⟨G, hG, -, hGc⟩ := hE.exists_tensor hF f e s t
    (fun n ↦ A.left_le_twoArcAlgebra I₁ I₂ (hsA n)) (fun n ↦ B.left_le_twoArcAlgebra I₁ I₂ (htB n))
    (fun m n h ↦ by simp [hs, h]) (fun m n h ↦ by simp [ht, h]) (fun n ↦ by simp [hs])
    (fun n ↦ by simp [ht]) hssum htsum
  exact ⟨G, hG, c * d, mul_pos hc hd, hGc c d hd.le hcE hdF⟩

end CftAnyons
