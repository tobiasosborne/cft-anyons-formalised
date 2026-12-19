/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalMobiusNet

/-! # The trivial local Möbius-covariant net -/

@[expose] public section

namespace CftAnyons

private theorem commutes_complex (a b : ℂ →L[ℂ] ℂ) : Commute a b := by
  have h (T : ℂ →L[ℂ] ℂ) (z : ℂ) : T z = z * T 1 := by
    simpa [smul_eq_mul] using T.map_smul z (1 : ℂ)
  change a * b = b * a
  apply ContinuousLinearMap.ext
  intro z
  change a (b z) = b (a z)
  rw [h a (b z), h b (a z), h b z, h a z]
  ring

private theorem complex_centralizer (s : Set (ℂ →L[ℂ] ℂ)) : Set.centralizer s = Set.univ := by
  ext a
  simpa only [Set.mem_centralizer_iff, Set.mem_univ, iff_true] using
    fun m (_ : m ∈ s) ↦ (commutes_complex m a).eq

private noncomputable def scalarAlgebra : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (Set.univ : Set (ℂ →L[ℂ] ℂ))) = Set.univ
    simp only [complex_centralizer]

/-- The scalar net on `ℂ`, with trivial representation and vacuum `1`. `db: trivial-mobius-net` -/
@[no_expose] noncomputable def trivialMobiusNet : LocalMobiusNet ℂ where
  algebras := ⟨fun _ ↦ scalarAlgebra, fun _ _ _ ↦ le_rfl⟩
  locality _ a _ b _ := commutes_complex a b
  U := 1
  stronglyContinuous ξ := by simpa using continuous_const (y := ξ)
  covariance _ _ := by
    change (fun T : ℂ →L[ℂ] ℂ ↦ 1 * T * 1) '' (scalarAlgebra : Set (ℂ →L[ℂ] ℂ)) =
      (scalarAlgebra : Set (ℂ →L[ℂ] ℂ))
    simp
  positiveEnergy := by
    intro n hn ξ h
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne
    have hθ := h (Real.pi / n)
    push_cast at hθ
    rw [mul_div_cancel₀ _ hn', Complex.exp_pi_mul_I] at hθ
    simp at hθ
    linear_combination hθ / 2
  vacuum := 1
  vacuum_norm := norm_one
  vacuum_invariant _ := by simp
  vacuum_cyclic := by
    rw [complex_centralizer, Set.image_univ, Set.range_eq_univ.mpr]
    · exact dense_univ
    · exact fun z ↦ ⟨z • (1 : ℂ →L[ℂ] ℂ), by simp [smul_eq_mul]⟩

end CftAnyons
