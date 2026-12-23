/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.HilbertBasisSum

/-!
# The first entry of a square-summable sequence

A square-summable sequence is the same as its first entry together with the sequence of the others.
-/

@[expose] public section

namespace CftAnyons

/-- The space `ℓ²(ℕ)` is the orthogonal sum of `ℓ²(ℕ)`, the entries from `1` on, and `ℂ`, the entry
at `0`. -/
theorem exists_ell2_shift :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] WithLp 2 (lp (fun _ : ℕ ↦ ℂ) 2 × ℂ),
      ∀ x, (T x).snd = x 0 ∧ ∀ n, (T x).fst n = x (n + 1) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : HilbertBasis Unit ℂ ℂ, ⇑f = fun _ ↦ 1 :=
    Orthonormal.exists_hilbertBasis (by simp) fun x hx ↦ by simpa using hx ()
  let σ : ℕ ≃ ℕ ⊕ Unit := (Equiv.natSumPUnitEquivNat).symm
  obtain ⟨T, hT, -⟩ := (ell2Basis ℕ).orthonormal.exists_isometryEquiv_prod f σ
  have hin (n : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) : inner ℂ (ell2Basis ℕ n) x = x n := by
    rw [ell2Basis_apply, lp.inner_single_left]
    simp
  refine ⟨T, fun x ↦ ⟨?_, fun n ↦ ?_⟩⟩
  · have h := T.inner_map_map (ell2Basis ℕ 0) x
    rw [hT, hin, show σ 0 = .inr () from rfl] at h
    simpa [WithLp.prod_inner_apply, hf] using h
  · have h := T.inner_map_map (ell2Basis ℕ (n + 1)) x
    rw [hT, hin, show σ (n + 1) = .inl n from rfl] at h
    simpa [WithLp.prod_inner_apply, hin] using h

end CftAnyons
