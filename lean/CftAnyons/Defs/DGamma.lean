/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! # One-body second quantisation

An endomorphism acts on an exterior product by acting on one factor at a time
and summing the resulting products.
-/

@[expose] public noncomputable section

open exteriorPower Function

namespace CftAnyons

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

private def dGammaAlternating (p : ℕ) (h : E →ₗ[R] E) :
    E [⋀^Fin p]→ₗ[R] ⋀[R]^p E where
  toMultilinearMap :=
    ∑ i, (ιMulti R p).toMultilinearMap.compLinearMap (update (fun _ ↦ LinearMap.id) i h)
  map_eq_zero_of_eq' x j k heq hjk := by
    change (∑ i, (ιMulti R p).toMultilinearMap.compLinearMap
      (update (fun _ ↦ LinearMap.id) i h)) x = 0
    simp only [sum_apply, MultilinearMap.compLinearMap_apply]
    have hu (i : Fin p) :
        (fun a ↦ update (fun _ ↦ LinearMap.id) i h a (x a)) = update x i (h (x i)) := by
      funext a
      by_cases ha : a = i <;> simp [ha]
    simp only [hu]
    change (∑ i, ιMulti R p (update x i (h (x i)))) = 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.sum_eq_zero (fun i hi ↦ ?_), add_zero]
    · have hswap : update x k (h (x k)) ∘ Equiv.swap j k = update x j (h (x j)) := by
        funext a
        by_cases haj : a = j
        · simp [haj, heq]
        by_cases hak : a = k
        · simp [hak, hjk, hjk.symm, heq]
        simp [haj, hak, Equiv.swap_apply_of_ne_of_ne]
      rw [← hswap]
      exact (ιMulti R p).map_swap_add _ hjk
    · have hi' := Finset.mem_erase.mp hi
      apply (ιMulti R p).map_eq_zero_of_eq _ _ hjk
      rw [update_of_ne (Finset.mem_erase.mp hi'.2).1.symm, update_of_ne hi'.1.symm, heq]

private theorem dGammaAlternating_apply (p : ℕ) (h : E →ₗ[R] E) (x : Fin p → E) :
    dGammaAlternating p h x = ∑ i, ιMulti R p (update x i (h (x i))) := by
  change (∑ i, (ιMulti R p).toMultilinearMap.compLinearMap
    (update (fun _ ↦ LinearMap.id) i h)) x = _
  simp only [sum_apply, MultilinearMap.compLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (ιMulti R p) ?_
  funext a
  by_cases ha : a = i <;> simp [ha]

/-- One-body second quantisation, linear in the one-body operator. `db: dgamma` -/
@[no_expose]
def dGamma (p : ℕ) : (E →ₗ[R] E) →ₗ[R] (⋀[R]^p E →ₗ[R] ⋀[R]^p E) where
  toFun h := alternatingMapLinearEquiv (dGammaAlternating p h)
  map_add' h k := by
    rw [← map_add]
    congr 1
    ext x
    simp [dGammaAlternating_apply, Finset.sum_add_distrib]
  map_smul' c h := by
    simp only [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [dGammaAlternating_apply, Finset.smul_sum]

/-- On products, second quantisation sums the replacements of one factor at a time. -/
@[simp] theorem dGamma_ιMulti (p : ℕ) (h : E →ₗ[R] E) (x : Fin p → E) :
    dGamma p h (ιMulti R p x) = ∑ i, ιMulti R p (update x i (h (x i))) := by
  exact (alternatingMapLinearEquiv_apply_ιMulti _ _).trans (dGammaAlternating_apply p h x)

/-- In degree zero the second quantisation is zero. -/
@[simp] theorem dGamma_zero (h : E →ₗ[R] E) : dGamma 0 h = 0 := by
  apply exteriorPower.linearMap_ext
  ext x
  simp

/-- In degree one the second quantisation agrees with the original operator. -/
theorem oneEquiv_comp_dGamma (h : E →ₗ[R] E) :
    (oneEquiv R E).toLinearMap ∘ₗ dGamma 1 h = h ∘ₗ (oneEquiv R E).toLinearMap := by
  apply exteriorPower.linearMap_ext
  ext x
  simp

/-- The eigenvalue on a product of eigenvectors is the sum of their eigenvalues. -/
theorem dGamma_ιMulti_of_smul {p : ℕ} {h : E →ₗ[R] E} {x : Fin p → E} {l : Fin p → R}
    (hx : ∀ i, h (x i) = l i • x i) :
    dGamma p h (ιMulti R p x) = (∑ i, l i) • ιMulti R p x := by
  simp [hx, Finset.sum_smul]

end CftAnyons
