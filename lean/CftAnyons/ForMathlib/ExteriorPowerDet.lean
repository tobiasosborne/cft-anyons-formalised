/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants from expanding exterior products

Expanding each factor of an exterior product in a fixed family of vectors multiplies the
product by the determinant of the coefficient matrix (`exteriorPower.ιMulti_sum_smul`). The
appended form expands only the second block of factors, and the two-slot form
(`exteriorPower.ιMulti_update_update`) expands two factors in a common pair of vectors.
-/

@[expose] public section

namespace exteriorPower

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E] {p : ℕ}

/-- Expanding each factor of an exterior product in a fixed family multiplies the product by
the determinant of the coefficient matrix. -/
theorem ιMulti_sum_smul (M : Matrix (Fin p) (Fin p) R) (y : Fin p → E) :
    ιMulti R p (fun i ↦ ∑ j, M j i • y j) = M.det • ιMulti R p y := by
  have expand : ιMulti R p (fun i ↦ ∑ j, M j i • y j) =
      ∑ r : Fin p → Fin p, (∏ i, M (r i) i) • ιMulti R p (y ∘ r) := by
    rw [show ιMulti R p (fun i ↦ ∑ j, M j i • y j) =
        (ιMulti R p).toMultilinearMap (fun i ↦ ∑ j, M j i • y j) from rfl,
      MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rfl
  classical
  rw [expand, Matrix.det_apply, Finset.sum_smul]
  rw [← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) (s₂ := Finset.univ)]
  · refine Finset.sum_bij
      (fun r hr ↦ Equiv.ofBijective r (Finset.mem_filter.mp hr).2.bijective_of_finite)
      (fun r _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ h
      funext k
      simpa using Equiv.ext_iff.mp h k
    · intro σ _
      exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩,
        Equiv.ext fun k ↦ rfl⟩
    · intro r hr
      rw [show y ∘ r = y ∘ Equiv.ofBijective r (Finset.mem_filter.mp hr).2.bijective_of_finite
          from rfl, AlternatingMap.map_perm]
      simp only [Equiv.ofBijective_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul R,
        smul_smul, smul_eq_mul, mul_comm]
  · intro r _ hr
    rw [Finset.mem_filter] at hr
    push Not at hr
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp (hr (Finset.mem_univ r))
    rw [(ιMulti R p).map_eq_zero_of_eq (y ∘ r) (i := a) (j := b) (by simp [hab]) hne, smul_zero]

/-- Expanding the second block of an appended exterior product in a fixed family multiplies
the product by the determinant of the coefficient matrix. -/
theorem ιMulti_append_sum_smul {m q : ℕ} (x : Fin m → E) {w z : Fin q → E}
    (C : Matrix (Fin q) (Fin q) R) (hz : z = fun i ↦ ∑ j, C j i • w j) :
    ιMulti R (m + q) (Fin.append x z) = C.det • ιMulti R (m + q) (Fin.append x w) := by
  have hq : (ExteriorAlgebra.ιMulti R q z : ExteriorAlgebra R E) =
      C.det • ExteriorAlgebra.ιMulti R q w := by
    have h := ιMulti_sum_smul (R := R) (E := E) C w
    rw [← hz] at h
    have h' := congrArg (fun u : ⋀[R]^q E ↦ (u : ExteriorAlgebra R E)) h
    simpa only [ιMulti_apply_coe, Submodule.coe_smul] using h'
  refine Subtype.coe_injective ?_
  change (ExteriorAlgebra.ιMulti R (m + q) (Fin.append x z) : ExteriorAlgebra R E) =
    C.det • ExteriorAlgebra.ιMulti R (m + q) (Fin.append x w)
  rw [← ExteriorAlgebra.ιMulti_mul_ιMulti, ← ExteriorAlgebra.ιMulti_mul_ιMulti, hq,
    mul_smul_comm]

/-- Expanding two factors of an exterior product in a common pair of vectors multiplies the
product by the determinant of the two-by-two coefficient matrix. -/
theorem ιMulti_update_update {a b : Fin p} (hab : a ≠ b) (v : Fin p → E) (x y : E)
    (c₁ c₂ d₁ d₂ : R) :
    ιMulti R p (Function.update (Function.update v a (c₁ • x + c₂ • y)) b (d₁ • x + d₂ • y)) =
      (c₁ * d₂ - c₂ * d₁) • ιMulti R p (Function.update (Function.update v a x) b y) := by
  classical
  have hswap : ιMulti R p (Function.update (Function.update v a y) b x) =
      -ιMulti R p (Function.update (Function.update v a x) b y) := by
    have hfun : Function.update (Function.update v a y) b x =
        Function.update (Function.update v a x) b y ∘ Equiv.swap a b := by
      funext i
      by_cases ha : i = a
      · subst ha
        simp [Function.update_of_ne hab, Equiv.swap_apply_left]
      by_cases hb : i = b
      · subst hb
        simp [Function.update_self, Equiv.swap_apply_right, Function.update_of_ne hab]
      · simp [Function.update_of_ne ha, Function.update_of_ne hb,
          Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [hfun]
    exact (ιMulti R p).map_swap _ hab
  have hxx (u : E) : ιMulti R p (Function.update (Function.update v a u) b u) = 0 :=
    (ιMulti R p).map_eq_zero_of_eq _ (by simp [Function.update_of_ne hab]) hab
  have term (p₁ p₂ : R) (u₁ u₂ : E) :
      ιMulti R p (Function.update (Function.update v a (p₁ • u₁)) b (p₂ • u₂)) =
        (p₁ * p₂) • ιMulti R p (Function.update (Function.update v a u₁) b u₂) := by
    rw [AlternatingMap.map_update_smul, Function.update_comm hab (p₁ • u₁) u₂ v,
      AlternatingMap.map_update_smul, Function.update_comm hab.symm u₂ u₁ v, smul_smul, mul_comm]
  have sum_a (u : E) :
      ιMulti R p (Function.update (Function.update v a (c₁ • x + c₂ • y)) b u) =
        ιMulti R p (Function.update (Function.update v a (c₁ • x)) b u) +
          ιMulti R p (Function.update (Function.update v a (c₂ • y)) b u) := by
    rw [Function.update_comm hab (c₁ • x + c₂ • y) u v, AlternatingMap.map_update_add,
      Function.update_comm hab.symm u (c₁ • x) v, Function.update_comm hab.symm u (c₂ • y) v]
  rw [AlternatingMap.map_update_add, sum_a, sum_a, term, term, term, term, hxx x, hxx y, hswap,
    smul_zero, smul_zero, smul_neg, sub_smul]
  abel

end exteriorPower
