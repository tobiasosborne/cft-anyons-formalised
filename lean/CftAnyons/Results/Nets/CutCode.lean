/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CutCode
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.MovingVacuum
import CftAnyons.Results.Nets.WordFibres

/-! # The code of the cuts is an isometry and covariant

On a grid that resolves the hats, the squares of the weights of all configurations add up to one and
the moving fibres at different configurations are orthogonal, so the code is an isometry. The shift
of the bins turns the code into the code after a rotation by one bin. This needs no condition on the
grid, because the law and the moving vacuum are covariant under all rotations. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)
  {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {n g : ℕ}
  [NeZero n] (k : ℕ)

/-- On a grid that resolves the hats the code of the cuts is an isometry.
`module: cut-code.isometry` -/
theorem adjoint_comp_cutCode (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    (D.cutCode k b B)† ∘L D.cutCode k b B = 1 := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun η ↦ ?_
  have hV : OrthogonalFamily ℂ (fun _ ↦ HilbertTensorPow H (cutCount D.m k)) (wordFibre b B) :=
    fun _ _ h ξ ζ ↦ inner_wordFibre b B h ξ ζ
  have hng : (0 : ℝ) < n * g := by exact_mod_cast Nat.mul_pos (NeZero.pos n) hg
  have hsum : ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g, ((√(n * g : ℝ) ^ cutCount D.m k)⁻¹ *
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i))) ^ 2 = 1 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [sum_cutLaw_sq D.ξ D.q_pos hg k hL, inv_pow, pow_right_comm, Real.sq_sqrt hng.le,
      Nat.cast_mul, inv_mul_cancel₀ (pow_pos hng _).ne']
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp_rw [cutCode_apply, movingFibre_apply, ← map_smul (wordFibre b B _)]
  rw [hV.norm_sum]
  simp_rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans ((Finset.sum_mul _ _ _).symm.trans
    ((congrArg (· * ‖η‖ ^ 2) hsum).trans (one_mul _)))
  rw [← (wordFibre b B x).norm_map, ← movingFibre_apply, norm_movingFibre_apply,
    LinearIsometry.norm_map]

/-- The moving fibre one bin further, after a rotation by one bin, is the shifted moving fibre. -/
private theorem movingFibre_shift {N : ℕ} (hR : A.IsRotationCovariant R) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S)
    (x : Fin N → ZMod n × Fin g) (ζ : HilbertTensorPow H N) :
    movingFibre hR.onCircle b B (fun l ↦ ((x l).1 + 1, (x l).2))
        (map N (R (1 / n) : H →L[ℂ] H) ζ) = S (movingFibre hR.onCircle b B x ζ) := by
  have h (l : Fin N) : (hR.onCircle (-gridPoint ((x l).1 + 1, (x l).2)) : H →L[ℂ] H) *
      (R (1 / n) : H →L[ℂ] H) = hR.onCircle (-gridPoint (x l)) := by
    rw [← hR.onCircle_coe, ← Submonoid.coe_mul, ← hR.onCircle_add, gridPoint_shift,
      neg_add, neg_add_cancel_right]
  rw [movingFibre_apply, movingFibre_apply, shift_wordFibre b B hS, ← placeAll_const,
    ← mul_apply_eq_comp, ← placeAll_mul]
  simp only [h]

/-- The shift of the bins acts on the code of the cuts as the rotation by one bin.
`module: cut-code.shift` -/
theorem shift_comp_cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) :
    S ∘L D.cutCode k b B = D.cutCode k b B ∘L (R (1 / n) : H →L[ℂ] H) := by
  ext η
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, cutCode_apply, cutCode_apply,
    map_sum]
  let e : (Fin (cutCount D.m k) → ZMod n × Fin g) ≃ (Fin (cutCount D.m k) → ZMod n × Fin g) :=
    Equiv.piCongrRight fun _ ↦ (Equiv.addRight 1).prodCongr (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have he : (fun i ↦ gridPoint (e x i)) = fun i ↦ gridPoint (x i) + ((1 / n : ℝ) : UnitAddCircle) :=
    funext fun i ↦ gridPoint_shift (x i)
  rw [he, cutLaw_add, D.movingVacuum_covariant, map_smul]
  exact congrArg _ (movingFibre_shift D.rotation b B hS x _).symm

end MovingVacuumData

end CftAnyons
