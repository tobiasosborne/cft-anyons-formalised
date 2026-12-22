/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CutCode
import CftAnyons.Results.Nets.GridCutLaw
import CftAnyons.Results.Nets.WordFibres

/-! # Weighted sums of moving fibres over all configurations

The code of the cuts adds up vectors of the tensor powers, one for each configuration on the grid,
with the weights of the law of the cuts and in the moving fibres. On a grid that resolves the hats
the sum of vectors of one norm has that norm. The shift of the bins acts on the sum as the rotation
by one bin acts on the vectors. Where the vectors come from does not matter, so both statements hold
for the code of every sector. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace
open HilbertTensorPow

namespace MovingVacuumData

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R)
  {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {n g : ℕ}
  [NeZero n] (k : ℕ)

/-- On a grid that resolves the hats the weighted sum of the moving fibres at vectors of norm `c`
has the norm `c`. Auxiliary to `module: cut-code.isometry`. -/
theorem norm_sum_cutLaw_smul_movingFibre (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g)
    (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {v : (Fin (cutCount D.m k) → ZMod n × Fin g) → HilbertTensorPow H (cutCount D.m k)} {c : ℝ}
    (hc : 0 ≤ c) (hv : ∀ x, ‖v x‖ = c) :
    ‖∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      (((√(n * g) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
        movingFibre D.rotation.onCircle b B x (v x)‖ = c := by
  have hV : OrthogonalFamily ℂ (fun _ ↦ HilbertTensorPow H (cutCount D.m k)) (wordFibre b B) :=
    fun _ _ h ξ ζ ↦ inner_wordFibre b B h ξ ζ
  have hng : (0 : ℝ) < n * g := by exact_mod_cast Nat.mul_pos (NeZero.pos n) hg
  have hsum : ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g, ((√(n * g : ℝ) ^ cutCount D.m k)⁻¹ *
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i))) ^ 2 = 1 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [sum_cutLaw_sq D.ξ D.q_pos hg k hL, inv_pow, pow_right_comm, Real.sq_sqrt hng.le,
      Nat.cast_mul, inv_mul_cancel₀ (pow_pos hng _).ne']
  refine (sq_eq_sq₀ (norm_nonneg _) hc).1 ?_
  simp_rw [movingFibre_apply, ← map_smul (wordFibre b B _)]
  rw [hV.norm_sum]
  simp_rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans ((Finset.sum_mul _ _ _).symm.trans
    ((congrArg (· * c ^ 2) hsum).trans (one_mul _)))
  rw [← (wordFibre b B x).norm_map, ← movingFibre_apply, norm_movingFibre_apply, hv]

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

/-- The shift of the bins acts on a weighted sum of moving fibres as the rotation by one bin acts on
the vectors `v x` to give the vectors `v' x`. This needs no condition on the grid.
Auxiliary to `module: cut-code.shift`. -/
theorem shift_sum_cutLaw_smul_movingFibre (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S)
    {v v' : (Fin (cutCount D.m k) → UnitAddCircle) → HilbertTensorPow H (cutCount D.m k)}
    (h : ∀ x, v' (fun i ↦ x i + ((1 / n : ℝ) : UnitAddCircle)) =
      HilbertTensorPow.map _ (R (1 / n) : H →L[ℂ] H) (v x)) :
    S (∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      (((√(n * g) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
        movingFibre D.rotation.onCircle b B x (v fun i ↦ gridPoint (x i))) =
    ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      (((√(n * g) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
        movingFibre D.rotation.onCircle b B x (v' fun i ↦ gridPoint (x i)) := by
  rw [map_sum]
  let e : (Fin (cutCount D.m k) → ZMod n × Fin g) ≃ (Fin (cutCount D.m k) → ZMod n × Fin g) :=
    Equiv.piCongrRight fun _ ↦ (Equiv.addRight 1).prodCongr (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have he : (fun i ↦ gridPoint (e x i)) = fun i ↦ gridPoint (x i) + ((1 / n : ℝ) : UnitAddCircle) :=
    funext fun i ↦ gridPoint_shift (x i)
  rw [he, cutLaw_add, h, map_smul]
  exact congrArg _ (movingFibre_shift D.rotation b B hS x _).symm

end MovingVacuumData

end CftAnyons
