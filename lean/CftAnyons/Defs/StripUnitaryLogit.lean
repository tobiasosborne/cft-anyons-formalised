/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StripUnitary
public import CftAnyons.ForMathlib.ContinuousLinearMapBounds

/-!
# Strip unitaries of `X` and `1 - X`

The product of the strip unitaries of `1 - X` at time `t` and of `X` at time `-t` is
`(X / (1 - X)) ^ (i t)`. Times `(X (1 - X))²` it is a value of the continuous functional calculus of
`X`. For complex `t` see `CftAnyons.ForMathlib.CfcLogitPower`.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The function `(w (1 - w))² (w / (1 - w)) ^ (i z)` of `w`. -/
local notation "κ[" z "]" => fun w : ℂ ↦
  (w * (1 - w)) ^ 2 * Complex.exp (Complex.I * z * (Real.log ‖w‖ - Real.log ‖1 - w‖ : ℝ))

/-- The operator `(X (1 - X))² (X / (1 - X)) ^ (i t)` is the product of two strip unitaries and
`(X (1 - X))²`. `db: strip-unitary` -/
theorem cfc_logitPower_eq_stripUnitary_mul {X : H →L[ℂ] H} (hX : IsStarNormal X) (t : ℝ) :
    cfc κ[(t : ℂ)] X = stripUnitary (1 - X) t * stripUnitary X (-t) * (X * (1 - X)) ^ 2 := by
  let g := fun (s : ℝ) (w : ℂ) ↦ w * Complex.exp (-(s * Real.log ‖w‖) * Complex.I)
  have hg (s : ℝ) : Continuous (g s) := continuous_stripUnitary_symbol s
  have hsub : Continuous fun w : ℂ ↦ 1 - w := by fun_prop
  have hY : cfc (fun w : ℂ ↦ 1 - w) X = 1 - X := by
    rw [cfc_sub (fun _ ↦ 1) (fun w ↦ w) X, cfc_const_one ℂ X, cfc_id' ℂ X]
  have h1 : stripUnitary X (-t) * X = cfc (g (-t)) X :=
    stripUnitary_comp X (-t) (exists_stripUnitary X (-t))
  have h2 : stripUnitary (1 - X) t * (1 - X) = cfc (fun w ↦ g t (1 - w)) X := by
    rw [cfc_comp' (g t) (fun w ↦ 1 - w) X (hg t).continuousOn hsub.continuousOn, hY]
    exact stripUnitary_comp (1 - X) t (exists_stripUnitary (1 - X) t)
  have hc : Commute (cfc (g (-t)) X) (1 - X) := hY ▸ cfc_commute_cfc _ _ X
  have hp : cfc (fun w : ℂ ↦ w * (1 - w)) X = X * (1 - X) := by
    rw [cfc_mul (fun w ↦ w) (fun w ↦ 1 - w) X, hY, cfc_id' ℂ X]
  calc cfc κ[(t : ℂ)] X
      = cfc (fun w ↦ g t (1 - w) * g (-t) w * (w * (1 - w))) X := by
        refine cfc_congr fun w _ ↦ ?_
        have he : Complex.exp (Complex.I * t * (Real.log ‖w‖ - Real.log ‖1 - w‖ : ℝ)) =
            Complex.exp (-(t * Real.log ‖1 - w‖) * Complex.I) *
              Complex.exp (-((-t : ℝ) * Real.log ‖w‖) * Complex.I) := by
          rw [← Complex.exp_add]
          push_cast
          ring_nf
        simp only [g, he]
        ring
    _ = stripUnitary (1 - X) t * (1 - X) * (stripUnitary X (-t) * X) * (X * (1 - X)) := by
        rw [cfc_mul (fun w ↦ g t (1 - w) * g (-t) w) (fun w ↦ w * (1 - w)) X
          (((hg t).comp hsub).mul (hg (-t))).continuousOn, cfc_mul (fun w ↦ g t (1 - w)) (g (-t)) X
          ((hg t).comp hsub).continuousOn (hg (-t)).continuousOn, hp, h1, h2]
    _ = stripUnitary (1 - X) t * ((1 - X) * cfc (g (-t)) X) * (X * (1 - X)) := by
        rw [h1]
        simp only [mul_assoc]
    _ = _ := by
        rw [← hc.eq, ← h1, sq]
        simp only [mul_assoc]

/-- The operator `(X (1 - X))² (X / (1 - X)) ^ (i t)` is the product of `(X (1 - X))²` and two
strip unitaries. `db: strip-unitary` -/
theorem cfc_logitPower_eq_mul_stripUnitary {X : H →L[ℂ] H} (hX : IsSelfAdjoint X)
    (hi : Function.Injective X) (hi' : Function.Injective (1 - X : H →L[ℂ] H)) (t : ℝ) :
    cfc κ[(t : ℂ)] X = (X * (1 - X)) ^ 2 * (stripUnitary (1 - X) t * stripUnitary X (-t)) := by
  have hY : IsSelfAdjoint (1 - X) := (IsSelfAdjoint.one _).sub hX
  have hXY : Commute X (1 - X) := (Commute.one_right X).sub_right (Commute.refl X)
  have hs : IsSelfAdjoint ((X * (1 - X)) ^ 2) := ((IsSelfAdjoint.commute_iff hX hY).mp hXY).pow 2
  have hinj : Function.Injective ((X * (1 - X)) ^ 2 : H →L[ℂ] H) := by
    rw [sq]
    exact (hi.comp hi').comp (hi.comp hi')
  have hc : Commute (cfc κ[(t : ℂ)] X) ((X * (1 - X)) ^ 2) := by
    have h : Commute (cfc κ[(t : ℂ)] X) X := by
      simpa only [cfc_id' ℂ X hX.isStarNormal] using cfc_commute_cfc κ[(t : ℂ)] (fun w ↦ w) X
    exact (h.mul_right ((Commute.one_right _).sub_right h)).pow_right 2
  apply DFunLike.ext'
  apply Continuous.ext_on (hs.denseRange_of_injective hinj) (cfc _ X).continuous
    (ContinuousLinearMap.continuous _)
  rintro _ ⟨v, rfl⟩
  have h := hc.eq
  nth_rw 2 [cfc_logitPower_eq_stripUnitary_mul hX.isStarNormal] at h
  exact DFunLike.congr_fun h v

end CftAnyons
