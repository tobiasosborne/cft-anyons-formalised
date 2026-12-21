/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.CentralizerImage
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! # Reflection of half-line and interval algebras

Module `half-line-reflection`. An antiunitary that reflects both translation factors and
sends the algebra at the origin to its commutant exchanges the covariant half-line families.
-/

@[expose] public section

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def antiunitaryConj (J : H ≃ₗᵢ⋆[ℂ] H) : (H →L[ℂ] H) ≃* (H →L[ℂ] H) where
  toFun X := ((J : H →SL[starRingEnd ℂ] H).comp X).comp (J.symm : H →SL[starRingEnd ℂ] H)
  invFun X := ((J.symm : H →SL[starRingEnd ℂ] H).comp X).comp (J : H →SL[starRingEnd ℂ] H)
  left_inv X := by
    ext x
    change J.symm (J (X (J.symm (J x)))) = X x
    simp
  right_inv X := by
    ext x
    change J (J.symm (X (J (J.symm x)))) = X x
    simp
  map_mul' X Y := by
    ext x
    change J (X (Y (J.symm x))) = J (X (J.symm (J (Y (J.symm x)))))
    rw [J.symm_apply_apply]

private abbrev translateOperator (Up Um : ℝ → H →L[ℂ] H) (s : ℝ)
    (X : H →L[ℂ] H) : H →L[ℂ] H :=
  Up s * Um (-s) * X * (Up (-s) * Um s)

omit [CompleteSpace H] in
private theorem reflectionAt_eq (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H) (c : ℝ) :
    (fun X ↦ Up c * Um (-c) *
        ((J : H →SL[starRingEnd ℂ] H).comp (Up (-c) * Um c * X * (Up c * Um (-c)))).comp
          (J.symm : H →SL[starRingEnd ℂ] H) * (Up (-c) * Um c)) =
      translateOperator Up Um c ∘ antiunitaryConj J ∘ translateOperator Up Um (-c) := by
  funext X
  simp only [Function.comp_apply, translateOperator, neg_neg]
  rfl

omit [CompleteSpace H] in
/-- If an antiunitary reflects each translation factor, it reflects their product.

`module: half-line-reflection.translation` -/
theorem halfLine_translation_reflection (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (s : ℝ) :
    ((J : H →SL[starRingEnd ℂ] H).comp (Up s * Um (-s))).comp
      (J.symm : H →SL[starRingEnd ℂ] H) = Up (-s) * Um s := by
  change antiunitaryConj J (Up s * Um (-s)) = _
  rw [map_mul]
  have h := hUm (-s)
  rw [neg_neg] at h
  exact congrArg₂ (· * ·) (hUp s) h

omit [CompleteSpace H] in
private theorem image_translateOperator (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, antiunitaryConj J (Up s) = Up (-s))
    (hUm : ∀ s, antiunitaryConj J (Um s) = Um (-s))
    (s : ℝ) (S : Set (H →L[ℂ] H)) :
    antiunitaryConj J '' (translateOperator Up Um s '' S) =
      translateOperator Up Um (-s) '' (antiunitaryConj J '' S) := by
  have reflect (t : ℝ) :
      antiunitaryConj J (Up t * Um (-t)) = Up (-t) * Um t :=
    halfLine_translation_reflection J Up Um hUp hUm t
  have reflect_neg : antiunitaryConj J (Up (-s) * Um s) = Up s * Um (-s) := by
    simpa only [neg_neg] using reflect (-s)
  rw [← Set.image_comp, ← Set.image_comp]
  congr 1
  funext X
  simp only [Function.comp_apply, translateOperator]
  rw [map_mul, map_mul, reflect, reflect_neg, neg_neg]

private theorem image_commutant (J : H ≃ₗᵢ⋆[ℂ] H) (M : VonNeumannAlgebra H)
    (hTomita : antiunitaryConj J '' (M : Set (H →L[ℂ] H)) = M.commutant) :
    antiunitaryConj J '' (M.commutant : Set (H →L[ℂ] H)) = M := by
  rw [VonNeumannAlgebra.coe_commutant, Set.image_centralizer, hTomita,
    ← VonNeumannAlgebra.coe_commutant, VonNeumannAlgebra.commutant_commutant]

/-- Reflection about the origin takes the right half-line at `a` to the left half-line at `-a`.

`module: half-line-reflection.right` -/
theorem halfLine_reflection_right (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (M : VonNeumannAlgebra H)
    (hTomita : (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp
      (J.symm : H →SL[starRingEnd ℂ] H)) '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)))
    (Bp Bm : ℝ → Set (H →L[ℂ] H)) (hBp : Bp 0 = M) (hHaag : Bm 0 = M.commutant)
    (hp : ∀ s a, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bp a = Bp (a + s))
    (hm : ∀ s b, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bm b = Bm (b + s))
    (a : ℝ) :
    (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp (J.symm : H →SL[starRingEnd ℂ] H)) ''
      Bp a = Bm (-a) := by
  have h₀ : antiunitaryConj J '' Bp 0 = Bm 0 := by
    rw [hBp, hHaag]
    exact hTomita
  have hp₀ : translateOperator Up Um a '' Bp 0 = Bp a := by
    simpa only [zero_add] using hp a 0
  change antiunitaryConj J '' Bp a = _
  rw [← hp₀, image_translateOperator J Up Um hUp hUm, h₀]
  simpa only [zero_add, translateOperator] using hm (-a) 0

/-- Reflection about the origin takes the left half-line at `b` to the right half-line at `-b`.

`module: half-line-reflection.left` -/
theorem halfLine_reflection_left (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (M : VonNeumannAlgebra H)
    (hTomita : (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp
      (J.symm : H →SL[starRingEnd ℂ] H)) '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)))
    (Bp Bm : ℝ → Set (H →L[ℂ] H)) (hBp : Bp 0 = M) (hHaag : Bm 0 = M.commutant)
    (hp : ∀ s a, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bp a = Bp (a + s))
    (hm : ∀ s b, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bm b = Bm (b + s))
    (b : ℝ) :
    (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp (J.symm : H →SL[starRingEnd ℂ] H)) ''
      Bm b = Bp (-b) := by
  have h₀ : antiunitaryConj J '' Bm 0 = Bp 0 := by
    rw [hHaag, hBp]
    exact image_commutant J M hTomita
  have hm₀ : translateOperator Up Um b '' Bm 0 = Bm b := by
    simpa only [zero_add] using hm b 0
  change antiunitaryConj J '' Bm b = _
  rw [← hm₀, image_translateOperator J Up Um hUp hUm, h₀]
  simpa only [zero_add, translateOperator] using hp (-b) 0

/-- Reflection takes the intersection for `(a, b)` onto the intersection for `(-b, -a)`.

`module: half-line-reflection.interval` -/
theorem halfLine_reflection_interval (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (M : VonNeumannAlgebra H)
    (hTomita : (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp
      (J.symm : H →SL[starRingEnd ℂ] H)) '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)))
    (Bp Bm : ℝ → Set (H →L[ℂ] H)) (hBp : Bp 0 = M) (hHaag : Bm 0 = M.commutant)
    (hp : ∀ s a, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bp a = Bp (a + s))
    (hm : ∀ s b, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bm b = Bm (b + s))
    (a b : ℝ) :
    (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp (J.symm : H →SL[starRingEnd ℂ] H)) ''
      (Bp a ∩ Bm b) = Bp (-b) ∩ Bm (-a) := by
  have hr : antiunitaryConj J '' Bp a = Bm (-a) :=
    halfLine_reflection_right J Up Um hUp hUm M hTomita Bp Bm hBp hHaag hp hm a
  have hl : antiunitaryConj J '' Bm b = Bp (-b) :=
    halfLine_reflection_left J Up Um hUp hUm M hTomita Bp Bm hBp hHaag hp hm b
  change antiunitaryConj J '' (Bp a ∩ Bm b) = _
  rw [Set.image_inter (antiunitaryConj J).injective, hr, hl, Set.inter_comm]

/-- Translating the reflection to `c` takes the right half-line at `a` to the left half-line
at `2 * c - a`.

`module: half-line-reflection.reflection_at` -/
theorem halfLine_reflection_at (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (M : VonNeumannAlgebra H)
    (hTomita : (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp
      (J.symm : H →SL[starRingEnd ℂ] H)) '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)))
    (Bp Bm : ℝ → Set (H →L[ℂ] H)) (hBp : Bp 0 = M) (hHaag : Bm 0 = M.commutant)
    (hp : ∀ s a, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bp a = Bp (a + s))
    (hm : ∀ s b, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bm b = Bm (b + s))
    (c a : ℝ) :
    (fun X ↦ Up c * Um (-c) *
        ((J : H →SL[starRingEnd ℂ] H).comp (Up (-c) * Um c * X * (Up c * Um (-c)))).comp
          (J.symm : H →SL[starRingEnd ℂ] H) * (Up (-c) * Um c)) '' Bp a = Bm (2 * c - a) := by
  have hp' : translateOperator Up Um (-c) '' Bp a = Bp (a + -c) := by
    simpa only [translateOperator, neg_neg] using hp (-c) a
  have hr : antiunitaryConj J '' Bp (a + -c) = Bm (-(a + -c)) :=
    halfLine_reflection_right J Up Um hUp hUm M hTomita Bp Bm hBp hHaag hp hm (a + -c)
  have hm' : translateOperator Up Um c '' Bm (-(a + -c)) = Bm (-(a + -c) + c) :=
    hm c (-(a + -c))
  have harg : -(a + -c) + c = 2 * c - a := by ring
  rw [reflectionAt_eq, Set.image_comp, Set.image_comp, hp', hr, hm', harg]

/-- If opposite translations are inverse, reflection about `c` sends the interval intersection
for `(a, b)` onto that for `(2 * c - b, 2 * c - a)`.

`module: half-line-reflection.reflection_at_interval` -/
theorem halfLine_reflection_at_interval (J : H ≃ₗᵢ⋆[ℂ] H) (Up Um : ℝ → H →L[ℂ] H)
    (hUp : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Up s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Up (-s))
    (hUm : ∀ s, ((J : H →SL[starRingEnd ℂ] H).comp (Um s)).comp (J.symm : H →SL[starRingEnd ℂ] H)
      = Um (-s))
    (hT : ∀ s, Up s * Um (-s) * (Up (-s) * Um s) = 1)
    (M : VonNeumannAlgebra H)
    (hTomita : (fun X ↦ ((J : H →SL[starRingEnd ℂ] H).comp X).comp
      (J.symm : H →SL[starRingEnd ℂ] H)) '' (M : Set (H →L[ℂ] H)) = (M.commutant : Set (H →L[ℂ] H)))
    (Bp Bm : ℝ → Set (H →L[ℂ] H)) (hBp : Bp 0 = M) (hHaag : Bm 0 = M.commutant)
    (hp : ∀ s a, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bp a = Bp (a + s))
    (hm : ∀ s b, (fun X ↦ Up s * Um (-s) * X * (Up (-s) * Um s)) '' Bm b = Bm (b + s))
    (c a b : ℝ) :
    (fun X ↦ Up c * Um (-c) *
        ((J : H →SL[starRingEnd ℂ] H).comp (Up (-c) * Um c * X * (Up c * Um (-c)))).comp
          (J.symm : H →SL[starRingEnd ℂ] H) * (Up (-c) * Um c)) '' (Bp a ∩ Bm b) =
      Bp (2 * c - b) ∩ Bm (2 * c - a) := by
  let T (s : ℝ) := Up s * Um (-s)
  have hcancel (s : ℝ) : T s * T (-s) = 1 := by
    simpa only [T, neg_neg] using hT s
  have hQ (s : ℝ) (X : H →L[ℂ] H) :
      translateOperator Up Um s X = T s * X * T (-s) := by
    simp only [translateOperator, T, neg_neg]
  have hinj (s : ℝ) : Function.Injective (translateOperator Up Um s) := by
    refine Function.LeftInverse.injective (g := translateOperator Up Um (-s)) ?_
    intro X
    have hs : T (-s) * T s = 1 := by simpa only [neg_neg] using hcancel (-s)
    calc
      translateOperator Up Um (-s) (translateOperator Up Um s X) =
          T (-s) * (T s * X * T (-s)) * T s := by rw [hQ (-s), hQ s, neg_neg]
      _ = (T (-s) * T s) * X * (T (-s) * T s) := by simp only [mul_assoc]
      _ = X := by rw [hs, one_mul, mul_one]
  have hp₁ : translateOperator Up Um (-c) '' Bp a = Bp (a + -c) := by
    simpa only [translateOperator, neg_neg] using hp (-c) a
  have hm₁ : translateOperator Up Um (-c) '' Bm b = Bm (b + -c) := by
    simpa only [translateOperator, neg_neg] using hm (-c) b
  have hi : antiunitaryConj J '' (Bp (a + -c) ∩ Bm (b + -c)) =
      Bp (-(b + -c)) ∩ Bm (-(a + -c)) :=
    halfLine_reflection_interval J Up Um hUp hUm M hTomita Bp Bm hBp hHaag hp hm
      (a + -c) (b + -c)
  have hp₂ : translateOperator Up Um c '' Bp (-(b + -c)) = Bp (-(b + -c) + c) :=
    hp c (-(b + -c))
  have hm₂ : translateOperator Up Um c '' Bm (-(a + -c)) = Bm (-(a + -c) + c) :=
    hm c (-(a + -c))
  have harg (x : ℝ) : -(x + -c) + c = 2 * c - x := by ring
  rw [reflectionAt_eq, Set.image_comp, Set.image_comp, Set.image_inter (hinj (-c)), hp₁, hm₁,
    hi, Set.image_inter (hinj c), hp₂, hm₂, harg, harg]

end CftAnyons
