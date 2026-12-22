/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.WindowOperator
import CftAnyons.Results.Nets.WordFibres

/-! # One local operator for operators that only see the labels in a set of bins

For each good placement of the labels let operators on the tensor power be given that act only on
the slots of the labels in a set `A` of bins and depend only on what the placement shows in `A`.
They all come from one operator on the words that is supported on `A`. -/

@[expose] public section

open ContinuousLinearMap

namespace CftAnyons

open scoped InnerProduct
open HilbertTensorPow

/-- Operators `P x a` for the good placements `x`, which act only on the slots of the labels that
`x` has in `A` and depend only on what `x` shows in `A`, are implemented on the encodings by one
operator supported on `A`, with the same bound and compatible with adjoints.
`module: window-lifts.exists` -/
theorem exists_window_lifts {H 𝒟 J X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟] {N n g : ℕ}
    [NeZero n] [Nonempty J] [Star X] (A : Set (ZMod n)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) {ν : X → ℝ} (hν : ∀ a, 0 ≤ ν a)
    (good : Set (Fin N → ZMod n × Fin g))
    {P : (Fin N → ZMod n × Fin g) → X → (HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N)}
    (hnorm : ∀ x ∈ good, ∀ a, ‖P x a‖ ≤ ν a) (hstar : ∀ x ∈ good, ∀ a, star (P x a) = P x (star a))
    (hcomm : ∀ x ∈ good, ∀ a l, (x l).1 ∉ A → ∀ v : H →L[ℂ] H, Commute (P x a) (place l v))
    (hcongr : ∀ x ∈ good, ∀ x' ∈ good, placeMask A x = placeMask A x' → ∀ a, P x a = P x' a) :
    ∃ Λ : X → 𝒟 →L[ℂ] 𝒟, ∀ a, IsBinSupportedOn B A (Λ a) ∧ ‖Λ a‖ ≤ ν a ∧
      (Λ a)† = Λ (star a) ∧ ∀ x ∈ good, Λ a ∘L (wordFibre b B x).toContinuousLinearMap =
        (wordFibre b B x).toContinuousLinearMap ∘L P x a := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty J›
  -- the placement for a mask is chosen before the operator `a`
  let T (a : X) (c : Mask A N g) : HilbertTensorPow H N →L[ℂ] HilbertTensorPow H N :=
    if h : ∃ x ∈ good, placeMask A x = c then P h.choose a else 0
  have hT {x} (hx : x ∈ good) (a : X) : T a (placeMask A x) = P x a := by
    have h : ∃ x' ∈ good, placeMask A x' = placeMask A x := ⟨x, hx, rfl⟩
    simp only [T, dite_eq_left h]
    exact hcongr _ h.choose_spec.1 _ hx h.choose_spec.2 a
  refine ⟨fun a ↦ windowOp b B j₀ (T a) 0, fun a ↦ ⟨isBinSupportedOn_windowOp b B j₀, ?_, ?_, ?_⟩⟩
  · refine norm_windowOp_le b B j₀ (hν a) (fun c ↦ ?_) (by simpa using hν a)
    simp only [T]
    split_ifs with h
    · exact hnorm _ h.choose_spec.1 a
    · simpa using hν a
  · rw [← star_eq_adjoint, windowOp_star, star_zero]
    congr 1
    funext c
    simp only [T]
    split_ifs with h
    · exact hstar _ h.choose_spec.1 a
    · exact star_zero _
  · intro x hx
    ext ξ
    have h := windowOp_wordFibre (T := T a) (z := 0) b B j₀ x (fun l hl ↦ by
      rw [hT hx]
      exact hcomm x hx a l (placeMask_eq_none_iff.1 hl)) ξ
    rwa [hT hx] at h

end CftAnyons
