/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DiffeomorphismCovariantNet

/-! # Dilations and translations near one point of the circle

For `a < d < 0` a diffeomorphism that is the identity on `(a, d)` and the dilation by `1 / 2` on
the positive half-line and near its two ends, and diffeomorphisms that translate the point `0` and
move nothing far away from it. The statement speaks of their implementers in a diffeomorphism
covariant net only. -/

@[expose] public section

open Filter Topology

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Implementers of a dilation at the point `0` and of small translations of this point.
`module: point-dilation.main` -/
theorem LocalMobiusNet.IsDiffeomorphismCovariant.exists_point_dilation {A : LocalMobiusNet H}
    (hA : A.IsDiffeomorphismCovariant) {a d : ℝ} (had : a < d) (hd : d < 0) :
    ∃ (B : unitary (H →L[ℂ] H)) (T : ℝ → unitary (H →L[ℂ] H)) (r : ℝ), 0 < r ∧
      -- `B` commutes with the algebra of `(a, d)` and is the dilation on the positive half-line
      (B : H →L[ℂ] H) ∈ (A.algebras (.ofIoo a d had)).commutant ∧
      (∀ v ∈ A.algebras .positiveHalfLine, (B : H →L[ℂ] H) * v * star (B : H →L[ℂ] H) =
        (A.U (mobiusDilate (-Real.log 2)) : H →L[ℂ] H) * v *
          star (A.U (mobiusDilate (-Real.log 2)) : H →L[ℂ] H)) ∧
      -- `B` preserves `(d, 0)`, the arc from `0` through infinity to `a`, and `(-∞, a)`
      (∀ K ∈ ({.ofIoo d 0 hd, (ProperArc.ofIoo a 0 (had.trans hd)).compl,
          (mobiusTranslate a • ProperArc.positiveHalfLine).compl} : Set ProperArc),
        (fun x : H →L[ℂ] H ↦ (B : H →L[ℂ] H) * x * star (B : H →L[ℂ] H)) ''
          (A.algebras K : Set (H →L[ℂ] H)) = A.algebras K) ∧
      -- its inverse stretches `(d, t)`
      (∀ (t : ℝ) (ht : 0 < t),
        (fun x : H →L[ℂ] H ↦ star (B : H →L[ℂ] H) * x * (B : H →L[ℂ] H)) ''
          (A.algebras (.ofIoo d t (hd.trans ht)) : Set (H →L[ℂ] H)) =
            A.algebras (.ofIoo d (2 * t) (by linarith))) ∧
      -- `T t` moves the point `0` to `t` and keeps `a` and `d`
      (∀ (t : ℝ) (ht : 0 < t), t < r →
        (fun x : H →L[ℂ] H ↦ (T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ''
          (A.algebras (.ofIoo d 0 hd) : Set (H →L[ℂ] H)) =
            A.algebras (.ofIoo d t (hd.trans ht)) ∧
        (fun x : H →L[ℂ] H ↦ (T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ''
          (A.algebras (ProperArc.ofIoo a 0 (had.trans hd)).compl : Set (H →L[ℂ] H)) =
            A.algebras (ProperArc.ofIoo a t (by linarith)).compl) ∧
      -- the scaling relation, on operators that commute with the algebras of both sides of `0`
      (∀ t : ℝ, 0 < t → t < r → ∀ k : ℕ,
        ∀ x ∈ (A.algebras (.ofIoo d 0 hd)).commutant,
        x ∈ (A.algebras (ProperArc.ofIoo a 0 (had.trans hd)).compl).commutant →
          (B : H →L[ℂ] H) ^ k * ((T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) *
              star (B : H →L[ℂ] H) ^ k =
            (T (t / 2 ^ k) : H →L[ℂ] H) *
              ((B : H →L[ℂ] H) ^ k * x * star (B : H →L[ℂ] H) ^ k) *
              star (T (t / 2 ^ k) : H →L[ℂ] H)) ∧
      -- the translations are strongly continuous at `0` on operators
      ∀ (x : H →L[ℂ] H) (ξ : H), Tendsto
        (fun t ↦ ((T t : H →L[ℂ] H) * x * star (T t : H →L[ℂ] H)) ξ) (𝓝[>] 0) (𝓝 (x ξ)) := by
  sorry

end CftAnyons
