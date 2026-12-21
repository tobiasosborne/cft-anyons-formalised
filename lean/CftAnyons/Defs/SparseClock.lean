/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockWord
public import CftAnyons.Defs.SparseWord
public import CftAnyons.Defs.WordShift

/-! # Payload spaces and operators of the sparse unit clock -/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CftAnyons.UnitChart

noncomputable section

/-- Number of data registers stored in a clock letter.
`db: sparse-clock-payload-length` -/
def payloadLength {N : ℕ} : ClockLetter Unit N → ℕ
  | .P _ | .D .. => 0
  | .G _ i .. => i + 1
  | _ => 1

/-- Payloads of a clock letter, restricted to sparse prefixes for collecting heads.
`db: sparse-clock-payload` -/
def Payload (n R : ℕ) (V : Type*) (a : ClockLetter Unit (n * R)) :=
  {x : Fin (payloadLength a) → Option V //
    match a, x with
    | .G _ _ _ h, x => ∃ (s : Fin R) (u : Fin n → V),
        ∀ t, x t = sparseWord s u (Fin.castLE h t)
    | _, _ => True}

/-- The admissibility condition cuts out a finite subtype of the register assignments.
`db: sparse-clock-payload` -/
instance {n R : ℕ} {V : Type*} [Fintype V] (a : ClockLetter Unit (n * R)) :
    Fintype (Payload n R V a) := by
  classical
  unfold Payload
  infer_instance

/-- A word fibre has one orthonormal basis vector per assignment of letter payloads.
`db: sparse-clock-word-fibre` -/
abbrev Fibre (n R : ℕ) (V : Type*) [Fintype V] (w : Fin (n * R) → ClockLetter Unit (n * R)) :=
  EuclideanSpace ℂ (∀ i, Payload n R V (w i))

open Classical in
/-- Matrix preserving the ordered data of a pair and fixing the exterior payloads.
`db: sparse-clock-pair-map` -/
def pairMap {n R : ℕ} {V : Type*} [Fintype V]
    {u w : Fin (n * R) → ClockLetter Unit (n * R)} (j : Fin (n * R)) :
    Fibre n R V u →L[ℂ] Fibre n R V w :=
  let k := finRotate (n * R) j
  ((EuclideanSpace.basisFun _ _).toBasis.constr ℂ fun x ↦
    ∑ y, if (∀ i, i ≠ j → i ≠ k → List.ofFn (x i).1 = List.ofFn (y i).1) ∧
        List.ofFn (x j).1 ++ List.ofFn (x k).1 = List.ofFn (y j).1 ++ List.ofFn (y k).1
      then EuclideanSpace.single y (1 : ℂ) else 0).toContinuousLinearMap

open Classical in
/-- The sum of on-site programs on every final head, in its stored order.
`db: sparse-clock-program` -/
def program {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (δ : ℝ) (K : EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    (w : Fin (n * R) → ClockLetter Unit (n * R)) : Fibre n R V w →L[ℂ] Fibre n R V w :=
  let N := n * R
  let Z := 1 + ((N : ℝ) + (N - 1 : ℕ)) * δ ^ 2
  ((Z / δ ^ 2 : ℝ) : ℂ) • ∑ t : Fin N, match a : w t with
    | .G _ i _ _ =>
      if h : i + 1 = N then
        let read (x : ∀ l, Payload n R V (w l)) : Fin N → Option V :=
          fun l ↦ (x t).1 (Fin.cast (by simp [a, payloadLength, h]) l)
        let j := finRotate N t
        let S := wordShift N (Option V)
        ((EuclideanSpace.basisFun _ _).toBasis.constr ℂ fun x ↦
          ∑ y, if ∀ l, l ≠ t → x l = y l then
            ⟪(S ^ (j : ℕ)) (EuclideanSpace.single (read y) 1),
              K ((S ^ (j : ℕ)) (EuclideanSpace.single (read x) 1))⟫_ℂ •
                EuclideanSpace.single y (1 : ℂ)
          else 0).toContinuousLinearMap
      else 0
    | _ => 0

end

end CftAnyons.UnitChart
