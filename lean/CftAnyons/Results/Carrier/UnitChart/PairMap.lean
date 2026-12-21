/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SparseClock
public import CftAnyons.Defs.ClockEdges
public import Mathlib.Data.List.OfFn

/-! # Payload matching for the sparse clock -/

@[expose] public section

namespace CftAnyons.UnitChart
open Module

variable {n R : ℕ} {V : Type*} [Fintype V]
variable {u w : Fin (n * R) → ClockLetter Unit (n * R)}

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The matching lists specify the unique basis image of a pair map.
`module: unit-chart.chart` -/
theorem pairMap_single (j : Fin (n * R))
    (x : ∀ i, Payload n R V (u i)) (y : ∀ i, Payload n R V (w i))
    (hout : ∀ i, i ≠ j → i ≠ finRotate _ j → List.ofFn (x i).1 = List.ofFn (y i).1)
    (hpair : List.ofFn (x j).1 ++ List.ofFn (x (finRotate _ j)).1 =
      List.ofFn (y j).1 ++ List.ofFn (y (finRotate _ j)).1) :
    pairMap j (EuclideanSpace.single x 1) = EuclideanSpace.single y 1 := by
  classical
  rw [pairMap, LinearMap.coe_toContinuousLinearMap', ← EuclideanSpace.basisFun_apply,
    ← OrthonormalBasis.coe_toBasis,
    Basis.constr_basis, Finset.sum_eq_single y, ite_eq_left ⟨hout, hpair⟩]
  · intro z _ hzy
    apply ite_eq_right
    rintro ⟨hzout, hzpair⟩
    apply hzy
    obtain ⟨hleft, hright⟩ := List.append_inj (hzpair.symm.trans hpair) (by simp)
    funext i
    by_cases h : i = j
    · subst i
      exact Subtype.ext (List.ofFn_injective hleft)
    by_cases h' : i = finRotate _ j
    · subst i
      exact Subtype.ext (List.ofFn_injective hright)
    exact Subtype.ext (List.ofFn_injective ((hzout i h h').symm.trans (hout i h h')))
  · simp

section

omit [Fintype V]

private def singletonPayload (a : ClockLetter Unit (n * R)) (h : payloadLength a = 1)
    (d : Option V) : Payload n R V a :=
  ⟨fun _ ↦ d, by
    cases a <;> simp_all [payloadLength]
    omega⟩

private theorem singletonPayload_list (a : ClockLetter Unit (n * R)) (h : payloadLength a = 1)
    (d : Option V) : List.ofFn (singletonPayload a h d).1 = [d] := by
  unfold singletonPayload
  simp [List.ofFn_congr h, List.ofFn_succ]

private theorem payload_list_eq_singleton (a : ClockLetter Unit (n * R))
    (h : payloadLength a = 1) (x : Payload n R V a) :
    List.ofFn x.1 = [x.1 ⟨0, by omega⟩] := by
  rw [List.ofFn_congr h, List.ofFn_succ]
  rfl

private def singletonPayloadEquiv {a b : ClockLetter Unit (n * R)}
    (ha : payloadLength a = 1) (hb : payloadLength b = 1) :
    Payload n R V a ≃ Payload n R V b where
  toFun x := singletonPayload b hb (x.1 ⟨0, by omega⟩)
  invFun y := singletonPayload a ha (y.1 ⟨0, by omega⟩)
  left_inv x := Subtype.ext (funext fun i ↦ congrArg x.1 (Fin.ext (by have := i.isLt; omega)))
  right_inv y := Subtype.ext (funext fun i ↦ congrArg y.1 (Fin.ext (by have := i.isLt; omega)))

private theorem singletonPayloadEquiv_list {a b : ClockLetter Unit (n * R)}
    (ha : payloadLength a = 1) (hb : payloadLength b = 1) (x : Payload n R V a) :
    List.ofFn (singletonPayloadEquiv ha hb x).1 = List.ofFn x.1 :=
  (singletonPayload_list b hb _).trans (payload_list_eq_singleton a ha x).symm

private theorem hop_tgt_out (e : HopEdge Unit (n * R)) (i : Fin (n * R))
    (hj : i ≠ e.1.2.1) (hk : i ≠ finRotate _ e.1.2.1) : e.src i = e.tgt i := by
  simp only [HopEdge.tgt, replacePair, Function.update_of_ne hj, Function.update_of_ne hk,
    HopEdge.src]

open Classical in
private def hopPayload (e : HopEdge Unit (n * R)) (i : Fin (n * R)) :
    Payload n R V (e.src i) ≃ Payload n R V (e.tgt i) :=
  if hj : i = e.1.2.1 then
    singletonPayloadEquiv (by rw [hj, show e.src _ = _ from e.2.1]; rfl)
      (by rw [hj, show e.tgt _ = .R from congrArg Prod.fst e.tgt_pair]; rfl)
  else if hk : i = finRotate _ e.1.2.1 then
    singletonPayloadEquiv (by rw [hk, show e.src _ = _ from e.2.2]; rfl)
      (by rw [hk, show e.tgt _ = .B0 _ from congrArg Prod.snd e.tgt_pair]; rfl)
  else Equiv.cast (congrArg (Payload n R V) (hop_tgt_out e i hj hk))

private theorem cast_payload_list {a b : ClockLetter Unit (n * R)} (h : a = b)
    (x : Payload n R V a) :
    List.ofFn (Equiv.cast (congrArg (Payload n R V) h) x).1 = List.ofFn x.1 := by
  subst b
  rfl

private theorem hopPayload_list (e : HopEdge Unit (n * R)) (i : Fin (n * R))
    (x : Payload n R V (e.src i)) :
    List.ofFn (hopPayload e i x).1 = List.ofFn x.1 := by
  unfold hopPayload
  split_ifs with hj hk
  · exact singletonPayloadEquiv_list _ _ _
  · exact singletonPayloadEquiv_list _ _ _
  · exact cast_payload_list (hop_tgt_out e i hj hk) _

end

open Classical in
/-- A hop preserves physical payload lists site by site, and acts isometrically on its fibre.
`module: unit-chart.chart` -/
theorem hop_isometry (e : HopEdge Unit (n * R)) :
    ∃ B : (∀ i, Payload n R V (e.src i)) ≃ (∀ i, Payload n R V (e.tgt i)),
      (∀ x i, List.ofFn (B x i).1 = List.ofFn (x i).1) ∧
      pairMap e.1.2.1 =
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ B).toLinearIsometry.toContinuousLinearMap := by
  let B := Equiv.piCongrRight (hopPayload (V := V) e)
  have hl (x : ∀ i, Payload n R V (e.src i)) (i : Fin (n * R)) :
      List.ofFn (B x i).1 = List.ofFn (x i).1 := hopPayload_list e i (x i)
  refine ⟨B, hl, ContinuousLinearMap.coe_injective ?_⟩
  have he := (EuclideanSpace.basisFun _ ℂ).toBasis.ext
    (f₁ := (pairMap e.1.2.1 : Fibre n R V e.src →L[ℂ] Fibre n R V e.tgt).toLinearMap)
    (f₂ := (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ B).toLinearEquiv.toLinearMap) ?_
  · exact he
  intro x
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [EuclideanSpace.piLpCongrLeft_single,
    pairMap_single e.1.2.1 x (B x) (fun i _ _ ↦ (hl x i).symm)]
  simp only [hl]

end CftAnyons.UnitChart
