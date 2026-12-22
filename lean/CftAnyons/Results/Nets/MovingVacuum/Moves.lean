/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutMoves
public import CftAnyons.Defs.NetIntertwiner
public import CftAnyons.Defs.PastedRepresentation
public import CftAnyons.Defs.TensorSlots
public import CftAnyons.Defs.TwoCopyTransition
public import Mathlib.Topology.Instances.AddCircle.Real
import CftAnyons.ForMathlib.FinCyclic
import CftAnyons.ForMathlib.IsometryCompression
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.CutChange
import CftAnyons.Results.Nets.PastedLocality
import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.TensorSlotExtension
import CftAnyons.Results.Nets.TransitionGateRules

/-! # One pass of moves: intertwiners and strong continuity

An intertwiner from any family of maps of the net to a pasted representation does not depend on the
real lifts of the cuts, and one pass of moves carries it to the new cuts. For covariant families of
transitions on the circle the gates and the pass of moves are strongly continuous in the cuts. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Intertwiners -/

namespace CircleNet

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {K : Type*} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A unitary intertwines a family of maps with the conjugated family.
Auxiliary to `module: moving-vacuum.intertwines`. -/
theorem isNetIntertwiner_conj [CompleteSpace K] {G : K →L[ℂ] K} (hG : G ∈ unitary (K →L[ℂ] K)) :
    A.IsNetIntertwiner ρ (fun I a ↦ G * ρ I a * star G) G := fun I a _ ↦ by
  change G * ρ I a * star G * G = G * ρ I a
  rw [mul_assoc, Unitary.star_mul_self_of_mem hG, mul_one]

/-- Filling with a unit vector intertwines a family of maps with its extension to all slots.
Auxiliary to `module: moving-vacuum.intertwines`. -/
theorem isNetIntertwiner_fillSlots {n m : ℕ} (f : Fin n ↪ Fin m) (ω : H) (hω : ‖ω‖ = 1)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)} :
    A.IsNetIntertwiner π (fun I a ↦ extendSlots f (π I a))
      (fillSlots f ω hω).toContinuousLinearMap := fun _ _ _ ↦ extendSlots_fillSlots _ _ _ _

/-- An intertwiner for one pasted representation at some lifts of the cuts is one for every pasted
representation at all lifts, and there is one at all lifts.
Auxiliary to `module: moving-vacuum.intertwines`. -/
theorem intertwiner_of_lift (hA : A.IsStronglyAdditive) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {y w r : Fin n → ℝ} (hy : IsCircleCuts y r) (hw : IsCircleCuts w r)
    (h : ∀ i, (w i : UnitAddCircle) = y i) {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {J : K →L[ℂ] HilbertTensorPow H n}
    (hJ : ∃ π, A.IsPasted y r W π ∧ A.IsNetIntertwiner ρ π J) :
    (∃ π, A.IsPasted w r W π) ∧ ∀ π, A.IsPasted w r W π → A.IsNetIntertwiner ρ π J := by
  obtain ⟨π₀, h₀, hJ⟩ := hJ
  have h₁ := h₀.of_lift hy.lt_nextCut hw.lt_nextCut h
  refine ⟨⟨π₀, h₁⟩, fun π hπ I a ha ↦ ?_⟩
  rw [hπ.eqOn hA hn hw h₁ I ha]
  exact hJ I a ha

/-- One pass of moves carries an intertwiner at the old cuts to one at the new cuts.
Auxiliary to `module: moving-vacuum.moved`. -/
theorem intertwiner_moveGates (hA : A.IsStronglyAdditive) {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {x r x' : Fin n → ℝ} {r₁ : ℝ} (hx : IsCircleCuts x r) {V V' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (V i))
    (h₀ : 0 < r₁) (h₁ : r₁ < 1 / 8) (hV' : ∀ i, A.IsTwoCopyTransition (x' i) r₁ h₀ h₁ (V' i))
    (hn' : ∀ i, |x' i - x i| + r₁ ≤ r i)
    (hs : ∀ i j l, nextCut x i - x i + r j + |x' l - x l| ≤ 1 / 8)
    {J : K →L[ℂ] HilbertTensorPow H n}
    (hJ : ∃ π, A.IsPasted x r V π ∧ A.IsNetIntertwiner ρ π J) :
    ∃ π, A.IsPasted x' (fun _ ↦ r₁) V' π ∧ A.IsNetIntertwiner ρ π ((moveGates V V').val ∘L J) := by
  obtain ⟨π, hπ, hJ⟩ := hJ
  have hs' (i j) : nextCut x i - x i + r j ≤ 1 / 8 :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hs i j i)
  obtain ⟨-, hG, hπ'⟩ := hπ.change_all hA hx hV (fun _ ↦ h₀) (fun _ ↦ h₁)
    (fun i ↦ by linarith [hn' i, neg_abs_le (x' i - x i)])
    (fun i ↦ by linarith [hn' i, le_abs_self (x' i - x i)])
    (fun i ↦ by linarith [hs' i i])
    (fun i ↦ by
      rw [nextCut_eq_add x]
      linarith [hs i i (i + 1), le_abs_self (x' (i + 1) - x (i + 1))])
    (fun i ↦ by linarith [hs' i (i + 1)])
    (fun i ↦ by linarith [hs i (i + 1) i, neg_abs_le (x' i - x i)])
    hV' (Fin.sub_one_ne_self hn) (moveGates_val V V' (Fin.sub_one_ne_self hn))
  exact ⟨_, hπ', (isNetIntertwiner_conj hG).comp hJ⟩

/-! ### Strong continuity -/

/-- The gate between covariant families on the circle is strongly continuous in both points.
Auxiliary to `module: moving-vacuum.continuous`. -/
theorem continuous_gate (hR : A.IsRotationCovariant R)
    {T T' : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hT : ∀ x (u : ℝ) η, T (x + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T x η))
    (hT' : ∀ x (u : ℝ) η, T' (x + u) ((R u : H →L[ℂ] H) η) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (T' x η)) (z : H ⊗̂ H) :
    Continuous fun p : UnitAddCircle × UnitAddCircle ↦ (transitionGate (T p.1) (T' p.2)).val z := by
  have hq : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle) := QuotientAddGroup.isOpenQuotientMap_mk
  refine (hq.prodMap hq).isQuotientMap.continuous_iff.2 ?_
  exact continuous_transitionGate hR (S := fun x ↦ T x) (S' := fun x ↦ T' x)
    (fun u x η ↦ by rw [AddCircle.coe_add]; exact hT x u η)
    (fun u x η ↦ by rw [AddCircle.coe_add]; exact hT' x u η) z

end CircleNet

/-- A strongly continuous family of unitaries, applied to a continuous family of vectors.
Auxiliary to `module: moving-vacuum.continuous`. -/
theorem continuous_unitary_apply {X K : Type*} [TopologicalSpace X] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {U : X → unitary (K →L[ℂ] K)}
    (hU : ∀ η, Continuous fun x ↦ (U x : K →L[ℂ] K) η) {v : X → K} (hv : Continuous v) :
    Continuous fun x ↦ (U x : K →L[ℂ] K) (v x) :=
  ContinuousLinearMap.continuous_apply_of_norm_le_one
    (fun x ↦ ContinuousLinearMap.norm_le_one_of_mem_unitary (U x).2) hU hv

/-- One pass of moves is strongly continuous in a parameter in which every gate is.
Auxiliary to `module: moving-vacuum.continuous`. -/
theorem continuous_moveGates {n : ℕ} [NeZero n] (hn : 2 ≤ n) {X : Type*}
    [TopologicalSpace X] {V V' : X → Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hc : ∀ i z, Continuous fun s ↦ (transitionGate (V s i) (V' s i)).val z)
    (z : HilbertTensorPow H n) : Continuous fun s ↦ (moveGates (V s) (V' s)).val z := by
  have hi := Fin.sub_one_ne_self hn
  have h (l : List (Fin n)) := continuous_prod_gates (p := fun i ↦ i - 1) (q := id) hi hc l
  simp only [moveGates_val _ _ hi, mul_apply_eq_comp]
  exact continuous_unitary_apply (U := fun s ↦ ⟨_, prod_gates_mem_unitary (p := fun i ↦ i - 1)
    (q := id) hi (V s) (V' s) _⟩) (h _) (h _ z)

end CftAnyons
