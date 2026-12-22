/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CutLetters
public import CftAnyons.Defs.LabelSpread
public import CftAnyons.Defs.MovingVacuum
public import CftAnyons.Defs.TensorPlaceAll

/-! # The code of the cuts on a grid

A configuration of cuts on a ring of bins is written into the words over the ring, each slot turned
back by the place of its label. The code of the cuts is the sum over all configurations on the grid
of the moving vacuum, written in this way and weighted by the law of the cuts. A refinement of the
grid acts on one configuration by the step of the moving vacuum, summed over the fine places. -/

@[expose] public section

namespace CftAnyons

open scoped HilbertTensor InnerProductSpace
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The step from one configuration to a finer one -/

section step

variable {N : ℕ} [NeZero N]

/-- The step from the cuts `x` to the cuts `z`: move the cuts `x` to the even entries of `z`, fill
the fresh slots with `ω`, and insert new cuts at the odd entries of `z`. `db: cut-step` -/
noncomputable def cutStep (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H)
    (hω : ‖ω‖ = 1) (x : Fin N → UnitAddCircle) (z : Fin (2 * N) → UnitAddCircle) :
    HilbertTensorPow H N →L[ℂ] HilbertTensorPow H (2 * N) :=
  (insertGates (fun i ↦ S (z (oddLabel i))) fun i ↦ W' (z (oddLabel i))).val ∘L
    (fillSlots evenLabel ω hω).toContinuousLinearMap ∘L
      (moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i))).val

variable (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H) (hω : ‖ω‖ = 1)
  (x : Fin N → UnitAddCircle) (z : Fin (2 * N) → UnitAddCircle)

/-- The value of the step: first the moves, then the vacuum in the fresh slots, then the new cuts.
`db: cut-step` -/
theorem cutStep_apply (ζ : HilbertTensorPow H N) :
    cutStep W W' S ω hω x z ζ =
      (insertGates (fun i ↦ S (z (oddLabel i))) fun i ↦ W' (z (oddLabel i))).val
        (fillSlots evenLabel ω hω
          ((moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i))).val ζ)) := rfl

/-- The step preserves the inner product. `db: cut-step` -/
@[simp] theorem inner_cutStep_apply (ζ ζ' : HilbertTensorPow H N) :
    ⟪cutStep W W' S ω hω x z ζ, cutStep W W' S ω hω x z ζ'⟫_ℂ = ⟪ζ, ζ'⟫_ℂ :=
  ((Unitary.linearIsometryEquiv
    (insertGates (fun i ↦ S (z (oddLabel i))) fun i ↦ W' (z (oddLabel i)))).inner_map_map _ _).trans
    (((fillSlots evenLabel ω hω).inner_map_map _ _).trans
      ((Unitary.linearIsometryEquiv
        (moveGates (fun i ↦ W (x i)) fun i ↦ W' (z (evenLabel i)))).inner_map_map ζ ζ'))

/-- The step preserves the norm. `db: cut-step` -/
@[simp] theorem norm_cutStep_apply (ζ : HilbertTensorPow H N) :
    ‖cutStep W W' S ω hω x z ζ‖ = ‖ζ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_cutStep_apply, ← @norm_eq_sqrt_re_inner ℂ]

end step

/-- The recursion of the moving vacuum is the step from the even entries of `z` to `z`.
`db: cut-step` -/
theorem MovingVacuumData.movingVacuum_succ {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (D : MovingVacuumData A R) (k : ℕ) (z : Fin (cutCount D.m (k + 1)) → UnitAddCircle) :
    (D.movingVacuum (k + 1) z).toContinuousLinearMap =
      cutStep (D.W k) (D.W (k + 1)) D.S A.vacuum A.vacuum_norm (z ∘ evenLabel) z ∘L
        (D.movingVacuum k (z ∘ evenLabel)).toContinuousLinearMap := rfl

/-! ### The moving fibre -/

variable {𝒟 𝒟' J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
  {N n n' g g' M : ℕ} [NeZero n] [NeZero n']

/-- The encoding at the places `x` in moving coordinates: slot `l` is turned back by the place of
label `l` before it is written. `db: moving-fibre` -/
noncomputable def movingFibre (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g) :
    HilbertTensorPow H N →L[ℂ] 𝒟 :=
  (wordFibre b B x).toContinuousLinearMap ∘L placeAll fun l ↦ (r (-gridPoint (x l))).val

section fibre

variable (r : UnitAddCircle → unitary (H →L[ℂ] H)) (b : HilbertBasis J ℂ H)
  (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟) (x : Fin N → ZMod n × Fin g)

/-- The value of the moving fibre: first turn back every slot, then encode. `db: moving-fibre` -/
theorem movingFibre_apply (ζ : HilbertTensorPow H N) :
    movingFibre r b B x ζ = wordFibre b B x (placeAll (fun l ↦ (r (-gridPoint (x l))).val) ζ) := rfl

/-- The moving fibre preserves the inner product. `db: moving-fibre` -/
@[simp] theorem inner_movingFibre_apply (ζ ζ' : HilbertTensorPow H N) :
    ⟪movingFibre r b B x ζ, movingFibre r b B x ζ'⟫_ℂ = ⟪ζ, ζ'⟫_ℂ :=
  ((wordFibre b B x).inner_map_map _ _).trans
    ((Unitary.linearIsometryEquiv
      ⟨_, placeAll_mem_unitary fun l ↦ (r (-gridPoint (x l))).2⟩).inner_map_map ζ ζ')

/-- The moving fibre preserves the norm. `db: moving-fibre` -/
@[simp] theorem norm_movingFibre_apply (ζ : HilbertTensorPow H N) :
    ‖movingFibre r b B x ζ‖ = ‖ζ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, inner_movingFibre_apply, ← @norm_eq_sqrt_re_inner ℂ]

end fibre

/-! ### Refinements -/

/-- The operator `V` refines the fibre at the places `x`: it takes the moving fibre at `x` to the
sum over the child places `x'` of `x` and all fine places `y` of the new cuts. Each term is the
step from `x` to the interleaving of `x'` and `y`, weighted by the hats of the new cuts around the
middles of the cells of `x'`. `db: cut-refinement-action` -/
def IsCutRefinement [NeZero N] (W W' S : UnitAddCircle → (H ≃ₗᵢ[ℂ] H ⊗̂ H)) (ω : H) (hω : ‖ω‖ = 1)
    (r : UnitAddCircle → unitary (H →L[ℂ] H)) (ε : ℝ) (b : HilbertBasis J ℂ H)
    (hg : 2 * g' = M * g) (B : HilbertBasis (ZMod n → CutLetter (Fin N) g J) ℂ 𝒟)
    (B' : HilbertBasis (ZMod n' → CutLetter (Fin (2 * N)) g' J) ℂ 𝒟')
    (x : Fin N → ZMod n × Fin g) (V : 𝒟 →L[ℂ] 𝒟') : Prop :=
  ∀ ζ, V (movingFibre r b B x ζ) =
    ∑ c : Fin N → Fin M, ∑ y : Fin N → ZMod n' × Fin g',
      let x' := fun i ↦ childPlace n' hg (x i) (c i)
      (((√(M * (n' * g')) ^ N)⁻¹ * ∏ i, hatAmplitude ε (gridPoint (y i) - gridPoint (x' i) -
          ((‖gridPoint (x' (i + 1)) - gridPoint (x' i)‖ / 2 : ℝ) : UnitAddCircle)) : ℝ) : ℂ) •
        movingFibre r b B' (interleave x' y) (cutStep W W' S ω hω (fun i ↦ gridPoint (x i))
          (fun l ↦ gridPoint (interleave x' y l)) ζ)

/-! ### The code -/

namespace MovingVacuumData

variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (D : MovingVacuumData A R) (k : ℕ)
  (b : HilbertBasis J ℂ H) (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)

/-- The code of the cuts at stage `k` on a ring of `n` bins with `g` places each: the sum over all
configurations of the amplitude times the moving vacuum, written into the words by the moving fibre
for the rotations. `db: cut-code` -/
noncomputable def cutCode : H →L[ℂ] 𝒟 :=
  ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
    (((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
      (movingFibre D.rotation.onCircle b B x ∘L
        (D.movingVacuum k fun i ↦ gridPoint (x i)).toContinuousLinearMap)

/-- The value of the code at a vector is a finite sum over the configurations. `db: cut-code` -/
theorem cutCode_apply (η : H) :
    D.cutCode k b B η = ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      (((√(n * g) ^ cutCount D.m k)⁻¹ *
          cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
        movingFibre D.rotation.onCircle b B x (D.movingVacuum k (fun i ↦ gridPoint (x i)) η) := by
  simp [cutCode]

end MovingVacuumData

end CftAnyons
