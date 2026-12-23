/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockSelector
public import CftAnyons.Results.Carrier.SectorClockChart.Pieces

/-!
# Rows in coordinates

Module `sector-clock-chart`. If the gate of a move carries the words of one sector, read from the
mark, to those of another one, then the row of the move edge is a difference in the coordinates.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

/-- Two linear maps on a tensor product with a space of words agree if they agree on the pure
tensors with the image of a word under a unitary. -/
private theorem tensor_ext_single {β M P : Type*} [Fintype β] [DecidableEq β] [AddCommGroup M]
    [Module ℂ M] [AddCommGroup P] [Module ℂ P]
    (A : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) {f g : M ⊗[ℂ] EuclideanSpace ℂ β →ₗ[ℂ] P}
    (hfg : ∀ b m, f (m ⊗ₜ A (EuclideanSpace.single b 1)) =
      g (m ⊗ₜ A (EuclideanSpace.single b 1))) : f = g := by
  refine TensorProduct.ext' fun m y ↦ ?_
  obtain ⟨y, rfl⟩ := A.surjective y
  have key : f ∘ₗ TensorProduct.mk ℂ M _ m ∘ₗ A.toLinearEquiv.toLinearMap =
      g ∘ₗ TensorProduct.mk ℂ M _ m ∘ₗ A.toLinearEquiv.toLinearMap :=
    (EuclideanSpace.basisFun β ℂ).toBasis.ext fun b ↦ by simpa using hfg b m
  exact LinearMap.congr_fun key y

/-- A subspace of a tensor product with a space of words contains the tensors over `Y`, if it
contains the pure tensors with the images of the words in `Y`, where `Y` is spanned by words and
kept by the unitary. -/
private theorem range_lTensor_le {β M : Type*} [Fintype β] [DecidableEq β] [AddCommGroup M]
    [Module ℂ M] (A : EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β)
    {Y : Submodule ℂ (EuclideanSpace ℂ β)}
    (hY : Y ≤ Submodule.span ℂ {y | y ∈ Y ∧ ∃ b, y = EuclideanSpace.single b (1 : ℂ)})
    (hA : ∀ y, A y ∈ Y ↔ y ∈ Y) {W : Submodule ℂ (M ⊗[ℂ] EuclideanSpace ℂ β)}
    (hW : ∀ b, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m, m ⊗ₜ A (EuclideanSpace.single b 1) ∈ W) :
    (Y.subtype.lTensor M).range ≤ W := by
  rintro _ ⟨t, rfl⟩
  induction t with
  | add s t hs ht => rw [map_add]; exact W.add_mem hs ht
  | tmul m y =>
    obtain ⟨y, hy⟩ := y
    obtain ⟨y, rfl⟩ := A.surjective y
    have hle : Submodule.span ℂ {y | y ∈ Y ∧ ∃ b, y = EuclideanSpace.single b (1 : ℂ)} ≤
        W.comap (TensorProduct.mk ℂ M _ m ∘ₗ A.toLinearEquiv.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨hb, b, rfl⟩
      exact hW b hb m
    exact hle (hY ((hA y).1 hy))

include hz hv

/-- The row of a move of the probe in coordinates. The words `ω b` and `ω' b` are read from the mark
at the cell `j`, and the gate of the move acts between them by `ι` on the charge. -/
theorem norm_moveRow_probe (h : 2 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q)
    (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    {w w' : Fin (n * R) → ClockLetter Q (n * R)} (hs : e.src = w) (ht : e.tgt = w')
    (μ : ClockMove Q (n * R)) (hμ : e.kind = μ) (r : ℕ)
    (hr : ((e.1.2.1 - j : Fin (n * R)) : ℕ) = r)
    (hq : μ = .emit q ∨ μ = .carry q ∨ μ = .absorb q) {O O' : C}
    (ω : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (ω' : (Fin (n * R) → Option V) → (O' ⟶ tensorPow X (n * R)))
    (Θ : wordSector z a' X v w ≃ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (Θ' : wordSector z a' X v w' ≃ₗᵢ[ℂ]
      HomSpace z.1 a' O' ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hΘ : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O),
      (Θ.symm ((m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
        RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b))
    (hΘ' : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O'),
      (Θ'.symm ((m : HomSpace z.1 a' O') ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
        RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω' b))
    (ι : HomSpace z.1 a' O →ₗᵢ[ℂ] HomSpace z.1 a' O')
    (hmove : ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O),
      arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (r : ℤ) (moveGate v μ) (m ≫ ω b) =
        (show z.1 ⟶ O' from ι m) ≫ ω' b)
    (x : PiLp 2 fun w ↦ wordSector z a' X v w) :
    ‖moveRow (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h)
      (rowTarget z a' X X' v h) e x‖ =
      ‖Θ' (x w') - (e.weight δ : ℂ) •
        ι.rTensor (EuclideanSpace ℂ (Fin (n * R) → Option V)) (Θ (x w))‖ := by
  subst hs ht hμ hr
  obtain ⟨G, hG, hrow⟩ := rowTarget_sub_rowSource_probe z hz a' X X' hv h e q hq
  have key : Θ'.toLinearEquiv.toLinearMap ∘ₗ G.toLinearMap ∘ₗ Θ.symm.toLinearEquiv.toLinearMap =
      ι.toLinearMap.rTensor (EuclideanSpace ℂ (Fin (n * R) → Option V)) := by
    refine tensor_ext_single A fun b m ↦ ?_
    refine (Θ'.symm_apply_eq.1 (Subtype.ext ?_)).symm
    refine (hΘ' b (ι m)).trans (.symm ?_)
    refine (hG _).trans ((congrArg _ (hΘ b m)).trans ?_)
    exact (arcOp_ringRotation_pow z X X' hz a' _ _ _ j _).trans (congrArg _ (hmove b m))
  have hG' (ψ) : ι.rTensor (EuclideanSpace ℂ (Fin (n * R) → Option V)) (Θ ψ) = Θ' (G ψ) := by
    refine (LinearMap.congr_fun key (Θ ψ)).symm.trans ?_
    exact congrArg (fun ψ ↦ Θ' (G ψ)) (Θ.symm_apply_apply ψ)
  refine (hrow (x e.src) (x e.tgt) (e.weight δ)).trans ?_
  refine (Θ'.norm_map _).symm.trans (congrArg norm ?_)
  exact (map_sub Θ' _ _).trans (congrArg _ ((map_smul Θ' _ _).trans (congrArg _ (hG' _).symm)))

/-- The row of a collecting move in coordinates. The data of the target are the words in the space
`Y`, and the adjoint of the gate of the move carries the words of the target to those of the
source. -/
theorem norm_moveRow_collect (h : 2 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q)
    (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V))
    {w w' : Fin (n * R) → ClockLetter Q (n * R)} (hs : e.src = w) (ht : e.tgt = w')
    (μ : ClockMove Q (n * R)) (hμ : e.kind = μ) (r : ℕ)
    (hr : ((e.1.2.1 - j : Fin (n * R)) : ℕ) = r)
    (hq : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn) {O : C}
    (ω ω' : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (Y : Submodule ℂ (EuclideanSpace ℂ (Fin (n * R) → Option V)))
    (hY : Y ≤ Submodule.span ℂ {y | y ∈ Y ∧ ∃ b, y = EuclideanSpace.single b (1 : ℂ)})
    (hA : ∀ y, A y ∈ Y ↔ y ∈ Y)
    (Θ : wordSector z a' X v w →ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (Θ' : wordSector z a' X v w' →ₗᵢ[ℂ]
      HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V))
    (hrange : ∀ x, Θ' x ∈ (Y.subtype.lTensor (HomSpace z.1 a' O)).range)
    (hΘ : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, ∃ x : wordSector z a' X v w, (x : RingSpace z a' X (n * R)) =
        (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) ∧
        Θ x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (hΘ' : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, ∃ x : wordSector z a' X v w', (x : RingSpace z a' X (n * R)) =
        (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω' b) ∧
        Θ' x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1))
    (hmove : ∀ b : Fin (n * R) → Option V, EuclideanSpace.single b (1 : ℂ) ∈ Y →
      ∀ m : z.1 ⟶ O, arcOp z X X' (show 2 + (n * R - 2) = n * R by omega) (r : ℤ) (moveGate v μ)†
        (m ≫ ω' b) = m ≫ ω b)
    (x : PiLp 2 fun w ↦ wordSector z a' X v w) :
    ‖moveRow (F := fun w ↦ wordSector z a' X v w) δ (rowSource z a' X X' v h)
      (rowTarget z a' X X' v h) e x‖ =
      ‖Θ' (x w') - (e.weight δ : ℂ) • Θ (x w)‖ := by
  subst hs ht hμ hr
  obtain ⟨G, hG, hrow⟩ := rowTarget_sub_rowSource_collect z hz a' X X' hv h e q hq
  have key : (Y.subtype.lTensor (HomSpace z.1 a' O)).range ≤
      (LinearMap.eqLocus (Θ.toLinearMap ∘ₗ G.toLinearMap) Θ'.toLinearMap).map Θ'.toLinearMap := by
    refine range_lTensor_le A hY hA fun b hb m ↦ ?_
    obtain ⟨φ, hφ, hφ'⟩ := hΘ' b hb m
    obtain ⟨ψ, hψ, hψ'⟩ := hΘ b hb m
    have hGφ : G φ = ψ := by
      refine Subtype.ext ((hG φ).trans ((congrArg _ hφ).trans (.trans ?_ hψ.symm)))
      exact (arcOp_ringRotation_pow z X X' hz a' _ _ _ j _).trans (congrArg _ (hmove b hb m))
    exact ⟨φ, (congrArg Θ hGφ).trans (hψ'.trans hφ'.symm), hφ'⟩
  have hG' (φ) : Θ (G φ) = Θ' φ := by
    obtain ⟨φ', h₁, h₂⟩ := key (hrange φ)
    obtain rfl : φ' = φ := Θ'.injective h₂
    exact h₁
  refine (hrow (x e.src) (x e.tgt) (e.weight δ)).trans ?_
  refine (Θ.norm_map _).symm.trans (congrArg norm ?_)
  exact (map_sub Θ _ _).trans (congrArg₂ _ (hG' _) (map_smul Θ _ _))

end CategoryTheory.Center
