/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SectorWord
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# The ring with a seam line

A ring of anyons with the word `X` and a seam line `d`, cut open at a label `a`, has the states
`⨁ₐ Hom(d ⊗ a, a ⊗ X)`, where `a` runs over the simple objects. This file has this Hilbert space,
the map that inserts a puncture `z` of the centre and joins it to the seam, the move of one strand
of the word across the seam, the rotation and the Hamiltonian of the ring with a seam, and the
operators of the tubes that wind round the ring and change the seam.

The simple objects are given as a finite family `S` with duals `S'`. The definitions do not ask that
the family is complete; the theorems do.

## Main definitions

* `CategoryTheory.objDim`: the dimension of an object.
* `CategoryTheory.SeamSpace`: the states of the ring with a seam.
* `CategoryTheory.seamPost`: a morphism of words on these states.
* `CategoryTheory.Center.seamInsert`, `CategoryTheory.Center.seamMap`: the insertion of one
  puncture, and of a finite family of punctures.
* `CategoryTheory.seamMove`, `CategoryTheory.seamTurn`, `CategoryTheory.seamHamiltonian`: the seam
  move, the turn of the ring by one cell and the Hamiltonian.
* `CategoryTheory.seamTube`, `CategoryTheory.Center.tubeCharge`: the operator of a tube on the ring
  and on the multiplicity space of a puncture.
-/

@[expose] public section

universe v u

noncomputable section

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory TensorProduct

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-! Linearity of the morphisms in the definitions below, stated on the morphism spaces. -/

section Linearity

variable {a b d d₂ c X Y V W : C}

omit [Linear ℂ C] [DaggerCategory C] in
private theorem post_add (f g : a ⟶ b ⊗ X) (t : X ⟶ Y) :
    (f + g) ≫ b ◁ t = f ≫ b ◁ t + g ≫ b ◁ t := Preadditive.add_comp _ _ _ _ _ _

omit [DaggerCategory C] in
private theorem post_smul (r : ℂ) (f : a ⟶ b ⊗ X) (t : X ⟶ Y) :
    (r • f) ≫ b ◁ t = r • f ≫ b ◁ t := Linear.smul_comp _ _ _ _ _ _

variable [IsUnitaryFusionCategory C]

private theorem move_add (r : ℂ) (γ : b ⟶ a ⊗ Y) (γ' : a ⊗ Y ⟶ b) (f g : d ⊗ a ⟶ a ⊗ Y ⊗ V) :
    r • (d ◁ γ ⊗≫ (f + g) ▷ Y ⊗≫ γ' ▷ (V ⊗ Y)) =
      r • (d ◁ γ ⊗≫ f ▷ Y ⊗≫ γ' ▷ (V ⊗ Y)) + r • (d ◁ γ ⊗≫ g ▷ Y ⊗≫ γ' ▷ (V ⊗ Y)) := by
  simp [monoidalComp]

private theorem move_smul (r s : ℂ) (γ : b ⟶ a ⊗ Y) (γ' : a ⊗ Y ⟶ b) (f : d ⊗ a ⟶ a ⊗ Y ⊗ V) :
    r • (d ◁ γ ⊗≫ (s • f) ▷ Y ⊗≫ γ' ▷ (V ⊗ Y)) =
      s • r • (d ◁ γ ⊗≫ f ▷ Y ⊗≫ γ' ▷ (V ⊗ Y)) := by
  rw [smul_comm s r]; simp [monoidalComp]

private theorem tube_add (r : ℂ) (γ : b ⟶ c ⊗ a) (γ' : c ⊗ a ⟶ b) (t : d₂ ⊗ c ⟶ c ⊗ d)
    (f g : d ⊗ a ⟶ a ⊗ X) :
    r • (d₂ ◁ γ ⊗≫ t ▷ a ⊗≫ c ◁ (f + g) ⊗≫ γ' ▷ X) =
      r • (d₂ ◁ γ ⊗≫ t ▷ a ⊗≫ c ◁ f ⊗≫ γ' ▷ X) + r • (d₂ ◁ γ ⊗≫ t ▷ a ⊗≫ c ◁ g ⊗≫ γ' ▷ X) := by
  simp [monoidalComp]

private theorem tube_smul (r s : ℂ) (γ : b ⟶ c ⊗ a) (γ' : c ⊗ a ⟶ b) (t : d₂ ⊗ c ⟶ c ⊗ d)
    (f : d ⊗ a ⟶ a ⊗ X) :
    r • (d₂ ◁ γ ⊗≫ t ▷ a ⊗≫ c ◁ (s • f) ⊗≫ γ' ▷ X) =
      s • r • (d₂ ◁ γ ⊗≫ t ▷ a ⊗≫ c ◁ f ⊗≫ γ' ▷ X) := by
  rw [smul_comm s r]; simp [monoidalComp]

private theorem insert_add (r : ℂ) (e : W ⊗ a ⟶ a ⊗ W) (k l : W ⟶ X) (ψ : d ⟶ W) :
    r • (ψ ▷ a ≫ e ≫ a ◁ (k + l)) = r • (ψ ▷ a ≫ e ≫ a ◁ k) + r • (ψ ▷ a ≫ e ≫ a ◁ l) := by
  simp

private theorem insert_smul (r s : ℂ) (e : W ⊗ a ⟶ a ⊗ W) (k : W ⟶ X) (ψ : d ⟶ W) :
    r • (ψ ▷ a ≫ e ≫ a ◁ (s • k)) = s • r • (ψ ▷ a ≫ e ≫ a ◁ k) := by
  rw [smul_comm s r]; simp

private theorem insert_add' (r : ℂ) (e : W ⊗ a ⟶ a ⊗ W) (k : W ⟶ X) (ψ φ : d ⟶ W) :
    r • ((ψ + φ) ▷ a ≫ e ≫ a ◁ k) = r • (ψ ▷ a ≫ e ≫ a ◁ k) + r • (φ ▷ a ≫ e ≫ a ◁ k) := by
  simp

private theorem insert_smul' (r s : ℂ) (e : W ⊗ a ⟶ a ⊗ W) (k : W ⟶ X) (ψ : d ⟶ W) :
    r • ((s • ψ) ▷ a ≫ e ≫ a ◁ k) = s • r • (ψ ▷ a ≫ e ≫ a ◁ k) := by
  rw [smul_comm s r]; simp

variable {n : ℕ} {K : Fin n → Type} [∀ i, Fintype (K i)] {A : Fin n → C} (r : Fin n → ℂ) (s : ℂ)

private theorem sum_move_add (γ : ∀ i, K i → (b ⟶ A i ⊗ Y)) (f g : ∀ i, d ⊗ A i ⟶ A i ⊗ Y ⊗ V) :
    ∑ i, ∑ k, r i • (d ◁ γ i k ⊗≫ (f i + g i) ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) =
      ∑ i, ∑ k, r i • (d ◁ γ i k ⊗≫ f i ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) +
        ∑ i, ∑ k, r i • (d ◁ γ i k ⊗≫ g i ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) := by
  simp only [move_add, Finset.sum_add_distrib]

private theorem sum_move_smul (γ : ∀ i, K i → (b ⟶ A i ⊗ Y)) (f : ∀ i, d ⊗ A i ⟶ A i ⊗ Y ⊗ V) :
    ∑ i, ∑ k, r i • (d ◁ γ i k ⊗≫ (s • f i) ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) =
      s • ∑ i, ∑ k, r i • (d ◁ γ i k ⊗≫ f i ▷ Y ⊗≫ (γ i k)† ▷ (V ⊗ Y)) := by
  simp only [move_smul, Finset.smul_sum]

private theorem sum_tube_add (γ : ∀ i, K i → (b ⟶ c ⊗ A i)) (t : d₂ ⊗ c ⟶ c ⊗ d)
    (f g : ∀ i, d ⊗ A i ⟶ A i ⊗ X) :
    ∑ i, ∑ k, r i • (d₂ ◁ γ i k ⊗≫ t ▷ A i ⊗≫ c ◁ (f i + g i) ⊗≫ (γ i k)† ▷ X) =
      ∑ i, ∑ k, r i • (d₂ ◁ γ i k ⊗≫ t ▷ A i ⊗≫ c ◁ f i ⊗≫ (γ i k)† ▷ X) +
        ∑ i, ∑ k, r i • (d₂ ◁ γ i k ⊗≫ t ▷ A i ⊗≫ c ◁ g i ⊗≫ (γ i k)† ▷ X) := by
  simp only [tube_add, Finset.sum_add_distrib]

private theorem sum_tube_smul (γ : ∀ i, K i → (b ⟶ c ⊗ A i)) (t : d₂ ⊗ c ⟶ c ⊗ d)
    (f : ∀ i, d ⊗ A i ⟶ A i ⊗ X) :
    ∑ i, ∑ k, r i • (d₂ ◁ γ i k ⊗≫ t ▷ A i ⊗≫ c ◁ (s • f i) ⊗≫ (γ i k)† ▷ X) =
      s • ∑ i, ∑ k, r i • (d₂ ◁ γ i k ⊗≫ t ▷ A i ⊗≫ c ◁ f i ⊗≫ (γ i k)† ▷ X) := by
  simp only [tube_smul, Finset.smul_sum]

end Linearity

/-- The dimension of `X` for a pairing with `X'`, the trace of the identity.
`db: object-dimension` -/
def objDim [IsUnitaryFusionCategory C] (X X' : C) [ExactPairing X X'] : ℝ :=
  (traceForm X' (𝟙 X) (𝟙 X)).re

variable [IsUnitaryFusionCategory C] {n : ℕ} (S S' : Fin n → C) [∀ i, ExactPairing (S i) (S' i)]

/-- The states of the ring with the word `X` and the seam line `d`: the orthogonal sum over the cut
labels `i` of the morphisms `d ⊗ S i ⟶ S i ⊗ X` with the trace form. `db: seam-space` -/
abbrev SeamSpace (d d' X : C) [ExactPairing d d'] : Type v :=
  PiLp 2 fun i ↦ HomSpace (d ⊗ S i) (S' i ⊗ d') (S i ⊗ X)

variable (d d' : C) [ExactPairing d d']

/-- A morphism `t` of words acts on the states of the ring with a seam by composition.
`db: seam-post` -/
def seamPost {X X₁ : C} (t : X ⟶ X₁) : SeamSpace S S' d d' X →ₗ[ℂ] SeamSpace S S' d d' X₁ where
  toFun f := WithLp.toLp 2 fun i ↦ ((f i : d ⊗ S i ⟶ S i ⊗ X) ≫ S i ◁ t : d ⊗ S i ⟶ S i ⊗ X₁)
  map_add' f g := by
    ext i
    exact post_add (f i : d ⊗ S i ⟶ S i ⊗ X) (g i) t
  map_smul' r f := by
    ext i
    exact post_smul r (f i : d ⊗ S i ⟶ S i ⊗ X) t

/-- The move of the first strand `Y` of the word across the seam to the end of the word. The
component at `j` is the sum over the labels `i` and an orthonormal basis `γ` of `Hom(S j, S i ⊗ Y)`
in the trace form of `√(dᵢ dⱼ) (γ† ⊗ 1) (fᵢ ⊗ 1) (1 ⊗ γ)`. `db: seam-move` -/
def seamMove (Y V : C) : SeamSpace S S' d d' (Y ⊗ V) →ₗ[ℂ] SeamSpace S S' d d' (V ⊗ Y) where
  toFun f := WithLp.toLp 2 fun j ↦ (∑ i, ∑ k,
    ((√(objDim (S i) (S' i) * objDim (S j) (S' j)) : ℝ) : ℂ) •
      (d ◁ (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (S i ⊗ Y)) k : S j ⟶ S i ⊗ Y) ⊗≫
        (f i : d ⊗ S i ⟶ S i ⊗ Y ⊗ V) ▷ Y ⊗≫
        (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (S i ⊗ Y)) k : S j ⟶ S i ⊗ Y)† ▷ (V ⊗ Y)) :
      d ⊗ S j ⟶ S j ⊗ V ⊗ Y)
  map_add' f g := by
    ext j
    exact sum_move_add _ _ (fun i ↦ f i) (fun i ↦ g i)
  map_smul' r f := by
    ext j
    exact sum_move_smul _ r _ (fun i ↦ f i)

/-- The turn of the ring with a seam by one cell, for a word of `M` equal cells `Y`: the first cell
moves across the seam to the end. For `M = 0` it is the identity. `db: seam-turn` -/
def seamTurn (Y : C) : (M : ℕ) →
    SeamSpace S S' d d' (tensorPow Y M) →ₗ[ℂ] SeamSpace S S' d d' (tensorPow Y M)
  | 0 => LinearMap.id
  | m + 1 => seamPost S S' d d'
      (whiskerLeftIso (tensorPow Y m) (ρ_ Y).symm ≪≫ tensorPowIso Y (n := 1) rfl).hom ∘ₗ
        seamMove S S' d d' Y (tensorPow Y m)

/-- The Hamiltonian `∑ T^(-j) B₁ T^j` over `0 ≤ j < M` of the ring with a seam, where `B₁` is the
bond term `B` on the first `k` cells and `T` the turn by one cell. The adjoint `T†` stands for the
inverse; the turn is unitary if `S` is a complete family of simple objects.
`db: seam-hamiltonian` -/
def seamHamiltonian (Y : C) {k m M : ℕ} (h : k + m = M) (B : tensorPow Y k ⟶ tensorPow Y k) :
    SeamSpace S S' d d' (tensorPow Y M) →ₗ[ℂ] SeamSpace S S' d d' (tensorPow Y M) :=
  ∑ j ∈ Finset.range M, (LinearMap.adjoint (seamTurn S S' d d' Y M) ^ j) ∘ₗ
    seamPost S S' d d' ((tensorPowIso Y h).inv ≫ B ▷ tensorPow Y m ≫ (tensorPowIso Y h).hom) ∘ₗ
      (seamTurn S S' d d' Y M ^ j)

variable {d}

/-- The operator of the tube `t : d₂ ⊗ c ⟶ c ⊗ d`, which winds the line `c` round the ring and
changes the seam from `d` to `d₂`. The component at `j` is the sum over the labels `i` and an
orthonormal basis `γ` of `Hom(S j, c ⊗ S i)` in the trace form of
`√(dᵢ dⱼ) (γ† ⊗ 1) (1 ⊗ fᵢ) (t ⊗ 1) (1 ⊗ γ)`. `db: seam-tube` -/
def seamTube {d₂ : C} (d₂' : C) [ExactPairing d₂ d₂'] {c : C} (t : d₂ ⊗ c ⟶ c ⊗ d) (X : C) :
    SeamSpace S S' d d' X →ₗ[ℂ] SeamSpace S S' d₂ d₂' X where
  toFun f := WithLp.toLp 2 fun j ↦ (∑ i, ∑ k,
    ((√(objDim (S i) (S' i) * objDim (S j) (S' j)) : ℝ) : ℂ) •
      (d₂ ◁ (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (c ⊗ S i)) k : S j ⟶ c ⊗ S i) ⊗≫
        t ▷ S i ⊗≫ c ◁ (f i : d ⊗ S i ⟶ S i ⊗ X) ⊗≫
        (stdOrthonormalBasis ℂ (HomSpace (S j) (S' j) (c ⊗ S i)) k : S j ⟶ c ⊗ S i)† ▷ X) :
      d₂ ⊗ S j ⟶ S j ⊗ X)
  map_add' f g := by
    ext j
    exact sum_tube_add _ _ t (fun i ↦ f i) (fun i ↦ g i)
  map_smul' r f := by
    ext j
    exact sum_tube_smul _ r _ t (fun i ↦ f i)

namespace Center

variable (d)

/-- The insertion of the puncture `z` into the ring with a seam. For `k : z ⟶ X` and `ψ : d ⟶ z` the
component at `i` is `√(dᵢ d_z) / D` times `(1 ⊗ k) e (ψ ⊗ 1)`, with the half-braiding `e` of `z` at
`S i` and `D² = ∑ dᵢ²`. `db: seam-insertion` -/
def seamInsert (z : Center C) (z' : C) [ExactPairing z.1 z'] (X : C) :
    HomSpace z.1 z' X ⊗[ℂ] HomSpace d d' z.1 →ₗ[ℂ] SeamSpace S S' d d' X :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (k : HomSpace z.1 z' X) (ψ : HomSpace d d' z.1) ↦ WithLp.toLp 2 fun i ↦
      (((√(objDim (S i) (S' i) * objDim z.1 z') / √(∑ j, objDim (S j) (S' j) ^ 2) : ℝ) : ℂ) •
        ((ψ : d ⟶ z.1) ▷ S i ≫ (z.2.β (S i)).hom ≫ S i ◁ (k : z.1 ⟶ X)) : d ⊗ S i ⟶ S i ⊗ X))
    (fun k l ψ ↦ by ext i; exact insert_add _ _ _ _ _)
    (fun r k ψ ↦ by ext i; exact insert_smul _ r _ _ _)
    (fun k ψ φ ↦ by ext i; exact insert_add' _ _ _ _ _)
    (fun r k ψ ↦ by ext i; exact insert_smul' _ r _ _ _))

/-- The insertion of a finite family of punctures, on the orthogonal sum of the spaces
`Hom(zᵢ, X) ⊗ Hom(d, zᵢ)`. `db: seam-map` -/
def seamMap {m : ℕ} (Z : Fin m → Center C) (Z' : Fin m → C) [∀ i, ExactPairing (Z i).1 (Z' i)]
    (X : C) :
    (PiLp 2 fun i ↦ HomSpace (Z i).1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).1) →ₗ[ℂ]
      SeamSpace S S' d d' X :=
  ∑ i, seamInsert S S' d d' (Z i) (Z' i) X ∘ₗ
    (PiLp.proj (𝕜 := ℂ) 2
      (fun i ↦ HomSpace (Z i).1 (Z' i) X ⊗[ℂ] HomSpace d d' (Z i).1) i).toLinearMap

variable {d}

/-- The action of the tube `t : d₂ ⊗ c ⟶ c ⊗ d` on the multiplicity space `Hom(d, z)` of the
puncture `z`: the right partial trace over `c` of `e† (1 ⊗ ψ) t`. `db: tube-charge` -/
def tubeCharge (z : Center C) {d₂ c : C} (c' : C) [ExactPairing c c'] (t : d₂ ⊗ c ⟶ c ⊗ d) :
    (d ⟶ z.1) →ₗ[ℂ] (d₂ ⟶ z.1) where
  toFun ψ := 𝟙 d₂ ⊗≫ d₂ ◁ η_ c c' ⊗≫ (t ≫ c ◁ ψ ≫ (z.2.β c).inv) ▷ c' ⊗≫ z.1 ◁ (η_ c c')† ⊗≫ 𝟙 z.1
  map_add' ψ φ := by simp [monoidalComp]
  map_smul' r ψ := by simp [monoidalComp]

end Center

end CategoryTheory
