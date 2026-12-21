/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcOperator
public import CftAnyons.Defs.FusionCategory
public import CftAnyons.Defs.UnitaryCentre

/-! # Gathering, transport and insertion for a periodic bank -/

@[expose] public section

universe v u
open CategoryTheory MonoidalCategory ExactPairing
open scoped DaggerCategory

namespace CategoryTheory.Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The detail bend `k ↦ (1_X ⊗ \bar R_E†)(k ⊗ 1_{E'})`. `db: detail-bend` -/
noncomputable def detailBend (a X E E' : C) [ExactPairing E E'] :
    (a ⟶ X ⊗ E) →ₗ[ℂ] (a ⊗ E' ⟶ X) where
  toFun k := k ▷ E' ≫ (α_ X E E').hom ≫ X ◁ (η_ E E')† ≫ (ρ_ X).hom
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Left-nested powers in the unitary centre, `D'^(0) = 1`, `D'^(k+1) = D'^(k) ⊗ D'`.
`db: dual-power` -/
noncomputable def dualPow (D' : (isUnitary C).FullSubcategory) : ℕ → (isUnitary C).FullSubcategory
  | 0 => 𝟙_ _
  | k + 1 => dualPow D' k ⊗ D'

/-- The nested solution for `D^k` and `D'^(k)`. `db: dual-power-pairing` -/
@[instance_reducible]
noncomputable def tensorPowPairing (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] : (k : ℕ) →
    ExactPairing (tensorPow D k).obj.1 (dualPow D' k).obj.1
  | 0 => exactPairingUnit
  | k + 1 =>
    letI := tensorPowPairing D D' k
    inferInstanceAs
      (ExactPairing (D.obj.1 ⊗ (tensorPow D k).obj.1) ((dualPow D' k).obj.1 ⊗ D'.obj.1))

/-- Gathering by recursion on the first letter; `true` is a retained cell, `false` a detail.
`db: gathering-map-raw` -/
noncomputable def gatherAux (D : (isUnitary C).FullSubcategory) : (u : List Bool) →
    (tensorPow D.obj.1 u.length ⟶
      tensorPow D.obj.1 (u.count true) ⊗ (tensorPow D (u.count false)).obj.1)
  | [] => (λ_ _).inv
  | true :: u =>
    D.obj.1 ◁ gatherAux D u ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [List.count_cons_self, List.count_cons_of_ne (by decide)]; rfl)
  | false :: u =>
    D.obj.1 ◁ gatherAux D u ≫ (α_ _ _ _).inv ≫ (D.obj.2.β _).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [List.count_cons_self, List.count_cons_of_ne (by decide)]; rfl)

/-- The gathering map `β_u : Y^M → Y^N ⊗ E` of a linear slot word `u`. `db: gathering-map` -/
noncomputable def gather (D : (isUnitary C).FullSubcategory) (u : List Bool) {M N K : ℕ}
    (hM : u.length = M) (hN : u.count true = N) (hK : u.count false = K) :
    tensorPow D.obj.1 M ⟶ tensorPow D.obj.1 N ⊗ (tensorPow D K).obj.1 :=
  eqToHom (by rw [hM]) ≫ gatherAux D u ≫ eqToHom (by rw [hN, hK])

/-- The transport `Ψ^u_z = b_E ∘ β_u` at the reference cut. `db: bank-transport` -/
noncomputable def bankTransport (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (u : List Bool) {M N K : ℕ} (hM : u.length = M)
    (hN : u.count true = N) (hK : u.count false = K) (z : Center C) :
    (z.1 ⟶ tensorPow D.obj.1 M) →ₗ[ℂ] (z.1 ⊗ (dualPow D' K).obj.1 ⟶ tensorPow D.obj.1 N) :=
  letI := tensorPowPairing D D' K
  detailBend z.1 (tensorPow D.obj.1 N) (tensorPow D K).obj.1 (dualPow D' K).obj.1 ∘ₗ
    Linear.rightComp ℂ z.1 (gather D u hM hN hK)

/-- The transport at the cut `p ∈ ℕ` (lifted: `p` may exceed `M`):
`Ψ^(p)_z = U^k(p) Ψ^(w^(p))_z U^(-p)`, `U = L_Y⁻¹` the ring rotation for the bank's own solution,
`w^(p)` the word rotated to start at slot `p mod M`, and
`k(p) = (p / M) N + #retained letters among the first p mod M`. `db: bank-transport-cut` -/
noncomputable def bankTransportAt (D D' : (isUnitary C).FullSubcategory)
    [ExactPairing D.obj.1 D'.obj.1] (w : List Bool) {M N K : ℕ} (hM : w.length = M)
    (hN : w.count true = N) (hK : w.count false = K) (p : ℕ) (z : Center C) :
    (z.1 ⟶ tensorPow D.obj.1 M) →ₗ[ℂ] (z.1 ⊗ (dualPow D' K).obj.1 ⟶ tensorPow D.obj.1 N) :=
  (ringRotation (z ⊗ (dualPow D' K).obj) D.obj.1 D'.obj.1 N ^
      (((p / M) * N + (w.take (p % M)).count true : ℕ) : ℤ)).toLinearMap ∘ₗ
    bankTransport D D' (w.rotate p) (by rw [List.length_rotate, hM])
      (by rw [(List.rotate_perm w p).count_eq, hN])
      (by rw [(List.rotate_perm w p).count_eq, hK]) z ∘ₗ
    (ringRotation z D.obj.1 D'.obj.1 M ^ (-(p : ℤ))).toLinearMap

/-- A solution for the underlying objects of two objects of the unitary centre is central if its
coevaluation and evaluation are morphisms of the centre. `db: central-solution` -/
def IsCentralPairing (D D' : (isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1] :
    Prop :=
  (∃ c : 𝟙_ (Center C) ⟶ D.obj ⊗ D'.obj, c.f = η_ D.obj.1 D'.obj.1) ∧
    ∃ c : D'.obj ⊗ D.obj ⟶ 𝟙_ (Center C), c.f = ε_ D.obj.1 D'.obj.1

/-- Insertion of `i` at the detail letters, by recursion on the first letter.
`db: detail-insertion-raw` -/
noncomputable def insertAux (Y : C) (i : 𝟙_ C ⟶ Y) : (u : List Bool) →
    (tensorPow Y (u.count true) ⟶ tensorPow Y u.length)
  | [] => 𝟙 _
  | true :: u => eqToHom (by rw [List.count_cons_self]; rfl) ≫ Y ◁ insertAux Y i u
  | false :: u => eqToHom (by rw [List.count_cons_of_ne (by decide)]) ≫ (λ_ _).inv ≫
      i ▷ _ ≫ Y ◁ insertAux Y i u

/-- The map `v_u : Y^N → Y^M` that places `i` at the detail slots of `u`.
`db: detail-insertion` -/
noncomputable def detailInsertion (Y : C) (i : 𝟙_ C ⟶ Y) (u : List Bool) {M N : ℕ}
    (hM : u.length = M) (hN : u.count true = N) : tensorPow Y N ⟶ tensorPow Y M :=
  eqToHom (by rw [hN]) ≫ insertAux Y i u ≫ eqToHom (by rw [hM])

/-- The power `i^{⊗k} : 1 → D^{⊗k}` in the centre of a morphism `i : 1 → D` of the centre.
`db: vacancy-power` -/
noncomputable def vacancyPow (D : (isUnitary C).FullSubcategory) (i : 𝟙_ (Center C) ⟶ D.obj) :
    (k : ℕ) → (𝟙_ (Center C) ⟶ (tensorPow D k).obj)
  | 0 => 𝟙 _
  | k + 1 => (λ_ _).inv ≫ (i ⊗ₘ vacancyPow D i k)

end CategoryTheory.Center
