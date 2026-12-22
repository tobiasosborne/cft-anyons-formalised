/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.MatrixSubmatrixNorm
public import CftAnyons.Results.Carrier.SectorClockLocal.Gates

/-!
# The size of the hopping and of the program

Part of module `sector-clock-local`. For orthonormal letters the hopping gate with phases is a
partial isometry, and the program gate is bounded by the energies. Both bounds are stated as dagger
certificates `c² - B B† = g g†`, as `all-puncture-lower-bound.arc_norm` asks.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- The payloads of the pair `(B⁰, R)`, read as payloads of `(R, B⁰)` with the same data. -/
private def swapData (x : Payload n R V (.B0 ()) × Payload n R V .R) :
    Payload n R V .R × Payload n R V (.B0 ()) := (⟨x.1.1, trivial⟩, ⟨x.2.1, trivial⟩)

omit [Fintype V] in
private theorem pairData_eq_iff (x : Payload n R V (.B0 ()) × Payload n R V .R)
    (y : Payload n R V .R × Payload n R V (.B0 ())) :
    pairData x = pairData y ↔ y = swapData x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨⟨x₁, _⟩, ⟨x₂, _⟩⟩ := x
  obtain ⟨⟨y₁, _⟩, ⟨y₂, _⟩⟩ := y
  obtain ⟨h₁, h₂⟩ := List.append_inj
    (h : List.ofFn x₁ ++ List.ofFn x₂ = List.ofFn y₁ ++ List.ofFn y₂)
    (by rw [List.length_ofFn, List.length_ofFn]; rfl)
  obtain rfl := List.ofFn_injective (n := 1) h₁
  obtain rfl := List.ofFn_injective (n := 1) h₂
  rfl

omit [Linear ℂ C] [IsUnitaryFusionCategory C] [Fintype Q] in
private theorem hopGate_eq (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) (q : Q) :
    hopGate v q = ∑ x : Payload n R V (.B0 ()) × Payload n R V .R,
      (letterPair (v ⟨.B0 q, x.1⟩) (v ⟨.R, x.2⟩))† ≫
        ((ρ_ (T.mark q)).hom ≫ (λ_ (T.mark q)).inv) ≫
          letterPair (v ⟨.R, (swapData x).1⟩) (v ⟨.B0 q, (swapData x).2⟩) := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (swapData x) (fun y _ hy ↦ ite_eq_right fun h ↦
    hy ((pairData_eq_iff x y).1 h)) (by simp), ite_eq_left ((pairData_eq_iff x _).2 rfl)]
  exact congrArg _ (Category.assoc _ _ _).symm

/-- The hopping with phases is a partial isometry. This is the certificate for its norm. Auxiliary
to `module: sector-clock-local.unused`. -/
theorem IsObjectCopies.exists_hopGate_certificate (hv : IsObjectCopies v) {p : Q → ℂ}
    (hp : ∀ q, ‖p q‖ = 1) : ∃ g : tensorPow X 2 ⟶ tensorPow X 2,
      𝟙 _ - (∑ q, p q • hopGate v q) ≫ (∑ q, p q • hopGate v q)† = g ≫ g† := by
  let I := Q × (Payload n R V (.B0 ()) × Payload n R V .R)
  have hx := hv.letterPair.comp_injective (f := fun i : I ↦
    ((⟨.B0 i.1, i.2.1⟩, ⟨.R, i.2.2⟩) : SectorLetter Q n R V × SectorLetter Q n R V)) (by
      rintro ⟨q, x₁, x₂⟩ ⟨q', y₁, y₂⟩ h
      cases h
      rfl)
  have hy := hv.letterPair.comp_injective (f := fun i : I ↦
    ((⟨.R, (swapData i.2).1⟩, ⟨.B0 i.1, (swapData i.2).2⟩) :
      SectorLetter Q n R V × SectorLetter Q n R V)) (by
      rintro ⟨q, ⟨x₁, _⟩, ⟨x₂, _⟩⟩ ⟨q', ⟨y₁, _⟩, ⟨y₂, _⟩⟩ h
      cases h
      rfl)
  have e : ∑ q, p q • hopGate v q = ∑ i : I, p i.1 •
      ((CategoryTheory.letterPair (v ⟨.B0 i.1, i.2.1⟩) (v ⟨.R, i.2.2⟩))† ≫
        ((ρ_ (T.mark i.1)).hom ≫ (λ_ (T.mark i.1)).inv) ≫
          CategoryTheory.letterPair (v ⟨.R, (swapData i.2).1⟩)
            (v ⟨.B0 i.1, (swapData i.2).2⟩)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hopGate_eq, Finset.smul_sum]
  have hk (m : C) : ((ρ_ m).hom ≫ (λ_ m).inv) ≫ ((ρ_ m).hom ≫ (λ_ m).inv)† = 𝟙 (m ⊗ 𝟙_ C) := by
    simp
  rw [e]
  exact ⟨_, hx.one_sub_comp_dagger hy (k := fun i ↦ (ρ_ (T.mark i.1)).hom ≫ (λ_ (T.mark i.1)).inv)
    (fun i ↦ hk _) fun i ↦ hp i.1⟩

private theorem IsObjectCopies.whiskerRight_unit {I : Type*} {A : I → C} {Y : C}
    {u : ∀ i, A i ⟶ Y} (hu : IsObjectCopies u) : IsObjectCopies fun i ↦ u i ▷ 𝟙_ C := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight, hu.1, id_whiskerRight]
  · rw [DaggerMonoidal.dagger_whiskerRight, ← comp_whiskerRight, hu.2 i j hij,
      MonoidalPreadditive.zero_whiskerRight]

private theorem sum_blockDiagonal_whiskerRight {F : Type*} [Fintype F] [DecidableEq Q]
    {A Y : C} (u : F × Q → (A ⟶ Y)) (D : Q → Matrix F F ℂ) :
    (∑ q, ∑ x, ∑ y, D q x y • ((u (x, q))† ≫ u (y, q))) ▷ 𝟙_ C =
      ∑ i, ∑ j, Matrix.blockDiagonal D i j • ((u i ▷ 𝟙_ C)† ≫ u j ▷ 𝟙_ C) := by
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, comp_whiskerRight,
    DaggerMonoidal.dagger_whiskerRight, Fintype.sum_prod_type_right, Matrix.blockDiagonal_apply,
    ite_smul, zero_smul]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    simp

open scoped Matrix.Norms.L2Operator in
/-- The certificate for the norm of the program gate. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.exists_sectorProgramGate_certificate [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R) {K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)} {κ : ℝ}
    (hK : ∀ q, clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 * ‖K q‖ ≤ κ)
    (t : Fin (n * R)) : ∃ g : tensorPow X 1 ⟶ tensorPow X 1,
      (κ ^ 2 : ℂ) • 𝟙 _ - sectorProgramGate v h K t ≫ (sectorProgramGate v h K t)† = g ≫ g† := by
  classical
  let F := Payload n R V (.G () (n * R - 1) (by omega) (by omega))
  let f (x : F) : Fin 1 → Letter n R V := ![⟨_, x⟩]
  have hf : Function.Injective f := fun x y hxy ↦ by
    have h₀ := congrFun hxy 0
    exact eq_of_heq (Sigma.mk.inj h₀).2
  let D (q : Q) : Matrix F F ℂ := (programSite (K q) t).submatrix f f
  have hD (q : Q) : ‖D q‖ ≤ κ := by
    refine ((Matrix.l2_opNorm_submatrix_le _ hf).trans ?_).trans (hK q)
    exact norm_programSite_le (K q) t
  choose L hL using fun q ↦ Matrix.exists_defect_eq_mul_conjTranspose (hD q)
  let u (i : F × Q) : 𝟙_ C ⟶ X := v ⟨.G i.2 (n * R - 1) (by omega) (by omega), i.1⟩
  have hu : IsObjectCopies u := hv.comp_injective (f := fun i : F × Q ↦
    (⟨.G i.2 (n * R - 1) (by omega) (by omega), i.1⟩ : SectorLetter Q n R V)) (by
      rintro ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ e
      cases e
      rfl)
  have hblock : (κ ^ 2 : ℂ) • 1 - Matrix.blockDiagonal D * (Matrix.blockDiagonal D).conjTranspose =
      Matrix.blockDiagonal L * (Matrix.blockDiagonal L).conjTranspose := by
    rw [Matrix.blockDiagonal_conjTranspose, Matrix.blockDiagonal_conjTranspose,
      ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_one,
      ← Matrix.blockDiagonal_smul, ← Matrix.blockDiagonal_sub]
    exact congrArg _ (funext hL)
  obtain ⟨g, hg⟩ := hu.whiskerRight_unit.exists_matrix_certificate hblock
  have e : sectorProgramGate v h K t = (∑ q, ∑ x : F, ∑ y : F, D q x y •
      ((u (x, q))† ≫ u (y, q))) ▷ 𝟙_ C := rfl
  exact ⟨g, by rw [e]; exact (sum_blockDiagonal_whiskerRight u D).symm ▸ hg⟩

end CategoryTheory
