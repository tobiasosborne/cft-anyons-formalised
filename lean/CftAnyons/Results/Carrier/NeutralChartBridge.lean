/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Carrier.UnitCodeSector

/-!
# The unit code in word-fibre coordinates

The word fibres map isometrically onto the common kernel of the unused projections.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

@[reassoc]
private theorem unitWord_comp_dagger {X : C} {ι : Type*} [DecidableEq ι]
    {v : ι → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (M : ℕ) (w w' : Fin M → ι) :
    unitWord v M w ≫ (unitWord v M w')† = if w = w' then 𝟙 _ else 0 := by
  induction M with
  | zero =>
    rw [unitWord_zero, unitWord_zero, ite_eq_left (Subsingleton.elim w w')]
    change (𝟙 (𝟙_ C)) ≫ (𝟙 (𝟙_ C))† = _
    simp
  | succ M ih =>
    rw [unitWord_succ, unitWord_succ]
    change ((λ_ (𝟙_ C)).inv ≫ (v (w 0) ⊗ₘ unitWord v M (Fin.tail w))) ≫
      ((λ_ (𝟙_ C)).inv ≫ (v (w' 0) ⊗ₘ unitWord v M (Fin.tail w')))† = _
    simp only [DaggerCategory.dagger_comp, DaggerCategory.dagger_leftUnitor_inv,
      DaggerCategory.dagger_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc, ih]
    by_cases h : w 0 = w' 0
    · rw [h, hv.1]
      by_cases ht : Fin.tail w = Fin.tail w'
      · have hw : w = w' := by
          rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', h, ht]
        simp [hw]
      · have hw : w ≠ w' := fun e ↦ ht (congrArg Fin.tail e)
        simp [ht, hw]
    · have hw : w ≠ w' := fun e ↦ h (congrFun e 0)
      simp [hv.2 _ _ h, hw]

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- The neutral word fibres identify with the ring code, with its rotation and arc actions.
`module: neutral-chart-bridge.bridge` -/
theorem neutral_chart_bridge {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B']
    (f : z.1 ⟶ 𝟙_ C) (hf : traceForm a' f f = 1)
    (hline : ∀ g : z.1 ⟶ 𝟙_ C, ∃ c : ℂ, g = c • f)
    {Λ : Type*} [Fintype Λ] (A : Λ → Type*) [∀ a, Fintype (A a)]
    (b : (Σ a, A a) → (𝟙_ C ⟶ B)) (hb : IsUnitCopies b)
    {m M : ℕ} (h₁ : 1 + m = M) :
    let H := RingSpace z a' B M
    let F (w : Fin M → Λ) := EuclideanSpace ℂ (∀ i, A (w i))
    let P : ℤ → H →L[ℂ] H := fun j ↦
      ringOp a' (arcOp z B B' h₁ j (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C))
    let basis (w : Fin M → Σ a, A a) : PiLp 2 F := PiLp.single 2 (fun i ↦ (w i).1)
      (EuclideanSpace.single (fun i ↦ (w i).2) (1 : ℂ))
    ∃ J : PiLp 2 F →ₗᵢ[ℂ] H,
      J.toLinearMap.range = ⨅ j, LinearMap.ker (P j : H →ₗ[ℂ] H) ∧
      (∀ j, IsStarProjection (P j)) ∧ (∀ i j, Commute (P i) (P j)) ∧
      (∀ w, J (basis w) = f ≫ unitWord b M w) ∧
      (∀ w, ringOp a' (ringRotation z B B' M).toLinearMap (J (basis w)) =
        J (basis (w ∘ (finRotate M).symm))) ∧
      ∀ {k r : ℕ} (h : k + r = M)
        (t : (Fin k → Σ a, A a) → (Fin k → Σ a, A a) → ℂ) (c : ℂ) (j : ℤ),
        let T : tensorPow B k ⟶ tensorPow B k
          := (∑ p, ∑ q, t p q • ((unitWord b k p)† ≫ unitWord b k q)) +
            c • (𝟙 (tensorPow B k) - ∑ p, (unitWord b k p)† ≫ unitWord b k p)
        let G : H →L[ℂ] H := ringOp a' (arcOp z B B' h j T)
        let w (p : Fin k → Σ a, A a) (q : Fin r → Σ a, A a)
          := Fin.append p q ∘ Fin.cast h.symm ∘ ⇑(finRotate M ^ (-j))
        (∀ l, Commute G (P l)) ∧
        ∀ p q, G (J (basis (w p q))) = ∑ p', t p p' • J (basis (w p' q)) := by
  classical
  intro H F P basis
  let e : (Fin M → Σ a, A a) ≃ (Σ w : Fin M → Λ, ∀ i, A (w i)) :=
    ⟨fun w ↦ ⟨fun i ↦ (w i).1, fun i ↦ (w i).2⟩,
      fun w i ↦ ⟨w.1 i, w.2 i⟩, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let B₀ : OrthonormalBasis (Fin M → Σ a, A a) ℂ (PiLp 2 F) :=
    (Pi.orthonormalBasis fun w : Fin M → Λ ↦
    EuclideanSpace.basisFun (∀ i, A (w i)) ℂ).reindex e.symm
  have hbasis (w : Fin M → Σ a, A a) : B₀ w = basis w := by
    dsimp only [B₀]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm, Pi.orthonormalBasis_apply,
      EuclideanSpace.basisFun_apply]
    rfl
  let code (w : Fin M → Σ a, A a) : H := f ≫ unitWord b M w
  have hcode : Orthonormal ℂ code := by
    rw [orthonormal_iff_ite]
    intro w w'
    change traceForm a' (f ≫ unitWord b M w) (f ≫ unitWord b M w') = _
    rw [traceForm_comp_unitWord z a' hb, hf]
  let L : PiLp 2 F →ₗ[ℂ] H := B₀.toBasis.constr ℂ code
  have hL : Orthonormal ℂ (L ∘ B₀.toBasis) := by
    convert hcode using 1
    funext w
    exact B₀.toBasis.constr_basis ℂ code w
  let J : PiLp 2 F →ₗᵢ[ℂ] H :=
    L.isometryOfOrthonormal (v := B₀.toBasis) B₀.orthonormal hL
  have hJ (w) : J (basis w) = code w := by
    rw [← hbasis w]
    exact B₀.toBasis.constr_basis ℂ code w
  obtain ⟨hproj, hcomm, hker⟩ := unitCode_sector z hz a' B B' hb h₁
  refine ⟨J, ?_, hproj, hcomm, hJ, ?_, ?_⟩
  · change LinearMap.range L = _
    rw [hker]
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      rw [Module.Basis.constr_apply_fintype]
      exact Submodule.sum_mem _ fun w _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, w, rfl⟩)
    · apply Submodule.span_le.2
      rintro x ⟨g, w, rfl⟩
      obtain ⟨c, rfl⟩ := hline g
      rw [Linear.smul_comp]
      exact Submodule.smul_mem _ c ⟨basis w, hJ w⟩
  · intro w
    rw [hJ, hJ]
    exact ringRotation_comp_unitWord z hz B B' b M f w
  · intro k r h t c j T G w
    refine ⟨fun l ↦ unitCode_gate z hz a' B B' hb h h₁ t c j l, ?_⟩
    have hT (p : Fin k → Σ a, A a) :
        unitWord b k p ≫ T = ∑ p', t p p' • unitWord b k p' := by
      simp only [T, Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sum,
        Linear.comp_smul, Category.comp_id, ← Category.assoc, unitWord_comp_dagger hb]
      simp only [ite_comp, Category.id_comp, Limits.zero_comp, smul_ite, smul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, add_zero]
      rw [Finset.sum_comm]
      simp
    intro p q
    simp only [hJ]
    exact arcOp_comp_unitWord z hz B B' b h T t hT j f p q

end CategoryTheory.Center
