/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.Dagger.Positive
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.ProgramSite
public import CftAnyons.Defs.SectorGate
public import CftAnyons.Results.Carrier.SectorClockLocal.Terms

/-!
# The gates with charged letters

Part of module `sector-clock-local`. The gates of the ring Hamiltonian with charged letters are
self-adjoint. For orthonormal letters they vanish on the states with an unused cell, and the hopping
and the program have dagger certificates for their norms.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [DaggerCategory C]

/-! ### Orthonormal copies -/

section Copies

variable {I : Type*} {A : I → C} {Y : C} {x : ∀ i, A i ⟶ Y}

/-- A family of copies along an injective map of the labels. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.comp_injective (hx : IsObjectCopies x) {J : Type*} {f : J → I}
    (hf : Function.Injective f) : IsObjectCopies fun j ↦ x (f j) :=
  ⟨fun _ ↦ hx.1 _, fun _ _ h ↦ hx.2 _ _ (hf.ne h)⟩

variable [Fintype I] [DaggerPreadditive C]

omit [DaggerPreadditive C] in
/-- The projection onto the copies is an idempotent. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.comp_sum (hx : IsObjectCopies x) (i : I) :
    x i ≫ ∑ j, (x j)† ≫ x j = x i := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ hj ↦ by
    rw [← Category.assoc, hx.2 i j hj.symm, Limits.zero_comp]) (by simp), ← Category.assoc, hx.1,
    Category.id_comp]

omit [DaggerPreadditive C] in
/-- Copies vanish on the complement of their range. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.comp_compl (hx : IsObjectCopies x) (i : I) :
    x i ≫ (𝟙 Y - ∑ j, (x j)† ≫ x j) = 0 := by
  rw [Preadditive.comp_sub, hx.comp_sum, Category.comp_id, sub_self]

/-- The complement of the range of copies is self-adjoint. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem dagger_compl_copies (x : ∀ i, A i ⟶ Y) :
    (𝟙 Y - ∑ j, (x j)† ≫ x j)† = 𝟙 Y - ∑ j, (x j)† ≫ x j := by
  simp

omit [DaggerPreadditive C] in
/-- The complement of the range of copies is an idempotent. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.compl_comp_compl (hx : IsObjectCopies x) :
    (𝟙 Y - ∑ j, (x j)† ≫ x j) ≫ (𝟙 Y - ∑ j, (x j)† ≫ x j) = 𝟙 Y - ∑ j, (x j)† ≫ x j := by
  have h : (∑ j, (x j)† ≫ x j) ≫ (𝟙 Y - ∑ j, (x j)† ≫ x j) = 0 := by
    rw [Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Category.assoc, hx.comp_compl, Limits.comp_zero]
  rw [Preadditive.sub_comp, h, Category.id_comp, sub_zero]

/-- A sum of isometries between orthonormal copies, with phases, is a partial isometry. This is the
certificate for its norm. Auxiliary to `module: sector-clock-local.unused`. -/
theorem IsObjectCopies.one_sub_comp_dagger (hx : IsObjectCopies x) [Linear ℂ C] [DaggerLinear ℂ C]
    {B : I → C} {y : ∀ i, B i ⟶ Y} (hy : IsObjectCopies y) {k : ∀ i, A i ⟶ B i}
    (hk : ∀ i, k i ≫ (k i)† = 𝟙 _) {p : I → ℂ} (hp : ∀ i, ‖p i‖ = 1) :
    𝟙 Y - (∑ i, p i • ((x i)† ≫ k i ≫ y i)) ≫ (∑ i, p i • ((x i)† ≫ k i ≫ y i))† =
      (𝟙 Y - ∑ j, (x j)† ≫ x j) ≫ (𝟙 Y - ∑ j, (x j)† ≫ x j)† := by
  classical
  rw [dagger_compl_copies, hx.compl_comp_compl, DaggerCategory.dagger_sum, Preadditive.sum_comp]
  refine congrArg (𝟙 Y - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · have h : star (p i) * p i = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hp]
      simp
    simp only [DaggerLinear.dagger_smul, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
      Linear.smul_comp, Linear.comp_smul, smul_smul, h, one_smul,
      Category.assoc]
    rw [← Category.assoc (y i), hy.1, Category.id_comp, ← Category.assoc (k i), hk,
      Category.id_comp]
  · intro j _ hj
    simp only [DaggerLinear.dagger_smul, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
      Linear.smul_comp, Linear.comp_smul, Category.assoc]
    rw [← Category.assoc (y i), hy.2 i j hj.symm]
    simp
  · simp

/-- The certificate for the norm of a matrix on orthonormal copies of one object. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.exists_matrix_certificate [Linear ℂ C] [DaggerLinear ℂ C]
    {I : Type*} [Fintype I] [DecidableEq I] {A Y : C} {x : I → (A ⟶ Y)}
    (hx : IsObjectCopies x) {D L : Matrix I I ℂ} {κ : ℝ}
    (hL : (κ ^ 2 : ℂ) • 1 - D * D.conjTranspose = L * L.conjTranspose) :
    ∃ g : Y ⟶ Y, (κ ^ 2 : ℂ) • 𝟙 Y - (∑ i, ∑ j, D i j • ((x i)† ≫ x j)) ≫
      (∑ i, ∑ j, D i j • ((x i)† ≫ x j))† = g ≫ g† := by
  let G (M : Matrix I I ℂ) : Y ⟶ Y := ∑ i, ∑ j, M i j • ((x i)† ≫ x j)
  let E : Y ⟶ Y := 𝟙 Y - ∑ j, (x j)† ≫ x j
  have hxx (i j : I) : x i ≫ (x j)† = if i = j then 𝟙 A else 0 := by
    split_ifs with h
    · exact h ▸ hx.1 i
    · exact hx.2 i j h
  have hmul (M : Matrix I I ℂ) : G M ≫ (G M)† = G (M * M.conjTranspose) := by
    have e (i j k l : I) : (M i j • ((x i)† ≫ x j)) ≫ (M k l • ((x k)† ≫ x l))† =
        if j = l then (M i j * star (M k l)) • ((x i)† ≫ x k) else 0 := by
      simp only [DaggerLinear.dagger_smul, DaggerCategory.dagger_comp,
        DaggerCategory.dagger_dagger, Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
      rw [← Category.assoc (x j), hxx]
      split_ifs <;> simp [mul_comm]
    simp only [G, DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum, e,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_smul]
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
  have hGE (M : Matrix I I ℂ) : G M ≫ E = 0 := by
    have hxE (i : I) : x i ≫ E = 0 := hx.comp_compl i
    simp only [G, Preadditive.sum_comp, Linear.smul_comp, Category.assoc, hxE, Limits.comp_zero,
      smul_zero, Finset.sum_const_zero]
  have hEG (M : Matrix I I ℂ) : E ≫ (G M)† = 0 := by
    have h := congrArg (·†) (hGE M)
    rwa [DaggerCategory.dagger_comp, dagger_compl_copies, DaggerCategory.dagger_zero] at h
  have hone : G ((κ ^ 2 : ℂ) • 1) = (κ ^ 2 : ℂ) • ∑ j, (x j)† ≫ x j := by
    simp [G, Matrix.one_apply, Finset.smul_sum, ite_smul]
  have hsub (M N : Matrix I I ℂ) : G (M - N) = G M - G N := by
    simp [G, sub_smul, Finset.sum_sub_distrib]
  refine ⟨(κ : ℂ) • E + G L, ?_⟩
  change _ - G D ≫ (G D)† = _
  rw [DaggerPreadditive.dagger_add, DaggerLinear.dagger_smul, dagger_compl_copies,
    Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hEG, hGE, hx.compl_comp_compl, hmul,
    hmul, ← hL, hsub, hone, smul_zero, smul_zero, add_zero, zero_add, smul_smul, Complex.star_def,
    Complex.conj_ofReal, smul_sub, ← sq]
  abel

end Copies

variable [Linear ℂ C] [MonoidalCategory C] [IsUnitaryFusionCategory C]

omit [Preadditive C] [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem letterPair_comp_dagger [DaggerMonoidal C] {A B A' B' X : C} (f : A ⟶ X) (g : B ⟶ X)
    (f' : A' ⟶ X) (g' : B' ⟶ X) :
    letterPair f g ≫ (letterPair f' g')† = (f ≫ f'†) ⊗ₘ (g ≫ g'†) := by
  have h : (f ⊗ₘ (g ≫ (ρ_ X).inv)) ≫ (f' ⊗ₘ (g' ≫ (ρ_ X).inv))† = (f ≫ f'†) ⊗ₘ (g ≫ g'†) := by
    simp
  exact h

/-- The pairs of orthonormal letters are orthonormal. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.letterPair {I : Type*} {A : I → C} {Y : C} {x : ∀ i, A i ⟶ Y}
    (hx : IsObjectCopies x) :
    IsObjectCopies fun p : I × I ↦ letterPair (x p.1) (x p.2) := by
  refine ⟨fun p ↦ ?_, fun p q hpq ↦ ?_⟩
  · rw [letterPair_comp_dagger, hx.1, hx.1, id_tensorHom_id]
  · rw [letterPair_comp_dagger]
    by_cases h₁ : p.1 = q.1
    · rw [hx.2 p.2 q.2 fun h₂ ↦ hpq (Prod.ext h₁ h₂), MonoidalPreadditive.tensor_zero]
    · rw [hx.2 _ _ h₁, MonoidalPreadditive.zero_tensor]

/-! ### The gates vanish on an unused cell -/

variable {Q : Type*} [Fintype Q] {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- The complement of the letters on the first cell kills every pair of letters. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.letterPair_comp_left (hv : IsObjectCopies v) (a b : SectorLetter Q n R V) :
    CategoryTheory.letterPair (v a) (v b) ≫ (𝟙 X - ∑ l, (v l)† ≫ v l) ▷ tensorPow X 1 = 0 := by
  have h : (v a ⊗ₘ (v b ≫ (ρ_ X).inv)) ≫ (𝟙 X - ∑ l, (v l)† ≫ v l) ▷ (X ⊗ 𝟙_ C) = 0 := by
    rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, hv.comp_compl,
      MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
  exact h

/-- The complement of the letters on the second cell kills every pair of letters. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.letterPair_comp_right (hv : IsObjectCopies v) (a b : SectorLetter Q n R V) :
    CategoryTheory.letterPair (v a) (v b) ≫ X ◁ ((𝟙 X - ∑ l, (v l)† ≫ v l) ▷ 𝟙_ C) = 0 := by
  have h : (v a ⊗ₘ (v b ≫ (ρ_ X).inv)) ≫ X ◁ ((𝟙 X - ∑ l, (v l)† ≫ v l) ▷ 𝟙_ C) = 0 := by
    rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp, Category.assoc,
      ← rightUnitor_inv_naturality, reassoc_of% hv.comp_compl b, Limits.zero_comp,
      MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  exact h

/-- A self-adjoint endomorphism of two cells that kills all pairs of letters kills the two-cell term
on both sides. Auxiliary to `module: sector-clock-local.unused`. -/
theorem sectorBondTerm_comp_eq_zero {e : tensorPow X 2 ⟶ tensorPow X 2} (hed : e† = e)
    (he : ∀ a b, letterPair (v a) (v b) ≫ e = 0) (p : Q → ℂ) :
    e ≫ sectorBondTerm v p = 0 ∧ sectorBondTerm v p ≫ e = 0 := by
  classical
  have he' (a b : SectorLetter Q n R V) {Z : C} (g : _ ⟶ Z) :
      e ≫ (letterPair (v a) (v b))† ≫ g = 0 := by
    have h := congrArg (·†) (he a b)
    rw [DaggerCategory.dagger_comp, hed, DaggerCategory.dagger_zero] at h
    rw [reassoc_of% h, Limits.zero_comp]
  have h₁ : e ≫ violationGate v = 0 := by
    simp only [violationGate, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs
    · exact Limits.comp_zero
    · exact he' a b _
  have h₂ (δ : ℝ) (μ : ClockMove Q (n * R)) (x) : e ≫ moveRowGate v δ μ x = 0 := by
    have h (a b : SectorLetter Q n R V) : e ≫ (letterPair (v a) (v b))† = 0 := by
      simpa using he' a b (𝟙 _)
    rw [moveRowGate, Preadditive.comp_sub, Preadditive.comp_sum, Linear.comp_smul, he', smul_zero,
      sub_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · exact h _ _
    · exact Limits.comp_zero
  have h₃ (δ : ℝ) : e ≫ selectorGate v δ = 0 := by
    rw [selectorGate, Preadditive.comp_add, h₁, zero_add, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [reassoc_of% h₂, Limits.zero_comp]
  have h₄ (q : Q) : e ≫ hopGate v q = 0 := by
    simp only [hopGate, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · exact he' _ _ _
    · exact Limits.comp_zero
  have kill {Z₁ Z₂ Z₃ : C} (g₁ : tensorPow X 2 ⟶ Z₁) (g₂ : Z₁ ⟶ Z₂) (g₃ : Z₂ ⟶ Z₃)
      (f : Z₃ ⟶ tensorPow X 2) (hf : f ≫ e = 0) : (g₁ ≫ g₂ ≫ g₃ ≫ f) ≫ e = 0 := by
    simp only [Category.assoc, hf, Limits.comp_zero]
  have h₅ (q : Q) : e ≫ (hopGate v q)† = 0 := by
    have h : hopGate v q ≫ e = 0 := by
      simp only [hopGate, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs
      · exact kill _ _ _ _ (he _ _)
      · exact Limits.zero_comp
    have := congrArg (·†) h
    rwa [DaggerCategory.dagger_comp, hed, DaggerCategory.dagger_zero] at this
  have h₆ : e ≫ sectorHoppingGate v p = 0 := by
    rw [sectorHoppingGate, Preadditive.comp_neg, Preadditive.comp_sum,
      Finset.sum_eq_zero fun q _ ↦ ?_, neg_zero]
    rw [Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, h₄, h₅, smul_zero, smul_zero,
      add_zero]
  have h : e ≫ sectorBondTerm v p = 0 := by
    rw [sectorBondTerm, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, h₃, h₆,
      smul_zero, smul_zero, add_zero]
  refine ⟨h, ?_⟩
  have := congrArg (·†) h
  rwa [DaggerCategory.dagger_comp, hed, dagger_sectorBondTerm, DaggerCategory.dagger_zero] at this

/-- The projection onto the states of a cell that are no letter. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem one_sub_letterProjection : (𝟙 (tensorPow X 1) - letterProjection v fun _ ↦ True) =
    ((𝟙 X - ∑ l, (v l)† ≫ v l) ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) := by
  have h : 𝟙 (X ⊗ 𝟙_ C) - (∑ l, (v l)† ≫ v l) ▷ 𝟙_ C = (𝟙 X - ∑ l, (v l)† ≫ v l) ▷ 𝟙_ C := by
    rw [sub_eq_add_neg, sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, id_whiskerRight]
    exact congrArg _ (map_neg ((tensorRight (𝟙_ C)).mapAddHom (X := X) (Y := X)) _).symm
  simp only [letterProjection, ite_true]
  exact h

/-- The one-cell term commutes with the projection onto the states that are no letter. Auxiliary to
`module: sector-clock-local.unused`. -/
theorem IsObjectCopies.sectorCellTerm_comm [DecidableEq V] (hv : IsObjectCopies v) (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) :
    (𝟙 _ - letterProjection v fun _ ↦ True) ≫ sectorCellTerm v h K t =
      sectorCellTerm v h K t ≫ (𝟙 _ - letterProjection v fun _ ↦ True) := by
  classical
  set E : X ⟶ X := 𝟙 X - ∑ l, (v l)† ≫ v l with hE
  have hvE (l) : v l ≫ E = 0 := hv.comp_compl l
  have hEv (l) : E ≫ (v l)† = 0 := by
    have h := congrArg (·†) (hvE l)
    rwa [DaggerCategory.dagger_comp, hE, dagger_compl_copies, DaggerCategory.dagger_zero] at h
  -- a one-cell gate made of letters is killed on both sides
  have key {A : X ⟶ X} (h₁ : E ≫ A = 0) (h₂ : A ≫ E = 0) :
      (E ▷ 𝟙_ C ≫ A ▷ 𝟙_ C = 0) ∧ (A ▷ 𝟙_ C ≫ E ▷ 𝟙_ C = 0) := by
    simp only [← comp_whiskerRight, h₁, h₂, MonoidalPreadditive.zero_whiskerRight, true_and]
  obtain ⟨m₁, m₂⟩ := key (A := ∑ a : SectorLetter Q n R V, if a.1.IsMark then (v a)† ≫ v a else 0)
    (by
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs
      · rw [reassoc_of% hEv, Limits.zero_comp]
      · exact Limits.comp_zero)
    (by
      rw [Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs
      · rw [Category.assoc, hvE, Limits.comp_zero]
      · exact Limits.zero_comp)
  obtain ⟨q₁, q₂⟩ := key (A := ∑ q, ∑ x : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
      ∑ y : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
        programSite (K q) t ![⟨_, x⟩] ![⟨_, y⟩] •
          ((v ⟨.G q (n * R - 1) (by omega) (by omega), x⟩)† ≫
            v ⟨.G q (n * R - 1) (by omega) (by omega), y⟩))
    (by
      simp only [Preadditive.comp_sum, Linear.comp_smul]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      rw [reassoc_of% hEv, Limits.zero_comp, smul_zero])
    (by
      simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
      refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hvE, Limits.comp_zero, smul_zero])
  have hP := one_sub_letterProjection (v := v)
  have m₁' : (𝟙 _ - letterProjection v fun _ ↦ True) ≫
      letterProjection v (fun a ↦ a.1.IsMark) = 0 :=
    (congrArg (· ≫ letterProjection v fun a ↦ a.1.IsMark) hP).trans m₁
  have m₂' : letterProjection v (fun a ↦ a.1.IsMark) ≫
      (𝟙 _ - letterProjection v fun _ ↦ True) = 0 :=
    (congrArg (letterProjection v (fun a ↦ a.1.IsMark) ≫ ·) hP).trans m₂
  have q₁' : (𝟙 _ - letterProjection v fun _ ↦ True) ≫ sectorProgramGate v h K t = 0 :=
    (congrArg (· ≫ sectorProgramGate v h K t) hP).trans q₁
  have q₂' : sectorProgramGate v h K t ≫ (𝟙 _ - letterProjection v fun _ ↦ True) = 0 :=
    (congrArg (sectorProgramGate v h K t ≫ ·) hP).trans q₂
  rw [sectorCellTerm]
  generalize (𝟙 _ - letterProjection v fun _ ↦ True) = e at *
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sub, Preadditive.sub_comp,
    Linear.comp_smul, Linear.smul_comp, m₁', m₂', q₁', q₂', Category.comp_id, Category.id_comp]

end CategoryTheory
