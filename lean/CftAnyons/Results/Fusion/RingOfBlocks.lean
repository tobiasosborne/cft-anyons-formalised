/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BlockPower
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.CyclicArc
public import CftAnyons.Defs.NaturalFamily
public import CftAnyons.ForMathlib.AlgHomNormBound
public import CftAnyons.ForMathlib.LpDiagonal
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Fusion.NestedBlockBend
public import CftAnyons.Results.Fusion.RingLocality

/-!
# The ring of blocks is the ring of sites

Module `ring-of-blocks`. A ring of `N` blocks `B = Y^m` is a ring of `N * m` sites `Y`. The
identification is postcomposition with the regrouping `(Y^m)^N ≅ Y^(N * m)`, a unitary of the ring
spaces. With the nested solution for `B`, one rotation of the blocks is `m` rotations of the sites,
and an operator on the `a` blocks from block `j` is the regrouped operator on the `a * m` sites from
site `j * m`. The operators of one gate at all punctures are uniformly bounded, because the spectrum
of `T T†` in the finite-dimensional algebra of endomorphisms bounds all of them. So they form one
natural family in the arc subalgebra.

## Main results

* `CategoryTheory.Center.exists_blockPower_linearIsometryEquiv`: the unitary of the ring spaces.
* `CategoryTheory.Center.ringRotation_comp_blockPowerIso`: the rotation.
* `CategoryTheory.Center.arcOp_comp_blockPowerIso`: the operators on arcs.
* `CategoryTheory.Center.exists_mem_arcSubalgebra_blockArc`: the natural family of a gate.
* `CategoryTheory.Center.exists_unitary_blockArc`: it is unitary if the gate is.
* `CategoryTheory.Center.exists_unitary_cellArc`: the case of a gate on one block.
* `CftAnyons.cellArc_mul`, `CftAnyons.mem_cyclicArc_mul_iff`: the geometry of the two rings.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing
open scoped DaggerCategory InnerProductSpace

section Coherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem eqToHom_comp_tensorPowIso (Y : C) {k l n M : ℕ} (e : k = l) (h : l + n = M)
    (h' : k + n = M) :
    eqToHom (congrArg (tensorPow Y) e) ▷ tensorPow Y n ≫ (tensorPowIso Y h).hom =
      (tensorPowIso Y h').hom := by
  subst e
  simp

private theorem whiskerLeft_eqToHom_comp_tensorPowIso (Y : C) {k m n M : ℕ} (e : m = n)
    (h : k + n = M) (h' : k + m = M) :
    tensorPow Y k ◁ eqToHom (congrArg (tensorPow Y) e) ≫ (tensorPowIso Y h).hom =
      (tensorPowIso Y h').hom := by
  subst e
  simp

/-- Regrouping blocks is compatible with cutting the ring between two blocks. -/
theorem tensorPowIso_comp_blockPowerIso (Y : C) (m : ℕ) {i j M : ℕ} (h : i + j = M)
    (h' : i * m + j * m = M * m) :
    (tensorPowIso (tensorPow Y m) h).hom ≫ (blockPowerIso Y m M).hom =
      ((blockPowerIso Y m i).hom ⊗ₘ (blockPowerIso Y m j).hom) ≫ (tensorPowIso Y h').hom := by
  induction i generalizing M with
  | zero =>
    obtain rfl : j = M := by lia
    have key {A B : C} (g : A ⟶ B) : (λ_ A).hom ≫ g = 𝟙_ C ◁ g ≫ (λ_ B).hom := by simp
    rw [tensorPowIso_zero, tensorHom_def', Category.assoc]
    refine (key _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (eqToHom_comp_tensorPowIso Y (Nat.zero_mul m).symm h' (Nat.zero_add _)).symm
    rw [tensorPowIso_zero]
  | succ i ih =>
    obtain ⟨M, rfl⟩ : ∃ L, M = L + 1 := ⟨i + j, by lia⟩
    have hM : i + j = M := by lia
    have hM' : i * m + j * m = M * m := by rw [← add_mul, hM]
    have hi : m + i * m = (i + 1) * m := by ring
    have hm : m + M * m = (M + 1) * m := by ring
    rw [tensorPowIso_succ_hom _ h hM, blockPowerIso_succ Y m M hm, blockPowerIso_succ Y m i hi]
    have key {A P Q R S T U V : C} {r : P ⊗ Q ⟶ R} {g : R ⟶ S} {p : P ⟶ T} {q : Q ⟶ U}
        {s : T ⊗ U ⟶ S} {w : A ⊗ S ⟶ V} (e : r ≫ g = (p ⊗ₘ q) ≫ s) :
        ((α_ A P Q).hom ≫ A ◁ r) ≫ A ◁ g ≫ w =
          ((A ◁ p) ⊗ₘ q) ≫ (α_ A T U).hom ≫ A ◁ s ≫ w := by
      rw [Category.assoc, ← whiskerLeft_comp_assoc, e]
      simp [tensorHom_def]
    refine (key (ih hM hM')).trans ?_
    rw [← tensorPowIso_assoc Y hi h' hM' hm]
    have fin {A P P' Q Q' R V : C} (p : P ⟶ P') (q : Q ⟶ Q') (r : A ⊗ P' ⟶ R) (w : R ⊗ Q' ⟶ V) :
        ((A ◁ p) ⊗ₘ q) ≫ r ▷ Q' ≫ w = ((A ◁ p ≫ r) ⊗ₘ q) ≫ w := by
      rw [tensorHom_def, tensorHom_def, Category.assoc, whisker_exchange_assoc, comp_whiskerRight]
      simp only [Category.assoc]
    exact fin _ _ _ _

private theorem rightUnitor_inv_comp_blockPowerIso_one (Y : C) (m : ℕ) :
    (ρ_ (tensorPow Y m)).inv ≫ (blockPowerIso Y m 1).hom =
      eqToHom (congrArg (tensorPow Y) (Nat.one_mul m).symm) := by
  have key {k l : ℕ} (hk : 0 = k) (h : m + k = l) (hl : m = l) :
      (ρ_ (tensorPow Y m)).inv ≫ tensorPow Y m ◁ eqToHom (congrArg (tensorPow Y) hk) ≫
        (tensorPowIso Y h).hom = eqToHom (congrArg (tensorPow Y) hl) := by
    subst hk
    subst hl
    rw [tensorPowIso_zero_right]
    change (ρ_ (tensorPow Y m)).inv ≫ tensorPow Y m ◁ 𝟙 (𝟙_ C) ≫ (ρ_ _).hom = 𝟙 _
    simp
  exact key (Nat.zero_mul m).symm (by ring) (Nat.one_mul m).symm

/-- The regrouping in the rotation of the ring of blocks. -/
private theorem snoc_comp_blockPowerIso (Y : C) (m K : ℕ) (h : K * m + m = (K + 1) * m) :
    (whiskerLeftIso (tensorPow (tensorPow Y m) K) (ρ_ (tensorPow Y m)).symm ≪≫
      tensorPowIso (tensorPow Y m) (n := 1) rfl).hom ≫ (blockPowerIso Y m (K + 1)).hom =
    (blockPowerIso Y m K).hom ▷ tensorPow Y m ≫ (tensorPowIso Y h).hom := by
  have h₁ : K * m + 1 * m = (K + 1) * m := by ring
  have e := tensorPowIso_comp_blockPowerIso Y m (rfl : K + 1 = K + 1) h₁
  have key {A B T P Q R : C} {u : B ⟶ T} {r : A ⊗ T ⟶ P} {g : P ⟶ Q} {p : A ⟶ R}
      {S : C} {q : T ⟶ S} {s : R ⊗ S ⟶ Q} (e : r ≫ g = (p ⊗ₘ q) ≫ s) :
      (A ◁ u ≫ r) ≫ g = p ▷ B ≫ R ◁ (u ≫ q) ≫ s := by
    rw [Category.assoc, e, tensorHom_def]
    simp [whisker_exchange_assoc]
  refine (key (T := tensorPow (tensorPow Y m) 1) (u := (ρ_ (tensorPow Y m)).inv) e).trans ?_
  refine congrArg ((blockPowerIso Y m K).hom ▷ tensorPow Y m ≫ ·) (Eq.trans ?_
    (whiskerLeft_eqToHom_comp_tensorPowIso Y (Nat.one_mul m).symm h₁ h))
  exact congrArg (tensorPow Y (K * m) ◁ · ≫ (tensorPowIso Y h₁).hom)
    (rightUnitor_inv_comp_blockPowerIso_one Y m)

end Coherence

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

namespace Center

/-- Postcomposition with the regrouping of blocks. -/
private noncomputable def regroup (z : Center C) (Y : C) (m N : ℕ) :
    (z.1 ⟶ tensorPow (tensorPow Y m) N) ≃ₗ[ℂ] (z.1 ⟶ tensorPow Y (N * m)) :=
  Linear.homCongr ℂ (Iso.refl z.1) (blockPowerIso Y m N)

omit [DaggerCategory C] [IsUnitaryFusionCategory C] in
private theorem regroup_apply (z : Center C) (Y : C) (m N : ℕ)
    (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    regroup z Y m N f = f ≫ (blockPowerIso Y m N).hom := by
  change (𝟙 _ ≫ f) ≫ _ = _
  rw [Category.id_comp]

/-- Regrouping the blocks is a unitary from the ring space of `N` blocks `Y^m` to the ring space of
`N * m` sites `Y`. `module: ring-of-blocks.unitary` -/
theorem exists_blockPower_linearIsometryEquiv (z : Center C) (a' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] (Y : C) (m N : ℕ) :
    ∃ W : RingSpace z a' (tensorPow Y m) N ≃ₗᵢ[ℂ] RingSpace z a' Y (N * m),
      ∀ f : z.1 ⟶ tensorPow (tensorPow Y m) N, W f = f ≫ (blockPowerIso Y m N).hom := by
  let W : RingSpace z a' (tensorPow Y m) N ≃ₗ[ℂ] RingSpace z a' Y (N * m) := regroup z Y m N
  refine ⟨W.isometryOfInner fun f g ↦ ?_, regroup_apply z Y m N⟩
  rw [ringSpace_inner, ringSpace_inner]
  exact (congrArg₂ (traceForm a') (regroup_apply z Y m N f) (regroup_apply z Y m N g)).trans
    (traceForm_comp_hom a' (blockPowerIso_isUnitary Y m N) f g)

/-- One rotation of the ring of blocks is `m` rotations of the ring of sites, for the nested
solution of the block. `module: ring-of-blocks.rotation` -/
theorem ringRotation_comp_blockPowerIso (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] (m N : ℕ) (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    letI := tensorPowExactPairing Y Y' m
    ringRotation z (tensorPow Y m) (dualPow Y' m) N f ≫ (blockPowerIso Y m N).hom =
      (ringRotation z Y Y' (N * m) ^ m) (f ≫ (blockPowerIso Y m N).hom) := by
  let := tensorPowExactPairing Y Y' m
  cases N with
  | zero =>
    have key {M : ℕ} (hM : M = 0) (g : z.1 ⟶ tensorPow Y M) :
        (ringRotation z Y Y' M ^ m) g = g := by
      subst hM
      rw [ringRotation_zero]
      exact congrArg (· g) (one_pow (M := (z.1 ⟶ tensorPow Y 0) ≃ₗ[ℂ] (z.1 ⟶ tensorPow Y 0)) m)
    exact (key (Nat.zero_mul m) _).symm
  | succ K =>
    have h : m + K * m = (K + 1) * m := by ring
    have h' : K * m + m = (K + 1) * m := by ring
    have inv (f : z.1 ⟶ tensorPow (tensorPow Y m) (K + 1)) :
        ((ringRotation z Y Y' ((K + 1) * m)).symm ^ m) (f ≫ (blockPowerIso Y m (K + 1)).hom) =
          (ringRotation z (tensorPow Y m) (dualPow Y' m) (K + 1)).symm f ≫
            (blockPowerIso Y m (K + 1)).hom := by
      rw [ringRotation_symm_pow_apply z hz Y Y' h h', ringRotation_succ_symm_apply]
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (snoc_comp_blockPowerIso Y m K h')).symm.trans
        (Category.assoc _ _ _).symm)
      rw [blockPowerIso_succ Y m K h]
      have cancel {A B D E : C} (f : A ⟶ B) (p : B ≅ D) (q : D ≅ E) :
          (f ≫ (p ≪≫ q).hom) ≫ q.inv = f ≫ p.hom := by simp
      refine (congrArg (bend ℂ z _ _ _ · ≫ _) (cancel f _ _)).trans ?_
      exact (congrArg (· ≫ _) (bend_comp_whiskerLeft ℂ z _ _ f _)).trans (Category.assoc _ _ _)
    have e := inv (ringRotation z (tensorPow Y m) (dualPow Y' m) (K + 1) f)
    rw [LinearEquiv.symm_apply_apply] at e
    rw [← e]
    change _ = (ringRotation z Y Y' ((K + 1) * m) ^ m)
      (((ringRotation z Y Y' ((K + 1) * m))⁻¹ ^ m) _)
    rw [← mul_apply_eq_comp, inv_pow, mul_inv_cancel, one_apply_eq_self]

private theorem zpow_intertwines {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (e : A ≃ₗ[ℂ] A) (d : B ≃ₗ[ℂ] B)
    (s : B → A) (h : ∀ b, e (s b) = s (d b)) (j : ℤ) (b : B) :
    (e ^ j) (s b) = s ((d ^ j) b) := by
  have key (e : A ≃ₗ[ℂ] A) (d : B ≃ₗ[ℂ] B) (h : ∀ b, e (s b) = s (d b)) (n : ℕ) (b : B) :
      (e ^ n) (s b) = s ((d ^ n) b) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
  · simpa only [zpow_natCast] using key e d h n b
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    refine key e⁻¹ d⁻¹ (fun b ↦ e.injective ?_) n b
    change e (e.symm (s b)) = e (s (d.symm b))
    rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private theorem ringRotation_zpow_comp_blockPowerIso (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] (m N : ℕ) (j : ℤ)
    (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    letI := tensorPowExactPairing Y Y' m
    (ringRotation z Y Y' (N * m) ^ (j * m)) (f ≫ (blockPowerIso Y m N).hom) =
      (ringRotation z (tensorPow Y m) (dualPow Y' m) N ^ j) f ≫ (blockPowerIso Y m N).hom := by
  let := tensorPowExactPairing Y Y' m
  have e : ringRotation z Y Y' (N * m) ^ (j * m) = (ringRotation z Y Y' (N * m) ^ m) ^ j := by
    rw [mul_comm j, zpow_mul, zpow_natCast]
  refine (congrArg (fun u ↦ u (f ≫ (blockPowerIso Y m N).hom)) e).trans ?_
  exact zpow_intertwines (ringRotation z Y Y' (N * m) ^ m)
    (ringRotation z (tensorPow Y m) (dualPow Y' m) N) (· ≫ (blockPowerIso Y m N).hom)
    (fun f ↦ (ringRotation_comp_blockPowerIso z hz Y Y' m N f).symm) j f

/-- The operator of `T` on the `a` blocks from block `j` is the operator of the regrouped `T` on the
`a * m` sites from site `j * m`. `module: ring-of-blocks.arc` -/
theorem arcOp_comp_blockPowerIso (z : Center C) (hz : z.2.IsUnitary) (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] (m : ℕ) {a b N : ℕ} (h : a + b = N)
    (h' : a * m + b * m = N * m) (j : ℤ)
    (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a)
    (f : z.1 ⟶ tensorPow (tensorPow Y m) N) :
    letI := tensorPowExactPairing Y Y' m
    arcOp z (tensorPow Y m) (dualPow Y' m) h j T f ≫ (blockPowerIso Y m N).hom =
      arcOp z Y Y' h' (j * m) ((blockPowerIso Y m a).inv ≫ T ≫ (blockPowerIso Y m a).hom)
        (f ≫ (blockPowerIso Y m N).hom) := by
  let := tensorPowExactPairing Y Y' m
  have key {A B D A' B' D' : C} (r : A ⊗ B ≅ D) (r' : A' ⊗ B' ≅ D') (p : A ≅ A') (q : B ≅ B')
      (g : D ≅ D') (e : r.hom ≫ g.hom = (p.hom ⊗ₘ q.hom) ≫ r'.hom) (T : A ⟶ A) :
      (r.inv ≫ T ▷ B ≫ r.hom) ≫ g.hom =
        g.hom ≫ r'.inv ≫ (p.inv ≫ T ≫ p.hom) ▷ B' ≫ r'.hom := by
    have e' : g.hom ≫ r'.inv = r.inv ≫ (p.hom ⊗ₘ q.hom) := by
      rw [Iso.eq_inv_comp, ← Category.assoc, e, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc g.hom, e', Category.assoc, Category.assoc, e, Category.assoc]
    simp [tensorHom_def, whisker_exchange_assoc]
  rw [arcOp_apply, arcOp_apply, ← neg_mul]
  refine (ringRotation_zpow_comp_blockPowerIso z hz Y Y' m N j _).symm.trans (congrArg _ ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (key _ (tensorPowIso Y h')
    (blockPowerIso Y m a) (blockPowerIso Y m b) (blockPowerIso Y m N)
    (tensorPowIso_comp_blockPowerIso Y m h h') T)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact congrArg (· ≫ _) (ringRotation_zpow_comp_blockPowerIso z hz Y Y' m N (-j) f).symm

/-! ### The natural family of an arc operator -/

private theorem bend_source {z₁ z₂ : Center C} (φ : z₁ ⟶ z₂) (Y Y' V : C)
    [ExactPairing Y Y'] (f : z₂.1 ⟶ Y ⊗ V) :
    bend ℂ z₁ Y Y' V (φ.f ≫ f) = φ.f ≫ bend ℂ z₂ Y Y' V f := by
  calc
    _ = 𝟙 z₁.1 ⊗≫ z₁.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₁.2.β Y').hom ≫ Y' ◁ φ.f ≫ bendLeft Y' f) ▷ Y := by
      rw [← bendLeft_comp]
      rfl
    _ = 𝟙 z₁.1 ⊗≫ (z₁.1 ◁ (ε_ Y Y')† ≫ φ.f ▷ (Y' ⊗ Y)) ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y := by
      rw [← φ.comm_assoc]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      change _ = φ.f ≫ (𝟙 z₂.1 ⊗≫ z₂.1 ◁ (ε_ Y Y')† ⊗≫
        ((z₂.2.β Y').hom ≫ bendLeft Y' f) ▷ Y)
      monoidal

private theorem ringRotation_zpow_source {z₁ z₂ : Center C} (φ : z₁ ⟶ z₂) (Y Y' : C)
    [ExactPairing Y Y'] (M : ℕ) (j : ℤ) (f : z₂.1 ⟶ tensorPow Y M) :
    (ringRotation z₁ Y Y' M ^ j) (φ.f ≫ f) = φ.f ≫ (ringRotation z₂ Y Y' M ^ j) f := by
  refine zpow_intertwines _ _ (φ.f ≫ ·) (fun f ↦ ?_) j f
  have inv (f : z₂.1 ⟶ tensorPow Y M) : (ringRotation z₁ Y Y' M).symm (φ.f ≫ f) =
      φ.f ≫ (ringRotation z₂ Y Y' M).symm f := by
    cases M with
    | zero => rfl
    | succ m =>
      rw [ringRotation_succ_symm_apply, ringRotation_succ_symm_apply]
      exact (congrArg (· ≫ _) (bend_source φ Y Y' (tensorPow Y m) f)).trans (Category.assoc ..)
  apply (ringRotation z₁ Y Y' M).symm.injective
  rw [LinearEquiv.symm_apply_apply, inv, LinearEquiv.symm_apply_apply]

private theorem arcOp_source {z₁ z₂ : Center C} (φ : z₁ ⟶ z₂) (Y Y' : C) [ExactPairing Y Y']
    {m n M : ℕ} (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m)
    (f : z₂.1 ⟶ tensorPow Y M) :
    arcOp z₁ Y Y' h j T (φ.f ≫ f) = φ.f ≫ arcOp z₂ Y Y' h j T f := by
  rw [arcOp_apply, arcOp_apply, ringRotation_zpow_source, Category.assoc, ringRotation_zpow_source]

private theorem adjoint_ringOp_arcOp (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ}
    (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) (p : Puncture C) :
    (ringOp p.dual (arcOp p.obj.obj Y Y' h j T)).adjoint =
      ringOp p.dual (arcOp p.obj.obj Y Y' h j T†) := by
  refine ContinuousLinearMap.ext fun g ↦ ext_inner_left ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact traceForm_arcOp p.obj.obj p.obj.property p.dual Y Y' h j T f g

private theorem exists_norm_arcOp_le (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m n M : ℕ}
    (h : m + n = M) (j : ℤ) (T : tensorPow Y m ⟶ tensorPow Y m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ p : Puncture C, ‖ringOp p.dual (arcOp p.obj.obj Y Y' h j T)‖ ≤ c := by
  have : FiniteDimensional ℂ (End (tensorPow Y m)) :=
    (End.linearEquiv (R := ℂ) (X := tensorPow Y m)).symm.finiteDimensional
  let t : End (tensorPow Y m) := .of T
  obtain ⟨c, hc, hb⟩ := AlgHom.exists_norm_map_le.{v} (star t * t)
  refine ⟨√c, Real.sqrt_nonneg c, fun p ↦ Real.le_sqrt_of_sq_le ?_⟩
  let R := RingSpace p.obj.obj p.dual Y M
  let φ : End (tensorPow Y m) →ₐ[ℂ] (R →L[ℂ] R) := AlgHom.ofLinearMap
    { toFun := fun S ↦ ringOp p.dual (arcOp p.obj.obj Y Y' h j S.asHom)
      map_add' := fun S S' ↦ (congrArg (ringOp p.dual) (arcOp_add ..)).trans (ringOp_add ..)
      map_smul' := fun r S ↦ (congrArg (ringOp p.dual) (arcOp_smul ..)).trans (ringOp_smul ..) }
    ((congrArg (ringOp p.dual) (arcOp_id p.obj.obj Y Y' h j)).trans (ringOp_id p.dual))
    fun S S' ↦ (congrArg (ringOp p.dual) (arcOp_comp p.obj.obj Y Y' h j S'.asHom S.asHom)).trans
      (ringOp_comp p.dual _ _)
  have hs : φ (star t * t) = star (φ t) * φ t := by
    rw [map_mul]
    exact congrArg (· * φ t) (adjoint_ringOp_arcOp Y Y' h j T p).symm
  have hn := hb (R →L[ℂ] R) φ (by rw [hs]; exact .star_mul_self _)
  rw [hs, CStarRing.norm_star_mul_self, ← sq] at hn
  exact hn

/-- A gate `T` on the `a` blocks from block `j` acts on all punctures as one natural family in the
arc subalgebra of the `a * m` sites from site `j * m`. `module: ring-of-blocks.gate` -/
theorem exists_mem_arcSubalgebra_blockArc (Y Y' : C)
    [ExactPairing Y Y'] [IsStandard Y Y'] {m a b N : ℕ} [NeZero (N * m)] (h : a + b = N)
    (h' : a * m + b * m = N * m) (j : ℤ)
    (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a) :
    letI := tensorPowExactPairing Y Y' m
    ∃ S ∈ arcSubalgebra Y Y' h' ((j * m : ℤ) : ZMod (N * m)), ∀ (p : Puncture C)
      (f : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) N),
      block (S : PunctureSum C Y (N * m) →L[ℂ] _) p p (f ≫ (blockPowerIso Y m N).hom) =
        (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) h j T f ≫ (blockPowerIso Y m N).hom :
          RingSpace p.obj.obj p.dual Y (N * m)) := by
  let := tensorPowExactPairing Y Y' m
  let E := (blockPowerIso Y m a).inv ≫ T ≫ (blockPowerIso Y m a).hom
  obtain ⟨c, hc, hb⟩ := exists_norm_arcOp_le Y Y' h' (j * m) E
  let A (p : Puncture C) := ringOp p.dual (arcOp p.obj.obj Y Y' h' (j * m) E)
  let S : PunctureSum C Y (N * m) →L[ℂ] PunctureSum C Y (N * m) := lp.diagonal A hc hb
  have hS (p : Puncture C) : block S p p = A p := lp.operatorBlock_diagonal_same A hc hb p
  have hn : IsNaturalFamily S := by
    refine ⟨fun p q hpq ↦ lp.operatorBlock_diagonal_ne A hc hb hpq, fun p q φ f ↦ ?_⟩
    rw [hS, hS]
    exact arcOp_source φ.hom Y Y' h' (j * m) E f
  have hn' : IsNaturalFamily (star S) := by
    refine ⟨fun p q hpq ↦ ?_, fun p q φ f ↦ ?_⟩
    · rw [block_star, hn.1 q p hpq.symm, map_zero]
    · rw [block_star, block_star, hS, hS, adjoint_ringOp_arcOp, adjoint_ringOp_arcOp]
      exact arcOp_source φ.hom Y Y' h' (j * m) E† f
  refine ⟨⟨S, hn, hn'⟩, StarAlgebra.subset_adjoin ℂ _
    ⟨E, fun p ↦ (hS p).trans (congrArg (ringOp p.dual) ?_)⟩, fun p f ↦ ?_⟩
  · refine arcOp_eq_of_intCast_eq p.obj.obj p.obj.property p.dual Y Y' h' ?_ E
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · refine (congrArg (fun A ↦ A (f ≫ (blockPowerIso Y m N).hom)) (hS p)).trans ?_
    exact (arcOp_comp_blockPowerIso p.obj.obj p.obj.property Y Y' m h h' j T f).symm

/-- The diagonal blocks determine a natural family. -/
private theorem naturalFamily_ext {Y : C} {n : ℕ} {S T : naturalFamilyAlgebra C Y n}
    (h : ∀ p, block (S : PunctureSum C Y n →L[ℂ] _) p p =
      block (T : PunctureSum C Y n →L[ℂ] _) p p) : S = T := by
  refine Subtype.ext (lp.ext_operatorBlock fun p q ↦ ?_)
  by_cases hpq : p = q
  · subst q
    exact h p
  · exact (S.2.1.1 p q hpq).trans (T.2.1.1 p q hpq).symm

/-- A bounded operator that is unitarily equivalent to a surjective isometry is unitary. -/
private theorem adjoint_mul_self_of_conj {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (E : H ≃ₗᵢ[ℂ] K) (A : H → H) (hA : ∀ x y, ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hs : Function.Surjective A) (B : K →L[ℂ] K) (hB : ∀ x, B (E x) = E (A x)) :
    B.adjoint ∘L B = 1 ∧ B ∘L B.adjoint = 1 := by
  have h : B.adjoint ∘L B = 1 := by
    refine ContinuousLinearMap.ext fun k ↦ ext_inner_left ℂ fun l ↦ ?_
    obtain ⟨x, rfl⟩ := E.surjective k
    obtain ⟨y, rfl⟩ := E.surjective l
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hB, hB,
      E.inner_map_map, hA, one_apply_eq_self, E.inner_map_map]
  refine ⟨h, ContinuousLinearMap.ext fun k ↦ ?_⟩
  obtain ⟨x, rfl⟩ := E.surjective k
  obtain ⟨y, rfl⟩ := hs x
  rw [← hB]
  exact congrArg B (DFunLike.congr_fun h (E y))

/-- The arc operator of a unitary is an isometry of the ring space onto itself. -/
private theorem arcOp_unitary (p : Puncture C) (X X' : C) [ExactPairing X X'] [IsStandard X X']
    {a b m : ℕ} (h : a + b = m) (j : ℤ) (T : tensorPow X a ⟶ tensorPow X a)
    (h₁ : T ≫ T† = 𝟙 _) (h₂ : T† ≫ T = 𝟙 _) :
    (∀ f g, traceForm p.dual (arcOp p.obj.obj X X' h j T f) (arcOp p.obj.obj X X' h j T g) =
      traceForm p.dual f g) ∧ Function.Surjective (arcOp p.obj.obj X X' h j T) := by
  have hc (S S' : tensorPow X a ⟶ tensorPow X a) (hS : S ≫ S' = 𝟙 _)
      (f : p.obj.obj.1 ⟶ tensorPow X m) :
      arcOp p.obj.obj X X' h j S' (arcOp p.obj.obj X X' h j S f) = f := by
    rw [← LinearMap.comp_apply, ← arcOp_comp, hS, arcOp_id, LinearMap.id_apply]
  exact ⟨fun f g ↦ by rw [traceForm_arcOp p.obj.obj p.obj.property, hc T T† h₁],
    fun f ↦ ⟨_, hc T† T h₂ f⟩⟩

/-- A gate `T` on the `a` blocks from block `j` acts at all punctures as one natural family in the
arc subalgebra of the `a * m` sites from site `j * m`, which is unitary if `T` is. Complements
`module: ring-of-blocks.gate`. -/
theorem exists_unitary_blockArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m a b N : ℕ}
    [NeZero (N * m)] (h : a + b = N) (h' : a * m + b * m = N * m) (j : ℤ)
    (T : tensorPow (tensorPow Y m) a ⟶ tensorPow (tensorPow Y m) a) :
    letI := tensorPowExactPairing Y Y' m
    ∃ W ∈ arcSubalgebra Y Y' h' ((j * m : ℤ) : ZMod (N * m)),
      (T ≫ T† = 𝟙 _ → T† ≫ T = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y (N * m))) ∧
      ∀ (p : Puncture C) (f : p.obj.obj.1 ⟶ tensorPow (tensorPow Y m) N),
        block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p (f ≫ (blockPowerIso Y m N).hom) =
          (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) h j T f ≫ (blockPowerIso Y m N).hom :
            RingSpace p.obj.obj p.dual Y (N * m)) := by
  let := tensorPowExactPairing Y Y' m
  have := isStandard_tensorPowExactPairing Y Y' m
  obtain ⟨W, hW, hb⟩ := exists_mem_arcSubalgebra_blockArc Y Y' h h' j T
  refine ⟨W, hW, fun h₁ h₂ ↦ ?_, hb⟩
  have hu (p : Puncture C) : (block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p).adjoint ∘L
      block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p = 1 ∧
      block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p ∘L
      (block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p).adjoint = 1 := by
    obtain ⟨E, hE⟩ := exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y m N
    obtain ⟨hi, hs⟩ := arcOp_unitary p (tensorPow Y m) (dualPow Y' m) h j T h₁ h₂
    refine adjoint_mul_self_of_conj E (arcOp p.obj.obj (tensorPow Y m) (dualPow Y' m) h j T)
      hi hs _ fun f ↦ ?_
    exact (congrArg (block (W : PunctureSum C Y (N * m) →L[ℂ] _) p p) (hE f)).trans
      ((hb p f).trans (hE _).symm)
  rw [Unitary.mem_iff]
  refine ⟨naturalFamily_ext fun p ↦ ?_, naturalFamily_ext fun p ↦ ?_⟩
  · refine (block_mul (star W.1) W.1 p p W.2.1.1).trans ?_
    rw [block_star]
    exact (hu p).1.trans (block_one p).symm
  · refine (block_mul W.1 (star W.1) p p W.2.2.1).trans ?_
    rw [block_star]
    exact (hu p).2.trans (block_one p).symm

/-- An endomorphism `U` of the block `p` acts at all punctures as one natural family in the arc
subalgebra of the `s` sites of the block, which is unitary if `U` is. Complements
`module: ring-of-blocks.gate`. -/
theorem exists_unitary_cellArc (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {s c b m M : ℕ}
    [NeZero M] (hM : m * s = M) (h' : s + c = M) (hb : 1 + b = m)
    (U : tensorPow Y s ⟶ tensorPow Y s) (p : Fin m) :
    letI := tensorPowExactPairing Y Y' s
    ∃ W ∈ arcSubalgebra Y Y' h' ((p.val * s : ℕ) : ZMod M),
      (U ≫ U† = 𝟙 _ → U† ≫ U = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y M)) ∧
      ∀ (q : Puncture C) (f : q.obj.obj.1 ⟶ tensorPow (tensorPow Y s) m),
        block (W : PunctureSum C Y M →L[ℂ] _) q q
            ((f ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) =
          ((arcOp q.obj.obj (tensorPow Y s) (dualPow Y' s) hb p.val
            (U ▷ 𝟙_ C : tensorPow (tensorPow Y s) 1 ⟶ tensorPow (tensorPow Y s) 1) f ≫
              (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM]) :
                RingSpace q.obj.obj q.dual Y M) := by
  subst hM
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  have h₁ : 1 * s + b * s = m * s := by rw [← add_mul, hb]
  obtain ⟨W, hW, hu, ha⟩ := exists_unitary_blockArc Y Y' hb h₁ p.val (U ▷ 𝟙_ C)
  refine ⟨W, ?_, fun h₂ h₃ ↦ hu ?_ ?_, fun q f ↦ ?_⟩
  · have key {k l : ℕ} (hk : k = s) (hl : l = c) (e : k + l = m * s) {i i' : ZMod (m * s)}
        (hi : i = i') (hW : W ∈ arcSubalgebra Y Y' e i) : W ∈ arcSubalgebra Y Y' h' i' := by
      subst hk hl hi
      exact hW
    exact key (one_mul s) (by lia) h₁ (by push_cast; rfl) hW
  · refine (congrArg (U ▷ 𝟙_ C ≫ ·) (DaggerMonoidal.dagger_whiskerRight _ _)).trans ?_
    rw [← comp_whiskerRight, h₂, id_whiskerRight]
    rfl
  · refine (congrArg (· ≫ U ▷ 𝟙_ C) (DaggerMonoidal.dagger_whiskerRight _ _)).trans ?_
    rw [← comp_whiskerRight, h₃, id_whiskerRight]
    rfl
  · have key (g : q.obj.obj.1 ⟶ tensorPow Y (m * s)) : g ≫ eqToHom rfl = g := Category.comp_id g
    exact (congrArg (block (W : PunctureSum C Y (m * s) →L[ℂ] _) q q) (key _)).trans
      ((ha q f).trans (key _).symm)

/-! ### An example: a cup-cap on one of three blocks -/

-- Three blocks of two self-dual sites. The cup-cap on block `1` is the cup-cap on the sites `2, 3`
-- of the ring of six sites. It is not a scalar as soon as `Y ⊗ Y` has a second channel `g`.
example (z : Center C) (hz : z.2.IsUnitary) (Y W : C) [ExactPairing Y Y] [IsStandard Y Y]
    (g : Y ⊗ Y ⟶ W) (hg : g ≠ 0) (hη : η_ Y Y ≫ g = 0) (f : z.1 ⟶ tensorPow (tensorPow Y 2) 3) :
    letI := tensorPowExactPairing Y Y 2
    let E : Y ⊗ Y ⟶ Y ⊗ Y := (η_ Y Y)† ≫ η_ Y Y
    let T : tensorPow Y 2 ⟶ tensorPow Y 2 := Y ◁ (ρ_ Y).hom ≫ E ≫ Y ◁ (ρ_ Y).inv
    (∀ c : ℂ, E ≠ c • 𝟙 (Y ⊗ Y)) ∧
      arcOp z (tensorPow Y 2) (dualPow Y 2) (show 1 + 2 = 3 from rfl) 1 (T ▷ 𝟙_ C) f ≫
          (blockPowerIso Y 2 3).hom =
        arcOp z Y Y (show 2 + 4 = 6 from rfl) 2 T (f ≫ (blockPowerIso Y 2 3).hom) := by
  intro E T
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have h₁ : E ≫ g = 0 := by rw [Category.assoc, hη, Limits.comp_zero]
    rw [hc, Linear.smul_comp, Category.id_comp] at h₁
    obtain rfl := (smul_eq_zero.1 h₁).resolve_right hg
    have h₂ : η_ Y Y = 0 :=
      DaggerCategory.dagger_comp_eq_zero_iff.1 (hc.trans (zero_smul ℂ _))
    have h₃ : 𝟙 Y = 0 := by
      have := evaluation_coevaluation Y Y
      rw [h₂, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at this
      rw [← cancel_epi (λ_ Y).hom, ← cancel_mono (ρ_ Y).inv]
      simpa using this.symm
    refine hg ?_
    rw [← Category.id_comp g, ← id_whiskerRight, h₃, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp]
  · refine (arcOp_comp_blockPowerIso z hz Y Y 2 (show 1 + 2 = 3 from rfl) rfl 1 (T ▷ 𝟙_ C) f).trans
      (congrArg (arcOp z Y Y (show 2 + 4 = 6 from rfl) 2 · _) ?_)
    have e : (blockPowerIso Y 2 1).hom = (ρ_ (tensorPow Y 2)).hom :=
      ((Iso.inv_comp_eq _).1 (rightUnitor_inv_comp_blockPowerIso_one Y 2)).trans
        (Category.comp_id _)
    rw [Iso.inv_comp_eq]
    exact (congrArg (T ▷ 𝟙_ C ≫ ·) e).trans ((rightUnitor_naturality T).trans
      (congrArg (· ≫ T) e.symm))

end Center
end CategoryTheory

namespace CftAnyons

private theorem val_intCast_mul {N m : ℕ} [NeZero N] [NeZero (N * m)] (j : ℤ) :
    ((j * m : ℤ) : ZMod (N * m)).val = (j : ZMod N).val * m := by
  have hm : (0 : ℤ) < m := by
    exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (N * m)))
  apply Nat.cast_injective (R := ℤ)
  rw [ZMod.val_intCast, Nat.cast_mul, Nat.cast_mul, ZMod.val_intCast, mul_comm j,
    mul_comm (N : ℤ), Int.mul_emod_mul_of_pos _ _ hm, mul_comm]

/-- The open arc of `a * m` sites from site `j * m` is the open arc of `a` blocks from block `j`.
`module: ring-of-blocks.arcs` -/
theorem cellArc_mul {N a m : ℕ} [NeZero N] [NeZero (N * m)] (j : ℤ) (ha : 0 < a) (haN : a < N)
    (ham : 0 < a * m) (haNm : a * m < N * m) :
    cellArc (N * m) (a * m) ((j * m : ℤ) : ZMod (N * m)) ham haNm =
      cellArc N a (j : ZMod N) ha haN := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (NeZero.ne (N * m))
  apply ProperArc.ext
  rw [cellArc, cellArc, ProperArc.coe_ofTurnIoo, ProperArc.coe_ofTurnIoo, val_intCast_mul,
    ← add_mul]
  push_cast
  rw [mul_div_mul_right _ _ hm, mul_div_mul_right _ _ hm]

/-- A site lies on the arc of `a * m` sites from site `j * m` if and only if its block lies on the
arc of `a` blocks from block `j`. `module: ring-of-blocks.cells` -/
theorem mem_cyclicArc_mul_iff {N a m : ℕ} [NeZero N] [NeZero (N * m)] (j : ℤ) (i : ZMod (N * m)) :
    i ∈ cyclicArc (N * m) (a * m) ((j * m : ℤ) : ZMod (N * m)) ↔
      ((i.val / m : ℕ) : ZMod N) ∈ cyclicArc N a (j : ZMod N) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (N * m)))
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨v, hvlt, rfl⟩ : ∃ v < N * m, (v : ZMod (N * m)) = i :=
    ⟨i.val, i.val_lt, ZMod.natCast_zmod_val i⟩
  rw [ZMod.val_natCast_of_lt hvlt, mem_cyclicArc, mem_cyclicArc]
  constructor
  · rintro ⟨r, hr, e⟩
    refine ⟨r / m, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_⟩
    have e' : ((j * m + r : ℤ) : ZMod (N * m)) = ((v : ℤ) : ZMod (N * m)) := by
      simpa using e
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
    have hvm : ((v / m : ℕ) : ℤ) = j + (r / m : ℕ) + N * k := by
      push_cast at hk ⊢
      rw [show (v : ℤ) = r + (j + N * k) * m by linear_combination hk,
        Int.add_mul_ediv_right _ _ hm']
      ring
    rw [← Int.cast_natCast (v / m), hvm]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  · rintro ⟨q, hq, e⟩
    refine ⟨q * m + v % m, ?_, ?_⟩
    · calc q * m + v % m < q * m + m := by have := Nat.mod_lt v hm; lia
        _ = (q + 1) * m := by ring
        _ ≤ a * m := Nat.mul_le_mul_right m hq
    · have e' : ((j + q : ℤ) : ZMod N) = (((v / m : ℕ) : ℤ) : ZMod N) := by
        rw [Int.cast_add, Int.cast_natCast, Int.cast_natCast, e]
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
      have hvm : (v : ℤ) = j * m + ((q * m + v % m : ℕ) : ℤ) + (N * m : ℕ) * k := by
        have hd : ((v / m : ℕ) : ℤ) * m + (v % m : ℕ) = v := by
          exact_mod_cast Nat.div_add_mod' v m
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
        linear_combination -hd + (m : ℤ) * hk
      rw [← Int.cast_natCast v, hvm]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]

end CftAnyons
