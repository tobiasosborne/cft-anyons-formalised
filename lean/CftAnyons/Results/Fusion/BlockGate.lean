/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.UnitWord
public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Fusion.RingOfBlocks
public import CftAnyons.Results.Fusion.SphericalTrace

/-!
# Gates on a run of groups as natural families

Module `block-gate`. A ring of `m * s` sites is a ring of `m` groups of `s` sites. An endomorphism
`T` of `a` groups and an integer start `j` give one natural family in the subalgebra of the run of
`a * s` sites from `j * s`, also through the seam. It is unitary if `T` is, because the arc operator
of a unitary is unitary at every puncture and the diagonal blocks determine a natural family. At the
unit puncture it acts on words of maps from the unit, letter by letter.

## Main results

* `CategoryTheory.Center.exists_blockGate`: a gate on `a` groups acts on words by its matrix.
* `CategoryTheory.Center.exists_singleGate`: a gate on one group acts on arbitrary words.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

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

/-- An endomorphism of `a` groups gives a natural family in the subalgebra of its run. It is unitary
if the endomorphism is, and it acts on the ring of groups as the arc operator. -/
private theorem exists_groupGate (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {s a b m : ℕ}
    [NeZero (m * s)] (h : a + b = m) (h' : a * s + b * s = m * s) (j : ℤ)
    (T : tensorPow (tensorPow Y s) a ⟶ tensorPow (tensorPow Y s) a) :
    letI := tensorPowExactPairing Y Y' s
    ∃ W ∈ arcSubalgebra Y Y' h' ((j * s : ℤ) : ZMod (m * s)),
      (T ≫ T† = 𝟙 _ → T† ≫ T = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y (m * s))) ∧
      ∀ f : 𝟙_ C ⟶ tensorPow (tensorPow Y s) m,
        neutralProjection Y (m * s) W (f ≫ (blockPowerIso Y s m).hom) =
          (arcOp (𝟙_ (Center C)) (tensorPow Y s) (dualPow Y' s) h j T f ≫
            (blockPowerIso Y s m).hom : 𝟙_ C ⟶ tensorPow Y (m * s)) := by
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  obtain ⟨W, hW, hb⟩ := exists_mem_arcSubalgebra_blockArc Y Y' h h' j T
  refine ⟨W, hW, fun h₁ h₂ ↦ ?_, fun f ↦ hb .unit f⟩
  have hu (p : Puncture C) : (block (W : PunctureSum C Y (m * s) →L[ℂ] _) p p).adjoint ∘L
      block (W : PunctureSum C Y (m * s) →L[ℂ] _) p p = 1 ∧
      block (W : PunctureSum C Y (m * s) →L[ℂ] _) p p ∘L
      (block (W : PunctureSum C Y (m * s) →L[ℂ] _) p p).adjoint = 1 := by
    obtain ⟨E, hE⟩ := exists_blockPower_linearIsometryEquiv p.obj.obj p.dual Y s m
    obtain ⟨hi, hs⟩ := arcOp_unitary p (tensorPow Y s) (dualPow Y' s) h j T h₁ h₂
    refine adjoint_mul_self_of_conj E (arcOp p.obj.obj (tensorPow Y s) (dualPow Y' s) h j T)
      hi hs _ fun f ↦ ?_
    exact (congrArg (block (W : PunctureSum C Y (m * s) →L[ℂ] _) p p) (hE f)).trans
      ((hb p f).trans (hE _).symm)
  rw [Unitary.mem_iff]
  refine ⟨naturalFamily_ext fun p ↦ ?_, naturalFamily_ext fun p ↦ ?_⟩
  · refine (block_mul (star W.1) W.1 p p W.2.1.1).trans ?_
    rw [block_star]
    exact (hu p).1.trans (block_one p).symm
  · refine (block_mul W.1 (star W.1) p p W.2.2.1).trans ?_
    rw [block_star]
    exact (hu p).2.trans (block_one p).symm

/-- Every `T` on `a` groups gives a natural family in the subalgebra of the run of `a` groups from
`j`, also through the seam. On words it acts by the matrix of `T`. It is unitary if `T` is.
`module: block-gate.run` -/
theorem exists_blockGate {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {ι : Type*} [Fintype ι]
    {s a b m M : ℕ} [NeZero M] (h : a + b = m) (hM : m * s = M) (h' : a * s + b * s = M) (j : ℤ)
    (v : ι → (𝟙_ C ⟶ tensorPow Y s))
    (T : tensorPow (tensorPow Y s) a ⟶ tensorPow (tensorPow Y s) a)
    (τ : (Fin a → ι) → (Fin a → ι) → ℂ)
    (hτ : ∀ u, unitWord v a u ≫ T = ∑ u', τ u u' • unitWord v a u') :
    ∃ W ∈ arcSubalgebra Y Y' h' ((j * s : ℤ) : ZMod M),
      (T ≫ T† = 𝟙 _ → T† ≫ T = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y M)) ∧
      ∀ (u : Fin a → ι) (r : Fin b → ι),
        neutralProjection Y M W ((unitWord v m (Fin.append u r ∘ Fin.cast h.symm ∘
            ⇑(finRotate m ^ (-j))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) =
          (∑ u', τ u u' • ((unitWord v m (Fin.append u' r ∘ Fin.cast h.symm ∘
            ⇑(finRotate m ^ (-j))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) :
              𝟙_ C ⟶ tensorPow Y M) := by
  subst hM
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  obtain ⟨W, hW, hu, ha⟩ := exists_groupGate Y Y' h h' j T
  refine ⟨W, hW, hu, fun u r ↦ ?_⟩
  let w (u : Fin a → ι) : 𝟙_ C ⟶ tensorPow (tensorPow Y s) m :=
    unitWord v m (Fin.append u r ∘ Fin.cast h.symm ∘ ⇑(finRotate m ^ (-j)))
  have e : arcOp (𝟙_ (Center C)) (tensorPow Y s) (dualPow Y' s) h j T (w u) =
      ∑ u', τ u u' • w u' := by
    have e := arcOp_comp_unitWord (𝟙_ (Center C)) (Puncture.unit (C := C)).obj.property
      (tensorPow Y s) (dualPow Y' s) v h T τ hτ j (𝟙 (𝟙_ C)) u r
    have hw (f : 𝟙_ C ⟶ tensorPow (tensorPow Y s) m) : 𝟙 (𝟙_ C) ≫ f = f := Category.id_comp f
    exact (congrArg _ (hw _).symm).trans (e.trans (Finset.sum_congr rfl fun u' _ ↦
      congrArg (τ u u' • ·) (hw _)))
  have key (q : 𝟙_ C ⟶ tensorPow Y (m * s)) : q ≫ eqToHom rfl = q := Category.comp_id q
  refine (congrArg (neutralProjection Y (m * s) W) (key _)).trans ((ha (w u)).trans ?_)
  refine (congrArg (· ≫ (blockPowerIso Y s m).hom) e).trans ?_
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun u' _ ↦ ?_)
  exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (τ u u' • ·) (key _).symm)

/-- The arc operator of one cell acts on a word of arbitrary maps at that cell. -/
private theorem arcOp_single_comp_unitWord (z : Center C) (X X' : C)
    [ExactPairing X X'] {b m : ℕ} (hb : 1 + b = m) (U : X ⟶ X) (p : Fin m)
    (f : z.1 ⟶ 𝟙_ C) (h : Fin m → (𝟙_ C ⟶ X)) :
    arcOp z X X' hb p.val (U ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) (f ≫ unitWord id m h) =
      f ≫ unitWord id m (Function.update h p (h p ≫ U)) := by
  have hp := p.isLt
  obtain ⟨q, hq⟩ : ∃ q, p.val + (1 + q) = m := ⟨m - 1 - p.val, by lia⟩
  let x (i : Fin p.val) := h ⟨i, by lia⟩
  let y (i : Fin q) := h ⟨p.val + (1 + i), by lia⟩
  have hw (c : 𝟙_ C ⟶ X) : Function.update h p c =
      Fin.append x (Fin.append (fun _ : Fin 1 ↦ c) y) ∘ Fin.cast hq.symm := by
    funext i
    obtain ⟨i, rfl⟩ : ∃ i', i = Fin.cast hq i' := ⟨Fin.cast hq.symm i, by simp⟩
    rw [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [Fin.append_left, Function.update_of_ne (Fin.ne_of_val_ne (by simp; lia))]
      rfl
    · rw [Fin.append_right]
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
      · rw [Fin.append_left]
        have e : Fin.cast hq (Fin.natAdd p.val (Fin.castAdd q i)) = p := Fin.ext (by simp)
        rw [e, Function.update_self]
      · rw [Fin.append_right, Function.update_of_ne (Fin.ne_of_val_ne (by simp))]
        rfl
  let L (c : 𝟙_ C ⟶ X) : 𝟙_ C ⟶ tensorPow X 1 := c ≫ (ρ_ X).inv
  have hv (c : 𝟙_ C ⟶ X) : unitWord id m (Function.update h p c) =
      (λ_ (𝟙_ C)).inv ≫ (unitWord id p.val x ⊗ₘ ((λ_ (𝟙_ C)).inv ≫
        (L c ⊗ₘ unitWord id q y) ≫ (tensorPowIso X rfl).hom)) ≫
          (tensorPowIso X hq).hom := by
    have e := unitWord_append id (rfl : 1 + q = 1 + q) (fun _ ↦ c) y
    rw [unitWord_one] at e
    rw [hw, ← unitWord_append id hq]
    exact congrArg (fun k ↦ (λ_ (𝟙_ C)).inv ≫ (unitWord id p.val x ⊗ₘ k) ≫ (tensorPowIso X hq).hom)
      e.symm
  have hU : L (h p) ≫ (U ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1) = L (h p ≫ U) := by
    change (h p ≫ (ρ_ X).inv) ≫ U ▷ 𝟙_ C = (h p ≫ U) ≫ (ρ_ X).inv
    simp
  conv_lhs => rw [← Function.update_eq_self p h]
  refine (DFunLike.congr_fun (arcOp_natCast z X X' hb hq
    (U ▷ 𝟙_ C : tensorPow X 1 ⟶ tensorPow X 1)) _).trans ?_
  rw [hv, hv, ← hU]
  have key {A B D E F : C} (g : 𝟙_ C ⟶ A) (c : 𝟙_ C ⟶ B) (d : 𝟙_ C ⟶ D) (R : B ⊗ D ≅ E)
      (S : A ⊗ E ≅ F) (V : B ⟶ B) :
      (f ≫ (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (c ⊗ₘ d) ≫ R.hom)) ≫ S.hom) ≫
        S.inv ≫ A ◁ (R.inv ≫ V ▷ D ≫ R.hom) ≫ S.hom =
      f ≫ (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (c ≫ V ⊗ₘ d) ≫ R.hom)) ≫ S.hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_whiskerLeft_assoc,
      tensorHom_comp_whiskerRight_assoc]
  exact key _ _ _ _ _ _

/-- An operator on one group acts on arbitrary words by composition at that group.
`module: block-gate.single` -/
theorem exists_singleGate {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {s c m M : ℕ} [NeZero M]
    (hM : m * s = M) (h' : s + c = M) (U : tensorPow Y s ⟶ tensorPow Y s) (p : Fin m) :
    ∃ W ∈ arcSubalgebra Y Y' h' ((p.val * s : ℕ) : ZMod M),
      (U ≫ U† = 𝟙 _ → U† ≫ U = 𝟙 _ → W ∈ unitary (naturalFamilyAlgebra C Y M)) ∧
      ∀ h : Fin m → (𝟙_ C ⟶ tensorPow Y s),
        neutralProjection Y M W
            ((unitWord id m h ≫ (blockPowerIso Y s m).hom) ≫ eqToHom (by rw [hM])) =
          ((unitWord id m (Function.update h p (h p ≫ U)) ≫ (blockPowerIso Y s m).hom) ≫
            eqToHom (by rw [hM]) : 𝟙_ C ⟶ tensorPow Y M) := by
  subst hM
  let := tensorPowExactPairing Y Y' s
  have := isStandard_tensorPowExactPairing Y Y' s
  obtain ⟨b, hb⟩ : ∃ b, 1 + b = m := ⟨m - 1, by have := p.isLt; lia⟩
  have h₁ : 1 * s + b * s = m * s := by rw [← add_mul, hb]
  obtain ⟨W, hW, hu, ha⟩ := exists_groupGate Y Y' hb h₁ p.val (U ▷ 𝟙_ C)
  refine ⟨W, ?_, fun h₂ h₃ ↦ hu ?_ ?_, fun h ↦ ?_⟩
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
  · have e := arcOp_single_comp_unitWord (𝟙_ (Center C))
      (tensorPow Y s) (dualPow Y' s) hb U p (𝟙 (𝟙_ C)) h
    have hw (f : 𝟙_ C ⟶ tensorPow (tensorPow Y s) m) : 𝟙 (𝟙_ C) ≫ f = f := Category.id_comp f
    have key (q : 𝟙_ C ⟶ tensorPow Y (m * s)) : q ≫ eqToHom rfl = q := Category.comp_id q
    refine (congrArg (neutralProjection Y (m * s) W) (key _)).trans ((ha _).trans ?_)
    refine Eq.trans ?_ (key _).symm
    exact congrArg (· ≫ (blockPowerIso Y s m).hom)
      ((congrArg _ (hw _).symm).trans (e.trans (hw _)))

end CategoryTheory.Center
