/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.NaturalFamilyRules

/-! # Isotony, locality, and unitary gates for natural arc algebras -/

@[expose] public section

universe v u

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing CftAnyons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private def regroupEnd (Y : C) {a b k : ℕ} (h : a + b = k)
    (F : tensorPow Y a ⟶ tensorPow Y a) (G : tensorPow Y b ⟶ tensorPow Y b) :
    tensorPow Y k ⟶ tensorPow Y k :=
  (tensorPowIso Y h).inv ≫ (F ⊗ₘ G) ≫ (tensorPowIso Y h).hom

@[reassoc]
private theorem hom_comp_regroupEnd (Y : C) {a b k : ℕ} (h : a + b = k)
    (F : tensorPow Y a ⟶ tensorPow Y a) (G : tensorPow Y b ⟶ tensorPow Y b) :
    (tensorPowIso Y h).hom ≫ regroupEnd Y h F G =
      (F ⊗ₘ G) ≫ (tensorPowIso Y h).hom := by
  simp [regroupEnd]

private theorem regroupEnd_assoc (Y : C) {a b c p q k : ℕ}
    (hp : a + b = p) (hpc : p + c = k) (hq : b + c = q) (haq : a + q = k)
    (F : tensorPow Y a ⟶ tensorPow Y a) (G : tensorPow Y b ⟶ tensorPow Y b)
    (H : tensorPow Y c ⟶ tensorPow Y c) :
    regroupEnd Y hpc (regroupEnd Y hp F G) H =
      regroupEnd Y haq F (regroupEnd Y hq G H) := by
  have e := tensorPowIso_assoc Y hp hpc hq haq
  rw [← cancel_epi ((tensorPowIso Y hp).hom ▷ tensorPow Y c ≫ (tensorPowIso Y hpc).hom)]
  calc
    _ = ((F ⊗ₘ G) ⊗ₘ H) ≫
        (tensorPowIso Y hp).hom ▷ tensorPow Y c ≫ (tensorPowIso Y hpc).hom := by
      simp only [Category.assoc, hom_comp_regroupEnd, ← tensorHom_id]
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, hom_comp_regroupEnd,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = _ := by
      conv_rhs => rw [e]
      rw [e, associator_naturality_assoc]
      simp only [Category.assoc, hom_comp_regroupEnd, ← id_tensorHom]
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id,
        tensorHom_comp_tensorHom_assoc, Category.id_comp, hom_comp_regroupEnd]

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsUnitaryFusionCategory C]

private theorem arcOp_pad (Y Y' : C) [ExactPairing Y Y'] (p : Puncture C)
    {a b m n m' n' M : ℕ} (h : m + n = M) (h' : m' + n' = M)
    (hab : a + (m + b) = m') (j : ℤ) (B : tensorPow Y m ⟶ tensorPow Y m) :
    arcOp p.obj.obj Y Y' h ((a : ℤ) + j) B =
      arcOp p.obj.obj Y Y' h' j
        (regroupEnd Y hab (𝟙 _) (regroupEnd Y rfl B (𝟙 (tensorPow Y b)))) := by
  rw [arcOp_add_start]
  conv_rhs => rw [← zero_add j, arcOp_add_start]
  congr 2
  rw [arcOp_natCast _ _ _ h (p := b + n') (by omega), arcOp_zero_start]
  apply congrArg (Linear.rightComp ℂ p.obj.obj.1)
  have htotal : a + (m + (b + n')) = M := by omega
  have htail : (m + b) + n' = m + (b + n') := Nat.add_assoc ..
  have he : regroupEnd Y htotal (𝟙 _)
      (regroupEnd Y rfl B (𝟙 (tensorPow Y (b + n')))) =
        regroupEnd Y h' (regroupEnd Y hab (𝟙 _) (regroupEnd Y rfl B (𝟙 (tensorPow Y b))))
          (𝟙 _) := by
    rw [regroupEnd_assoc Y hab h' htail htotal, regroupEnd_assoc Y rfl htail rfl rfl]
    simp [regroupEnd]
  simpa only [regroupEnd, id_tensorHom, tensorHom_id] using he

private theorem arc_offset_of_subset {M m m' : ℕ} [NeZero M] {i j : ZMod M}
    (hm : 0 < m) (hm' : m' < M) (hij : cyclicArc M m i ⊆ cyclicArc M m' j) :
    ∃ a : ℕ, j + (a : ZMod M) = i ∧ a + m ≤ m' := by
  have hi : i ∈ cyclicArc M m i := mem_cyclicArc.mpr ⟨0, hm, by simp⟩
  obtain ⟨a, ha, hi⟩ := mem_cyclicArc.mp (hij hi)
  refine ⟨a, hi, ?_⟩
  by_contra! h
  have hend : j + (m' : ZMod M) ∈ cyclicArc M m i := by
    refine mem_cyclicArc.mpr ⟨m' - a, by omega, ?_⟩
    rw [← hi, add_assoc, ← Nat.cast_add, show a + (m' - a) = m' by omega]
  obtain ⟨r, hr, he⟩ := mem_cyclicArc.mp (hij hend)
  have hc := congrArg ZMod.val (add_left_cancel he)
  rw [ZMod.val_natCast_of_lt (hr.trans hm'), ZMod.val_natCast_of_lt hm'] at hc
  omega

/-- Inclusion into a proper arc induces inclusion of the associated algebras.
`module: natural-arc-algebra.mono` -/
theorem arcSubalgebra_mono (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m n m' n' M : ℕ} [NeZero M] (h : m + n = M) (h' : m' + n' = M)
    (i j : ZMod M) (hm' : m' < M) (hij : cyclicArc M m i ⊆ cyclicArc M m' j) :
    arcSubalgebra Y Y' h i ≤ arcSubalgebra Y Y' h' j := by
  intro T hT
  obtain ⟨B, hB⟩ := (mem_arcSubalgebra_iff Y Y' h i T).mp hT
  apply (mem_arcSubalgebra_iff Y Y' h' j T).mpr
  obtain rfl | hm := m.eq_zero_or_pos
  · refine ⟨unitScalar B • 𝟙 _, fun p ↦ ?_⟩
    rw [hB]
    have hscalar : B = unitScalar B • 𝟙 (tensorPow Y 0) := (unitScalar_smul_id B).symm
    conv_lhs => rw [hscalar]
    rw [arcOp_smul, arcOp_smul, arcOp_id, arcOp_id]
  obtain ⟨a, ha, ham⟩ := arc_offset_of_subset hm hm' hij
  let b := m' - (a + m)
  have hab : a + (m + b) = m' := by omega
  refine ⟨regroupEnd Y hab (𝟙 _) (regroupEnd Y rfl B (𝟙 (tensorPow Y b))), fun p ↦ ?_⟩
  have hcast : ((i.val : ℤ) : ZMod M) = ((a : ℤ) + (j.val : ℤ) : ℤ) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm, ha]
  rw [hB, arcOp_eq_of_intCast_eq p.obj.obj p.obj.property p.dual Y Y' h hcast,
    arcOp_pad Y Y' p h h' hab]

/-- The natural families supported on disjoint arcs commute.
`module: natural-arc-algebra.commute` -/
theorem commute_of_mem_arcSubalgebra (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m n m' n' M : ℕ} [NeZero M] (h : m + n = M) (h' : m' + n' = M)
    (i j : ZMod M) (hij : Disjoint (cyclicArc M m i) (cyclicArc M m' j))
    (S : naturalFamilyAlgebra C Y M) (hS : S ∈ arcSubalgebra Y Y' h i)
    (T : naturalFamilyAlgebra C Y M) (hT : T ∈ arcSubalgebra Y Y' h' j) : Commute S T := by
  obtain ⟨B, hB⟩ := (mem_arcSubalgebra_iff Y Y' h i S).mp hS
  obtain ⟨D, hD⟩ := (mem_arcSubalgebra_iff Y Y' h' j T).mp hT
  apply Subtype.ext
  apply lp.ext_operatorBlock
  intro p q
  let S₀ := (S : PunctureSum C Y M →L[ℂ] PunctureSum C Y M)
  let T₀ := (T : PunctureSum C Y M →L[ℂ] PunctureSum C Y M)
  change block (S₀ * T₀) p q = block (T₀ * S₀) p q
  rw [block_mul _ _ _ _ T.property.1.1, block_mul _ _ _ _ S.property.1.1]
  by_cases hpq : p = q
  · subst q
    rw [hB, hD]
    have hc := commute_arcOp p.obj.obj p.obj.property p.dual Y Y' h h' i.val j.val B D
      (by simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hij)
    exact congrArg (ringOp p.dual) hc.eq
  · rw [S.property.1.1 p q hpq, T.property.1.1 p q hpq,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]

/-- A unitary gate enlarges arc support by at most its width minus one on each side.
`module: natural-arc-algebra.gate` -/
theorem unitary_conj_mem_arcSubalgebra (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {g ng m nm m' n' M : ℕ} [NeZero M] (hg : g + ng = M) (hm : m + nm = M)
    (h' : m' + n' = M) (j i : ZMod M) (hg₁ : 1 ≤ g)
    (hlen : m' = m + 2 * (g - 1)) (hproper : m' < M)
    (W : naturalFamilyAlgebra C Y M) (hW : W ∈ arcSubalgebra Y Y' hg j)
    (hU : W ∈ unitary (naturalFamilyAlgebra C Y M))
    (A : naturalFamilyAlgebra C Y M) (hA : A ∈ arcSubalgebra Y Y' hm i) :
    W * A * star W ∈ arcSubalgebra Y Y' h' (i - ((g - 1 : ℕ) : ZMod M)) := by
  let d := g - 1
  let k := i - (d : ZMod M)
  have hIK : cyclicArc M m i ⊆ cyclicArc M m' k := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_cyclicArc.mp hx
    refine mem_cyclicArc.mpr ⟨d + r, by omega, ?_⟩
    dsimp [k]
    rw [Nat.cast_add]
    ring
  have hAK := arcSubalgebra_mono Y Y' hm h' i k hproper hIK hA
  by_cases hd : Disjoint (cyclicArc M g j) (cyclicArc M m i)
  · rw [(commute_of_mem_arcSubalgebra Y Y' hg hm j i hd W hW A hA).eq,
      mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]
    exact hAK
  · obtain ⟨x, hxJ, hxI⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨s, hs, hsx⟩ := mem_cyclicArc.mp hxJ
    obtain ⟨r, hr, hrx⟩ := mem_cyclicArc.mp hxI
    have hJK : cyclicArc M g j ⊆ cyclicArc M m' k := by
      intro y hy
      obtain ⟨u, hu, rfl⟩ := mem_cyclicArc.mp hy
      refine mem_cyclicArc.mpr ⟨d + r - s + u, by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_sub (show s ≤ d + r by omega), Nat.cast_add]
      dsimp [k]
      have hj : j = i + (r : ZMod M) - (s : ZMod M) :=
        eq_sub_of_add_eq (hsx.trans hrx.symm)
      rw [hj]
      ring
    have hWK := arcSubalgebra_mono Y Y' hg h' j k hproper hJK hW
    exact mul_mem (mul_mem hWK hAK) (star_mem hWK)

end CategoryTheory.Center
