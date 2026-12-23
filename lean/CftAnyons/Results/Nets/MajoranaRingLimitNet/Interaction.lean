/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalInteraction
public import CftAnyons.Defs.MajoranaRing
public import Mathlib.Topology.Instances.AddCircle.Defs
import CftAnyons.Results.Fermion.EvenAlgebraRules
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRing

/-!
# The critical Majorana ring as a local interaction on the circle

The site `x` of the ring with `n = 4 r` sites sits at the point `x / n` of the circle of
circumference one, and the term of `x` is supported at `x / n` and `(x + 1) / n`. The last term
crosses the seam, where `γ_n = -γ_0`.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

/-- The next site after `x`, read in `0, …, 4 r - 1`: another site at the point `(x + 1) / (4 r)`,
whose vector is that of `x + 1` up to the sign of the seam. -/
private theorem exists_next_site {r x : ℕ} (hx : x < 4 * r) :
    ∃ y < 4 * r, x ≠ y ∧
      (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ)) = ((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∧
      (majoranaSite r (x + 1) = majoranaSite r y ∨
        majoranaSite r (x + 1) = -majoranaSite r y) := by
  obtain h | h := Nat.lt_or_ge (x + 1) (4 * r)
  · exact ⟨x + 1, h, by omega, by push_cast; rfl, .inl rfl⟩
  · have e : x + 1 = 0 + 4 * r := by omega
    have hr : (r : ℝ) ≠ 0 := by
      have : r ≠ 0 := by omega
      exact_mod_cast this
    refine ⟨0, by omega, by omega, ?_, .inr (by rw [e, majoranaSite_add (by omega)])⟩
    have e' : (x : ℝ) + 1 = 4 * r := by exact_mod_cast e.trans (zero_add _)
    rw [e', div_self (by positivity), Nat.cast_zero, zero_div, AddCircle.coe_period,
      QuotientAddGroup.mk_zero]

variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

private theorem adjoint_comp_one_comp (j : K →ₗᵢ[ℂ] F) :
    adjoint j.toContinuousLinearMap ∘L (1 : F →L[ℂ] F) ∘L j.toContinuousLinearMap = 1 := by
  rw [one_def, id_comp, j.adjoint_comp_self, one_def]

/-- The compression of the operator of a bond is a combination of the identity and a generator of
the even algebra. -/
private theorem bond_eq (j : K →ₗᵢ[ℂ] F) (a : ℂ) (A : F →L[ℂ] F) :
    adjoint j.toContinuousLinearMap ∘L (a • (1 + Complex.I • A)) ∘L j.toContinuousLinearMap =
      a • (1 + Complex.I •
        (adjoint j.toContinuousLinearMap ∘L A ∘L j.toContinuousLinearMap)) := by
  rw [smul_comp, comp_smul, add_comp, comp_add, adjoint_comp_one_comp, smul_comp, comp_smul]

/-- `i γ_x γ_{x+1}` is self-adjoint, also across the seam. -/
private theorem isSelfAdjoint_bond (hc : IsFockRep c Ω) {x : ℕ} (hx : x < 4 * r) :
    IsSelfAdjoint (Complex.I • (c (majoranaSite r x) * c (majoranaSite r (x + 1)))) := by
  obtain ⟨y, hy, hxy, -, h⟩ := exists_next_site hx
  have h0 : (⟪majoranaSite r x, majoranaSite r (x + 1)⟫_ℂ).re = 0 := by
    obtain h | h := h <;> simp [h, inner_neg_right, re_inner_majoranaSite hx hy, hxy]
  have ha := hc.anticomm (majoranaSite r x) (majoranaSite r (x + 1))
  rw [h0, mul_zero, Complex.ofReal_zero, zero_smul] at ha
  rw [IsSelfAdjoint, star_smul, star_mul, (hc.isSelfAdjoint _).star_eq,
    (hc.isSelfAdjoint _).star_eq, eq_neg_of_add_eq_zero_right ha, Complex.star_def, Complex.conj_I,
    neg_smul_neg]

/-- **The critical Majorana ring as a local interaction on the circle.** The algebra of a set of
points is the even algebra of the sites in it, and the term of the site `x` is the compression of
`-(r / 2π) (1 + i γ_x γ_{x+1})` with the support `{x / n, (x + 1) / n}`, `n = 4 r`. The successor
`x + 1` is taken in `ℕ`, so the last term carries the sign of the seam. The sum of the terms minus
`r / π` times the lowest energy of the ring is the generator of the ring. The hypothesis `0 < r` is
not needed: for `r = 0` there are no sites. `module: majorana-ring-limit-net.interaction` -/
theorem exists_majoranaRingInteraction {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {r : ℕ} (_hr : 0 < r)
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : K →ₗᵢ[ℂ] F}
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ Φ : LocalInteraction (AddCircle (1 : ℝ)) K (Fin (4 * r)),
      (∀ S, Φ.alg S = (evenAlgebra c j {f | ∃ x < 4 * r,
        ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧ f = majoranaSite r x}).toStarSubalgebra) ∧
      (∀ x, Φ.supp x = {((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
        (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))}) ∧
      (∀ x : Fin (4 * r), Φ.term x = adjoint j.toContinuousLinearMap ∘L
        ((-(r / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
          (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap) ∧
      Φ.hamiltonian Set.univ - ((r / Real.pi * majoranaRingGroundEnergy (4 * r) : ℝ) : ℂ) • 1 =
        majoranaRingGenerator r c j := by
  let Φ : LocalInteraction (AddCircle (1 : ℝ)) K (Fin (4 * r)) :=
    { alg := ⟨fun S ↦ (evenAlgebra c j {f | ∃ x < 4 * r,
          ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧ f = majoranaSite r x}).toStarSubalgebra,
        fun S S' h ↦ evenAlgebra_mono hc j fun f ⟨x, hx, hxS, hf⟩ ↦
          subset_closure (Submodule.subset_span ⟨x, hx, h hxS, hf⟩)⟩
      commute := fun S S' h ↦ evenAlgebra_commute hc (hj.apply_mem_range hc) <| by
        rintro _ ⟨x, hx, hxS, rfl⟩ _ ⟨y, hy, hyS, rfl⟩
        rw [re_inner_majoranaSite hx hy, ite_eq_right]
        rintro rfl
        exact Set.disjoint_left.1 h hxS hyS
      supp := fun x ↦ {((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
        (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))}
      term := fun x ↦ adjoint j.toContinuousLinearMap ∘L
        ((-(r / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
          (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap
      term_mem := fun x ↦ by
        rw [bond_eq]
        refine SMulMemClass.smul_mem _ (add_mem (one_mem _) (SMulMemClass.smul_mem _ ?_))
        obtain ⟨y, hy, -, hp, h⟩ := exists_next_site x.2
        have hgen := generator_mem_evenAlgebra c j (V := {f | ∃ z < 4 * r,
            ((z / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∈
              ({((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
                (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) ∧
              f = majoranaSite r z})
          ⟨x, x.2, .inl rfl, rfl⟩ ⟨y, hy, .inr hp.symm, rfl⟩
        obtain h | h := h
        · rw [h]
          exact hgen
        · rw [h, map_neg, mul_neg, neg_comp, comp_neg]
          exact neg_mem hgen
      isSelfAdjoint_term := fun x ↦ by
        refine IsSelfAdjoint.adjoint_conj (.smul ?_ (.add (.one _) (isSelfAdjoint_bond hc x.2))) _
        simp [isSelfAdjoint_iff] }
  refine ⟨Φ, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hsum : Φ.hamiltonian Set.univ = ∑ x : Fin (4 * r), Φ.term x := by
    simp [LocalInteraction.hamiltonian]
  have hbond : Φ.hamiltonian Set.univ = adjoint j.toContinuousLinearMap ∘L
      ((-(r / (2 * Real.pi)) : ℂ) • ∑ x ∈ Finset.range (4 * r), (1 + Complex.I •
        (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap := by
    rw [hsum, Finset.smul_sum, finsetSum_comp, comp_finsetSum, ← Fin.sum_univ_eq_sum_range
      (fun x ↦ adjoint j.toContinuousLinearMap ∘L ((-(r / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
        (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap)]
  rw [hbond, majoranaRingGenerator, majoranaRingHamiltonian, smul_sub, sub_comp, comp_sub,
    smul_smul, smul_smul, smul_comp _ (1 : F →L[ℂ] F), comp_smul, adjoint_comp_one_comp]
  congr 4
  · ring
  · push_cast
    rfl

end CftAnyons
