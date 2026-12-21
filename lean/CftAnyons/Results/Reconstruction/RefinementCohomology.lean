/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DeformationComplex
public import CftAnyons.Defs.PunctureOffDiagonal
public import CftAnyons.Defs.RefinementTower
public import CftAnyons.Results.Reconstruction.MassFunctional
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Degree-two cohomology of a refinement tower

Module `refinement-cohomology`. The mass functionals on a tower send coboundaries into the
span of the vector of size differences. Rank-one cocycles realise arbitrary mass values.
Passing to the quotient by that span gives the lower bound on the rank of the cohomology.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace
open Cardinal ContinuousLinearMap Module

namespace CftAnyons

local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- On an exact tower, the mass functional of a coboundary equals the size difference times
the common derivative of the splitting.

`module: refinement-cohomology.coboundary` -/
theorem RefinementTower.massFunctional_d1 {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (hE : ∀ l, T.defect l = 0)
    (ξp ξm : ∀ k, K k) (bp bm : Fin (L + 1) → ℝ)
    (hbp : ∀ k, T.gen k (ξp k) = (bp k : ℂ) • ξp k)
    (hbm : ∀ k, T.gen k (ξm k) = (bm k : ℂ) • ξm k)
    (hξp : ∀ k, ‖ξp k‖ = 1) (hξm : ∀ k, ‖ξm k‖ = 1)
    (tp tm : Fin L → ℂ) (htp : ∀ l, ‖tp l‖ = 1) (htm : ∀ l, ‖tm l‖ = 1)
    (hVp : ∀ l, T.emb l (ξp l.castSucc) = tp l • ξp l.succ)
    (hVm : ∀ l, T.emb l (ξm l.castSucc) = tm l • ξm l.succ)
    (N : Fin (L + 1) → ℝ) (dμ : U → ℝ)
    (hd : ∀ k u, RCLike.re ⟪ξm k, T.response k u (ξm k)⟫_ℂ -
      RCLike.re ⟪ξp k, T.response k u (ξp k)⟫_ℂ = N k * dμ u)
    (c : U × (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) (l : Fin L) :
    RCLike.re ((⟪ξm l.succ, T.emb l (ξm l.castSucc)⟫_ℂ)⁻¹ *
        ⟪ξm l.succ, (T.d1 c).1 l (ξm l.castSucc)⟫_ℂ) -
      RCLike.re ((⟪ξp l.succ, T.emb l (ξp l.castSucc)⟫_ℂ)⁻¹ *
        ⟪ξp l.succ, (T.d1 c).1 l (ξp l.castSucc)⟫_ℂ) =
      (N l.succ - N l.castSucc) * dμ c.1 := by
  have hintertwine := sub_eq_zero.mp (hE l)
  have hmass := mass_functional_response_of_exact
    (T.gen l.castSucc) (T.gen l.succ) (T.isSelfAdjoint_gen l.succ)
    (T.emb l) (T.adjoint_emb_comp_emb l) hintertwine
    (bp l.castSucc) (bm l.castSucc) (ξp l.castSucc) (ξm l.castSucc) (ξp l.succ) (ξm l.succ)
    (hbp l.castSucc) (hbm l.castSucc) (tp l) (tm l) (htp l) (htm l) (hVp l) (hVm l)
    (hξp l.succ) (hξm l.succ) (T.response l.castSucc c.1) (T.response l.succ c.1) (c.2 l)
  simp only [RefinementTower.d1, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hmass, sub_mul]
  linarith only [hd l.succ c.1, hd l.castSucc c.1]

/-- Rank-one maps in a common puncture block give cocycles with prescribed mass values.

`module: refinement-cohomology.cocycle` -/
theorem RefinementTower.rankOne_mem_ker_d2 {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (ξp ξm : ∀ k, K k)
    (hξm : ∀ k, ‖ξm k‖ = 1) (tm : Fin L → ℂ) (htm : ∀ l, ‖tm l‖ = 1)
    (hVm : ∀ l, T.emb l (ξm l.castSucc) = tm l • ξm l.succ)
    (hort : ∀ k, ⟪ξm k, ξp k⟫_ℂ = 0) (τ : ι) (hτ : ∀ k, T.proj k τ (ξm k) = ξm k)
    (r : Fin L → ℝ) :
    ((fun l ↦ (((r l : ℂ) * tm l) • InnerProductSpace.rankOne ℂ (ξm l.succ) (ξm l.castSucc)),
      0, 0) : (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ) ×
      (∀ l : Fin L, K l.castSucc →L[ℂ] K l.castSucc) ×
      (∀ l : Fin L, K l.castSucc →L[ℂ] K l.succ)) ∈ T.cochains2 ⊓ LinearMap.ker T.d2 ∧
      ∀ l, RCLike.re ((⟪ξm l.succ, T.emb l (ξm l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξm l.succ, (((r l : ℂ) * tm l) • InnerProductSpace.rankOne ℂ (ξm l.succ)
            (ξm l.castSucc)) (ξm l.castSucc)⟫_ℂ) -
        RCLike.re ((⟪ξp l.succ, T.emb l (ξp l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξp l.succ, (((r l : ℂ) * tm l) • InnerProductSpace.rankOne ℂ (ξm l.succ)
            (ξm l.castSucc)) (ξp l.castSucc)⟫_ℂ) = r l := by
  classical
  let X (l : Fin L) := ((r l : ℂ) * tm l) • InnerProductSpace.rankOne ℂ (ξm l.succ) (ξm l.castSucc)
  have hprescribed (l : Fin L) := mass_functional_rankOne (T.emb l) (T.adjoint_emb_comp_emb l)
    (ξp l.castSucc) (ξm l.castSucc) (ξp l.succ) (ξm l.succ)
    (tm l) (htm l) (hVm l) (hξm l.succ) (hort l.castSucc) (r l)
  have hoff (l : Fin L) : punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) (X l) = 0 := by
    have hblock (i : ι) :
        T.proj l.succ i ∘L X l ∘L T.proj l.castSucc i =
          ((r l : ℂ) * tm l) • InnerProductSpace.rankOne ℂ
            (T.proj l.succ i (ξm l.succ)) (T.proj l.castSucc i (ξm l.castSucc)) := by
      simp only [X, comp_smul, smul_comp, InnerProductSpace.rankOne_comp,
        (T.isSelfAdjoint_proj l.castSucc i).adjoint_eq, InnerProductSpace.comp_rankOne]
    rw [punctureOffDiagonal, Finset.sum_eq_single τ]
    · rw [hblock, hτ l.succ, hτ l.castSucc, sub_self]
    · intro i _ hi
      have hzero : T.proj l.succ i (ξm l.succ) = 0 := by
        rw [← hτ l.succ, ← comp_apply, T.proj_comp_proj_of_ne l.succ i τ hi, zero_apply]
      rw [hblock, hzero]
      simp
    · simp
  refine ⟨⟨?_, ?_⟩, fun l ↦ (hprescribed l).2⟩
  · change ∀ l : Fin L, IsSelfAdjoint (0 : K l.castSucc →L[ℂ] K l.castSucc) ∧
      punctureOffDiagonal (T.proj l.castSucc) (T.proj l.succ) 0 = 0
    intro l
    simp [punctureOffDiagonal]
  · change T.d2 (X, 0, 0) = 0
    refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
    · simpa [RefinementTower.d2, X] using (hprescribed l).1
    · simpa [RefinementTower.d2] using hoff l

/-- For an exact tower with matched bottoms, degree-two cohomology has rank at least the
length of the tower minus one.

`module: refinement-cohomology.rank` -/
theorem RefinementTower.le_rank_cohomology_add_one {L : ℕ} {K : Fin (L + 1) → Type*}
    [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
    [∀ k, FiniteDimensional ℂ (K k)] {ι : Type*} [Fintype ι] {U B : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup B] [Module ℝ B]
    (T : RefinementTower L K ι U B) (hE : ∀ l, T.defect l = 0)
    (ξp ξm : ∀ k, K k) (bp bm : Fin (L + 1) → ℝ)
    (hbp : ∀ k, T.gen k (ξp k) = (bp k : ℂ) • ξp k)
    (hbm : ∀ k, T.gen k (ξm k) = (bm k : ℂ) • ξm k)
    (hξp : ∀ k, ‖ξp k‖ = 1) (hξm : ∀ k, ‖ξm k‖ = 1)
    (tp tm : Fin L → ℂ) (htp : ∀ l, ‖tp l‖ = 1) (htm : ∀ l, ‖tm l‖ = 1)
    (hVp : ∀ l, T.emb l (ξp l.castSucc) = tp l • ξp l.succ)
    (hVm : ∀ l, T.emb l (ξm l.castSucc) = tm l • ξm l.succ)
    (N : Fin (L + 1) → ℝ) (dμ : U → ℝ)
    (hd : ∀ k u, RCLike.re ⟪ξm k, T.response k u (ξm k)⟫_ℂ -
      RCLike.re ⟪ξp k, T.response k u (ξp k)⟫_ℂ = N k * dμ u)
    (hort : ∀ k, ⟪ξm k, ξp k⟫_ℂ = 0) (τ : ι) (hτ : ∀ k, T.proj k τ (ξm k) = ξm k) :
    (L : Cardinal) ≤ Module.rank ℝ (↥(T.cochains2 ⊓ LinearMap.ker T.d2) ⧸
      (LinearMap.range T.d1).comap (T.cochains2 ⊓ LinearMap.ker T.d2).subtype) + 1 := by
  let Z := T.cochains2 ⊓ LinearMap.ker T.d2
  let boundaries := (LinearMap.range T.d1).comap Z.subtype
  let Λ : Z →ₗ[ℝ] (Fin L → ℝ) :=
    { toFun := fun z l ↦
        RCLike.re ((⟪ξm l.succ, T.emb l (ξm l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξm l.succ, z.val.1 l (ξm l.castSucc)⟫_ℂ) -
        RCLike.re ((⟪ξp l.succ, T.emb l (ξp l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξp l.succ, z.val.1 l (ξp l.castSucc)⟫_ℂ)
      map_add' := by
        intro x y
        funext l
        simp only [Submodule.coe_add, Prod.fst_add, Pi.add_apply, add_apply, inner_add_right,
          mul_add, map_add, add_sub_add_comm]
      map_smul' := by
        intro a z
        funext l
        simp only [Submodule.coe_smul, Prod.smul_fst, Pi.smul_apply, smul_apply,
          inner_smul_right_eq_smul, mul_smul_comm, RCLike.smul_re, RingHom.id_apply,
          smul_eq_mul, mul_sub] }
  have hΛ : Function.Surjective Λ := by
    intro r
    obtain ⟨hz, hmass⟩ := T.rankOne_mem_ker_d2 ξp ξm hξm tm htm hVm hort τ hτ r
    exact ⟨⟨_, hz⟩, funext hmass⟩
  let w (l : Fin L) := N l.succ - N l.castSucc
  let S := Submodule.span ℝ ({w} : Set (Fin L → ℝ))
  have hboundaries : boundaries ≤ LinearMap.ker (S.mkQ.comp Λ) := by
    intro z hz
    change z.val ∈ LinearMap.range T.d1 at hz
    obtain ⟨c, hc⟩ := hz
    have hmass : Λ z = dμ c.1 • w := by
      funext l
      change RCLike.re ((⟪ξm l.succ, T.emb l (ξm l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξm l.succ, z.val.1 l (ξm l.castSucc)⟫_ℂ) -
        RCLike.re ((⟪ξp l.succ, T.emb l (ξp l.castSucc)⟫_ℂ)⁻¹ *
          ⟪ξp l.succ, z.val.1 l (ξp l.castSucc)⟫_ℂ) = dμ c.1 * w l
      rw [← hc, mul_comm (dμ c.1)]
      exact T.massFunctional_d1 hE ξp ξm bp bm hbp hbm hξp hξm tp tm htp htm hVp hVm N dμ hd c l
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hmass, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact S.smul_mem _ (Submodule.mem_span_singleton_self w)
  let f := boundaries.liftQ (S.mkQ.comp Λ) hboundaries
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, hz⟩ := S.mkQ_surjective.comp hΛ y
    exact ⟨boundaries.mkQ z, hz⟩
  have hrank : lift (Module.rank ℝ ((Fin L → ℝ) ⧸ S)) ≤ Module.rank ℝ (Z ⧸ boundaries) := by
    simpa only [lift_uzero] using LinearMap.lift_rank_le_of_surjective f hf
  have hline : Module.rank ℝ S ≤ 1 := by
    simpa [S] using (rank_span_le (R := ℝ) ({w} : Set (Fin L → ℝ)))
  have hdim : Module.rank ℝ ((Fin L → ℝ) ⧸ S) + Module.rank ℝ S = (L : Cardinal) :=
    S.rank_quotient_add_rank.trans (rank_fin_fun (R := ℝ) L)
  calc
    (L : Cardinal) = lift (Module.rank ℝ ((Fin L → ℝ) ⧸ S) + Module.rank ℝ S) := by
      rw [hdim, lift_natCast]
    _ = lift (Module.rank ℝ ((Fin L → ℝ) ⧸ S)) + lift (Module.rank ℝ S) := lift_add _ _
    _ ≤ Module.rank ℝ (Z ⧸ boundaries) + 1 :=
      add_le_add hrank (by simpa only [lift_one] using lift_le.mpr hline)

end CftAnyons
