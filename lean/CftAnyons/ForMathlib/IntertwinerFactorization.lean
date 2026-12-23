/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.InnerProductFamily
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Absolute values of intertwiners, and a regularising operator for a family of them

Let `T` be an operator on `K` and `T'` one on `L`. An operator `B : K → L` intertwines them if
`B T = T' B`.

## Main results

* `ContinuousLinearMap.exists_inner_apply_eq_of_intertwines`: for an intertwiner `B` of the pairs
  `(T, T')` and `(T†, T'†)` the vectors `B z` and `|B| z` have the same expectation values.
* `ContinuousLinearMap.exists_apply_eq_of_comp_adjoint_eq`: if `p p† = q²` and `q`
  is self-adjoint, then the range of `p` lies in the range of `q`.
* `ContinuousLinearMap.exists_regularizer`: if `(Cᵢ e)ᵢ` is square summable, then `e = Q z` for an
  operator `Q` with `‖Cᵢ Q‖ ≤ 1` for all `i`, which commutes with everything that the `Cᵢ`
  intertwine.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The vector `B z` has the expectation values of the vector `|B| z`, for every pair of operators
that `B` intertwines together with their adjoints. -/
theorem exists_inner_apply_eq_of_intertwines (B : K →L[ℂ] L) (z : K) :
    ∃ x : K, ∀ (T : K →L[ℂ] K) (T' : L →L[ℂ] L), B ∘L T = T' ∘L B →
      B ∘L T.adjoint = T'.adjoint ∘L B → ⟪x, T x⟫_ℂ = ⟪B z, T' (B z)⟫_ℂ := by
  have h0 : 0 ≤ B.adjoint ∘L B := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self B)
  let A := CFC.sqrt (B.adjoint ∘L B)
  have hA : A * A = B.adjoint ∘L B := CFC.sqrt_mul_sqrt_self _ h0
  have hAs : A.adjoint = A := (CFC.sqrt_nonneg (B.adjoint ∘L B)).isSelfAdjoint
  refine ⟨A z, fun T T' h h' ↦ ?_⟩
  have h'' : T ∘L B.adjoint = B.adjoint ∘L T' := by
    simpa [adjoint_comp] using congrArg adjoint h'
  have hc : Commute (B.adjoint ∘L B) T := by
    change (B.adjoint ∘L B) ∘L T = T ∘L (B.adjoint ∘L B)
    rw [comp_assoc, h, ← comp_assoc, ← h'', comp_assoc]
  have hAT : A * T = T * A := hc.cfcₙ_nnreal _
  have h1 (x : K) : A (T x) = T (A x) := DFunLike.congr_fun hAT x
  have h2 (x : K) : A (A x) = B.adjoint (B x) := DFunLike.congr_fun hA x
  calc ⟪A z, T (A z)⟫_ℂ = ⟪z, A (A (T z))⟫_ℂ := by rw [← h1, ← adjoint_inner_right A, hAs]
    _ = ⟪B z, B (T z)⟫_ℂ := by rw [h2, adjoint_inner_right]
    _ = _ := by rw [← comp_apply B T, h, comp_apply]

/-- If `p p† = q²` and `q` is self-adjoint, then every value of `p` is a value of `q`. -/
theorem exists_apply_eq_of_comp_adjoint_eq {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] {p : G →L[ℂ] K} {q : K →L[ℂ] K}
    (hq : q.adjoint = q) (h : p ∘L p.adjoint = q ∘L q) (g : G) : ∃ z, q z = p g := by
  let R : Submodule ℂ K := (LinearMap.range q.toLinearMap).topologicalClosure
  let v (x : K) : R := ⟨q x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
  have hv : Dense (Submodule.span ℂ (Set.range v) : Set R) := by
    intro y
    rw [closure_subtype]
    refine closure_mono ?_ y.2
    rintro _ ⟨x, rfl⟩
    exact ⟨v x, Submodule.subset_span ⟨x, rfl⟩, rfl⟩
  have : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨f, hf⟩ := exists_linearIsometry_of_inner_eq (𝕜 := ℂ) v (fun x ↦ p.adjoint x) hv
    fun x y ↦ by
      change _ = ⟪q x, q y⟫_ℂ
      rw [adjoint_inner_left, ← comp_apply p, h, comp_apply, ← adjoint_inner_left, hq]
  refine ⟨(f.toContinuousLinearMap.adjoint g : R), ext_inner_left ℂ fun x ↦ ?_⟩
  rw [← adjoint_inner_left q, hq, ← adjoint_inner_left p, ← hf x]
  exact adjoint_inner_right f.toContinuousLinearMap (v x) g

private theorem norm_comp_adjoint_self {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (D : G →L[ℂ] L) :
    ‖D ∘L D.adjoint‖ = ‖D‖ * ‖D‖ := by
  have h := norm_adjoint_comp_self D.adjoint
  rwa [adjoint_adjoint, LinearIsometryEquiv.norm_map] at h

variable {ι : Type*}

/-- The graph of a family of operators, as a closed subspace of the sum of `K` and the square
summable families in `L`. -/
private def familyGraph (C : ι → K →L[ℂ] L) :
    Submodule ℂ (WithLp 2 (K × lp (fun _ : ι ↦ L) 2)) where
  carrier := {w | ∀ i, C i w.fst = w.snd i}
  add_mem' hv hw i := by simp [hv i, hw i]
  zero_mem' i := by simp
  smul_mem' c w hw i := by simp [hw i]

omit [CompleteSpace K] [CompleteSpace L] in
private theorem isClosed_familyGraph (C : ι → K →L[ℂ] L) :
    IsClosed (familyGraph C : Set (WithLp 2 (K × lp (fun _ : ι ↦ L) 2))) := by
  have : (familyGraph C : Set (WithLp 2 (K × lp (fun _ : ι ↦ L) 2))) =
      ⋂ i, {w | C i w.fst = w.snd i} := by
    ext; simp only [Set.mem_iInter]; rfl
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_eq
    ((C i).continuous.comp (WithLp.fstL 2 ℂ K (lp (fun _ : ι ↦ L) 2)).continuous)
    ((lp.evalCLM ℂ (fun _ : ι ↦ L) 2 i).continuous.comp
      (WithLp.sndL 2 ℂ K (lp (fun _ : ι ↦ L) 2)).continuous)

/-- Let `(Cᵢ e)ᵢ` be square summable. Then `e = Q z` for an operator `Q` such that every `Cᵢ Q` is a
contraction, and `Q` commutes with every operator that the family intertwines together with its
adjoint. -/
theorem exists_regularizer (C : ι → K →L[ℂ] L) (e : K) (he : Memℓp (fun i ↦ C i e) 2) :
    ∃ (Q : K →L[ℂ] K) (z : K), Q z = e ∧ (∀ i, ‖C i ∘L Q‖ ≤ 1) ∧
      ∀ (T : K →L[ℂ] K) (T' : L →L[ℂ] L), (∀ i, C i ∘L T = T' ∘L C i) →
        (∀ i, C i ∘L T.adjoint = T'.adjoint ∘L C i) → Q ∘L T = T ∘L Q := by
  have : CompleteSpace (familyGraph C) := (isClosed_familyGraph C).completeSpace_coe
  let p : familyGraph C →L[ℂ] K :=
    (WithLp.fstL 2 ℂ K (lp (fun _ : ι ↦ L) 2)) ∘L (familyGraph C).subtypeL
  have h0 : 0 ≤ p ∘L p.adjoint := nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint p)
  let Q := CFC.sqrt (p ∘L p.adjoint)
  have hQ : p ∘L p.adjoint = Q ∘L Q := (CFC.sqrt_mul_sqrt_self _ h0).symm
  have hQs : Q.adjoint = Q := (CFC.sqrt_nonneg (p ∘L p.adjoint)).isSelfAdjoint
  obtain ⟨z, hz⟩ := exists_apply_eq_of_comp_adjoint_eq hQs hQ
    ⟨WithLp.toLp 2 (e, ⟨fun i ↦ C i e, he⟩), fun i ↦ rfl⟩
  refine ⟨Q, z, hz, fun i ↦ ?_, fun T T' h h' ↦ ?_⟩
  · have hp : ‖C i ∘L p‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [one_mul]
      calc ‖C i w.1.fst‖ = ‖w.1.snd i‖ := by rw [w.2 i]
        _ ≤ ‖w.1.snd‖ := lp.norm_apply_le_norm (by simp) _ _
        _ ≤ ‖w.1‖ := WithLp.norm_snd_le ..
    have hs : (C i ∘L Q) ∘L (C i ∘L Q).adjoint = (C i ∘L p) ∘L (C i ∘L p).adjoint := by
      simp only [adjoint_comp, hQs, comp_assoc]
      rw [← comp_assoc Q Q, ← hQ, comp_assoc]
    have hn := (norm_comp_adjoint_self (C i ∘L Q)).symm.trans
      ((congrArg norm hs).trans (norm_comp_adjoint_self (C i ∘L p)))
    exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp hn).trans_le hp
  · -- the action of a pair of intertwined operators on the graph
    have hmem (S : L →L[ℂ] L) (y : lp (fun _ : ι ↦ L) 2) : Memℓp (fun i ↦ S (y i)) 2 := by
      have hy := (lp.memℓp y).summable (by simp)
      refine memℓp_gen (.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
        (hy.mul_left (‖S‖ ^ (2 : ℝ≥0∞).toReal)))
      rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (S.le_opNorm _) (by simp)
    let act (T : K →L[ℂ] K) (T' : L →L[ℂ] L) (h : ∀ i, C i ∘L T = T' ∘L C i)
        (w : familyGraph C) : familyGraph C :=
      ⟨WithLp.toLp 2 (T w.1.fst, ⟨fun i ↦ T' (w.1.snd i), hmem T' _⟩), fun i ↦ by
        change C i (T w.1.fst) = T' (w.1.snd i)
        rw [← w.2 i]
        exact DFunLike.congr_fun (h i) _⟩
    have hact (v w : familyGraph C) : ⟪act T T' h v, w⟫_ℂ =
        ⟪v, act T.adjoint T'.adjoint h' w⟫_ℂ := by
      simp only [Submodule.coe_inner, WithLp.prod_inner_apply, lp.inner_eq_tsum]
      congr 1
      · exact (adjoint_inner_right T _ _).symm
      · exact tsum_congr fun i ↦ (adjoint_inner_right T' _ _).symm
    have hpT (x : K) : p.adjoint (T x) = act T T' h (p.adjoint x) := by
      refine ext_inner_right ℂ fun w ↦ ?_
      rw [hact, adjoint_inner_left, adjoint_inner_left, ← adjoint_inner_right]
      rfl
    have hc : Commute (p ∘L p.adjoint) T := by
      ext x
      change p (p.adjoint (T x)) = T (p (p.adjoint x))
      rw [hpT]
      rfl
    exact hc.cfcₙ_nnreal _

end ContinuousLinearMap
