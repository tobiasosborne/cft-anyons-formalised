/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import CftAnyons.ForMathlib.KaplanskyDensity.SelfAdjoint
import CftAnyons.ForMathlib.SeqMemTendsto
import CftAnyons.ForMathlib.StrongConvergenceSpan
import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Limits of operators along a sequence of isometries

Let `V r : K r → H` be isometries with `V r (V r)† → 1` strongly. An operator `P` on `H` has
approximants in the *-algebras `E r` of operators on `K r` if there are `X r ∈ E r` and operators
`Q r → P` in norm on `H` with `V r X r = Q r V r` and `V r (X r)† = (Q r)† V r`. The operators with
approximants form a *-algebra. By Kaplansky's density theorem every operator `T` of its bicommutant
is a strong limit of `V r A r (V r)†` with `A r ∈ E r` and `‖A r‖ ≤ 2 ‖T‖`, together with the
adjoints. Conversely a weak limit of bounded operators that commute with the approximants of `P`
commutes with `P`.
-/

@[expose] public section

open ContinuousLinearMap Filter TopologicalSpace
open scoped InnerProductSpace Topology

namespace LinearIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : ℕ → Type*} [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
  [∀ r, CompleteSpace (K r)]

/-- The adjoint of an isometry is a left inverse. -/
private theorem adjoint_apply_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →ₗᵢ[ℂ] H) (y : K) : adjoint V.toContinuousLinearMap (V y) = y :=
  DFunLike.congr_fun (V.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp V.norm_map) y

private theorem norm_adjoint_apply_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →ₗᵢ[ℂ] H) (ξ : H) : ‖adjoint V.toContinuousLinearMap ξ‖ ≤ ‖ξ‖ := by
  refine ((adjoint V.toContinuousLinearMap).le_opNorm ξ).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) V.norm_toContinuousLinearMap_le

variable {V : ∀ r, K r →ₗᵢ[ℂ] H}

/-- If `ξ` is a limit of vectors in the ranges of the isometries `V r`, then `V r (V r)† ξ`
converges to `ξ`. -/
theorem tendsto_apply_adjoint_of_tendsto {ξ : H} {y : ∀ r, K r}
    (h : Tendsto (fun r ↦ V r (y r)) atTop (𝓝 ξ)) :
    Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ) := by
  have h₀ : Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap (ξ - V r (y r)))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r ↦ ‖ξ - V r (y r)‖) (fun r ↦ ?_) ?_
    · rw [(V r).norm_map]
      exact norm_adjoint_apply_le _ _
    · simpa using (h.const_sub ξ).norm
  simpa only [map_sub, adjoint_apply_self, sub_add_cancel, zero_add] using h₀.add h

/-- If the operators `Q r` on `H` converge in norm and extend the operators `X r`, then the
operators `V r X r (V r)†` converge strongly to the same limit. -/
theorem tendsto_apply_of_intertwine
    (hV : ∀ ξ, Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ))
    {X : ∀ r, K r →L[ℂ] K r} {Q : ℕ → H →L[ℂ] H} {P : H →L[ℂ] H}
    (hX : ∀ r y, V r (X r y) = Q r (V r y)) (hQ : Tendsto Q atTop (𝓝 P)) (ξ : H) :
    Tendsto (fun r ↦ V r (X r (adjoint (V r).toContinuousLinearMap ξ))) atTop (𝓝 (P ξ)) := by
  simpa only [hX, Function.comp_def] using
    ((isBoundedBilinearMap_apply (𝕜 := ℂ)).continuous.tendsto (P, ξ)).comp
      (hQ.prodMk_nhds (hV ξ))

/-! ### The algebra of the operators with approximants -/

/-- `X` and `Q` are approximants of `P` in the algebras `E r`. -/
private structure IsApproximant (V : ∀ r, K r →ₗᵢ[ℂ] H) (E : ∀ r, StarSubalgebra ℂ (K r →L[ℂ] K r))
    (P : H →L[ℂ] H) (X : ∀ r, K r →L[ℂ] K r) (Q : ℕ → H →L[ℂ] H) : Prop where
  mem : ∀ r, X r ∈ E r
  apply_eq : ∀ r y, V r (X r y) = Q r (V r y)
  star_apply_eq : ∀ r y, V r (star (X r) y) = star (Q r) (V r y)
  tendsto : Tendsto Q atTop (𝓝 P)

section approximants

variable {E : ∀ r, StarSubalgebra ℂ (K r →L[ℂ] K r)} {P P' : H →L[ℂ] H}
  {X X' : ∀ r, K r →L[ℂ] K r} {Q Q' : ℕ → H →L[ℂ] H}

private theorem IsApproximant.conj (h : IsApproximant V E P X Q) :
    IsApproximant V E (star P) (fun r ↦ star (X r)) fun r ↦ star (Q r) where
  mem r := star_mem (h.mem r)
  apply_eq := h.star_apply_eq
  star_apply_eq := by simpa only [star_star] using h.apply_eq
  tendsto := h.tendsto.star

private theorem IsApproximant.add (h : IsApproximant V E P X Q) (h' : IsApproximant V E P' X' Q') :
    IsApproximant V E (P + P') (fun r ↦ X r + X' r) fun r ↦ Q r + Q' r where
  mem r := add_mem (h.mem r) (h'.mem r)
  apply_eq r y := by simp [h.apply_eq, h'.apply_eq]
  star_apply_eq r y := by simp [h.star_apply_eq, h'.star_apply_eq]
  tendsto := h.tendsto.add h'.tendsto

private theorem IsApproximant.mul (h : IsApproximant V E P X Q) (h' : IsApproximant V E P' X' Q') :
    IsApproximant V E (P * P') (fun r ↦ X r * X' r) fun r ↦ Q r * Q' r where
  mem r := mul_mem (h.mem r) (h'.mem r)
  apply_eq r y := by simp [h.apply_eq, h'.apply_eq]
  star_apply_eq r y := by simp [h.star_apply_eq, h'.star_apply_eq]
  tendsto := h.tendsto.mul h'.tendsto

private theorem IsApproximant.smul (h : IsApproximant V E P X Q) (z : ℂ) :
    IsApproximant V E (z • P) (fun r ↦ z • X r) fun r ↦ z • Q r where
  mem r := (E r).smul_mem (h.mem r) z
  apply_eq r y := by simp [h.apply_eq]
  star_apply_eq r y := by simp [h.star_apply_eq]
  tendsto := h.tendsto.const_smul z

variable (V E) in
private theorem isApproximant_one : IsApproximant V E 1 (fun _ ↦ 1) fun _ ↦ 1 where
  mem r := one_mem (E r)
  apply_eq r y := by simp
  star_apply_eq r y := by simp
  tendsto := tendsto_const_nhds

/-- An approximant is bounded by the operator that extends it. -/
private theorem IsApproximant.norm_le (h : IsApproximant V E P X Q) (r : ℕ) : ‖X r‖ ≤ ‖Q r‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
    rw [← (V r).norm_map, h.apply_eq, ← (V r).norm_map y]
    exact (Q r).le_opNorm _

/-- A self-adjoint operator with approximants has self-adjoint ones. -/
private theorem IsApproximant.symmetrise (h : IsApproximant V E P X Q) (hP : IsSelfAdjoint P) :
    IsApproximant V E P (fun r ↦ (2⁻¹ : ℂ) • (X r + star (X r)))
      fun r ↦ (2⁻¹ : ℂ) • (Q r + star (Q r)) := by
  convert (h.add h.conj).smul 2⁻¹
  rw [hP.star_eq, ← two_smul ℂ P, inv_smul_smul₀ two_ne_zero]

variable (V E) in
/-- The *-algebra of the operators with approximants. -/
private def approximable : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {P | ∃ X Q, IsApproximant V E P X Q}
  mul_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ ⟨_, _, h.mul h'⟩
  add_mem' := fun ⟨_, _, h⟩ ⟨_, _, h'⟩ ↦ ⟨_, _, h.add h'⟩
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, _, (isApproximant_one V E).smul z⟩
  star_mem' := fun ⟨_, _, h⟩ ↦ ⟨_, _, h.conj⟩

end approximants

private theorem isSelfAdjoint_half_smul_add_star {A : Type*} [AddCommGroup A] [StarAddMonoid A]
    [Module ℂ A] [StarModule ℂ A] (a : A) : IsSelfAdjoint ((2⁻¹ : ℂ) • (a + star a)) :=
  .smul (by simp [isSelfAdjoint_iff]) (.add_star_self a)

/-- A self-adjoint contraction in the closure of a *-algebra is a limit of self-adjoint members of
norm less than one. -/
private theorem mem_closure_selfAdjoint_norm_lt_one (D : StarSubalgebra ℂ (H →L[ℂ] H))
    {B : H →L[ℂ] H} (hB : B ∈ closure (D : Set (H →L[ℂ] H))) (hsa : IsSelfAdjoint B)
    (h₁ : ‖B‖ ≤ 1) : B ∈ closure {P | P ∈ D ∧ IsSelfAdjoint P ∧ ‖P‖ < 1} := by
  have hB' : B ∈ closure {P | P ∈ D ∧ IsSelfAdjoint P} := by
    have hcont : Continuous fun P : H →L[ℂ] H ↦ (2⁻¹ : ℂ) • (P + star P) := by fun_prop
    have h := map_mem_closure hcont hB (t := {P | P ∈ D ∧ IsSelfAdjoint P}) fun P hP ↦
      ⟨D.smul_mem (add_mem hP (star_mem hP)) _, isSelfAdjoint_half_smul_add_star P⟩
    rwa [hsa.star_eq, ← two_smul ℂ B, inv_smul_smul₀ two_ne_zero] at h
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨P, ⟨hP, hPsa⟩, hPB⟩ := Metric.mem_closure_iff.1 hB' (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hPB
  have hpos : 0 < 1 + ε / 2 := by positivity
  have hnorm : ‖P‖ < 1 + ε / 2 := by
    have := norm_sub_norm_le P B
    rw [norm_sub_rev] at this
    linarith
  have hs : ‖(((1 + ε / 2)⁻¹ : ℝ) : ℂ)‖ = (1 + ε / 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨(((1 + ε / 2)⁻¹ : ℝ) : ℂ) • P, ⟨D.smul_mem hP _, .smul (by simp [isSelfAdjoint_iff]) hPsa,
    ?_⟩, ?_⟩
  · rw [norm_smul, hs, inv_mul_lt_one₀ hpos]
    exact hnorm
  · have hsub : P - (((1 + ε / 2)⁻¹ : ℝ) : ℂ) • P = ((ε / 2 * (1 + ε / 2)⁻¹ : ℝ) : ℂ) • P := by
      have h : ε / 2 * (1 + ε / 2)⁻¹ = 1 - (1 + ε / 2)⁻¹ := by field_simp; ring
      rw [h, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    have hle : ‖P - (((1 + ε / 2)⁻¹ : ℝ) : ℂ) • P‖ ≤ ε / 2 := by
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
      exact mul_le_of_le_one_right (by positivity) ((inv_mul_le_one₀ hpos).2 hnorm.le)
    rw [dist_eq_norm]
    linarith [norm_sub_le_norm_sub_add_norm_sub B P ((((1 + ε / 2)⁻¹ : ℝ) : ℂ) • P)]

/-- A self-adjoint contraction in the bicommutant of the operators with approximants is a strong
limit of self-adjoint contractions. -/
private theorem exists_selfAdjoint_seq [SeparableSpace H]
    (hV : ∀ ξ, Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ))
    (E : ∀ r, StarSubalgebra ℂ (K r →L[ℂ] K r)) {T : H →L[ℂ] H}
    (hT : T ∈ Set.centralizer (Set.centralizer (approximable V E : Set (H →L[ℂ] H))))
    (hsa : IsSelfAdjoint T) (h₁ : ‖T‖ ≤ 1) :
    ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ E r) ∧ (∀ r, IsSelfAdjoint (A r)) ∧ (∀ r, ‖A r‖ ≤ 1) ∧
      ∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop
        (𝓝 (T ξ)) := by
  -- Read off an operator on a dense sequence of vectors.
  let ζ : ℕ → H := denseSeq H
  let S (r : ℕ) : Set (ℕ → H) := (fun A i ↦ V r (A (adjoint (V r).toContinuousLinearMap (ζ i)))) ''
    {A : K r →L[ℂ] K r | A ∈ E r ∧ IsSelfAdjoint A ∧ ‖A‖ ≤ 1}
  have hS (r : ℕ) : (S r).Nonempty :=
    ⟨_, 0, ⟨zero_mem _, .zero _, by simp⟩, rfl⟩
  let L : Set (ℕ → H) := {x | ∃ g : ℕ → ℕ → H, (∀ r, g r ∈ S r) ∧ Tendsto g atTop (𝓝 x)}
  have hL : IsClosed L := isClosed_setOf_exists_seq_mem_tendsto hS
  have hread : Continuous fun (B : H →L[ℂ] H) (i : ℕ) ↦ B (ζ i) := by fun_prop
  have hDL : ∀ P ∈ {P | P ∈ approximable V E ∧ IsSelfAdjoint P ∧ ‖P‖ < 1},
      (fun i ↦ P (ζ i)) ∈ L := by
    rintro P ⟨⟨X, Q, h⟩, hP, hP₁⟩
    have h' := h.symmetrise hP
    refine (exists_seq_mem_tendsto_iff hS).2 fun U hU ↦ ?_
    have hlim : Tendsto (fun r i ↦ V r ((2⁻¹ : ℂ) • (X r + star (X r)) <|
        adjoint (V r).toContinuousLinearMap (ζ i))) atTop (𝓝 fun i ↦ P (ζ i)) :=
      tendsto_pi_nhds.2 fun i ↦ tendsto_apply_of_intertwine hV h'.apply_eq h'.tendsto (ζ i)
    filter_upwards [hlim.eventually_mem hU, h'.tendsto.norm.eventually_lt_const hP₁] with r hr hr₁
    exact ⟨_, ⟨_, ⟨h'.mem r, isSelfAdjoint_half_smul_add_star _, (h'.norm_le r).trans hr₁.le⟩, rfl⟩,
      hr⟩
  -- Kaplansky: `T` is on finitely many vectors close to contractions in the closed algebra.
  have hTL : (fun i ↦ T (ζ i)) ∈ L := by
    have hcomm : T ∈ Set.centralizer (Set.centralizer
        ((approximable V E).topologicalClosure : Set (H →L[ℂ] H))) :=
      Set.centralizer_subset (Set.centralizer_subset
        (StarSubalgebra.le_topologicalClosure _)) hT
    choose B hB hBsa hB₁ hBT using fun n : ℕ ↦
      CftAnyons.StarSubalgebra.exists_norm_le_one_forall_norm_sub_lt
        (approximable V E).topologicalClosure (StarSubalgebra.isClosed_topologicalClosure _) T
        hcomm hsa h₁ (fun i : Fin n ↦ ζ i) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
    refine hL.mem_of_tendsto (b := atTop) (f := fun n i ↦ B n (ζ i)) (tendsto_pi_nhds.2 fun i ↦ ?_)
      (.of_forall fun n ↦ ?_)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop i] with n hn
      rw [norm_sub_rev]
      exact (hBT n ⟨i, hn⟩).le
    · rw [← hL.closure_eq]
      exact map_mem_closure hread (mem_closure_selfAdjoint_norm_lt_one _ (hB n) (hBsa n) (hB₁ n))
        hDL
  obtain ⟨g, hg, hgT⟩ := hTL
  choose A hA hAg using hg
  refine ⟨A, fun r ↦ (hA r).1, fun r ↦ (hA r).2.1, fun r ↦ (hA r).2.2, ?_⟩
  refine tendsto_apply_of_bounded_of_dense_span (s := Set.range ζ) (C := 1 + 1)
    (T := fun r ↦ (V r).toContinuousLinearMap ∘L A r ∘L adjoint (V r).toContinuousLinearMap)
    ((denseRange_denseSeq H).mono Submodule.subset_span) (by norm_num) (.of_forall fun r ↦ ?_) ?_
  · refine (norm_sub_le _ _).trans (add_le_add (opNorm_le_bound _ zero_le_one fun ξ ↦ ?_) h₁)
    rw [comp_apply, comp_apply, LinearIsometry.coe_toContinuousLinearMap, (V r).norm_map]
    exact ((A r).le_opNorm _).trans
      (mul_le_mul (hA r).2.2 (norm_adjoint_apply_le _ _) (norm_nonneg _) zero_le_one)
  · rintro _ ⟨i, rfl⟩
    have h := tendsto_pi_nhds.1 hgT i
    simp only [← hAg] at h
    exact h

/-- Let `V r : K r → H` be isometries into a separable space with `V r (V r)† → 1` strongly, and let
`G` be a set of operators on `H` with approximants in the *-algebras `E r`. Then every operator `T`
in the bicommutant of `G` is the strong limit of `V r A r (V r)†` for some `A r ∈ E r` with
`‖A r‖ ≤ 2 ‖T‖`, and the adjoints converge strongly to the adjoint of `T`. -/
theorem exists_seq_norm_le_two_mul_tendsto [SeparableSpace H]
    (hV : ∀ ξ, Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ))
    (E : ∀ r, StarSubalgebra ℂ (K r →L[ℂ] K r)) {G : Set (H →L[ℂ] H)}
    (hG : ∀ P ∈ G, ∃ (X : ∀ r, K r →L[ℂ] K r) (Q : ℕ → H →L[ℂ] H), (∀ r, X r ∈ E r) ∧
      (∀ r y, V r (X r y) = Q r (V r y)) ∧ (∀ r y, V r (adjoint (X r) y) = adjoint (Q r) (V r y)) ∧
      Tendsto Q atTop (𝓝 P)) {T : H →L[ℂ] H} (hT : T ∈ Set.centralizer (Set.centralizer G)) :
    ∃ A : ∀ r, K r →L[ℂ] K r, (∀ r, A r ∈ E r) ∧ (∀ r, ‖A r‖ ≤ 2 * ‖T‖) ∧
      (∀ ξ, Tendsto (fun r ↦ V r (A r (adjoint (V r).toContinuousLinearMap ξ))) atTop (𝓝 (T ξ))) ∧
      ∀ ξ, Tendsto (fun r ↦ V r (adjoint (A r) (adjoint (V r).toContinuousLinearMap ξ))) atTop
        (𝓝 (adjoint T ξ)) := by
  have hGD : G ⊆ (approximable V E : Set (H →L[ℂ] H)) := fun P hP ↦ by
    obtain ⟨X, Q, h₁, h₂, h₃, h₄⟩ := hG P hP
    exact ⟨X, Q, h₁, h₂, h₃, h₄⟩
  let N := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (approximable V E : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
  have hN (S : H →L[ℂ] H) : S ∈ N ↔
      S ∈ Set.centralizer (Set.centralizer (approximable V E : Set (H →L[ℂ] H))) := by
    rw [← SetLike.mem_coe, StarSubalgebra.coe_centralizer_centralizer, StarMemClass.star_coe_eq,
      Set.union_self]
  have hTN : T ∈ N := (hN T).2 (Set.centralizer_subset (Set.centralizer_subset hGD) hT)
  obtain rfl | hT₀ := eq_or_ne T 0
  · exact ⟨fun _ ↦ 0, fun r ↦ zero_mem _, by simp, by simp, by simp⟩
  -- The self-adjoint part of a contraction in the bicommutant is a limit.
  have key (a : H →L[ℂ] H) (ha : a ∈ N) (ha₁ : ‖a‖ ≤ 1) := exists_selfAdjoint_seq hV E
    ((hN _).1 (N.smul_mem (add_mem ha (star_mem ha)) 2⁻¹))
    (isSelfAdjoint_half_smul_add_star a) <| by
      rw [norm_smul, norm_inv, Complex.norm_ofNat]
      linarith [(norm_add_le a (star a)).trans_eq (by rw [norm_star])]
  have hτ : (‖T‖ : ℂ) ≠ 0 := by simpa using hT₀
  let a : H →L[ℂ] H := (‖T‖ : ℂ)⁻¹ • T
  have ha : a ∈ N := N.smul_mem hTN _
  have ha₁ : ‖a‖ = 1 := by simp [a, norm_smul, hT₀]
  have haT : (‖T‖ : ℂ) • a = T := smul_inv_smul₀ hτ T
  clear_value a
  obtain ⟨X₁, hE₁, hsa₁, hX₁, hlim₁⟩ := key a ha ha₁.le
  obtain ⟨X₂, hE₂, hsa₂, hX₂, hlim₂⟩ := key (-Complex.I • a) (N.smul_mem ha _)
    (by rw [norm_smul, ha₁]; simp)
  have hI : Complex.I • (2⁻¹ : ℂ) • (-Complex.I • a + star (-Complex.I • a)) =
      (2⁻¹ : ℂ) • (a - star a) := by
    have hs : star (-Complex.I) = Complex.I := by simp
    rw [star_smul, hs, smul_comm, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
      one_smul, neg_one_smul, sub_eq_add_neg]
  have hsum : (2⁻¹ : ℂ) • (a + star a) +
      Complex.I • (2⁻¹ : ℂ) • (-Complex.I • a + star (-Complex.I • a)) = a := by
    rw [hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ a, inv_smul_smul₀ two_ne_zero]
  have hdiff : (2⁻¹ : ℂ) • (a + star a) -
      Complex.I • (2⁻¹ : ℂ) • (-Complex.I • a + star (-Complex.I • a)) = star a := by
    rw [hI, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ (star a), inv_smul_smul₀ two_ne_zero]
  refine ⟨fun r ↦ (‖T‖ : ℂ) • (X₁ r + Complex.I • X₂ r),
    fun r ↦ (E r).smul_mem (add_mem (hE₁ r) ((E r).smul_mem (hE₂ r) _)) _, fun r ↦ ?_, fun ξ ↦ ?_,
    fun ξ ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_norm, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith [hX₁ r, hX₂ r]
  · have h := ((hlim₁ ξ).add ((hlim₂ ξ).const_smul Complex.I)).const_smul (‖T‖ : ℂ)
    rw [← smul_apply, ← add_apply, ← smul_apply, hsum, haT] at h
    simpa only [smul_apply, add_apply, map_smul, map_add] using h
  · have h := ((hlim₁ ξ).sub ((hlim₂ ξ).const_smul Complex.I)).const_smul (‖T‖ : ℂ)
    rw [← smul_apply, ← sub_apply, ← smul_apply, hdiff] at h
    have hT' : (‖T‖ : ℂ) • star a = adjoint T := by
      conv_rhs => rw [← haT, ← star_eq_adjoint, star_smul, Complex.star_def, Complex.conj_ofReal]
    have hA (r : ℕ) : adjoint ((‖T‖ : ℂ) • (X₁ r + Complex.I • X₂ r)) =
        (‖T‖ : ℂ) • (X₁ r - Complex.I • X₂ r) := by
      rw [← star_eq_adjoint, star_smul, star_add, star_smul, (hsa₁ r).star_eq, (hsa₂ r).star_eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [hT'] at h
    simpa only [hA, smul_apply, sub_apply, map_smul, map_sub] using h

/-- Let `V r : K r → H` be isometries with `V r (V r)† → 1` strongly, let `T` be the weak limit of
the bounded sequence `V r A r (V r)†`, and let `P` have approximants `X r` that commute with `A r`.
Then `T` commutes with `P`. -/
theorem commute_of_tendsto_inner_of_intertwine {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    (hV : ∀ ξ, Tendsto (fun r ↦ V r (adjoint (V r).toContinuousLinearMap ξ)) atTop (𝓝 ξ))
    {A : ∀ r, K r →L[ℂ] K r} {M : ℝ} (hM : ∀ r, ‖A r‖ ≤ M) {T : H →L[ℂ] H}
    (hT : ∀ ξ η, Tendsto (fun r ↦ ⟪adjoint (V r).toContinuousLinearMap ξ,
      A r (adjoint (V r).toContinuousLinearMap η)⟫_ℂ) l (𝓝 ⟪ξ, T η⟫_ℂ))
    {X : ∀ r, K r →L[ℂ] K r} {Q : ℕ → H →L[ℂ] H} {P : H →L[ℂ] H}
    (hX : ∀ r y, V r (X r y) = Q r (V r y))
    (hX' : ∀ r y, V r (adjoint (X r) y) = adjoint (Q r) (V r y)) (hQ : Tendsto Q atTop (𝓝 P))
    (hAX : ∀ r, Commute (A r) (X r)) : Commute T P := by
  -- The matrix coefficients also converge for convergent sequences of vectors.
  have key {ξ η : H} {x y : ℕ → H} (hx : Tendsto x l (𝓝 ξ)) (hy : Tendsto y l (𝓝 η)) :
      Tendsto (fun r ↦ ⟪adjoint (V r).toContinuousLinearMap (x r),
        A r (adjoint (V r).toContinuousLinearMap (y r))⟫_ℂ) l (𝓝 ⟪ξ, T η⟫_ℂ) := by
    have hbound (r : ℕ) (x y : H) : ‖⟪adjoint (V r).toContinuousLinearMap x,
        A r (adjoint (V r).toContinuousLinearMap y)⟫_ℂ‖ ≤ ‖x‖ * (M * ‖y‖) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul (norm_adjoint_apply_le _ _) ?_
        (norm_nonneg _) (norm_nonneg _))
      exact ((A r).le_opNorm _).trans (mul_le_mul (hM r) (norm_adjoint_apply_le _ _)
        (norm_nonneg _) ((norm_nonneg _).trans (hM r)))
    have h₁ : Tendsto (fun r ↦ ⟪adjoint (V r).toContinuousLinearMap (x r),
        A r (adjoint (V r).toContinuousLinearMap (y r - η))⟫_ℂ) l (𝓝 0) :=
      squeeze_zero_norm (fun r ↦ hbound r _ _)
        (by simpa using hx.norm.mul ((hy.sub_const η).norm.const_mul M))
    have h₂ : Tendsto (fun r ↦ ⟪adjoint (V r).toContinuousLinearMap (x r - ξ),
        A r (adjoint (V r).toContinuousLinearMap η)⟫_ℂ) l (𝓝 0) :=
      squeeze_zero_norm (fun r ↦ hbound r _ _)
        (by simpa using (hx.sub_const ξ).norm.mul_const (M * ‖η‖))
    refine (((h₁.add h₂).add (hT ξ η)).congr fun r ↦ ?_).trans (by simp)
    simp only [map_sub, inner_sub_left, inner_sub_right]
    ring
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  have h₁ := key (tendsto_const_nhds (x := ξ))
    ((tendsto_apply_of_intertwine hV hX hQ η).mono_left hl)
  have h₂ := key ((tendsto_apply_of_intertwine hV hX' hQ.star ξ).mono_left hl)
    (tendsto_const_nhds (x := η))
  refine (tendsto_nhds_unique h₁ (h₂.congr fun r ↦ ?_)).trans (adjoint_inner_left _ _ _)
  rw [adjoint_apply_self, adjoint_apply_self, adjoint_inner_left]
  exact congrArg _ (DFunLike.congr_fun (hAX r).eq _).symm

end LinearIsometry
