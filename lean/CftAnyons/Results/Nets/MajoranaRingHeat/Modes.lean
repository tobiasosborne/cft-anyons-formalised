/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaRing
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.ForMathlib.HilbertBasisRange
import CftAnyons.Results.Fermion.FockIsometry
import CftAnyons.Results.Fermion.MajoranaRingEnergy
import CftAnyons.Results.Nets.MajoranaHeat
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The modes of the Majorana ring in the modes of two branches

Part of the module `majorana-ring-heat`. The modes `(β, m)` of the two branches carry the
lexicographic order, in the ring and in the limit, so the modes of the ring embed as an ordered
subset. An intertwiner of two Fock representations maps the word of a set of modes to the word of
its image, without a sign. The even words of the ring are eigenvectors of its generator.
-/

@[expose] public section

open ContinuousLinearMap Filter Topology

namespace CftAnyons

/-- The basis vectors of the two branches are a Hilbert basis. `db: two-branch-basis` -/
theorem exists_twoBranchBasis : ∃ e : HilbertBasis (Fin 2 ×ₗ ℕ) ℂ TwoBranchL2,
    ∀ p, e p = twoBranchBasisVector (ofLex p) := by
  obtain ⟨e, he⟩ := (orthonormal_twoBranchBasisVector.comp _
    (ofLex (α := Fin 2 × ℕ)).injective).exists_hilbertBasis fun x hx ↦ by
      refine WithLp.ofLp_injective 2 (Prod.ext (lp.ext (funext fun m ↦ ?_))
        (lp.ext (funext fun m ↦ ?_)))
      · simpa [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_left] using
          hx (toLex (0, m))
      · simpa [twoBranchBasisVector, WithLp.prod_inner_apply, lp.inner_single_left] using
          hx (toLex (1, m))
  exact ⟨e, fun p ↦ congrFun he p⟩

/-- The modes of the ring are an ordered subset of the modes of the two branches. -/
theorem exists_modeEmbedding (r : ℕ) : ∃ φ : Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ,
    ∀ p, φ p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ)) :=
  ⟨.ofStrictMono (fun p ↦ toLex ((ofLex p).1, ((ofLex p).2 : ℕ))) fun p q h ↦ by
    simpa [Prod.Lex.lt_iff] using h, fun _ ↦ rfl⟩

/-- An operator that intertwines two fields and maps vacuum to vacuum maps words to words. -/
theorem map_fieldCreation_word_eq_smul {h h₂ F F₂ ι κ : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω : F} {Ω₂ : F₂} {u : h →ₗ[ℂ] h₂}
    {V : F →L[ℂ] F₂} (hΩ : V Ω = Ω₂) (hV : ∀ f x, V (c f x) = c₂ (u f) (V x))
    {e : ι → h} {e₂ : κ → h₂} {φ : ι → κ} {z : ι → ℂ} (hu : ∀ i, u (e i) = z i • e₂ (φ i))
    (l : List ι) : V ((l.map fun i ↦ fieldCreation c (e i)).prod Ω) =
      (l.map z).prod • ((l.map φ).map fun i ↦ fieldCreation c₂ (e₂ i)).prod Ω₂ := by
  induction l with
  | nil => simp [hΩ]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [map_fieldCreation hV, ih, hu, fieldCreation_smul, smul_apply, map_smul, smul_smul]

/-- The partition function of the two branches is finite. -/
theorem summable_exp_neg_twoBranchEnergy {t : ℝ} (ht : 0 < t) :
    Summable fun S : Finset (Fin 2 ×ₗ ℕ) ↦
      Real.exp (-(t * ∑ p ∈ S, (((ofLex p).2 : ℝ) + 1 / 2))) := by
  have h₁ : Summable fun n : ℕ ↦ Real.exp (-(t * ((n : ℝ) + 1 / 2))) := by
    simpa [Function.comp_def] using
      (summable_exp_neg_sum_half_integer ht).comp_injective Finset.singleton_injective
  have h₂ : Summable fun p : Fin 2 ×ₗ ℕ ↦ Real.exp (-(t * (((ofLex p).2 : ℝ) + 1 / 2))) := by
    have h := (Summable.of_finite (f := fun _ : Fin 2 ↦ (1 : ℝ))).mul_of_nonneg h₁
      (fun _ ↦ zero_le_one) fun _ ↦ (Real.exp_pos _).le
    simpa [Function.comp_def] using h.comp_injective (ofLex (α := Fin 2 × ℕ)).injective
  refine (summable_finsetProd_of_summable_nonneg (fun p ↦ (Real.exp_pos _).le) h₂).congr fun S ↦ ?_
  rw [← Real.exp_sum, Finset.sum_neg_distrib, Finset.mul_sum]

/-- The energy of a mode of the ring converges to the energy of the mode of the branch. -/
theorem tendsto_majoranaRingEnergy (m : ℕ) :
    Tendsto (fun r : ℕ ↦ r / Real.pi * (2 * Real.sin (2 * Real.pi * (m + 1 / 2) / (4 * r)))) atTop
      (𝓝 (m + 1 / 2 : ℝ)) := by
  have h : Tendsto (fun r : ℕ ↦ (m + 1 / 2 : ℝ) - Real.pi ^ 2 * (m + 1 / 2) ^ 3 / (24 * r ^ 2))
      atTop (𝓝 (m + 1 / 2 - 0 : ℝ)) := by
    refine .const_sub _ (Tendsto.const_div_atTop ?_ _)
    exact ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop m] with r hr
  · linarith [(majoranaRingEnergy_bounds hr).2.2]
  · exact (majoranaRingEnergy_bounds hr).2.1

/-- The embedding of the ring on the basis vectors. `db: majorana-ring-embedding` -/
theorem majoranaRingEmbedding_single {r : ℕ} (p : Fin 2 × Fin r) :
    majoranaRingEmbedding r (EuclideanSpace.single p 1) = twoBranchBasisVector (p.1, p.2) := by
  have h := (EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).toBasis.constr_basis ℂ
    (fun p ↦ twoBranchBasisVector (p.1, p.2)) p
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact h

/-- The basis vectors of the modes of the ring, in lexicographic order, are a Hilbert basis.
`db: majorana-ring-modes` -/
theorem exists_modesBasis (r : ℕ) : ∃ e : HilbertBasis (Fin 2 ×ₗ Fin r) ℂ (MajoranaRingModes r),
    ∀ p, e p = EuclideanSpace.single (ofLex p) 1 :=
  ⟨((EuclideanSpace.basisFun (Fin 2 × Fin r) ℂ).reindex toLex).toHilbertBasis, fun p ↦ by simp⟩

/-- A common eigenvector of the number operators of the modes is an eigenvector of their linear
combinations. -/
theorem sum_smul_number_apply {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] {r : ℕ}
    {c' : MajoranaRingModes r →ₗ[ℝ] (F' →L[ℂ] F')} (S : Finset (Fin 2 ×ₗ Fin r)) {ξ : F'}
    (hξ : ∀ p, fieldCreation c' (EuclideanSpace.single p 1)
      (fieldAnnihilation c' (EuclideanSpace.single p 1) ξ) = if toLex p ∈ S then ξ else 0)
    (z : Fin 2 × Fin r → ℂ) :
    (∑ p, z p • (fieldCreation c' (EuclideanSpace.single p 1) *
      fieldAnnihilation c' (EuclideanSpace.single p 1))) ξ = (∑ p ∈ S, z (ofLex p)) • ξ := by
  rw [sum_apply, Finset.sum_smul, ← Finset.univ_inter S, ← Finset.sum_ite_mem,
    ← Equiv.sum_comp toLex]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_apply, mul_apply_eq_comp, hξ, ofLex_toLex, smul_ite, smul_zero]

/-- A finite set of modes of the two branches consists of modes of the ring if the ring is large. -/
theorem eventually_mem_range_map {φ : ∀ r, Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ}
    (hφ : ∀ r p, φ r p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ)))
    (S : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) :
    ∀ᶠ r in atTop, S ∈ Set.range fun T : {S : Finset (Fin 2 ×ₗ Fin r) // Even S.card} ↦
      (⟨T.1.map (φ r).toEmbedding, by simpa using T.2⟩ :
        {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card}) := by
  have h : ∀ᶠ r : ℕ in atTop, ∀ p ∈ S.1, (ofLex p).2 < r :=
    (Filter.eventually_all_finset S.1).mpr fun p _ ↦ eventually_gt_atTop _
  filter_upwards [h] with r hr
  obtain ⟨T, -, hT⟩ := (Finset.subset_map_iff (f := (φ r).toEmbedding) (t := .univ)).mp
    fun p hp ↦ Finset.mem_map.mpr
      ⟨toLex ((ofLex p).1, ⟨(ofLex p).2, hr p hp⟩), Finset.mem_univ _, by simp [hφ]⟩
  exact ⟨⟨T, by simpa [hT] using S.2⟩, Subtype.ext hT.symm⟩

/-- A common eigenvector of the number operators of the modes of the ring in the even part is an
eigenvector of the generator. -/
private theorem majoranaRingGenerator_apply_eq_smul {F' K : Type*}
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {r : ℕ} {c' : MajoranaRingModes r →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} (j' : K →ₗᵢ[ℂ] F')
    (hc' : IsFockRep c' Ω') (S : Finset (Fin 2 ×ₗ Fin r)) {ξ : K}
    (hξ : ∀ p, fieldCreation c' (EuclideanSpace.single p 1)
      (fieldAnnihilation c' (EuclideanSpace.single p 1) (j' ξ)) =
        if toLex p ∈ S then j' ξ else 0) :
    majoranaRingGenerator r c' j' ξ = ((∑ p ∈ S,
      r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) : ℝ) : ℂ) •
        ξ := by
  obtain rfl | hr := r.eq_zero_or_pos
  · simp [majoranaRingGenerator]
  have hsum := sum_smul_number_apply S hξ
    fun p ↦ (2 * Real.sin (2 * Real.pi * (p.2 + 1 / 2) / (4 * r)) : ℂ)
  have hadj : adjoint j'.toContinuousLinearMap (j' ξ) = ξ :=
    DFunLike.congr_fun (LinearIsometry.adjoint_comp_self j') ξ
  rw [majoranaRingGenerator, majoranaRingHamiltonian_eq hr hc', add_sub_cancel_left,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply,
    LinearIsometry.coe_toContinuousLinearMap, hsum, smul_smul, map_smul, hadj, Finset.mul_sum]
  push_cast
  rfl

/-- The even words of the ring are a Hilbert basis of the even part of its Fock space. They are
eigenvectors of the generator, and the isometry into the even part of the limit maps them to the
even words of the same modes. -/
theorem exists_ringBasis {F H F' K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
    {e : Fin 2 ×ₗ ℕ → TwoBranchL2} (he : ∀ p, e p = twoBranchBasisVector (ofLex p))
    {b : {S : Finset (Fin 2 ×ₗ ℕ) // Even S.card} → H}
    (hb : ∀ S, j (b S) = ((S.1.sort (· ≤ ·)).map fun i ↦ fieldCreation c (e i)).prod Ω)
    {r : ℕ} {c' : MajoranaRingModes r →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} {j' : K →ₗᵢ[ℂ] F'}
    (hc' : IsFockRep c' Ω') (hj' : IsEvenPart c' Ω' j')
    {U : F' →ₗᵢ[ℂ] F} (hU : U Ω' = Ω)
    (hUc : ∀ f x, U (c' f x) = c (majoranaRingEmbedding r f) (U x))
    {V : K →ₗᵢ[ℂ] H} (hV : ∀ x, j (V x) = U (j' x))
    {φ : Fin 2 ×ₗ Fin r ↪o Fin 2 ×ₗ ℕ} (hφ : ∀ p, φ p = toLex ((ofLex p).1, ((ofLex p).2 : ℕ))) :
    ∃ a : HilbertBasis {S : Finset (Fin 2 ×ₗ Fin r) // Even S.card} ℂ K,
      (∀ S, V (a S) = b ⟨S.1.map φ.toEmbedding, by simpa using S.2⟩) ∧
      ∀ S, majoranaRingGenerator r c' j' (a S) = ((∑ p ∈ S.1.map φ.toEmbedding,
        r / Real.pi * (2 * Real.sin (2 * Real.pi * ((ofLex p).2 + 1 / 2) / (4 * r))) : ℝ) : ℂ) •
          a S := by
  obtain ⟨e', he'⟩ := exists_modesBasis r
  obtain ⟨B, hBw, hBn, hBj⟩ := hc'.exists_occupationBasis e'
  obtain ⟨a, ha⟩ := B.exists_of_mem_range_or_orthogonal j' (hBj j' hj')
  have hemb (p) : majoranaRingEmbedding r (e' p) = (1 : ℂ) • e (φ p) := by
    rw [he', he, hφ, one_smul, majoranaRingEmbedding_single, ofLex_toLex]
  refine ⟨a, fun S ↦ j.injective ?_, fun S ↦ ?_⟩
  · have h : U (((S.1.sort (· ≤ ·)).map fun i ↦ fieldCreation c' (e' i)).prod Ω') = _ :=
      map_fieldCreation_word_eq_smul (u := (majoranaRingEmbedding r).toLinearMap)
        (V := U.toContinuousLinearMap) hU hUc hemb (S.1.sort (· ≤ ·))
    rw [hV, ha, hBw, hb, h, List.map_const', List.prod_replicate, one_pow, one_smul]
    congr 3
    exact (φ.strictMono.strictMonoOn _).map_finsetSort (f := φ.toEmbedding)
  · rw [majoranaRingGenerator_apply_eq_smul j' hc' S.1 fun p ↦ ?_]
    · rw [Finset.sum_map]
      simp [hφ]
    · have h := hBn S.1 (toLex p)
      rwa [he', ofLex_toLex, ← ha] at h

end CftAnyons
