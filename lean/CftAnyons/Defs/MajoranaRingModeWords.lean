/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FieldAnnihilation
public import CftAnyons.Defs.MajoranaRing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Prod.Lex.Basic
import CftAnyons.ForMathlib.HilbertBasisSum

/-!
# The modes of the Majorana ring in the modes of two branches

The modes `(β, m)` of the two branches carry the lexicographic order, in the ring and in the limit,
so the modes of the ring embed as an ordered subset. An intertwiner of two fields maps the word of a
list of modes to the word of its image. A common eigenvector of the number operators is an
eigenvector of their linear combinations.
-/

public section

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

end CftAnyons
