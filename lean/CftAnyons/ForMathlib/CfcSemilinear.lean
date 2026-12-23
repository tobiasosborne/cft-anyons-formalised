/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Semilinear intertwiners and the continuous functional calculus

Let `S` and `T` be self-adjoint operators and `A` a continuous linear or antilinear map with
`A S = T A`. Then `A f(S) = f(T) A` in the linear case and `A f(S) = conj f (T) A` in the antilinear
case, for every function `f` that is continuous on both spectra. Both cases are one statement about
maps that are semilinear for a continuous ring homomorphism of `ℂ`.
-/

public section

open Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A continuous ring homomorphism of `ℂ` fixes the real numbers. -/
theorem Complex.map_ofReal_of_continuous {σ : ℂ →+* ℂ} (hσ : Continuous σ) (r : ℝ) :
    σ r = r := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hσ with rfl | rfl
  · rfl
  · exact Complex.conj_ofReal r

namespace ContinuousLinearMap

private theorem star_eq_of_mem_spectrum {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) {z : ℂ}
    (hz : z ∈ spectrum ℂ S) : star z = z := by
  rw [hS.mem_spectrum_eq_re hz]
  exact Complex.conj_ofReal _

/-- **Semilinear intertwiners respect the functional calculus.** If `A` is semilinear for a
continuous ring homomorphism `σ` of `ℂ`, that is linear or antilinear, and intertwines the
self-adjoint operators `S` and `T`, then `A f(S) = (σ ∘ f)(T) A`. -/
theorem map_cfc_apply_of_semiconj {σ : ℂ →+* ℂ} (hσ : Continuous σ) {S : E →L[ℂ] E}
    {T : F →L[ℂ] F} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) (A : E →SL[σ] F)
    (h : ∀ x, A (S x) = T (A x)) {f : ℂ → ℂ} (hfS : ContinuousOn f (spectrum ℂ S))
    (hfT : ContinuousOn f (spectrum ℂ T)) (x : E) :
    A (cfc f S x) = cfc (fun z ↦ σ (f z)) T (A x) := by
  let s := spectrum ℂ S ∪ spectrum ℂ T
  have hs : IsCompact s := (spectrum.isCompact S).union (spectrum.isCompact T)
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let i : C(spectrum ℂ S, s) := ⟨Set.inclusion Set.subset_union_left, by fun_prop⟩
  let j : C(spectrum ℂ T, s) := ⟨Set.inclusion Set.subset_union_right, by fun_prop⟩
  let σ' : C(ℂ, ℂ) := ⟨σ, hσ⟩
  have key (g : C(s, ℂ)) : ∀ x, A (cfcHom hS.isStarNormal (g.comp i) x) =
      cfcHom hT.isStarNormal (σ'.comp (g.comp j)) (A x) := by
    have hid : (ContinuousMap.restrict s (.id ℂ)).comp i =
        (ContinuousMap.id ℂ).restrict (spectrum ℂ S) := rfl
    have hidT : σ'.comp ((ContinuousMap.restrict s (.id ℂ)).comp j) =
        (ContinuousMap.id ℂ).restrict (spectrum ℂ T) := by
      ext z
      change σ z = z
      rw [hT.mem_spectrum_eq_re z.2]
      exact Complex.map_ofReal_of_continuous hσ _
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      intro x
      have h1 : (ContinuousMap.const s r).comp i = algebraMap ℂ C(spectrum ℂ S, ℂ) r := rfl
      have h2 : σ'.comp ((ContinuousMap.const s r).comp j) =
          algebraMap ℂ C(spectrum ℂ T, ℂ) (σ r) := rfl
      rw [h1, h2, AlgHomClass.commutes, AlgHomClass.commutes, algebraMap_apply, algebraMap_apply,
        map_smulₛₗ]
    | id =>
      intro x
      rw [hid, hidT, cfcHom_id, cfcHom_id, h]
    | star_id =>
      intro x
      have h1 : (star (ContinuousMap.restrict s (.id ℂ))).comp i =
          (ContinuousMap.restrict s (.id ℂ)).comp i := by
        ext z; exact star_eq_of_mem_spectrum hS z.2
      have h2 : (star (ContinuousMap.restrict s (.id ℂ))).comp j =
          (ContinuousMap.restrict s (.id ℂ)).comp j := by
        ext z; exact star_eq_of_mem_spectrum hT z.2
      rw [h1, h2, hid, hidT, cfcHom_id, cfcHom_id, h]
    | add f g hf hg =>
      intro x
      have h1 : (f + g).comp i = f.comp i + g.comp i := rfl
      have h2 : σ'.comp ((f + g).comp j) = σ'.comp (f.comp j) + σ'.comp (g.comp j) := by
        ext z; exact map_add σ _ _
      rw [h1, h2, map_add, map_add, add_apply, add_apply, map_add, hf, hg]
    | mul f g hf hg =>
      intro x
      have h1 : (f * g).comp i = f.comp i * g.comp i := rfl
      have h2 : σ'.comp ((f * g).comp j) = σ'.comp (f.comp j) * σ'.comp (g.comp j) := by
        ext z; exact map_mul σ _ _
      rw [h1, h2, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hf, hg]
    | frequently f hf =>
      intro x
      suffices hc : IsClosed {g : C(s, ℂ) | A (cfcHom hS.isStarNormal (g.comp i) x) =
          cfcHom hT.isStarNormal (σ'.comp (g.comp j)) (A x)} from
        hc.mem_of_frequently_of_tendsto (hf.mono fun g hg ↦ hg x) tendsto_id
      refine isClosed_eq ?_ ?_
      · exact A.continuous.comp ((ContinuousLinearMap.apply ℂ E x).continuous.comp
          ((cfcHom_continuous hS.isStarNormal).comp (ContinuousMap.continuous_precomp i)))
      · exact (ContinuousLinearMap.apply ℂ F (A x)).continuous.comp
          ((cfcHom_continuous hT.isStarNormal).comp
            ((ContinuousMap.continuous_postcomp σ').comp (ContinuousMap.continuous_precomp j)))
  have hf : ContinuousOn f s :=
    hfS.union_of_isClosed hfT (spectrum.isClosed S) (spectrum.isClosed T)
  rw [cfc_apply f S hS.isStarNormal hfS,
    cfc_apply (fun z ↦ σ (f z)) T hT.isStarNormal (hσ.comp_continuousOn hfT)]
  exact key ⟨s.domRestrict f, hf.domRestrict⟩ x

end ContinuousLinearMap
