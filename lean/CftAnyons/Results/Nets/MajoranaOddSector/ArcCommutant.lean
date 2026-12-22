/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.MajoranaSpace
public import CftAnyons.Defs.ProperArc
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.Ell2Basis
import CftAnyons.ForMathlib.StandardSubspaceNonzero
import CftAnyons.Results.Fermion.OddPartRules
import CftAnyons.Results.Nets.MajoranaOneParticle

/-!
# The commutant of the products of two fields in one arc

An operator that commutes with the products of two fields localised in one arc, for every proper
arc, commutes with all products of two fields. So it is a combination of the identity and the
parity. The same holds for an operator between two invariant subspaces that intertwines the
products.
-/

@[expose] public section

open ContinuousLinearMap
open scoped ClosedSubmodule

namespace CftAnyons

section general

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]

private theorem exists_norm_eq_one_mem [Nontrivial h] (S : StandardSubspace h) :
    ∃ f ∈ S.toClosedSubmodule, ‖f‖ = 1 := by
  obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ S.toClosedSubmodule, x ≠ 0 := by
    by_contra! h
    exact S.toClosedSubmodule_ne_bot
      (eq_bot_iff.mpr fun x hx ↦ ClosedSubmodule.mem_bot.mpr (h x hx))
  refine ⟨‖x‖⁻¹ • x, S.toClosedSubmodule.smul_mem _ hx, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]

private theorem exists_add_mem_orthogonal [CompleteSpace h] (S : ClosedSubmodule ℝ h) (f : h) :
    ∃ f₁ ∈ S, ∃ f₂ ∈ Sᗮ, f = f₁ + f₂ := by
  have : CompleteSpace S.toSubmodule := S.isClosed.completeSpace_coe
  exact S.toSubmodule.exists_add_mem_mem_orthogonal f

/-- Let every vector be a sum of vectors of `V` and `V'`, and let `f₀` and `g₀` be unit vectors of
`V` and `V'` that lie in one set `W`. An operator that commutes with the products of two fields of
each of the three sets commutes with all products of two fields. -/
private theorem commute_field_mul_field {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {S : F →L[ℂ] F}
    {V V' W : Set h} (hV : ∀ f ∈ V, ∀ g ∈ V, Commute S (c f * c g))
    (hV' : ∀ f ∈ V', ∀ g ∈ V', Commute S (c f * c g))
    (hW : ∀ f ∈ W, ∀ g ∈ W, Commute S (c f * c g)) (hVV' : ∀ f, ∃ f₁ ∈ V, ∃ f₂ ∈ V', f = f₁ + f₂)
    {f₀ g₀ : h} (hf₀ : ‖f₀‖ = 1) (hg₀ : ‖g₀‖ = 1) (hfV : f₀ ∈ V) (hfW : f₀ ∈ W) (hgV : g₀ ∈ V')
    (hgW : g₀ ∈ W) (f g : h) : Commute S (c f * c g) := by
  have hsq {f : h} (hf : ‖f‖ = 1) : c f * c f = 1 := by simp [hc.mul_self, hf]
  have hmix {e e' f g : h} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hf : Commute S (c f * c e))
      (hee' : Commute S (c e * c e')) (hg : Commute S (c e' * c g)) : Commute S (c f * c g) := by
    have h : c f * c g = (c f * c e) * (c e * c e') * (c e' * c g) := by
      calc c f * c g = c f * (c e * c e) * (c e' * c e') * c g := by
            rw [hsq he, hsq he', mul_one, mul_one]
        _ = _ := by simp only [mul_assoc]
    exact h ▸ (hf.mul_right hee').mul_right hg
  obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := hVV' f
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hVV' g
  rw [map_add, map_add, add_mul, mul_add, mul_add]
  exact ((hV f₁ hf₁ g₁ hg₁).add_right (hmix hf₀ hg₀ (hV f₁ hf₁ f₀ hfV) (hW f₀ hfW g₀ hgW)
    (hV' g₀ hgV g₂ hg₂))).add_right ((hmix hg₀ hf₀ (hV' f₂ hf₂ g₀ hgV) (hW g₀ hgW f₀ hfW)
      (hV f₀ hfV g₁ hg₁)).add_right (hV' f₂ hf₂ g₂ hg₂))

end general

/-- Every arc has a one-particle unit vector. `db: majorana-space` -/
theorem exists_norm_eq_one_mem_majoranaSpace (I : ProperArc) :
    ∃ f ∈ majoranaSpace (I : Set (OnePoint ℝ)), ‖f‖ = 1 := by
  have : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := (ell2Basis ℕ).nontrivial
  obtain ⟨K, hK⟩ := exists_standardSubspace_majoranaSpace (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  exact hK ▸ exists_norm_eq_one_mem K

/-- There are an arc `I`, unit vectors of `I` and of the complementary arc, and an arc `J` that
contains both. -/
private theorem exists_overlapping_arcs :
    ∃ I J : ProperArc, ∃ f₀ g₀ : lp (fun _ : ℕ ↦ ℂ) 2, ‖f₀‖ = 1 ∧ ‖g₀‖ = 1 ∧
      f₀ ∈ majoranaSpace (I : Set (OnePoint ℝ)) ∧ f₀ ∈ majoranaSpace (J : Set (OnePoint ℝ)) ∧
      g₀ ∈ majoranaSpace (I.compl : Set (OnePoint ℝ)) ∧
      g₀ ∈ majoranaSpace (J : Set (OnePoint ℝ)) := by
  let I : ProperArc := .ofIoo 0 1 one_pos
  let J : ProperArc := .ofIoo (-1) 1 (by norm_num)
  let L : ProperArc := .ofIoo (-1) 0 (by norm_num)
  have hmono {S T : Set (OnePoint ℝ)} (h : S ⊆ T) : majoranaSpace S ≤ majoranaSpace T :=
    majoranaSpace_mono (by rw [Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty)
  have hIJ : (I : Set (OnePoint ℝ)) ⊆ J := by
    simpa only [I, J, ProperArc.coe_ofIoo] using
      Set.image_mono (Set.Ioo_subset_Ioo_left (by norm_num))
  have hLJ : (L : Set (OnePoint ℝ)) ⊆ J := by
    simpa only [L, J, ProperArc.coe_ofIoo] using
      Set.image_mono (Set.Ioo_subset_Ioo_right zero_le_one)
  have hLI : (L : Set (OnePoint ℝ)) ⊆ I.compl := by
    rw [ProperArc.coe_compl]
    refine interior_maximal (Disjoint.subset_compl_right ?_) L.isOpen
    simp only [L, I, ProperArc.coe_ofIoo]
    refine (Set.disjoint_image_iff OnePoint.coe_injective).mpr
      (Set.disjoint_left.mpr fun x hx hx' ↦ hx.2.not_gt hx'.1)
  obtain ⟨f₀, hf₀, hf⟩ := exists_norm_eq_one_mem_majoranaSpace I
  obtain ⟨g₀, hg₀, hg⟩ := exists_norm_eq_one_mem_majoranaSpace L
  exact ⟨I, J, f₀, g₀, hf, hg, hf₀, hmono hIJ hf₀, hmono hLI hg₀, hmono hLJ hg₀⟩

/-- An operator that commutes with the products of two fields localised in one arc, for every
proper arc, is a combination of the identity and the parity.
`module: majorana-odd-sector.commutant` -/
theorem IsFockRep.exists_eq_smul_add_smul_parity_of_arcs {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {S : F →L[ℂ] F}
    (hS : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), Commute S (c f * c g)) :
    ∃ z w : ℂ, S = z • 1 + w • P := by
  obtain ⟨I, J, f₀, g₀, hf₀, hg₀, hfI, hfJ, hgI, hgJ⟩ := exists_overlapping_arcs
  exact hc.exists_eq_smul_add_smul_parity hP hPc <| commute_field_mul_field hc (hS I) (hS I.compl)
    (hS J) (majoranaSpace_arc_orthogonal I ▸ exists_add_mem_orthogonal _) hf₀ hg₀ hfI hfJ hgI hgJ

/-- Let the range of `k` be invariant under the products of two fields. An operator that intertwines
the products of two fields localised in one arc, for every proper arc, on the ranges of `k` and `l`
is a combination of the identity and the parity. -/
theorem IsFockRep.exists_apply_eq_smul_add_smul_parity {F K H : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {k : K →ₗᵢ[ℂ] F} {l : H →ₗᵢ[ℂ] F}
    (hk : ∀ f g ξ, c f (c g (k ξ)) ∈ Set.range k) {T : K →L[ℂ] H}
    (hT : ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
      ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ ξ,
        l (T (adjoint k.toContinuousLinearMap (c f (c g (k ξ))))) = c f (c g (l (T ξ)))) :
    ∃ z w : ℂ, ∀ ξ, l (T ξ) = z • k ξ + w • P (k ξ) := by
  have hkk (ξ : K) : adjoint k.toContinuousLinearMap (k ξ) = ξ :=
    DFunLike.congr_fun (k.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp k.norm_map) ξ
  -- the products commute with the projection onto the range of `k`
  have hred (f g : lp (fun _ : ℕ ↦ ℂ) 2) (y : F) :
      adjoint k.toContinuousLinearMap (c f (c g y)) =
        adjoint k.toContinuousLinearMap (c f (c g (k (adjoint k.toContinuousLinearMap y)))) := by
    refine ext_inner_left ℂ fun η ↦ ?_
    obtain ⟨ζ, hζ⟩ := hk g f η
    have hmove (x : F) : inner ℂ (k η) (c f (c g x)) = inner ℂ (k ζ) x := by
      rw [hζ]
      exact ((hc.isSelfAdjoint f).isSymmetric _ _).symm.trans
        ((hc.isSelfAdjoint g).isSymmetric _ _).symm
    rw [adjoint_inner_right, adjoint_inner_right]
    refine (hmove y).trans (Eq.trans ?_ (hmove _).symm)
    rw [k.inner_map_map]
    exact (adjoint_inner_right k.toContinuousLinearMap ζ y).symm
  obtain ⟨z, w, h⟩ := hc.exists_eq_smul_add_smul_parity_of_arcs hP hPc
    (S := l.toContinuousLinearMap ∘L T ∘L adjoint k.toContinuousLinearMap) fun I f hf g hg ↦
      ContinuousLinearMap.ext fun y ↦
        (congrArg (fun x ↦ l (T x)) (hred f g y)).trans (hT I f hf g hg _)
  refine ⟨z, w, fun ξ ↦ ?_⟩
  have := DFunLike.congr_fun h (k ξ)
  change l (T (adjoint k.toContinuousLinearMap (k ξ))) = _ at this
  rwa [hkk] at this

end CftAnyons
