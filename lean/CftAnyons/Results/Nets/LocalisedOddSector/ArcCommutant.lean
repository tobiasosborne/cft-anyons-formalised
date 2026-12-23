/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FermionicLocalisation
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.ProperArc
import CftAnyons.ForMathlib.ClosedRealSubspace
import CftAnyons.ForMathlib.StandardSubspaceNonzero

/-!
# The commutant of the products of two fields in one arc

Let the one-particle vectors be localised by a fermionic standard localisation. An operator that
commutes with the products of two fields localised in one arc, for every proper arc, commutes with
all products of two fields. For two fields of an arc `I` and of the complementary
arc one inserts the squares of two unit vectors that lie in one third arc.
-/

@[expose] public section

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

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
  {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h}

namespace IsFermionicLocalisation

private theorem mono_of_subset (hV : IsFermionicLocalisation V) {S T : Set (OnePoint ℝ)}
    (hST : S ⊆ T) : V S ≤ V T :=
  hV.mono (by rw [Set.sdiff_eq_empty.mpr hST]; exact Set.finite_empty)

/-- Every arc has a one-particle unit vector. `db: fermionic-localisation` -/
theorem exists_norm_eq_one_mem [Nontrivial h] (hV : IsFermionicLocalisation V) (I : ProperArc) :
    ∃ f ∈ V I, ‖f‖ = 1 := by
  obtain ⟨K, hK⟩ := hV.standard (S := (I : Set (OnePoint ℝ)))
    (I.isOpen.interior_eq.symm ▸ I.isConnected.nonempty) I.property.2.2
  exact hK ▸ CftAnyons.exists_norm_eq_one_mem K

/-- Every arc has a one-particle unit vector that is real orthogonal to its space.
`db: fermionic-localisation` -/
theorem exists_norm_eq_one_orthogonal [Nontrivial h] (hV : IsFermionicLocalisation V)
    (I : ProperArc) : ∃ g : h, ‖g‖ = 1 ∧ ∀ f ∈ V I, (inner ℂ f g).re = 0 := by
  obtain ⟨g, hg, hg1⟩ := hV.exists_norm_eq_one_mem I.compl
  refine ⟨g, hg1, ClosedSubmodule.mem_orthogonal_iff_re.mp ?_⟩
  rw [hV.orthogonal I.measurableSet_turns]
  exact hV.mono_of_subset (by rw [ProperArc.coe_compl]; exact interior_subset) hg

/-- There are an arc `I` whose space and the space of the complementary arc generate `h`, unit
vectors of `I` and of the complementary arc, and an arc `J` that contains both. -/
private theorem exists_overlapping_arcs [Nontrivial h] (hV : IsFermionicLocalisation V) :
    ∃ I J : ProperArc, ∃ f₀ g₀ : h, (V I)ᗮ ≤ V I.compl ∧ ‖f₀‖ = 1 ∧ ‖g₀‖ = 1 ∧
      f₀ ∈ V I ∧ f₀ ∈ V J ∧ g₀ ∈ V I.compl ∧ g₀ ∈ V J := by
  let I : ProperArc := .ofIoo 0 1 one_pos
  let J : ProperArc := .ofIoo (-1) 1 (by norm_num)
  let L : ProperArc := .ofIoo (-1) 0 (by norm_num)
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
  -- the complement of `I` is the complementary arc and the two end points
  have hI : ((I : Set (OnePoint ℝ))ᶜ \ I.compl).Finite := by
    refine (Set.toFinite ((↑) '' ({0, 1} : Set ℝ) : Set (OnePoint ℝ))).subset fun p hp ↦ ?_
    by_contra hp'
    refine hp.2 ?_
    rw [ProperArc.coe_compl]
    have hK : IsClosed ((↑) '' Set.Icc (0 : ℝ) 1 : Set (OnePoint ℝ)) :=
      (isCompact_Icc.image OnePoint.continuous_coe).isClosed
    refine interior_maximal (Set.compl_subset_compl.mpr ?_) hK.isOpen_compl fun hpK ↦ ?_
    · rw [ProperArc.coe_ofIoo]
      exact Set.image_mono Set.Ioo_subset_Icc_self
    · rw [← Set.Ioo_union_both zero_le_one, Set.image_union, ← ProperArc.coe_ofIoo 0 1 one_pos]
        at hpK
      exact hpK.elim hp.1 hp'
  obtain ⟨f₀, hf₀, hf⟩ := hV.exists_norm_eq_one_mem I
  obtain ⟨g₀, hg₀, hg⟩ := hV.exists_norm_eq_one_mem L
  exact ⟨I, J, f₀, g₀, (hV.orthogonal I.measurableSet_turns).trans_le (hV.mono hI), hf, hg, hf₀,
    hV.mono_of_subset hIJ hf₀, hV.mono_of_subset hLI hg₀, hV.mono_of_subset hLJ hg₀⟩

/-- An operator that commutes with the products of two fields localised in one arc, for every
proper arc, commutes with all products of two fields. This is the part of
`module: localised-odd-sector.commutant` that concerns the arcs. -/
theorem commute_field_mul_field_of_arcs [Nontrivial h] (hV : IsFermionicLocalisation V)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {S : F →L[ℂ] F}
    (hS : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, Commute S (c f * c g)) (f g : h) :
    Commute S (c f * c g) := by
  obtain ⟨I, J, f₀, g₀, hI, hf₀, hg₀, hfI, hfJ, hgI, hgJ⟩ := hV.exists_overlapping_arcs
  refine commute_field_mul_field hc (hS I) (hS I.compl) (hS J) (fun f ↦ ?_) hf₀ hg₀ hfI hfJ hgI hgJ
    f g
  obtain ⟨f₁, hf₁, f₂, hf₂, h⟩ := exists_add_mem_orthogonal (V I) f
  exact ⟨f₁, hf₁, f₂, hI hf₂, h⟩

end IsFermionicLocalisation

end CftAnyons
