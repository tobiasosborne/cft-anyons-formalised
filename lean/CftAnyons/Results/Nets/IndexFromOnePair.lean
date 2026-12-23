/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalImplementers
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.CentralizerImage
import CftAnyons.Results.Nets.FourPointDiffeo
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Finite index of one pair of arcs gives finite two-interval index

Conjugation by a unitary preserves finite index. If a net on the circle has local implementers of
the diffeomorphisms, then those that fix the point at infinity move the two-interval inclusion of
one pair of bounded arcs to that of any other pair. -/

@[expose] public section

open Set

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite index is invariant under conjugation by a unitary. `module: index-from-one-pair.conj` -/
theorem HasFiniteIndex.of_conj {N M N' M' : VonNeumannAlgebra H} (h : HasFiniteIndex N M)
    (u : unitary (H →L[ℂ] H))
    (hN : (fun a : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H)) '' N = N')
    (hM : (fun a : H →L[ℂ] H ↦ (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H)) '' M = M') :
    HasFiniteIndex N' M' := by
  obtain ⟨E, hE, c, hc, hEc⟩ := h
  let α := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) u
  have hβN {x : H →L[ℂ] H} (hx : x ∈ N') : α.symm x ∈ N := by
    rw [← SetLike.mem_coe, ← hN] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (α.symm_apply_apply y).symm ▸ hy
  have hβM {x : H →L[ℂ] H} (hx : x ∈ M') : α.symm x ∈ M := by
    rw [← SetLike.mem_coe, ← hM] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (α.symm_apply_apply y).symm ▸ hy
  have hαN {y : H →L[ℂ] H} (hy : y ∈ N) : α y ∈ N' := by
    rw [← SetLike.mem_coe, ← hN]
    exact mem_image_of_mem _ hy
  refine ⟨fun x ↦ α (E (α.symm x)), ?_, c, hc, fun x hx h₀ ↦ ?_⟩
  · exact {
      le := by
        rw [← SetLike.coe_subset_coe, ← hN, ← hM]
        exact image_mono hE.le
      mem := fun x hx ↦ hαN (hE.mem _ (hβM hx))
      map_add := fun x hx y hy ↦ by rw [map_add, hE.map_add _ (hβM hx) _ (hβM hy), map_add]
      map_smul := fun z x hx ↦ by rw [map_smul, hE.map_smul _ _ (hβM hx), map_smul]
      map_star := fun x hx ↦ by rw [map_star, hE.map_star _ (hβM hx), map_star]
      nonneg := fun x hx h₀ ↦ map_nonneg α (hE.nonneg _ (hβM hx) (map_nonneg α.symm h₀))
      of_mem := fun b hb ↦ by rw [hE.of_mem _ (hβN hb), α.apply_symm_apply]
      bimodule := fun b hb x hx d hd ↦ by
        rw [map_mul, map_mul, hE.bimodule _ (hβN hb) _ (hβM hx) _ (hβN hd), map_mul, map_mul,
          α.apply_symm_apply, α.apply_symm_apply]
      normal := by
        have hβ : IsNormalOn (M' : Set (H →L[ℂ] H)) α.symm :=
          (IsNormalOn.id _).mul (star (u : H →L[ℂ] H)) (u : H →L[ℂ] H)
        have hnorm (X : H →L[ℂ] H) : ‖α.symm X‖ = ‖X‖ :=
          (CStarRing.norm_mul_coe_unitary _ u).trans
            (CStarRing.norm_coe_unitary_mul (star u) X)
        exact (hE.normal.comp hβ fun r ↦ ⟨r, fun X hX hr ↦
          ⟨hβM hX, (hnorm X).trans_le hr⟩⟩).mul (u : H →L[ℂ] H) (star (u : H →L[ℂ] H)) }
  · have h := OrderHomClass.mono α (hEc _ (hβM hx) (map_nonneg α.symm h₀))
    rwa [← Complex.coe_smul, map_smul, α.apply_symm_apply, Complex.coe_smul] at h

namespace CircleNet

variable {A : CircleNet H}

private theorem isBounded_map_iff {g : OnePoint ℝ ≃ₜ OnePoint ℝ}
    (hg : g OnePoint.infty = OnePoint.infty) {I : ProperArc} :
    (I.map g).IsBounded ↔ I.IsBounded := by
  rw [ProperArc.IsBounded, ProperArc.IsBounded, ProperArc.coe_map, ← g.image_closure]
  nth_rw 1 [← hg]
  rw [g.injective.mem_set_image]

private theorem map_surjective (g : OnePoint ℝ ≃ₜ OnePoint ℝ) :
    Function.Surjective (ProperArc.map g) := fun I ↦
  ⟨I.map g.symm, ProperArc.ext (by simp [image_image])⟩

/-- An implementer moves the algebra of two arcs to the algebra of their images. -/
private theorem image_twoArcAlgebra {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) (g : circleDiffeoGroup) (I J : ProperArc) :
    (fun a : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) ''
      A.twoArcAlgebra I J = A.twoArcAlgebra (I.map g.val) (J.map g.val) := by
  have h (S : Set (H →L[ℂ] H)) :
      (fun a : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) '' centralizer S =
        centralizer ((fun a ↦ (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) '' S) :=
    image_centralizer (Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (U g)).toMulEquiv S
  rw [coe_twoArcAlgebra, coe_twoArcAlgebra, ← hU.covariant, ← hU.covariant, ← image_union, h, h]

/-- An implementer of a diffeomorphism that fixes the point at infinity moves the dual algebra of
two arcs to the dual algebra of their images. -/
private theorem image_twoArcDual {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U) {g : circleDiffeoGroup}
    (hg : g.val OnePoint.infty = OnePoint.infty) (I J : ProperArc) :
    (fun a : H →L[ℂ] H ↦ (U g : H →L[ℂ] H) * a * star (U g : H →L[ℂ] H)) ''
      A.twoArcDual I J = A.twoArcDual (I.map g.val) (J.map g.val) := by
  let α := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (U g)
  have key (x : H →L[ℂ] H) :
      α x ∈ A.twoArcDual (I.map g.val) (J.map g.val) ↔ x ∈ A.twoArcDual I J := by
    rw [mem_twoArcDual_iff, mem_twoArcDual_iff, (map_surjective g.val).forall]
    refine forall_congr' fun K ↦ ?_
    have hK : (∀ a ∈ A.algebras (K.map g.val), Commute a (α x)) ↔
        ∀ a ∈ A.algebras K, Commute a x := by
      simp only [← SetLike.mem_coe (p := A.algebras _)]
      rw [← hU.covariant, forall_mem_image]
      exact forall₂_congr fun a _ ↦ commute_map_iff α.injective
    rw [isBounded_map_iff hg, hK]
    simp only [ProperArc.coe_map, disjoint_image_iff g.val.injective]
  ext y
  obtain ⟨x, rfl⟩ := α.surjective y
  exact (α.injective.mem_set_image (s := (A.twoArcDual I J : Set (H →L[ℂ] H)))).trans (key x).symm

/-- The algebra of two arcs does not depend on their order. -/
private theorem twoArcAlgebra_comm (A : CircleNet H) (I J : ProperArc) :
    A.twoArcAlgebra I J = A.twoArcAlgebra J I := by
  apply SetLike.coe_injective
  rw [coe_twoArcAlgebra, coe_twoArcAlgebra, union_comm]

/-- The dual algebra of two arcs does not depend on their order. -/
private theorem twoArcDual_comm (A : CircleNet H) (I J : ProperArc) :
    A.twoArcDual I J = A.twoArcDual J I := by
  ext x
  rw [mem_twoArcDual_iff, mem_twoArcDual_iff]
  exact ⟨fun h K hK h₁ h₂ ↦ h K hK h₂ h₁, fun h K hK h₁ h₂ ↦ h K hK h₂ h₁⟩

/-- **One pair of arcs is enough.** A net on the circle with local implementers of the
diffeomorphisms has finite two-interval index as soon as the two-interval inclusion of one pair of
bounded arcs with disjoint closures has finite index. `module: index-from-one-pair.main` -/
theorem hasFiniteTwoIntervalIndex_of_pair {U : circleDiffeoGroup → unitary (H →L[ℂ] H)}
    (hU : LocalImplementers A circleDiffeoGroup U)
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    (h : HasFiniteIndex (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂)) :
    A.HasFiniteTwoIntervalIndex := by
  intro J₁ J₂ hJ₁ hJ₂ hJ
  obtain ⟨g, hg, hgIJ⟩ := exists_circleDiffeo_map_boundedArcs h₁ h₂ hJ₁ hJ₂ hd hJ
  have key := h.of_conj (U g) (image_twoArcAlgebra hU g I₁ I₂) (image_twoArcDual hU hg I₁ I₂)
  rcases hgIJ with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rwa [e₁, e₂] at key
  · rwa [e₁, e₂, twoArcAlgebra_comm, twoArcDual_comm] at key

end CircleNet

end CftAnyons
