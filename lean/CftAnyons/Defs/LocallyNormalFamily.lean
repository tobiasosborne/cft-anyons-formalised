/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism
import CftAnyons.ForMathlib.VonNeumannAlgebraMap
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Locally normal families of representations of a circle net

A representation of a net on the proper arcs is a family of maps, one for each arc, and not one
map: two arcs that cover the circle need not give the same value on the operators they share.
The rules below change a family on fewer arcs, off the local algebras, or on the target side. -/

@[expose] public section

open Set

namespace CftAnyons

variable {H K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

/-- One map for each arc of `S`: it is a locally normal representation of the algebra of its arc,
and the maps of two nested arcs agree on the smaller algebra. `db: locally-normal-family` -/
structure CircleNet.IsLocallyNormalFamily (A : CircleNet H) (S : Set ProperArc)
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) : Prop where
  /-- Each map represents the algebra of its arc. `db: locally-normal-family` -/
  rep : ∀ I ∈ S, A.IsLocallyNormalRep {I} (π I)
  /-- The maps of nested arcs agree on the smaller algebra. `db: locally-normal-family` -/
  compatible : ∀ I ∈ S, ∀ J ∈ S, I ≤ J → ∀ a ∈ A.algebras I, π I a = π J a

namespace CircleNet

variable {A : CircleNet H} {S T : Set ProperArc}

/-! ### Rules for one map -/

section rep
variable {π π' : (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A locally normal representation does not increase the norm on a local algebra.
`db: locally-normal-representation` -/
theorem IsLocallyNormalRep.norm_apply_le (h : A.IsLocallyNormalRep S π) {I : ProperArc}
    (hI : I ∈ S) {a : H →L[ℂ] H} (ha : a ∈ A.algebras I) : ‖π a‖ ≤ ‖a‖ :=
  (A.algebras I).norm_map_le h.map_one (h.map_add I hI) (h.map_smul I hI) (h.map_mul I hI)
    (h.map_star I hI) ha

/-- A locally normal representation on one arc is one on every smaller arc.
`db: locally-normal-representation` -/
theorem IsLocallyNormalRep.of_le {I J : ProperArc} (h : A.IsLocallyNormalRep {J} π)
    (hIJ : I ≤ J) : A.IsLocallyNormalRep {I} π := by
  have hm := A.algebras.monotone hIJ
  refine ⟨h.map_one, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · exact fun a ha b hb ↦ h.map_add J rfl a (hm ha) b (hm hb)
  · exact fun z a ha ↦ h.map_smul J rfl z a (hm ha)
  · exact fun a ha b hb ↦ h.map_mul J rfl a (hm ha) b (hm hb)
  · exact fun a ha ↦ h.map_star J rfl a (hm ha)
  · exact (h.normal J rfl).mono hm

/-- Values off the algebra of the arc do not matter. `db: locally-normal-representation` -/
theorem IsLocallyNormalRep.congr {I : ProperArc} (h : A.IsLocallyNormalRep {I} π)
    (he : EqOn π' π (A.algebras I)) : A.IsLocallyNormalRep {I} π' := by
  refine ⟨(he (one_mem _)).trans h.map_one, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro _ rfl
  · intro a ha b hb
    rw [he (add_mem ha hb), he ha, he hb, h.map_add _ rfl a ha b hb]
  · intro z a ha
    rw [he ((A.algebras _).toStarSubalgebra.smul_mem ha z), he ha, h.map_smul _ rfl z a ha]
  · intro a ha b hb
    rw [he (mul_mem ha hb), he ha, he hb, h.map_mul _ rfl a ha b hb]
  · intro a ha
    rw [he (star_mem ha), he ha, h.map_star _ rfl a ha]
  · exact fun r ↦ (h.normal _ rfl r).congr fun X hX ↦ he hX.1

/-- A normal unital star homomorphism after a locally normal representation gives another one.
`db: locally-normal-representation` -/
theorem IsLocallyNormalRep.starAlgHom_comp (h : A.IsLocallyNormalRep S π)
    (φ : (K →L[ℂ] K) →⋆ₐ[ℂ] (K' →L[ℂ] K')) (hφ : IsNormalOn univ φ) :
    A.IsLocallyNormalRep S (fun a ↦ φ (π a)) where
  map_one := by simp only [h.map_one, _root_.map_one]
  map_add I hI a ha b hb := by simp only [h.map_add I hI a ha b hb, _root_.map_add]
  map_smul I hI z a ha := by simp only [h.map_smul I hI z a ha, _root_.map_smul]
  map_mul I hI a ha b hb := by simp only [h.map_mul I hI a ha b hb, _root_.map_mul]
  map_star I hI a ha := by simp only [h.map_star I hI a ha, StarHomClass.map_star φ]
  normal I hI := hφ.comp (h.normal I hI) fun r ↦
    ⟨r, fun _ hX hr ↦ ⟨mem_univ _, (h.norm_apply_le hI hX).trans hr⟩⟩

/-- Conjugation by a unitary is a normal map. -/
private theorem isNormalOn_conj (V : unitary (K →L[ℂ] K)) (M : Set (K →L[ℂ] K)) :
    IsNormalOn M (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) V) :=
  (IsNormalOn.id M).mul (V : K →L[ℂ] K) (star (V : K →L[ℂ] K))

/-- A unitary of the target conjugates a locally normal representation into another one.
`db: locally-normal-representation` -/
theorem IsLocallyNormalRep.conj (h : A.IsLocallyNormalRep S π) (V : unitary (K →L[ℂ] K)) :
    A.IsLocallyNormalRep S (fun a ↦ (V : K →L[ℂ] K) * π a * star (V : K →L[ℂ] K)) :=
  h.starAlgHom_comp (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) V).toStarAlgHom (isNormalOn_conj V _)

end rep

/-! ### Rules for a family -/

section family
variable {π π' : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}

/-- A locally normal family restricts to fewer arcs. `db: locally-normal-family` -/
theorem IsLocallyNormalFamily.mono (h : A.IsLocallyNormalFamily T π) (hST : S ⊆ T) :
    A.IsLocallyNormalFamily S π where
  rep I hI := h.rep I (hST hI)
  compatible I hI J hJ := h.compatible I (hST hI) J (hST hJ)

/-- Values off the algebras of the arcs do not matter. `db: locally-normal-family` -/
theorem IsLocallyNormalFamily.congr (h : A.IsLocallyNormalFamily S π)
    (he : ∀ I ∈ S, EqOn (π' I) (π I) (A.algebras I)) : A.IsLocallyNormalFamily S π' where
  rep I hI := (h.rep I hI).congr (he I hI)
  compatible I hI J hJ hIJ a ha := by
    rw [he I hI ha, he J hJ (A.algebras.monotone hIJ ha), h.compatible I hI J hJ hIJ a ha]

/-- A normal unital star homomorphism after a locally normal family gives another one.
`db: locally-normal-family` -/
theorem IsLocallyNormalFamily.starAlgHom_comp (h : A.IsLocallyNormalFamily S π)
    (φ : (K →L[ℂ] K) →⋆ₐ[ℂ] (K' →L[ℂ] K')) (hφ : IsNormalOn univ φ) :
    A.IsLocallyNormalFamily S (fun I a ↦ φ (π I a)) where
  rep I hI := (h.rep I hI).starAlgHom_comp φ hφ
  compatible I hI J hJ hIJ a ha := by rw [h.compatible I hI J hJ hIJ a ha]

/-- A unitary of the target conjugates a locally normal family into another one.
`db: locally-normal-family` -/
theorem IsLocallyNormalFamily.conj (h : A.IsLocallyNormalFamily S π) (V : unitary (K →L[ℂ] K)) :
    A.IsLocallyNormalFamily S (fun I a ↦ (V : K →L[ℂ] K) * π I a * star (V : K →L[ℂ] K)) where
  rep I hI := (h.rep I hI).conj V
  compatible I hI J hJ hIJ a ha := by rw [h.compatible I hI J hJ hIJ a ha]

/-- One locally normal representation on a set of arcs is a constant family there.
`db: locally-normal-family` -/
theorem IsLocallyNormalRep.isLocallyNormalFamily {σ : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (h : A.IsLocallyNormalRep S σ) : A.IsLocallyNormalFamily S (fun _ ↦ σ) where
  rep _ hI := h.mono (singleton_subset_iff.2 hI)
  compatible _ _ _ _ _ _ _ := rfl

end family

/-- The vacuum representation: the identity on every arc. `db: locally-normal-family` -/
theorem isLocallyNormalFamily_id (A : CircleNet H) (S : Set ProperArc) :
    A.IsLocallyNormalFamily S (fun _ ↦ id) :=
  (isLocallyNormalRep_id A S).isLocallyNormalFamily

/-! ### A family of representations that are not compatible -/

/-- The von Neumann algebra generated by a self-adjoint operator. -/
private noncomputable def generatedAlgebra (p : H →L[ℂ] H) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.centralizer {p})
  centralizer_centralizer' := by simp

private theorem mem_generatedAlgebra {p : H →L[ℂ] H} (hp : IsSelfAdjoint p) :
    p ∈ generatedAlgebra p := by
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun c hc ↦ ?_
  have h : p * c = c * p := hc p rfl
  exact ⟨h.symm, by simpa [hp.star_eq] using congrArg star h⟩

private theorem generatedAlgebra_commute (p : H →L[ℂ] H) :
    ∀ a ∈ generatedAlgebra p, ∀ b ∈ generatedAlgebra p, Commute a b := by
  have hsub : ∀ a ∈ generatedAlgebra p, a ∈ Set.centralizer (Set.centralizer {p}) :=
    fun a ha c hc ↦ ((StarSubalgebra.mem_centralizer_iff ℂ).1 ha c hc).1
  exact fun a ha b hb ↦ Set.centralizer_centralizer_comm_of_comm
    (Set.pairwise_singleton _ _) a (hsub a ha) b (hsub b hb)

/-- The net with the same commutative algebra, generated by `p`, on every arc. -/
private noncomputable def constantNet (p : H →L[ℂ] H) (ξ : H) (hξ : ‖ξ‖ = 1) : CircleNet H where
  algebras := OrderHom.const _ (generatedAlgebra p)
  locality _ := generatedAlgebra_commute p
  vacuum := ξ
  vacuum_norm := hξ

/-- Compatibility is a condition of its own: there are a net and locally normal representations of
the algebras of all proper arcs that do not form a locally normal family.
`db: locally-normal-family` -/
theorem exists_rep_not_isLocallyNormalFamily :
    ∃ (A : CircleNet (EuclideanSpace ℂ (Fin 2)))
      (π : ProperArc → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      (∀ I, A.IsLocallyNormalRep {I} (π I)) ∧ ¬A.IsLocallyNormalFamily univ π := by
  classical
  -- On one arc the identity, on the others the flip of the two coordinates.
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  let p := e !![1, 0; 0, 0]
  have hu : e !![0, 1; 1, 0] ∈ unitary _ := by
    have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary _ := by
      rw [Unitary.mem_iff]
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply]
    exact Unitary.map_mem e h
  have hp : IsSelfAdjoint p := by
    have h : IsSelfAdjoint (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact h.map e
  let A := constantNet p (EuclideanSpace.single 0 1) (by simp)
  let I := ProperArc.ofIoo 0 1 zero_lt_one
  let J := ProperArc.ofIoo 0 2 zero_lt_two
  have hsub : (((↑) : ℝ → OnePoint ℝ) '' Ioo 0 1) ⊆ ((↑) : ℝ → OnePoint ℝ) '' Ioo 0 2 :=
    image_mono (Ioo_subset_Ioo_right one_le_two)
  have hIJ : I ≤ J := by
    change (I : Set (OnePoint ℝ)) ⊆ J
    simpa only [I, J, ProperArc.coe_ofIoo] using hsub
  have hne : J ≠ I := fun h ↦ by
    have h' := congrArg ((↑) : ProperArc → Set (OnePoint ℝ)) h
    simp only [I, J, ProperArc.coe_ofIoo] at h'
    have := OnePoint.coe_injective.image_injective h'
    have h₁ : (1 : ℝ) ∈ Ioo (0 : ℝ) 1 := this ▸ ⟨zero_lt_one, one_lt_two⟩
    exact lt_irrefl _ h₁.2
  have hid (L : ProperArc) := isLocallyNormalRep_id A {L}
  refine ⟨A, fun L ↦ if L = I then id else fun a ↦ e !![0, 1; 1, 0] * a * star (e !![0, 1; 1, 0]),
    fun L ↦ ?_, fun h ↦ ?_⟩
  · dsimp only
    split_ifs
    · exact hid L
    · exact (hid L).conj ⟨_, hu⟩
  · have h' := h.compatible I (mem_univ _) J (mem_univ _) hIJ p (mem_generatedAlgebra hp)
    simp only [ite_true, ite_eq_right hne, id, p, ← map_star, ← map_mul] at h'
    have := congrFun₂ (e.injective h') 0 0
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply] at this

end CircleNet
end CftAnyons
